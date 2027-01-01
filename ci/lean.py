#!/usr/bin/env python3
"""Deterministic Lean CI. Only read the sources under base/ and src/."""
from pathlib import Path
import hashlib, json, os, re, subprocess, sys, time
sys.stdout.reconfigure(line_buffering=True)
D=Path(__file__).resolve().parents[1]
os.chdir(D)
work=D/'.build'
ev=D/'evidence'
ev.mkdir(exist_ok=True)
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
files={}
deps={}
groups={}
external=set()
for g in ('base','src'):
    for f in sorted(Path(g).rglob('*.lean')):
        mod='.'.join(f.relative_to(g).with_suffix('').parts)
        assert mod not in files and re.fullmatch(r'[A-Za-z0-9_.]+',mod)
        text=f.read_text(encoding='utf8')
        assert not re.search(r'\b(sorry|admit|axiom|sorryAx|unsafe|native_decide|run_cmd|implemented_by|extern|initialize|partial_fixpoint)\b|#eval',text), f
        files[mod]=f
        groups[mod]=g
        deps[mod]=set(re.findall(r'^import[ \t]+(\S+)',text,re.M))
        external.update(k for k in deps[mod] if k.startswith('Mathlib.'))
base_hashes={f.as_posix():sha(f) for m,f in files.items() if groups[m]=='base'}
assert base_hashes==json.loads(Path('origin.json').read_text())['base_sha256']
order=[]
active=set()
def visit(m):
    assert m not in active, m
    if m in order: return
    active.add(m)
    for k in sorted(deps[m]-external): visit(k)
    active.remove(m)
    order.append(m)
visit('KAMReturn')
assert set(order)=={m for m in files if groups[m]=='base'}
visit('KAMFlow')
assert set(order)==set(files),set(files)-set(order)
if sys.argv[1]=='deps':
    print(' '.join(sorted(external)))
    sys.exit(0)
os.environ['LEAN_PATH']=os.pathsep.join([str(work/'src'),str(work/'base'),os.environ.get('LEAN_PATH','')])
lean=['lean','-j2','-s262144','-DwarningAsError=true']
def run(cmd,log):
    print('>>',*map(str,cmd),flush=True)
    with log.open('w',encoding='utf8') as out:
        p=subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding='utf8')
        for line in p.stdout:
            out.write(line)
            print(line,end='')
        if p.wait():raise SystemExit(p.returncode)
def obj(m):
    return work/groups[m]/(m.replace('.','/')+'.olean')
def object_map(g):
    return {m:sha(obj(m)) for m in order if groups[m]==g}
def compile_one(m):
    target=obj(m)
    target.parent.mkdir(exist_ok=True,parents=True)
    try:
        run(lean+['-R',groups[m],'-o',target,files[m]],ev/(m+'.log'))
    except SystemExit:
        return False
    assert target.stat().st_size>0
    return True
def compile_group(g):
    # Wait for each dependency before launching importers.
    from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
    members={k for k in order if groups[k]==g}
    pending={m:deps[m] & members for m in order if m in members}
    failed,blocked,done=set(),set(),set()
    limit=2 if g=='src' else 1
    running={}
    with ThreadPoolExecutor(max_workers=limit) as pool:
        while pending or running:
            for m,req in list(pending.items()):
                if req & (failed | blocked):
                    blocked.add(m)
                    del pending[m]
                    print('BLOCKED',m)
                elif len(running)<limit and req<=done:
                    running[pool.submit(compile_one,m)]=m
                    del pending[m]
            if not running:
                assert not pending, pending
                break
            for future in wait(running,return_when=FIRST_COMPLETED).done:
                m=running.pop(future)
                ok=future.result()
                (done if ok else failed).add(m)
                print('BUILT' if ok else 'FAILED',m)
    if failed or blocked:
        sys.exit('failed: '+str(sorted(failed))+'; blocked: '+str(sorted(blocked)))
    assert done==members
def build(g):
    dest=work/g
    dest.mkdir(exist_ok=True,parents=True)
    manifest=dest/'objects.json'
    if g=='base' and manifest.exists():
        record=json.loads(manifest.read_text())
        assert record['objects']==object_map(g) and record['sources']==base_hashes
        print('REUSED under source hash',len(record['objects']),'base modules')
    else:
        compile_group(g)
        record={'sources':{f.as_posix():sha(f) for m,f in files.items() if groups[m]==g},'objects':object_map(g)}
        manifest.write_text(json.dumps(record,indent=2))
    (ev/(g+'-objects.json')).write_bytes(manifest.read_bytes())
    print('COMPLETE',g,len(record['objects']))

def audit():
    targets=['KAMDrift.MatrixNF.'+name for name in [
        'Wiener40.original','Original40.velocity41','Original40.finite_follow41',
        'Original40.orbit41','Original40.perturbed41_deriv','ReducedFlow41',
        'Wiener40.original_flow41','double40_original_flow41',
        'Wiener40.kam41','double40_kam41','Return41',
        'Chain40.fullInvariantTorus41_through','Chain40.fullTorusEmbed41_eq_iff',
        'Chain40.fullTorusFlow41_add_on_image','ReducedFlow41.fullTorus41_orbit',
        'Chain40.disjointTorus41_embedding','Chain40.overlapTorus41_embedding',
        'Chain40.disjointTorus41_equivariant','Chain40.overlapTorus41_equivariant',
        'Original40.angular_deriv41','Original40.graph_equation41',
        'Original40.perturbed41_unique','Chain40.perturbed41_continuous',
        'ReducedFlow41.spatialOrbit41_massPhase','ReducedFlow41.trainSpatialOrbit41_coord',
        'Wiener40.fullSpatialFlows41','double40_fullSpatialFlows41',
        'Chain40.torusEmbed41_closed','Chain40.torusEmbed41_invariant',
        'Chain40.invariantTorus41_through','Original40.torus_orbit41']]
    targets+=['KAMModeSums.'+name for name in [
        'unitParameterLaw_cube','unitParameterLaw_resonance_coordinate',
        'unitParameterLaw_bad_bound','unitParameterLaw_good_cube_pos',
        'mode_log_growth','mode_exponential_growth','mode_loss_growth',
        'mode_inverse_small_divisor','physical_parameter_bound','weighted_parameter_envelope_summable',
        'mode_weighted_inverse_loss',
        'resonance_slice_width','lattice_finset_weight_bound','lattice_cutoff_sum']]
    targets+=['KAMCountable.'+name for name in [
        'reserve_finite_series','Steps.simultaneous_bootstrap','Steps.correction_tail',
        'scheduled_coefficients','stripLoss_summable','weighted_inverse_loss']]
    targets+=['KAMSpin.'+name for name in [
        'actionSpin_norm','spinEnergy_canonical','spinEnergy_zero_twist',
        'oscillator_feedback','frame_one_form','spin_resonance_diameter',
        'reduced_rates','mean_normalComponent','automaticReduction_hamiltonian',
        'correction_residual','quadratic_bootstrap','resonance_no_crossing']]
    targets+=['KAMPosterior.'+name for name in [
        'Budget.certify_table','Steps.simultaneous','Steps.correction_tail_identity',
        'Steps.correction_le','Steps.generator_total_le','silver_inverse_bound',
        'silver_shifted_inverse_bound']]
    targets+=['KAMRigidity.'+name for name in [
        'equal_parameters_of_tracking','reference_mass_observation_bound',
        'selected_mass_pos_and_below_reference','reference_mass_cannot_track']]
    targets+=['KAMScalarCertificate.'+name for name in [
        'approximate_division_bound','approximate_inverse_bound','average_inverse_bound',
        'inverse_bound_in_tube','zero_mean_counterterm','shifted_derivative_coefficient_sum',
        'high_order_derivative_budgets','drift_existsUnique_in_closedBall',
        'high_order_drift_inverse','mass_strictAntiOn_squared_perturbation',
        'mass_determines_absolute_perturbation','high_order_mean_square_separation']]
    targets+=['KAMFoldReal.'+name for name in [
        'CurveDerivatives.exists_simple_peak','CurveDerivatives.exactly_two_preimages',
        'ShapeInputs.certified_peak','ShapeInputs.certified_peak_with_narrow_bracket',
        'ShapeInputs.three_tenths_two_positive_masses',
        'ShapeInputs.no_finite_inverse_derivative_at_peak',
        'ShapeInputs.no_finite_correction_derivative_at_peak',
        'ShapeInputs.no_finite_mass_derivative_at_peak']]
    targets+=['KAMFoldReal.'+name for name in [
        'Numerical.cast_grid','Numerical.negative_curvature','Numerical.pointwise_certificate',
        'TailBudget.derivatives','TailBudget.shape','TailBudget.simple_fold','TailBudget.two_masses',
        'TailBudget.quantitative_two_masses']]
    targets+=["KAMDrift.MatrixNF.Chain40.undo_displacement","KAMDrift.MatrixNF.Return41.tracks_first_phase","KAMDrift.MatrixNF.Return41.same_mass_same_label","KAMWinding.pellGap_uniform_divisors","KAMWinding.pellGap_mem_lattice","KAMWinding.pellGap_tendsto_zero"]
    targets+=["KAMWinding.pellLabel_mem_Icc","KAMWinding.pellLabel_safe","KAMWinding.pellLabel_winding","KAMWinding.pellLabel_injective","KAMDrift.MatrixNF.windingHomeomorph41_conjugacy","KAMDrift.MatrixNF.WoundTori41","KAMDrift.MatrixNF.Return41.woundTori41","KAMDrift.MatrixNF.windingRadius_pos","KAMDrift.MatrixNF.WindingReturn41","KAMDrift.MatrixNF.WindingReturn41.index_unique","KAMDrift.MatrixNF.Wiener40.winding_family","KAMDrift.MatrixNF.double40_winding"]
    targets+=["KAMDrift.MatrixNF.Chain40.chartHomeo41","KAMDrift.MatrixNF.windingLift41_conjugacy","KAMDrift.MatrixNF.FixedGap41","KAMDrift.MatrixNF.Return41.fixed_gap_of_shift","KAMDrift.MatrixNF.Wiener40.infinite_fixed_gap","KAMDrift.MatrixNF.double40_infinite_fixed_gap"]
    targets+=["KAMDrift.MatrixNF.label_transfer","KAMDrift.MatrixNF.label_bad_volume","KAMDrift.MatrixNF.LabelSpinor.secant"]
    targets+=["KAMDrift.MatrixNF.Return41.mass_secant","KAMDrift.MatrixNF.compact_label_countable"]
    targets+=["KAMDrift.MatrixNF.label_asymptotic","KAMWinding.winding_approx","KAMDrift.MatrixNF.TrackedMass41.unique_mass","KAMDrift.MatrixNF.TrackedMass41.order","KAMDrift.MatrixNF.Wiener40.select_limit_masses"]
    targets+=["KAMDrift.MatrixNF.FixedGap41.spectrum","KAMDrift.MatrixNF.tracked_fixed_countable","KAMDrift.MatrixNF.woundSet_countable","KAMDrift.MatrixNF.Wiener40.mass_estimate","KAMDrift.MatrixNF.Wiener40.limit_measure","KAMDrift.MatrixNF.Wiener40.typical_mass","KAMDrift.MatrixNF.double40_typical_mass"]
    targets+=["KAMDrift.MatrixNF.FixedGap41.necessary","KAMDrift.MatrixNF.FixedGap41.half_class","KAMDrift.MatrixNF.TrackedMass41.half_iff"]
    targets+=["KAMDrift.MatrixNF.Wiener40.mass_cantor"]
    targets+=["KAMDrift.MatrixNF.FixedGap41.independent_class","KAMDrift.MatrixNF.Wiener40.free_mass_cantor"]
    targets+=["KAMEndpoint.lowDivisor_lower","KAMEndpoint.lowInverse_weighted","KAMEndpoint.lowInverse_weighted_sub","KAMEndpoint.lowInverse_swap_neg","KAMEndpoint.powerWeight_mono","KAMEndpoint.one_le_powerWeight","KAMEndpoint.row_square_bound","KAMEndpoint.schur_finite_bound","KAMEndpoint.schur_finite_norm_le","KAMEndpoint.critical_inverse","KAMEndpoint.critical_inverse_diff"]
    targets+=["KAMEndpoint.shiftedEigenvalue_gap","KAMEndpoint.shiftedEigenvalue_gap_secant","KAMEndpoint.melnikov_window_weight_bound","KAMEndpoint.melnikov_window_diameter","KAMEndpoint.melnikov_window_volume","KAMEndpoint.badRayMode_bound","KAMEndpoint.badRay_bound"]
    targets+=["KAMSharp.energy_neg_on_trapped_window","KAMSharp.action_pos_of_energy_neg","KAMSharp.cos_neg_of_same_energy","KAMSharp.volume_trapped_window","KAMSharp.volume_missed_ge_sqrt"]
    targets+=["KAMEndpoint.latticeBudget_sum","KAMEndpoint.rayExclusion_bound","KAMEndpoint.lattice_ray_bound","KAMBruno.truncated_newton_le","KAMBruno.truncated_newton_summable","KAMBruno.truncated_newton_correction_summable"]
    targets+=["KAMFeedback.connection_jet","KAMFeedback.connection_diagonal_gap","KAMFeedback.connection_in_moving_coordinates","KAMFeedback.connection_in_propagator","KAMFeedback.le_of_prefix_lt","KAMFeedback.feedback_time_of_prefix","KAMFeedback.feedback_time_of_integral","KAMFeedback.feedback_time_window"]
    targets+=["KAMEntropy.finset_card_of_separated","KAMEntropy.mode_card_of_gap","KAMEntropy.mode_card_of_inverse_bound"]
    targets+=["KAMFull.reference_secant","KAMFull.reference_window_volume","KAMFull.reference_windows_volume","KAMFull.frequency_window_slope","KAMFull.frequency_window_volume","KAMFull.combined_frequency_bad_volume","KAMFeedback.liouville_common_phase","KAMFeedback.groupAction_eq_norm","KAMFeedback.liouville_frame","KAMFeedback.hasDerivAt_groupAction","KAMFeedback.hasDerivAt_commonPhase","KAMFeedback.hasDerivAt_frame_pairing","KAMFeedback.full_symplectic_curve"]
    targets+=["KAMFull.measurePreserving_compensatedCoordinates","KAMFull.measurePreserving_compensatedPoint","KAMFull.compensated_slice_volume","KAMFull.compensated_rectangle_volume","KAMFull.compensated_window_volume","KAMFull.compensated_window_volume_of_error","KAMEffective.drift_budget","KAMEffective.drift_prefix_displacement","KAMEffective.radius_sq_le","KAMEffective.radius_tsum_le","KAMEffective.effective_radius_window"]
    targets+=["KAMFull.site_quarter_turn_average","KAMFull.site_real_four_phase_average","KAMFull.hasDerivAt_site_mean_twist","KAMFull.hasDerivAt_site_gradient","KAMFull.site_hessian_modes","KAMFull.site_hessian_small_mixing_coercive","KAMFull.site_hessian_small_mixing_inverse","KAMSite.two_stage_norm_bound","KAMSite.two_stage_reference_error","KAMSite.two_stage_window_volume","KAMSite.existsUnique_two_stage","KAMSite.normalized_error_le","KAMSite.normalized_error_le_half_pow","KAMSite.weighted_error_tail","KAMSite.coordinates_converge","KAMSite.exact_averaging_limit"]
    targets+=["KAMPure.chain_first_commutator","KAMPure.chain_second_commutator","KAMPure.chain_diag_succ","KAMPure.chain_off_formula","KAMPure.chain_diag_bounds","KAMPure.chain_off_bounds","KAMPure.chain_lower_bounds","KAMPure.chain_second_row_square_bound","KAMPure.chain_second_finite_square_bound","KAMPure.weightedSharp_mul","KAMPure.weightedSharp_involutive","KAMPure.frame_skew_rate","KAMPure.reduced_first_column","KAMPure.reduced_upper_right","KAMPure.reduced_lower_right","KAMPure.reduced_lower_right_inverse_rate","KAMPure.weighted_reduced_lower_right","KAMPure.relative_newton_step","KAMPure.stepCap_tail","KAMPure.relative_newton_closed_equation","KAMPure.balanced_square_zero_iff","KAMPure.balanced_square_gap","KAMPure.four_positive_quartic_gap","KAMPure.three_positive_quartic_gap","KAMPure.balanced_quartic_gap","KAMPure.balanced_quartic_zero_iff","KAMPure.balanced_resonant_monomial"]
    targets+=["KAMPure.isClosed_orbitDerivativeRelation_of_local","KAMPure.isClosed_orbitDerivativeRelation","KAMPure.isClosed_orbitResidualRelation","KAMPure.isClosed_orbitGraphStates","KAMPure.relative_newton_closed_orbit","KAMSpring.spring_ratio_decomposition","KAMSpring.spring_ratio_remainder_bounds","KAMSpring.spring_detuning_diagonal","KAMSpring.spring_detuning_bounds","KAMSpring.pythagorean_sides_ge_three","KAMSpring.pythagorean_detuning_ge_half","KAMSpring.pythagorean_frequency_le","KAMSpring.pythagorean_frequency_abs_ge","KAMSpring.non_pythagorean_frequency_abs_ge"]
    targets+=["KAMPure.exists_first_nonzero_tail_moment","KAMPure.exists_first_nonzero_tail_moment_finset","KAMPure.tail_frequency_lower_of_relative_remainder","KAMPure.tail_fourier_coefficient_sum","KAMPure.tail_fourier_oscillation","KAMPure.tail_derivative_coefficient_bound","KAMPure.tail_radius_same_ray","KAMPure.tail_radius_same_ray_of_relative","KAMPure.sum_weighted_tail_radius_sq_le","KAMPure.sum_weighted_tail_radius_same_ray_sq_le"]
    targets+=["KAMPure.abel_reciprocal_sum_succ","KAMPure.tendsto_abel_reciprocal_mean","KAMPure.tendsto_abel_reciprocal_log","KAMPure.linear_all_edges_zero_iff","KAMPure.linear_exists_nonzero_time_iff","KAMPure.linear_edge_abs_sin_int_mul_pi","KAMLinear.linear_shear_change","KAMLinear.linear_shear_unique","KAMLinear.linear_shear_solution_growth"]
    targets+=["KAMRotor.dir_mean_zero","KAMRotor.dir_pull","KAMRotor.dir_commute","KAMRotor.rotor_schedule","KAMRotor.rotor_double_solve"]
    targets+=["KAMRotor.rotor_correction","KAMRotor.angle_homeo","KAMRotor.Approx.identities","KAMRotor.rotor_limit","KAMRotor.Solution.orbit","KAMRotor.rotor_taylor","KAMRotor.rotor_quadratic","KAMRotor.rotor_step","KAMRotor.rotor_sequence"]
    targets+=["KAMRotor.rotor_kernel","KAMRotor.Solution.generate","KAMRotor.Solution.component_deriv","KAMRotor.Solution.choose_class","KAMRotor.rotor_kam","KAMRotor.invariant_graph_kam","KAMRotor.directional_kam","KAMRotor.hamiltonian_kam","KAMRotor.Torus.action_orbit","KAMRotor.pendulum_data","KAMRotor.pendulumV_two_angles"]
    tables=[]
    for job in ('Audit','Replay'):
        script=(Path('ci')/(job+'.txt')).read_text().replace('__MODULES__',', '.join(chr(96)+m for m in order))
        path=work/(job+'.lean')
        log=ev/(job+'.log')
        if job=='Audit':
            script=script.replace('import KAMReturn','import KAMFlow')
            script+='\n#print KAMDrift.MatrixNF.ReducedFlow41\n'
            script+='#print KAMDrift.MatrixNF.Return41\n'
            script+='#print KAMDrift.MatrixNF.FixedGap41\n'
            script+='#print KAMDrift.MatrixNF.WindingReturn41\n'
            script+='#print KAMDrift.MatrixNF.WoundTori41\n'
            script+='#print KAMFoldReal.TailBudget\n'
            for t in targets: script+='#check '+t+'\n#print axioms '+t+'\n'
            flags=[path]
        else:
            flags=['--run',path,'KAMFlow']
        path.write_text(script)
        run(lean+flags,log)
        label='AUDIT' if job=='Audit' else 'MODULE'
        result=log.read_text()
        table={m:int(k) for m,k in re.findall('^'+label+r' (\S+) (\d+)$',result,re.M)}
        assert set(table)==set(order), (set(table)^set(order))
        assert 'sorryAx' not in result
        tables.append(table)
        if job=='Audit':
            assert 'AXIOMS ' in result
            for name in targets:
                assert name in result
        else:
            match=re.findall(r'REPLAYED (\d+) distinct, (\d+) repeats, (\d+) compiler implementations',result)
            assert len(match)==1
            distinct,repeats,special=map(int,match[0])
            assert distinct>0 and distinct+repeats+special==sum(table.values())
    assert tables[0]==tables[1]
    summary=dict(commit=os.getenv('GITHUB_SHA'),baseline=len(base_hashes),extension=len(order)-len(base_hashes),
                 audit=sum(table.values()),replay=distinct,duplicates=repeats,compiler_only=special,
                 fresh_declarations=sum(table[m] for m in table if groups[m]=='src'),
                 declarations_by_module=table)
    (ev/'summary.json').write_text(json.dumps(summary,indent=2))
    print('AUDIT AND REPLAY PASS', {k:v for k,v in summary.items() if k!='declarations_by_module'})
if sys.argv[1] in ('base','src'): build(sys.argv[1])
elif sys.argv[1]=='audit': audit()
else: raise SystemExit('usage: ci/lean.py deps|base|src|audit')

