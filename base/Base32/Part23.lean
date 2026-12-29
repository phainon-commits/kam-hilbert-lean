import Base32.Part22

/- KAMCross.Commutator -/
section

/-! Exact exchange strength on every vector, including all active modes. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace


theorem det24_slot (h : ℝ) (x : V) (j : Fin 2) (n : ℕ) :
    det24 h x (slot23 j n) = (![h,-h] j:ℂ) * x (slot23 j n) := by
  rw [det24,laneDiag23_diag,Function.comp_apply,side_slot23]

theorem det24_anticommute (h : ℝ) (x : V) :
    det24 h (flip24 x) = -flip24 (det24 h x) := by
  apply lp.ext
  funext i
  revert i
  apply at_slots23
  intro j n
  rw [det24_slot,lp.coeFn_neg,Pi.neg_apply,flip24_slot,flip24_slot,det24_slot]
  fin_cases j <;> simp

theorem det24_sq (h : ℝ) (x : V) :
    det24 h (det24 h x) = ((h^2:ℝ):ℂ) • x := by
  apply lp.ext
  funext i
  revert i
  apply at_slots23
  intro j n
  rw [det24_slot,det24_slot,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  fin_cases j <;> simp <;> ring

theorem det24_norm (h : ℝ) (x : V) : ‖det24 h x‖ = |h| * ‖x‖ := by
  have hs : Sym23 (det24 h) := (laneDiag23_diag _).symm
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,sq_abs,@norm_sq_eq_re_inner ℂ,hs x,det24_sq,inner_smul_right,@norm_sq_eq_re_inner ℂ]
  exact Complex.re_ofReal_mul _ _

theorem commutator24_norm (h l : ℝ) (x : V) :
    ‖det24 h ((l:ℂ) • flip24 x) - (l:ℂ) • flip24 (det24 h x)‖ = 2*|h*l| *‖x‖ := by
  rw [map_smul,det24_anticommute,smul_neg,sub_eq_add_neg,← two_smul ℝ,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),norm_neg,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,flip24_norm,det24_norm,abs_mul]
  ring

theorem flip24_rotate (a : ℕ → ℝ) (t : ℝ) (x : V) :
    flip24 (rotateR (a ∘ key23) t x) = rotateR (a ∘ key23) t (flip24 x) := by
  apply lp.ext
  funext i
  revert i
  apply at_slots23
  intro j n
  rw [flip24_slot,rotateR_apply,rotateR_apply,flip24_slot]
  simp only [Function.comp_apply,key_slot23]

theorem flip24_twin (B : HS) (x : V) :
    flip24 (mv (twin23 B) x) = mv (twin23 B) (flip24 x) := by
  let e : Equiv.Perm ℕ := ⟨mate24,mate24,mate24_inv,mate24_inv⟩
  apply lp.ext
  funext i
  revert i
  apply at_slots23
  intro j n
  rw [flip24_slot,mv_apply,mv_apply,← e.tsum_eq]
  apply tsum_congr
  change ∀ k, twin23 B (slot23 (1-j) n,mate24 k) * x (mate24 k) =
    twin23 B (slot23 j n,k) * flip24 x k
  apply at_slots23
  intro i m
  rw [mate24_slot,flip24_slot,twin_slot23,twin_slot23]
  fin_cases i <;> fin_cases j <;> simp

end KAMDrift.MatrixNF

end
end

/- KAMCross.GlobalEnergy -/
section

/-! The two noncommuting parts are included in the same bounded Hamiltonian.
Its derivative along a mild solution depends only on the external drive. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {B : HS} {u : ℝ → Bank21 2} {h l : ℝ}

def power24 (h l : ℝ) (B : HS) (x : Bank21 2) : ℝ :=
  power23 (det24 h) B x +
    l * (⟪flip24 (x 0),mv B (x 0)⟫_ℝ + ⟪flip24 (x 1),mv B (x 1)⟫_ℝ)

theorem pairing24 (h l : ℝ) (x y : Bank21 2) :
    pairing21 ((-Complex.I) • field24 h l x) y =
      pairing21 ((-Complex.I) • modal23 (det24 h) x) y +
      l * (⟪flip24 (x 0),y 0⟫_ℝ + ⟪flip24 (x 1),y 1⟫_ℝ) := by
  simp only [pairing21_apply,Fin.sum_univ_two,Pi.smul_apply,field24,Pi.add_apply,
    smul_add,grad_symbol22,inner_add_left,real_inner_smul_left]
  ring

theorem energy24_map (h l : ℝ) (L : V ≃ₗᵢ[ℂ] V)
    (hd : ∀ z, det24 h (L z) = L (det24 h z))
    (hs : ∀ z, flip24 (L z) = L (flip24 z)) (x : Bank21 2) :
    energy24 h l (fun j => L (x j)) = energy24 h l x := by
  simp only [energy24,modalEnergy23_map L hd,hs,real_complex22,L.inner_map_map]

theorem pairing24_map (h l : ℝ) (L : V ≃ₗᵢ[ℂ] V)
    (hd : ∀ z, det24 h (L z) = L (det24 h z))
    (hs : ∀ z, flip24 (L z) = L (flip24 z)) (x y : Bank21 2) :
    pairing21 ((-Complex.I) • field24 h l (fun j => L (x j))) (fun j => L (y j)) =
      pairing21 ((-Complex.I) • field24 h l x) y := by
  simp only [pairing24,modal_pairing23_map L hd,hs,real_complex22,L.inner_map_map]

theorem field24_power (hb : ∀ i j, star (B (j,i)) = -B (i,j))
    (h l : ℝ) (x : Bank21 2) :
    pairing21 ((-Complex.I) • field24 h l x) (fun j => mv B (x j) + field24 h l x j) =
      power24 h l B x := by
  change pairing21 _ ((fun j => mv B (x j)) + field24 h l x) = _
  rw [map_add,pairing24 h l x (fun j => mv B (x j)),
    modal_pairing23 _ x (fun j => mv B (x j)),skew_energy22 hb,zero_add,pairing21_apply]
  simp only [Pi.smul_apply,skew_self22,Finset.sum_const_zero,add_zero,power24,power23]

theorem Physical21.power24_deriv (hu : Physical21 ω (a ∘ key23) P b (field24 h l) u)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (s : ℝ) :
    HasDerivAt (fun t => energy24 h l (u t)) (power24 h l (P (path ω (lift b) s)) (u s)) s := by
  have he := hu.frame22 hp (field24_law h l).smooth.continuous s
  simp only [frameField22,turnBank22_inv] at he
  have hw := (hasFDerivAt_energy24 h l _).comp_hasDerivAt s he
  have hf : FreeComm23 (det24 h) (a ∘ key23) := (laneDiag23_diag _).free _
  have hm (r : ℝ) (x : Bank21 2) : energy24 h l (turnBank22 (a ∘ key23) r x) =
      energy24 h l x := energy24_map h l (freeUnitary _ r) (hf r) (flip24_rotate a r) x
  have hg (x y : Bank21 2) :
      pairing21 ((-Complex.I) • field24 h l (turnBank22 (a ∘ key23) (-s) x))
        (turnBank22 (a ∘ key23) (-s) y) = pairing21 ((-Complex.I) • field24 h l x) y :=
    pairing24_map h l (freeUnitary _ (-s)) (hf (-s)) (flip24_rotate a (-s)) x y
  simp only [Function.comp_def] at hm hg hw
  simpa only [hm,hg,field24_power (ha s)] using hw

theorem power24_iff (h l : ℝ) (hb : ∀ i j, star (B (j,i)) = -B (i,j)) :
    (∀ x, power24 h l B x = 0) ↔
      (∀ y, det24 h (mv B y) = mv B (det24 h y)) ∧
      (l ≠ 0 → ∀ y, flip24 (mv B y) = mv B (flip24 y)) := by
  rw [← power23_iff_commute (det24_sym h) hb,← power23_iff_commute flip24_symm hb]
  constructor
  · intro H
    have hh (x : V) : ⟪det24 h x,mv B x⟫_ℝ = 0 ∧ l * ⟪flip24 x,mv B x⟫_ℝ = 0 := by
      have h₁ := H ![x,0]
      have h₂ := H ![0,x]
      simp only [power24,power23,Matrix.cons_val_zero,Matrix.cons_val_one,map_zero,
        inner_zero_right,sub_zero,zero_sub,add_zero,zero_add] at h₁ h₂
      constructor <;> linarith
    constructor
    · exact fun x => sub_eq_zero.mpr ((hh _).1.trans (hh _).1.symm)
    · intro hl x
      have hz (y : V) := (mul_eq_zero.mp (hh y).2).resolve_left hl
      exact sub_eq_zero.mpr ((hz _).trans (hz _).symm)
  · rintro ⟨hd,hs⟩ x
    rw [power24,hd,zero_add]
    by_cases hl : l = 0
    · rw [hl,zero_mul]
    have hz (y : V) : ⟪flip24 y,mv B y⟫_ℝ = 0 := by
      simpa only [power23,Matrix.cons_val_zero,Matrix.cons_val_one,map_zero,inner_zero_right,
        sub_zero] using hs hl ![y,0]
    rw [hz,hz,add_zero,mul_zero]

variable {ρ : ℝ} {F : MatrixData d} {Φ : Time21 d 2}

theorem Flow21.energy24_iff (H : Flow21 ω (a ∘ key23) (synth F) (field24 h l) Φ)
    (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F) :
    (∀ t p, energy24 h l (Φ t p).2 = energy24 h l p.2) ↔ ∀ b,
      (∀ y, det24 h (mv (synth F (lift b)) y) = mv (synth F (lift b)) (det24 h y)) ∧
      (l ≠ 0 → ∀ y, flip24 (mv (synth F (lift b)) y) = mv (synth F (lift b)) (flip24 y)) := by
  constructor
  · intro e b
    obtain ⟨hp,hs⟩ := field22_data hr hw ha ω b
    apply (power24_iff h l (synth_anti_real hw ha b ((real_lift b).mem hr))).mp
    intro x
    have hpw := (H.solves b x).power24_deriv hp hs 0
    have he : (fun t => energy24 h l (Φ t (baseCircle19 b,x)).2) =
        fun _ : ℝ => energy24 h l x := funext fun t => e t _
    rw [he,path_zero,H.zero] at hpw
    exact hpw.unique (hasDerivAt_const _ _)
  · rintro hc t ⟨p,x⟩
    obtain ⟨b,rfl⟩ := baseCircle19_surj d p
    obtain ⟨hp,hs⟩ := field22_data hr hw ha ω b
    have hd (s : ℝ) : HasDerivAt (fun r => energy24 h l (Φ r (baseCircle19 b,x)).2) 0 s := by
      have hpw := (H.solves b x).power24_deriv hp hs s
      have he := (power24_iff h l (hs s)).mpr (by rw [path_eq20]; exact hc _)
      rw [he] at hpw
      exact hpw
    simpa only [H.zero] using is_const_of_deriv_eq_zero
      (f := fun r => energy24 h l (Φ r (baseCircle19 b,x)).2)
      (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

end KAMDrift.MatrixNF

end
end

/- KAMCross.GlobalParameters -/
section

/-! Quantitative comparison in both coefficients, uniformly in the initial
phase. The resulting continuity applies to all times and initial states. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
variable {d : ℕ} {a : ℕ → ℝ} {ω : Frequency d} {ρ : ℝ} {F : MatrixData d}

theorem det24_dist (h k : ℝ) : ‖det24 h - det24 k‖ = |h-k| := by
  rw [det24,det24,← laneDiag23_sub,norm_laneDiag23]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => ?_) ?_
  · fin_cases j
    · change ‖h-k‖ ≤ _
      exact (Real.norm_eq_abs _).le
    · change ‖-h- -k‖ ≤ _
      rw [neg_sub_neg,norm_sub_rev,Real.norm_eq_abs]
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm ((![h,-h]:Frequency 2) - ![k,-k]) 0

theorem field24_gap (h l k m : ℝ) (x : Bank21 2) :
    ‖field24 h l x - field24 k m x‖ ≤ (|h-k|+|l-m|)*‖x‖ := by
  rw [field24,field24,add_sub_add_comm,add_mul,← det24_dist]
  refine (norm_add_le _ _).trans (add_le_add (modal_gap23 _ _ _) ?_)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply,← sub_smul,show symbol l - symbol m = symbol (l-m) by
    simp [symbol,mul_sub],norm_smul,norm_symbol,flip24_norm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)

theorem Flow21.vary24 {h l k m : ℝ} {U W : Time21 d 2}
    (hu : Flow21 ω a (synth F) (field24 h l) U) (hw : Flow21 ω a (synth F) (field24 k m) W)
    (hr : 0 < ρ) (hf : Wiener ρ F) (ha : Anti F)
    {t T R : ℝ} {p : Angles19 d × Bank21 2} (ht : |t| ≤ T) (hp : radius22 p.2 ≤ R) :
    ‖(U t p).2 - (W t p).2‖ ≤ gronwallBound 0 (T*(size ρ F + lip24 h l R))
      (T*((|h-k|+|l-m|)*R)) 1 := by
  rcases p with ⟨b,x⟩
  obtain ⟨c,rfl⟩ := baseCircle19_surj d b
  have hx : radius22 (U 0 (baseCircle19 c,x)).2 ≤ R := by rw [hu.zero]; exact hp
  have hy : radius22 (W 0 (baseCircle19 c,x)).2 ≤ R := by rw [hw.zero]; exact hp
  have hc := (field22_data hr hf ha ω c).1
  have hm (s : ℝ) : ‖synth F (path ω (lift c) s)‖ ≤ size ρ F :=
    hf.norm_synth (path_mem ((real_lift c).mem hr) ω s)
  have h1 (s : ℝ) := ((hu.solves c x).law_radius23 (field24_law h l) hr hf ha s).trans hx
  have h2 (s : ℝ) := ((hw.solves c x).law_radius23 (field24_law k m) hr hf ha s).trans hy
  have H := (hu.solves c x).law_compare23 (hw.solves c x) (field24_law h l)
    (field24_law k m).smooth.continuous hc hc hm (E:=0) (fun _ => by simp) h1 h2
    (fun s => (field24_gap h l k m _).trans (mul_le_mul_of_nonneg_left (h2 s)
      (add_nonneg (abs_nonneg _) (abs_nonneg _)))) ht
  simpa only [hu.zero,hw.zero,sub_self,norm_zero,zero_mul,zero_add] using H

abbrev Flows24 (d : ℕ) := ℝ × ℝ → Time21 d 2

theorem continuous_field24 {U : Flows24 d}
    (hu : ∀ p : ℝ × ℝ, Flow21 ω a (synth F) (field24 p.1 p.2) (U p))
    (hr : 0 < ρ) (hf : Wiener ρ F) (ha : Anti F) :
    Continuous (fun p : (ℝ × ℝ) × ℝ × Angles19 d × Bank21 2 => U p.1 p.2.1 p.2.2) := by
  refine Continuous.prodMk ?_ ?_
  · have hbase : (fun p : (ℝ × ℝ) × ℝ × Angles19 d × Bank21 2 => (U p.1 p.2.1 p.2.2).1) =
        fun p => rotate19 ω p.2.2.1 p.2.1 := funext fun p => (hu p.1).base _ _
    change Continuous (fun p : (ℝ × ℝ) × ℝ × Angles19 d × Bank21 2 => (U p.1 p.2.1 p.2.2).1)
    rw [hbase]
    exact continuous_pi fun j => (Circle.exp.continuous.comp
      (continuous_const.mul continuous_snd.fst)).mul ((continuous_apply j).comp continuous_snd.snd.fst)
  apply continuous_iff_continuousAt.mpr
  intro p
  let T := |p.2.1| + 1
  let R := radius22 p.2.2.2 + 1
  let L := T * (size ρ F + lip24 p.1.1 p.1.2 R)
  let B := fun q : (ℝ × ℝ) × ℝ × Angles19 d × Bank21 2 =>
    gronwallBound 0 L (T * ((|p.1.1-q.1.1|+|p.1.2-q.1.2|) * R)) 1
  let A := fun q : (ℝ × ℝ) × ℝ × Angles19 d × Bank21 2 =>
    dist (U p.1 q.2.1 q.2.2).2 (U p.1 p.2.1 p.2.2).2
  have ht : ∀ᶠ q in 𝓝 p, |q.2.1| < T :=
    continuous_snd.fst.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have hx : ∀ᶠ q in 𝓝 p, radius22 q.2.2.2 < R :=
    (radius22_cont.comp continuous_snd.snd.snd).continuousAt.eventually
      (gt_mem_nhds (lt_add_one _))
  have hb : Continuous B := (gronwallBound_continuous_ε 0 L 1).comp
    (continuous_const.mul (((continuous_const.sub continuous_fst.fst).abs.add
      (continuous_const.sub continuous_fst.snd).abs).mul continuous_const))
  have hA : Continuous A := ((hu p.1).joint.snd.comp continuous_snd).dist continuous_const
  have hz : B p + A p = 0 := by simp [B,A,gronwallBound_ε0_δ0]
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g:=fun q => B q + A q) ?_ ?_
  · filter_upwards [ht,hx] with q hq hrq
    refine (dist_triangle _ (U p.1 q.2.1 q.2.2).2 _).trans (add_le_add_left ?_ _)
    rw [dist_comm,dist_eq_norm]
    exact (hu p.1).vary24 (hu q.1) hr hf ha hq.le hrq.le
  · have hs : Continuous (fun q => B q + A q) := hb.add hA
    simpa only [ContinuousAt,hz] using hs.continuousAt (x := p)

theorem flow_family24 (hr : 0 < ρ) (hf : Wiener ρ F) (ha : Anti F)
    (ω : Frequency d) (a : ℕ → ℝ) :
    ∃ U : Flows24 d, (∀ p : ℝ × ℝ, Flow21 ω a (synth F) (field24 p.1 p.2) (U p)) ∧
      (∀ p t x, ∑ j, mass21 (U p t x).2 j = ∑ j, mass21 x.2 j) ∧
      Continuous (fun p : (ℝ × ℝ) × ℝ × Angles19 d × Bank21 2 => U p.1 p.2.1 p.2.2) := by
  choose U hu hm using fun p : ℝ × ℝ => flow24 hr hf ha ω a p.1 p.2
  exact ⟨U,hu,hm,continuous_field24 hu hr hf ha⟩

end KAMDrift.MatrixNF

end
end

/- KAMCross.GlobalDynamics -/
section

/-! One common physical dynamics for all invariant tori, with both exchange
and detuning as free external parameters. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ρ : ℝ} {F : MatrixData d}

structure Dynamics24 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (Ψ : Flows24 d) : Prop where
  flow : ∀ p, Flow21 ω a P (field24 p.1 p.2) (Ψ p)
  joint : Continuous (fun p : (ℝ × ℝ) × ℝ × Angles19 d × Bank21 2 => Ψ p.1 p.2.1 p.2.2)
  shifted : ∀ p b x, Shifted24 ω a P b p.1 p.2 (fun t => (Ψ p t (baseCircle19 b,x)).2)
  conserved : ∀ p t x, (∑ j, mass21 (Ψ p t x).2 j = ∑ j, mass21 x.2 j) ∧
    energy24 p.1 p.2 (Ψ p t x).2 = energy24 p.1 p.2 x.2

theorem dynamics24 (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F)
    (ω : Frequency d) (a : ℕ → ℝ) :
    ∃ Ψ, Dynamics24 ω (a ∘ key23) (synth (twin23 ∘ F)) Ψ := by
  have hf := twin_wiener23 hw
  have hs := twin_anti23 ha
  obtain ⟨Ψ,hΨ,hm,hj⟩ := flow_family24 hr hf hs ω (a ∘ key23)
  refine ⟨Ψ,hΨ,hj,fun p b x => field24_iff_shifted.mp ((hΨ p).solves b x),?_⟩
  intro p t x
  refine ⟨hm p t x,((hΨ p).energy24_iff hr hf hs).mpr ?_ t x⟩
  intro b
  rw [twin_synth23 hw ((real_lift b).mem hr)]
  exact ⟨lane_commutes23 _ _,fun _ => flip24_twin _⟩

end KAMDrift.MatrixNF

end
end

/- KAMCross.ScalarRecover -/
section

/-! Recovering the two tilts from the *observed* mixed powers. At each
index two different roots at the same observation would have product −1.
No sign choice is needed, and zero detuning is allowed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {I I' r r' A A' : Frequency 2} {h l : ℝ}

theorem Fit24.ne_zero (hf : Fit24 I h l r A) (hh : h ≠ 0) (j : Fin 2) : r j ≠ 0 := by
  fin_cases j
  · intro h0
    have ht := hf.turn0
    change r 0 = 0 at h0
    rw [h0,mul_zero] at ht
    exact hh ht.symm
  · intro h1
    have ht := hf.turn1
    change r 1 = 0 at h1
    rw [h1,mul_zero] at ht
    exact hh ht.symm

theorem Fit24.distinct (hf : Fit24 I h l r A) (hh : h ≠ 0) (hl : l ≠ 0) :
    r 0 ≠ r 1 := by
  intro he
  have h0 := hf.turn0
  have h1 := hf.turn1
  rw [he] at h0 h1
  have ht : 4*l*r 1 = 0 := by linear_combination h1 - h0
  exact mul_ne_zero (mul_ne_zero (by norm_num) hl) (hf.ne_zero hh 1) ht

theorem Fit24.gap (hf : Fit24 I h l r A) :
    gap21 (mixed23 r A) = gap21 I - h*(r 0 + r 1) := by
  unfold gap21
  rw [hf.plus,hf.minus]
  ring

theorem Fit24.inverse_eq (hf : Fit24 I h l r A) (j : Fin 2) :
    (gaps24 (mixed23 r A,h,l) j + h*r j)*r j = h := by
  fin_cases j
  · change (gap21 (mixed23 r A) - 2*l + h*r 0)*r 0 = h
    rw [hf.gap]
    linear_combination hf.turn0
  · change (gap21 (mixed23 r A) + 2*l + h*r 1)*r 1 = h
    rw [hf.gap]
    linear_combination hf.turn1

theorem inverse_unique24 {D x y : ℝ} (hh : |h| ≤ 1/64)
    (hx : |x| ≤ 6*|h|) (hy : |y| ≤ 6*|h|)
    (ex : (D + h*x)*x = h) (ey : (D + h*y)*y = h) : x = y := by
  by_cases h0 : h = 0
  · rw [h0,abs_zero,mul_zero] at hx hy
    exact (abs_nonpos_iff.mp hx).trans (abs_nonpos_iff.mp hy).symm
  have hp : 0 < 1 + x*y := by
    linarith only [(tilt22_small hh hx).2,(tilt22_small hh hy).2,sq_nonneg (x+y),
      show (x+y)^2 = x^2 + 2*x*y + y^2 by ring]
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero h0 hp.ne')
  rw [mul_zero]
  linear_combination y*ex - x*ey

theorem Fit24.recover_angle (hf : Fit24 I h l r A) (hg : Fit24 I' h l r' A')
    (hh : |h| ≤ 1/64) (he : mixed23 r A = mixed23 r' A') : r = r' := by
  funext j
  have ht := hf.inverse_eq j
  rw [he] at ht
  exact inverse_unique24 hh (hf.small j) (hg.small j) ht (hg.inverse_eq j)

theorem Fit24.recover (hf : Fit24 I h l r A) (hg : Fit24 I' h l r' A')
    (hh : |h| ≤ 1/64) (he : mixed23 r A = mixed23 r' A') : I = I' := by
  have er := hf.recover_angle hg hh he
  have hp := hf.plus
  have hm := hf.minus
  rw [he,hg.plus,er] at hp
  rw [he,hg.minus,er] at hm
  apply root22_inj
  funext j
  fin_cases j
  · change root21 I 0 = root21 I' 0
    linarith only [hp]
  change root21 I 1 = root21 I' 1
  linarith only [hm]

theorem recover24 (hi : (I,h,l) ∈ plate24) (hi' : (I',h,l) ∈ plate24)
    (he : mixed23 (angle24 (I,h,l)) (actions24 (I,h,l)) =
      mixed23 (angle24 (I',h,l)) (actions24 (I',h,l))) : I = I' :=
  (fit_plate24 hi).recover (fit_plate24 hi') hi.2.1 he

end KAMDrift.MatrixNF

end
end

/- KAMCross.Continue -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c h l : ℝ}
  {v : Fin 2 → V} {A I R ν ξ r : Frequency 2} {F : MatrixData d}
  {z : Frequency 2 × ℝ × ℝ}

structure Continuation24 (Ψ : Flows24 d) (ω : Frequency d)
    (ξ : Frequency 2) (ρ : ℝ) (Z : Chart24 d) : Prop where
  tori : ∀ z ∈ plate24, Torus21 (Ψ z.2) ω (ξ + root21 z.1) ρ (Z z)
  realAnalytic : ∀ p q, AnalyticOnNhd ℝ (fun z => Z z p q) plate24
  mass : ∀ z ∈ plate24, ∀ p q,
    mass21 (merge21 (Z z p q)) = mixed23 (angle24 z) (actions24 z)
  bias : ∀ z ∈ plate24, ∀ p q j, |mass21 (merge21 (Z z p q)) j - z.1 j| ≤ |z.2.2| + 10*z.2.1^2
  close : ∀ z ∈ plate24, ∀ p q, ‖Z z p q - Z (z.1,0) p q‖ ≤ 14*|z.2.1| + |z.2.2|

variable {Z : Chart24 d} {Ψ : Flows24 d}


def Window24 (p : ℝ × ℝ) := |p.1| ≤ 1/64 ∧ |p.2| ≤ 1/64

theorem window24_zero : Window24 0 := by norm_num [Window24]

theorem plate24_pair (hi : I ∈ cube20 2) {p : ℝ × ℝ} (hh : Window24 p) :
    (I,p) ∈ plate24 := ⟨hi,hh⟩

theorem Modes20.view24_zero (H : Modes20 ω a P (wave20 T v) ξ ρ)
    (hi : I ∈ cube20 2) (b : Frequency d) (q : Angles19 2) :
    view24 T v (I,0) b q = split21 (pack23 (fun _ => even24) (state21 T v (radii20 I) b q)) := by
  have he := view24_close H.on (plate24_pair hi window24_zero) b q
  norm_num at he
  exact sub_eq_zero.mp he

theorem BlockFlow.continue24 (G : BlockFlow ω a (synth F) B T ρ c)
    (hv : ∀ j, ‖v j‖ = 1) (H : Modes20 ω a (synth F) (wave20 T v) ξ ρ)
    {σ : ℝ} (hw : Wiener σ F) (hr : 0 < σ)
    (hΨ : Dynamics24 ω (a ∘ key23) (synth (twin23 ∘ F)) Ψ) :
    Continuation24 Ψ ω ξ ρ (shell24 T v) := by
  have hm (w : Frequency 2 × ℝ × ℝ) (hp : w ∈ plate24) (p : Angles19 d)
      (q : Angles19 2) : mass21 (merge21 (shell24 T v w p q)) =
      mixed23 (angle24 w) (actions24 w) := by
    unfold shell24 view24 place24
    rw [merge21_split21,mix24_mass]
    exact congrArg _ (H.power24 (fit_plate24 hp) _ _)
  refine ⟨fun _ hp => G.shell24_torus hv H hw hr hp (hΨ.flow _),?_,hm,?_,?_⟩
  · intro p q w hp
    exact (smoothAt_place24 (n:=⊤) hp (smoothAt_carrier24 (T:=T) (v:=v) hp
      (Function.surjInv (baseCircle19_surj d) p) q)).analyticAt
  · intro w hp p q j
    rw [hm w hp]
    exact mixed24_close hp j
  intro w hp p q
  unfold shell24
  rw [H.view24_zero hp.1]
  exact view24_close H.on hp _ _

theorem Continuation24.track (H : Continuation24 Ψ ω ξ ρ Z)
    (hi : I ∈ cube20 2) {y : ℝ × ℝ} (hh : Window24 y) (t : ℝ) (p : Angles19 d) (q : Angles19 2) :
    ‖(Ψ y t (p,Z (I,y) p q)).2 - (Ψ 0 t (p,Z (I,0) p q)).2‖ ≤ 14*|y.1| + |y.2| := by
  have ha := H.tori _ (plate24_pair hi hh)
  have hb := H.tori _ (plate24_pair hi window24_zero)
  rw [ha.rotate,hb.rotate]
  exact H.close _ (plate24_pair hi hh) _ _

end KAMDrift.MatrixNF

end
end

/- KAMCross.Family -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c l : ℝ}
  {v : Fin 2 → V} {A I R ν ξ r : Frequency 2} {F : MatrixData d}
  {z : Frequency 2 × ℝ × ℝ}

variable {Ψ : Flows24 d} {h : ℝ × ℝ}

theorem Continuation24.disjoint {Z : Chart24 d} (H : Continuation24 Ψ ω ξ ρ Z)
    {I' : Frequency 2} (hi : I ∈ cube20 2) (hi' : I' ∈ cube20 2) (hn : I ≠ I')
    (hh : Window24 h) : Disjoint (image22 (Z (I,h))) (image22 (Z (I',h))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,he⟩
  have ha := plate24_pair hi hh
  have hb := plate24_pair hi' hh
  have he' : Z (I',h) q.1 q.2 = Z (I,h) p.1 p.2 := congrArg Prod.snd he
  exact hn (recover24 ha hb
    ((H.mass _ ha p.1 p.2).symm.trans ((congrArg (mass21 ∘ merge21) he'.symm).trans
      (H.mass _ hb q.1 q.2))))

theorem Continuation24.fiber_injective {Z : Chart24 d} (H : Continuation24 Ψ ω ξ ρ Z)
    (hh : Window24 h) (p : Angles19 d) :
    Function.Injective (fun z : ↥(cube20 2) × Angles19 2 => Z (z.1,h) p z.2) := by
  rintro ⟨⟨I,hi⟩,q⟩ ⟨⟨I',hi'⟩,q'⟩ he
  change Z (I,h) p q = Z (I',h) p q' at he
  have hiq : I = I' := by
    by_contra hn
    exact (Set.disjoint_left.mp (H.disjoint hi hi' hn hh)) ⟨(p,q),rfl⟩
      ⟨(p,q'),Prod.ext rfl he.symm⟩
  subst I'
  have heq : (p,q) = (p,q') := (H.tori _ (plate24_pair hi hh)).embedding.injective
    (Prod.ext rfl he)
  obtain rfl := (Prod.mk.inj heq).2
  rfl

abbrev Domain24 (d : ℕ) := ↥plate24 × Angles19 d × Angles19 2

def graph24 (Z : Chart24 d) (p : Domain24 d) :=
  (p.1.val.2,p.2.1,Z p.1.val p.2.1 p.2.2)


theorem plate24_compact : IsCompact plate24 := by
  have he : {h : ℝ | |h| ≤ 1/64} = Metric.closedBall 0 (1/64) := by
    ext h
    simp [Metric.mem_closedBall]
  rw [plate24,he]
  exact (isCompact_Icc : IsCompact (cube20 2)).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))

theorem Continuation24.graph_injective {Z : Chart24 d} (H : Continuation24 Ψ ω ξ ρ Z) :
    Function.Injective (graph24 Z) := by
  rintro ⟨⟨⟨I,h⟩,hi⟩,p,q⟩ ⟨⟨⟨I',h'⟩,hi'⟩,p',q'⟩ he
  change (h,p,Z (I,h) p q) = (h',p',Z (I',h') p' q') at he
  obtain ⟨rfl,he'⟩ := Prod.mk.inj he
  obtain ⟨rfl,he''⟩ := Prod.mk.inj he'
  have e : ((⟨I,hi.1⟩ : ↥(cube20 2)),q) = (⟨I',hi'.1⟩,q') :=
    H.fiber_injective hi.2 p he''
  obtain ⟨es,rfl⟩ := Prod.mk.inj e
  have : I = I' := congrArg Subtype.val es
  subst I'
  rfl

theorem BlockFlow.graph_continuous24 (G : BlockFlow ω a P B T ρ c) (v : Fin 2 → V) :
    Continuous (graph24 (shell24 T v)) := by
  obtain ⟨U,hU,hθ⟩ := G.descend19
  have hangle : Continuous (fun p : Domain24 d => angle24 p.1.val) :=
    (analytic_fit24.1.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
      fun p => p.1.property)
  have hrad : Continuous (fun p : Domain24 d => radii24 p.1.val) :=
    analytic_fit24.2.2.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
      fun p => p.1.property
  let X := fun (p : Domain24 d) (j : Fin 2) =>
    amplitudes19 (radii24 p.1.val) p.2.2 j • U p.2.1 (v j)
  have hx : Continuous X := by
    refine continuous_pi fun j => ?_
    have hq : Continuous (fun p : Domain24 d => (p.2.2 j : ℂ)) := by fun_prop
    exact (((Complex.continuous_ofReal.comp ((continuous_apply j).comp hrad)).mul hq).smul
      ((hU.comp continuous_snd.fst).clm_apply (continuous_const (y:=v j))))
  have he : graph24 (shell24 T v) = fun p : Domain24 d =>
      (p.1.val.2,p.2.1,place24 (angle24 p.1.val) (X p)) := by
    funext p
    have hid : U p.2.1 = T (lift (Function.surjInv (baseCircle19_surj d) p.2.1)) := by
      rw [← hθ,Function.surjInv_eq (baseCircle19_surj d)]
    simp only [graph24,shell24,view24,X,hid]
    rfl
  rw [he]
  refine ((continuous_subtype_val.comp continuous_fst).snd).prodMk
    (continuous_snd.fst.prodMk (continuous_split21.comp (continuous_pi fun j => ?_)))
  have h0 := (continuous_apply 0).comp hx
  have h1 := (continuous_apply 1).comp hx
  have hc (j : Fin 2) := Complex.continuous_ofReal.comp ((continuous_apply j).comp hangle)
  fin_cases j
  · exact (even24.continuous.comp h0).add ((hc 1).smul (odd24.continuous.comp h1))
  · exact (even24.continuous.comp h1).sub ((hc 0).smul (odd24.continuous.comp h0))

theorem BlockFlow.graph_embedding24 (G : BlockFlow ω a P B T ρ c)
    (H : Continuation24 Ψ ω ξ ρ (shell24 T v)) :
    IsClosedEmbedding (graph24 (shell24 T v)) := by
  let inst : CompactSpace ↥plate24 := isCompact_iff_compactSpace.mp plate24_compact
  exact (G.graph_continuous24 v).isClosedEmbedding H.graph_injective

end KAMDrift.MatrixNF

end
end

/- KAMCross.ScalarDecode -/
section

/-! Known couplings: an analytic left inverse using the two mixed intensities
alone. Unknown couplings: the two signed tilts determine them as soon as the
detuning is nonzero and the nominal gap is positive. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff ENat

def readTilt24 (z : Frequency 2 × ℝ × ℝ) : Frequency 2 :=
  fun j => 2*z.2.1 / (gaps24 z j + Real.sqrt ((gaps24 z j)^2 + 4*z.2.1^2))

def readAction24 (z : Frequency 2 × ℝ × ℝ) : Frequency 2 :=
  target24 z.1 (-z.2.1) (-z.2.2) (readTilt24 z)

variable {I I' r A A' : Frequency 2} {h l h' l' : ℝ}

theorem Fit24.gaps_obs (hf : Fit24 I h l r A) (j : Fin 2) :
    gaps24 (mixed23 r A,h,l) j = gaps24 (I,h,l) j - h*r 0 - h*r 1 := by
  fin_cases j <;> simp only [gaps24,Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,
    Matrix.cons_val_one,hf.gap] <;> ring

theorem Fit24.obs_bound (hf : Fit24 I h l r A) (hz : (I,h,l) ∈ plate24) (j : Fin 2) :
    1/4 ≤ gaps24 (mixed23 r A,h,l) j ∧ 0 < gaps24 (mixed23 r A,h,l) j + 2*h*r j := by
  have hh : |h| ≤ 1/64 := hz.2.1
  have hb (k : Fin 2) : |h*r k| ≤ 1/64 := by
    rw [abs_mul]
    have hu : |r k| ≤ 1 := by linarith only [hf.small k,hh]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hh
  have hg : 1/4 ≤ gaps24 (mixed23 r A,h,l) j := by
    rw [hf.gaps_obs]
    linarith only [gaps24_bound hz j,(abs_le.mp (hb 0)).2,(abs_le.mp (hb 1)).2]
  exact ⟨hg,by linarith only [hg,(abs_le.mp (hb j)).1]⟩

theorem Fit24.read_tilt (hf : Fit24 I h l r A) (hz : (I,h,l) ∈ plate24) :
    readTilt24 (mixed23 r A,h,l) = r := by
  funext j
  let D := gaps24 (mixed23 r A,h,l) j
  have ht : (D + h*r j)*r j = h := hf.inverse_eq j
  have hd : 1/4 ≤ D ∧ 0 < D + 2*h*r j := hf.obs_bound hz j
  have he : D^2 + 4*h^2 = (D + 2*h*r j)^2 := by linear_combination -4*h*ht
  change 2*h/(D + Real.sqrt (D^2 + 4*h^2)) = r j
  rw [he,Real.sqrt_sq hd.2.le,div_eq_iff (add_pos (lt_of_lt_of_le (by norm_num) hd.1) hd.2).ne']
  linear_combination -2*ht

theorem Fit24.read_action (hf : Fit24 I h l r A) (hz : (I,h,l) ∈ plate24) :
    readAction24 (mixed23 r A,h,l) = I := by
  apply root22_inj
  rw [readAction24,hf.read_tilt hz,target24_root,hf.plus,hf.minus]
  funext j
  fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,Matrix.cons_val_one] <;> ring

theorem analytic_decoder24 {z : Frequency 2 × ℝ × ℝ} (hz : ∀ j, 0 < gaps24 z j) :
    AnalyticAt ℝ readTilt24 z ∧ AnalyticAt ℝ readAction24 z := by
  have hr : ContDiffAt ℝ ⊤ readTilt24 z := by
    apply contDiffAt_pi.mpr
    intro j
    have hs := contDiffAt_pi.mp (smoothAt_gaps24 (n:=⊤) (z:=z)) j
    have ht : ContDiffAt ℝ ⊤ (fun x : Frequency 2 × ℝ × ℝ =>
        (gaps24 x j)^2 + 4*x.2.1^2) z := (hs.pow 2).add (by fun_prop)
    have hq := ht.sqrt (add_pos_of_pos_of_nonneg (pow_pos (hz j) 2) (by positivity)).ne'
    have hc : ContDiffAt ℝ ⊤ (fun x : Frequency 2 × ℝ × ℝ => 2*x.2.1) z := by fun_prop
    exact hc.div (hs.add hq) (add_pos_of_pos_of_nonneg (hz j) (Real.sqrt_nonneg _)).ne'
  have ha : ContDiffAt ℝ ⊤ readAction24 z := by
    apply contDiffAt_pi.mpr
    intro j
    fin_cases j <;> simp only [readAction24,target24,shift24,same21,target23,correction23,
      Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,Matrix.cons_val_one] <;> fun_prop
  exact ⟨hr.analyticAt,ha.analyticAt⟩

theorem Fit24.identify (hf : Fit24 I h l r A) (hg : Fit24 I' h' l' r A')
    (hi : I ∈ cube20 2) (hh : |h| ≤ 1/64) (hn : h ≠ 0)
    (he : mixed23 r A = mixed23 r A') :
    h = h' ∧ l = l' ∧ I = I' := by
  have hs : r 0 + r 1 ≠ 0 := by
    intro hzero
    have ht : 2*gap21 I*r 0 = 0 := by
      linear_combination (gap21 I + 2*l) * hzero + hf.turn0 - hf.turn1
    exact mul_ne_zero (mul_pos (by norm_num) (gap21_pos hi)).ne' (hf.ne_zero hn 0) ht
  have hp : 0 < 1 - r 0*r 1 := by
    nlinarith only [(tilt22_small hh (hf.small 0)).2,(tilt22_small hh (hf.small 1)).2,
      sq_nonneg (r 0 - r 1)]
  have h0 := hf.inverse_eq 0
  have h1 := hf.inverse_eq 1
  have k0 := hg.inverse_eq 0
  have k1 := hg.inverse_eq 1
  rw [he] at h0 h1
  simp only [gaps24,Matrix.cons_val_zero,Matrix.cons_val_one] at h0 h1 k0 k1
  have eh : h = h' := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero hs hp.ne')
    rw [mul_zero]
    linear_combination r 1*(k0-h0) + r 0*(k1-h1)
  subst h'
  have el : l = l' := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (hf.ne_zero hn 0))
    rw [mul_zero]
    linear_combination k0-h0
  subst l'
  exact ⟨rfl,rfl,hf.recover hg hh he⟩

variable {z : Frequency 2 × ℝ × ℝ}

theorem gaps24_upper (hz : z ∈ plate24) (j : Fin 2) : gaps24 z j ≤ 5 := by
  have hr : Real.sqrt 2 ≤ 3/2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨hl,hu⟩ := abs_le.mp (show |z.2.2| ≤ 1/64 from hz.2.2)
  fin_cases j
  · change gap21 z.1 - 2*z.2.2 ≤ _
    linarith only [hl,hr,(gap21_bound hz.1).2]
  · change gap21 z.1 + 2*z.2.2 ≤ _
    linarith only [hu,hr,(gap21_bound hz.1).2]

theorem angle24_lower (hz : z ∈ plate24) (j : Fin 2) :
    |z.2.1| ≤ 5*|angle24 z j| := by
  have ht := congrArg abs (angle24_balance hz j)
  rw [angle24_product hz,abs_mul,abs_mul,abs_of_pos (gaps24_pos hz j),
    abs_of_pos (by positivity : 0 < 1 + tilt22 (mean24 z) z.2.1 ^ 2)] at ht
  linarith only [ht,mul_le_mul_of_nonneg_right (gaps24_upper hz j) (abs_nonneg (angle24 z j)),
    mul_nonneg (abs_nonneg z.2.1) (sq_nonneg (tilt22 (mean24 z) z.2.1))]

/-- The difference of the two tilts is of exact order |h l| on the full plate. -/
theorem angle24_asymmetry (hz : z ∈ plate24) :
    4/25 * |z.2.1*z.2.2| ≤ |angle24 z 0 - angle24 z 1| ∧
    |angle24 z 0 - angle24 z 1| ≤ 72 * |z.2.1*z.2.2| := by
  have ht : gaps24 z 0 * (angle24 z 0 - angle24 z 1) = 4*z.2.2*angle24 z 1 := by
    have he : gaps24 z 1 - gaps24 z 0 = 4*z.2.2 := by
      simp only [gaps24,Matrix.cons_val_zero,Matrix.cons_val_one]
      ring
    linear_combination angle24_balance hz 0 - angle24_balance hz 1 + angle24 z 1 * he
  have he := congrArg abs ht
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (gaps24_pos hz 0),abs_of_pos (by norm_num : (0:ℝ) < 4)] at he
  rw [abs_mul]
  constructor
  · linarith only [he,mul_le_mul_of_nonneg_right (gaps24_upper hz 0)
      (abs_nonneg (angle24 z 0 - angle24 z 1)),
      mul_le_mul_of_nonneg_left (angle24_lower hz 1) (abs_nonneg z.2.2)]
  · linarith only [he,mul_le_mul_of_nonneg_right (gaps24_bound hz 0)
      (abs_nonneg (angle24 z 0 - angle24 z 1)),
      mul_le_mul_of_nonneg_left (angle24_small hz 1) (abs_nonneg z.2.2)]

theorem silent24 (I : Frequency 2) (l : ℝ) :
    angle24 (I,0,l) = 0 ∧ actions24 (I,0,l) = shift24 I l := by
  have e : angle24 (I,0,l) = 0 := by funext j; simp [angle24,tilt22]
  refine ⟨e,?_⟩
  rw [actions24,e]
  funext j
  fin_cases j <;> simp [amplitudes23,unmix23,target24,target23,correction23,same21]

/-- At zero detuning two distinct exchange parameters may yield exactly the
same radii and tilt. Thus joint recovery needs an exclusion of this axis. -/
theorem ambiguity24 : ∃ I I' : Frequency 2, (I,0,0) ∈ plate24 ∧ (I',0,1/64) ∈ plate24 ∧
    I ≠ I' ∧ angle24 (I,0,0) = angle24 (I',0,1/64) ∧
    radii24 (I,0,0) = radii24 (I',0,1/64) := by
  let B : Frequency 2 := fun _ => 3/2
  let C := shift24 B (-(1/64))
  have hc (j : Fin 2) : 1 ≤ C j ∧ C j ≤ 2 := by
    change 1 ≤ 3/2 - -(1/64)*weights24 j ∧ 3/2 - -(1/64)*weights24 j ≤ 2
    obtain ⟨hl,hu⟩ := abs_le.mp (weights24_bound j)
    constructor <;> linarith
  have ha : B ∈ cube20 2 := ⟨fun j => by change (1:ℝ) ≤ 3/2; norm_num,
    fun j => by change (3:ℝ)/2 ≤ 2; norm_num⟩
  have hb : C ∈ cube20 2 := ⟨fun j => (hc j).1,fun j => (hc j).2⟩
  have he : shift24 B 0 = shift24 C (1/64) := by
    funext j
    simp only [C,shift24]
    ring
  refine ⟨B,C,⟨ha,by norm_num,by norm_num⟩,⟨hb,by norm_num,by norm_num⟩,?_,
    (silent24 _ _).1.trans (silent24 _ _).1.symm,?_⟩
  · intro e
    have ht := shift24_root B (-(1/64)) 0
    change root21 C 0 = _ at ht
    rw [← e] at ht
    linarith only [ht]
  rw [radii24,radii24,(silent24 _ _).2,(silent24 _ _).2,he]

end KAMDrift.MatrixNF

end
end

/- KAMCross.Observation -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c h l : ℝ}
  {v : Fin 2 → V} {A I R ν ξ r : Frequency 2} {F : MatrixData d}
  {z : Frequency 2 × ℝ × ℝ}

variable {w : Frequency 2 × ℝ × ℝ}

theorem small_angle24 (hz : z ∈ plate24) (j : Fin 2) : |angle24 z j| ≤ 1/8 := by
  linarith only [angle24_small hz j,show |z.2.1| ≤ 1/64 from hz.2.1]

theorem lane_dist24 {x y : Bank21 2} (hw : w ∈ plate24)
    (hx : ∀ j, 1/2 ≤ ‖x j‖)
    (j : Fin 2) :
    |angle24 z j - angle24 w j| ≤ 5 * ‖place24 (angle24 z) x -
      place24 (angle24 w) y‖ := by
  have h := merge_distance23 (place24 (angle24 z) x)
    (place24 (angle24 w) y)
  let e := ‖place24 (angle24 z) x - place24 (angle24 w) y‖
  have he : 0 ≤ e := norm_nonneg _
  have hl (i : Fin 2) : ‖mix24 (angle24 z) x i -
      mix24 (angle24 w) y i‖ ≤ 2 * e := by
    specialize h i
    unfold place24 at h
    rw [merge21_split21,merge21_split21] at h
    exact h
  have h0 := hl 0
  have h1 := hl 1
  simp only [mix24,Matrix.cons_val_zero,Matrix.cons_val_one,
    add_sub_add_comm,sub_sub_sub_comm] at h0 h1
  rw [← map_sub,← map_smul,← map_smul,← map_sub] at h0
  rw [← map_sub,← map_smul,← map_smul,← map_sub,sub_eq_add_neg,← map_neg] at h1
  have ha := (pair24 _ _).1.trans h0
  have hb := (pair24 _ _).2.trans h0
  have hc := (pair24 _ _).1.trans h1
  have hd := (pair24 _ _).2.trans h1
  rw [norm_neg] at hd
  fin_cases j
  · exact lane_slope23 (r:=angle24 z 0) (y:=y 0) he (hx 0) (small_angle24 hw 0) ha hd
  · exact lane_slope23 (r:=angle24 z 1) (y:=y 1) he (hx 1) (small_angle24 hw 1) hc hb

theorem shell_slope24 (ho : ∀ b, Orthonormal ℂ (wave20 T v b))
    (hz : z ∈ plate24) (hw : w ∈ plate24) (p p' : Angles19 d) (q q' : Angles19 2)
    {T' : Point d → V →L[ℂ] V} {v' : Fin 2 → V} (j : Fin 2) :
    |angle24 z j - angle24 w j| ≤
      5*‖shell24 T v z p q - shell24 T' v' w p' q'‖ := by
  unfold shell24 view24
  apply lane_dist24 hw
  intro i
  rw [state22_norm ho]
  unfold radii24 radii20
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have ht := (abs_le.mp (actions24_close hz i)).1
  have hb : 1/4 ≤ actions24 z i := by
    linarith only [ht,show 1 ≤ z.1 i from hz.1.1 i,small_sq22 (h:=z.2.1) hz.2.1,
      show |z.2.2| ≤ 1/64 from hz.2.2]
  exact (Real.le_sqrt (by norm_num) ((actions24_bounds hz i).1.le)).mpr (by linarith only [hb])


theorem observe24 {x y : Bank21 2} (hz : z ∈ plate24) (hw : w ∈ plate24)
    (hx : mass21 (merge21 x) = mixed23 (angle24 z) (actions24 z))
    (hy : mass21 (merge21 y) = mixed23 (angle24 w) (actions24 w)) :
    |root21 (mixed23 (angle24 z) (actions24 z)) 0 -
      root21 (mixed23 (angle24 w) (actions24 w)) 0| ≤ 24*‖x-y‖ := by
  have hnorm {a : Bank21 2} {u : Frequency 2 × ℝ × ℝ} (hu : u ∈ plate24)
      (ha : mass21 (merge21 a) = mixed23 (angle24 u) (actions24 u)) (j : Fin 2) :
      ‖merge21 a j‖ ≤ 2 := by
    rw [mixed_actions24 hu] at ha
    have he := congrFun ha j
    unfold mass21 at he
    nlinarith only [he,(target24_bounds hu j).2,sq_nonneg (‖merge21 a j‖-2)]
  have hb (j : Fin 2) : |mass21 (merge21 x) j - mass21 (merge21 y) j| ≤ 8*‖x-y‖ := by
    have ha := (abs_norm_sub_norm_le (merge21 x j) (merge21 y j)).trans (merge_distance23 x y j)
    unfold mass21
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖merge21 x j‖ + ‖merge21 y j‖)]
    linarith only [mul_le_mul (add_le_add (hnorm hz hx j) (hnorm hw hy j))
      ha (abs_nonneg _) (by norm_num)]
  rw [← hx,← hy]
  norm_num [root21,mix20,matrix21,Fin.sum_univ_two]
  exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp (hb 0),abs_le.mp (hb 1)])

end KAMDrift.MatrixNF

end
end

/- KAMCross.Inverse -/
section

/-! At a prescribed action the physical displacement controls both external
parameters, even if the two sets of phases are chosen independently. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

theorem product24_diff {h k r s e : ℝ} (he : 0 ≤ e)
    (hk : |k| ≤ 1/64) (hr : |r| ≤ 1/8) (hd : |r-s| ≤ 5*e) :
    |h*r-k*s| ≤ |h-k|/8 + e := by
  rw [show h*r-k*s = (h-k)*r + k*(r-s) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left hr (abs_nonneg (h-k)),
    mul_le_mul hk hd (abs_nonneg _) (by norm_num),he]

theorem parameters24 {I : Frequency 2} {a b : ℝ × ℝ} {e : ℝ}
    (ha : (I,a) ∈ plate24) (hb : (I,b) ∈ plate24) (he : 0 ≤ e)
    (hd : ∀ j, |angle24 (I,a) j - angle24 (I,b) j| ≤ 5*e)
    (hm : |root21 (mixed23 (angle24 (I,a)) (actions24 (I,a))) 0 -
           root21 (mixed23 (angle24 (I,b)) (actions24 (I,b))) 0| ≤ 24*e) :
    ‖a-b‖ ≤ 40*e := by
  let r := angle24 (I,a)
  let s := angle24 (I,b)
  have hp (j : Fin 2) : |a.1*r j-b.1*s j| ≤ |a.1-b.1|/8 + e :=
    product24_diff he hb.2.1 (small_angle24 ha j) (hd j)
  have hl : |a.2-b.2| ≤ |a.1-b.1|/8 + 25*e := by
    rw [(fit_plate24 ha).plus,(fit_plate24 hb).plus] at hm
    change |root21 I 0 - a.2 + a.1*r 0 - (root21 I 0 - b.2 + b.1*s 0)| ≤ _ at hm
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp (hp 0),abs_le.mp hm])
  have hg : |gap21 I - 2*a.2| ≤ 5 := by
    change |gaps24 (I,a) 0| ≤ 5
    rw [abs_of_pos (gaps24_pos ha _)]
    exact gaps24_upper ha _
  have hu : |a.1 - b.1| ≤ 40*e := by
    have eq : a.1-b.1 = (gap21 I-2*a.2)*(r 0-s 0) - 2*(a.2-b.2)*s 0 -
        (a.1*r 1-b.1*s 1)*s 0 - (a.1*r 1)*(r 0-s 0) := by
      have h0 : (gap21 I-2*a.2-a.1*r 1)*r 0 = a.1 := (fit_plate24 ha).turn0
      have h1 : (gap21 I-2*b.2-b.1*s 1)*s 0 = b.1 := (fit_plate24 hb).turn0
      linear_combination h1 - h0
    have hq : |a.1*r 1| ≤ 1/64*(1/8) := by
      rw [abs_mul]
      exact mul_le_mul ha.2.1 (small_angle24 ha 1) (abs_nonneg _) (by norm_num)
    have hab := (congrArg abs eq).trans_le ((abs_sub _ _).trans
      ((add_le_add_left (abs_sub _ _) _).trans (add_le_add_left (add_le_add_left (abs_sub _ _) _) _)))
    rw [abs_mul,abs_mul (2*_),abs_mul (2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 2),
      abs_mul (_ - _) (s 0),abs_mul (a.1*r 1)] at hab
    have hs : |s 0| ≤ 1/8 := small_angle24 hb 0
    have hd0 : |r 0-s 0| ≤ 5*e := hd 0
    linarith only [he,hab,mul_le_mul hg hd0 (abs_nonneg _) (by norm_num),
      mul_le_mul (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)) hs
        (abs_nonneg _) (by positivity),
      mul_le_mul (hp 1) hs (abs_nonneg _) (by positivity),
      mul_le_mul hq hd0 (abs_nonneg _) (by norm_num)]
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le hu (by linarith only [he,hu,hl])

variable {d : ℕ} {ω : Frequency d} {T : Point d → V →L[ℂ] V} {v : Fin 2 → V}
  {ρ : ℝ} {I ξ : Frequency 2} {Ψ : Flows24 d} {z w : Frequency 2 × ℝ × ℝ}

theorem Continuation24.inverse (H : Continuation24 Ψ ω ξ ρ (shell24 T v))
    (ho : ∀ b, Orthonormal ℂ (wave20 T v b))
    {a b : ℝ × ℝ} (ha : (I,a) ∈ plate24) (hb : (I,b) ∈ plate24)
    (p p' : Angles19 d) (q q' : Angles19 2) :
    ‖a-b‖ ≤ 40*‖shell24 T v (I,a) p q - shell24 T v (I,b) p' q'‖ :=
  parameters24 ha hb (norm_nonneg _) (shell_slope24 ho ha hb p p' q q')
    (observe24 ha hb (H.mass _ ha p q) (H.mass _ hb p' q'))

theorem Continuation24.track_both (H : Continuation24 Ψ ω ξ ρ (shell24 T v))
    (ho : ∀ b, Orthonormal ℂ (wave20 T v b))
    (hz : z ∈ plate24) (t : ℝ) (p : Angles19 d) (q : Angles19 2) :
    let e := ‖(Ψ z.2 t (p,shell24 T v z p q)).2 -
      (Ψ 0 t (p,shell24 T v (z.1,0) p q)).2‖
    ‖z.2‖/40 ≤ e ∧ e ≤ 14*|z.2.1| + |z.2.2| := by
  refine ⟨?_,H.track hz.1 hz.2 t p q⟩
  have h0 := plate24_pair hz.1 window24_zero
  rw [(H.tori z hz).rotate,(H.tori _ h0).rotate]
  have hi := H.inverse ho (I:=z.1) (a:=z.2) hz h0 (rotate19 ω p t) (rotate19 ω p t)
    (rotate19 (ξ + root21 z.1) q t) (rotate19 (ξ + root21 z.1) q t)
  rw [sub_zero] at hi
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 40)).mpr (by rw [mul_comm]; exact hi)

end KAMDrift.MatrixNF

end
end

/- KAMCross.Separation -/
section

/-! What can be read without external labels? Every physical state away
from h = 0 identifies its parameters. On that axis an exact collision exists. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d} {P : Point d → HS}
  {T : Point d → V →L[ℂ] V} {v : Fin 2 → V} {ρ c : ℝ} {ξ : Frequency 2}
  {Ψ : Flows24 d} {z w : Frequency 2 × ℝ × ℝ}

def physicalGraph24 (Z : Chart24 d) (p : Domain24 d) :=
  (p.2.1,Z p.1.val p.2.1 p.2.2)

theorem Continuation24.identify (H : Continuation24 Ψ ω ξ ρ (shell24 T v))
    (ho : ∀ b, Orthonormal ℂ (wave20 T v b)) (hz : z ∈ plate24) (hw : w ∈ plate24)
    (hn : z.2.1 ≠ 0) {p p' : Angles19 d} {q q' : Angles19 2}
    (he : shell24 T v z p q = shell24 T v w p' q') : z = w := by
  have hr : angle24 z = angle24 w := by
    funext j
    have heq := shell_slope24 ho hz hw p p' q q' (T':=T) (v':=v) j
    rw [he,sub_self,norm_zero,mul_zero] at heq
    exact sub_eq_zero.mp (abs_nonpos_iff.mp heq)
  have hm := H.mass _ hw p' q'
  rw [← he,H.mass _ hz,← hr] at hm
  have hf := fit_plate24 hw
  rw [← hr] at hf
  obtain ⟨e,f,g⟩ := (fit_plate24 hz).identify hf hz.1 hz.2.1 hn hm
  exact Prod.ext g (Prod.ext e f)

theorem Continuation24.separate (H : Continuation24 Ψ ω ξ ρ (shell24 T v))
    (ho : ∀ b, Orthonormal ℂ (wave20 T v b)) {x y : Domain24 d}
    (hn : x.1.val.2.1 ≠ 0)
    (he : physicalGraph24 (shell24 T v) x = physicalGraph24 (shell24 T v) y) : x = y := by
  apply H.graph_injective
  exact Prod.ext (congrArg Prod.snd (H.identify ho x.1.property y.1.property hn
    (p:=x.2.1) (q:=x.2.2) (p':=y.2.1) (q':=y.2.2) (congrArg Prod.snd he))) he

def band24 (d : ℕ) (δ : ℝ) := {x : Domain24 d | δ ≤ |x.1.val.2.1|}

theorem BlockFlow.physical_embedding24 (G : BlockFlow ω a P B T ρ c)
    (H : Continuation24 Ψ ω ξ ρ (shell24 T v))
    (ho : ∀ b, Orthonormal ℂ (wave20 T v b)) (δ : ℝ) (hδ : 0 < δ) :
    IsClosedEmbedding (fun p : ↥(band24 d δ) => physicalGraph24 (shell24 T v) p.val) := by
  let inst : CompactSpace ↥plate24 := isCompact_iff_compactSpace.mp plate24_compact
  have closed : IsClosed (band24 d δ) := isClosed_le continuous_const
    (show Continuous (fun p : Domain24 d => |p.1.val.2.1|) by fun_prop)
  let inst' : CompactSpace ↥(band24 d δ) := isCompact_iff_compactSpace.mp closed.isCompact
  refine ((G.graph_continuous24 v).snd.comp continuous_subtype_val).isClosedEmbedding ?_
  intro x y he
  exact Subtype.ext (H.separate ho (abs_pos.mp (hδ.trans_le x.property)) he)

theorem shell24_collision (T : Point d → V →L[ℂ] V) (v : Fin 2 → V) :
    ∃ I I' : Frequency 2, (I,0,0) ∈ plate24 ∧ (I',0,1/64) ∈ plate24 ∧ I ≠ I' ∧
      shell24 T v (I,0,0) = shell24 T v (I',0,1/64) := by
  obtain ⟨I,J,hI,hJ,hn,ha,hr⟩ := ambiguity24
  refine ⟨I,J,hI,hJ,hn,?_⟩
  funext p q
  unfold shell24 view24
  rw [ha,hr]

end KAMDrift.MatrixNF

end
end

/- KAMCross.Strength -/
section

/-! Size of the full bounded linear perturbation and separation from the HS drive. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

def block24 (h l : ℝ) : V →L[ℂ] V := det24 h + (l : ℂ) • flip24

theorem block24_apply (h l : ℝ) (x : V) :
    block24 h l x = det24 h x + (l : ℂ) • flip24 x := rfl

theorem block24_symm (h l : ℝ) : Sym23 (block24 h l) := by
  have hs : Sym23 (det24 h) := (laneDiag23_diag _).symm
  intro x y
  rw [block24_apply,block24_apply,inner_add_left,inner_add_right,inner_smul_left,
    inner_smul_right,Complex.conj_ofReal,flip24_symm,hs x y]

theorem block24_sq (h l : ℝ) (x : V) :
    block24 h l (block24 h l x) = ((h^2 + l^2:ℝ):ℂ) • x := by
  rw [block24_apply,block24_apply,map_add,map_smul,det24_anticommute,det24_sq,
    map_add,map_smul,flip24_inv,smul_add,smul_neg,smul_smul,Complex.ofReal_add,
    Complex.ofReal_pow l,sq (l:ℂ),add_smul]
  abel

theorem block24_norm (h l : ℝ) (x : V) :
    ‖block24 h l x‖ = Real.sqrt (h^2+l^2) * ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),@norm_sq_eq_re_inner ℂ,
    block24_symm h l x,block24_sq,inner_smul_right,@norm_sq_eq_re_inner ℂ]
  exact Complex.re_ofReal_mul _ _

theorem flip24_not_HS {c : ℂ} (hc : c ≠ 0) :
    ¬ ∃ B : HS, ∀ x : V, mv B x = c • flip24 x := by
  rintro ⟨B,hB⟩
  have he (n : ℕ) : B (n,mate24 n) = c := by
    have e := congrArg (fun x : V => x n) (hB (lp.single 2 (mate24 n) 1))
    change mv B _ n = c * (lp.single 2 (mate24 n) 1 : V) (mate24 n) at e
    rwa [mv_single,lp.single_apply_self,mul_one,mul_one] at e
  have hinj : Function.Injective (fun n => (n,mate24 n)) :=
    fun _ _ e => congrArg Prod.fst e
  have hs := ((lp.memℓp B).summable (by norm_num : 0 < (2 : ENNReal).toReal)).comp_injective hinj
  change Summable (fun n : ℕ => ‖B (n,mate24 n)‖ ^ (2 : ENNReal).toReal) at hs
  simp only [he] at hs
  exact Infinite.not_finite (Finite.of_summable_const (Real.rpow_pos_of_pos (norm_pos_iff.mpr hc) _) hs)

theorem injective24_rank {D : V →L[ℂ] V} (hi : Function.Injective D) :
    ¬ Module.Finite ℂ (LinearMap.range D.toLinearMap) := by
  have hind : LinearIndependent ℂ (fun n : ℕ => (lp.single 2 n 1 : V)) :=
    LinearIndependent.of_comp (mv shiftHS).toLinearMap shiftHS_independent
  let L := D.toLinearMap
  have hf : Function.Injective L.rangeRestrict := fun x y e => hi (congrArg Subtype.val e)
  intro hfin
  exact Infinite.not_finite (hind.map' L.rangeRestrict (LinearMap.ker_eq_bot.mpr hf)).finite

theorem block24_rank {h l : ℝ} (hp : 0 < h^2+l^2) :
    ¬ Module.Finite ℂ (LinearMap.range (block24 h l).toLinearMap) := by
  have hi : Function.Injective (block24 h l) := by
    intro x y hxy
    have e := congrArg (block24 h l) hxy
    rw [block24_sq,block24_sq] at e
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hp.ne') e
  exact injective24_rank hi

theorem det24_neg (h : ℝ) (x : V) : det24 (-h) x = -det24 h x := by
  apply lp.ext
  funext i
  revert i
  apply at_slots23
  intro j n
  rw [det24_slot,lp.coeFn_neg,Pi.neg_apply,det24_slot]
  fin_cases j <;> simp

theorem block24_commutator (h l : ℝ) (x : V) :
    ‖block24 h l (block24 (-h) l x) - block24 (-h) l (block24 h l x)‖ =
      4 * |h*l| * ‖x‖ := by
  have e : block24 h l (block24 (-h) l x) - block24 (-h) l (block24 h l x) =
      (2:ℝ) • (det24 h ((l:ℂ) • flip24 x) - (l:ℂ) • flip24 (det24 h x)) := by
    simp only [block24_apply,det24_neg,map_add,map_neg,map_smul,smul_neg,smul_add,two_smul]
    abel
  rw [e,norm_smul,commutator24_norm,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  ring

theorem block24_no_joint_eigen {h l : ℝ} (hh : h ≠ 0) (hl : l ≠ 0)
    {x : V} {u v : ℂ} (hpos : block24 h l x = u • x)
    (hneg : block24 (-h) l x = v • x) : x = 0 := by
  have e := block24_commutator h l x
  rw [hneg,hpos,map_smul,map_smul,hneg,hpos,smul_comm,sub_self,norm_zero] at e
  by_contra hx
  have hp := norm_pos_iff.mpr hx
  exact (show 0 < 4 * |h*l| * ‖x‖ by positivity).ne e

theorem field24_block (h l : ℝ) (x : Bank21 2) (j : Fin 2) :
    field24 h l x j - coupled21 root21 x j =
      Complex.I • block24 (if j = 0 then h else -h) l (x j) := by
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp only [field24,modal23,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      ite_true,one_ne_zero,ite_false,block24_apply,det24_neg,symbol,smul_add,smul_neg,smul_smul] <;>
    abel

theorem field24_strength (h l : ℝ) (x : Bank21 2) (j : Fin 2) :
    ‖field24 h l x j - coupled21 root21 x j‖ = Real.sqrt (h^2+l^2)*‖x j‖ := by
  rw [field24_block,norm_smul,Complex.norm_I,one_mul,block24_norm]
  split <;> simp

theorem flip24_rank {c : ℂ} (hc : c ≠ 0) :
    ¬ Module.Finite ℂ (LinearMap.range (c • flip24).toLinearMap) := by
  have hi : Function.Injective (c • flip24 : V →L[ℂ] V) := by
    intro x y hxy
    have e : flip24 x = flip24 y := smul_right_injective _ hc hxy
    exact (flip24_inv x).symm.trans ((congrArg flip24 e).trans (flip24_inv y))
  exact injective24_rank hi

end KAMDrift.MatrixNF

end
end

/- KAMCross.Active -/
section

/-! Lower bounds in each physical component at every real time. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {ω : Frequency d} {T : Point d → V →L[ℂ] V} {v : Fin 2 → V}
  {ρ : ℝ} {ξ : Frequency 2} {Ψ : Flows24 d} {z : Frequency 2 × ℝ × ℝ}

theorem mix24_orth {x : Bank21 2} (ho : ⟪x 0,x 1⟫_ℂ = 0) (r : Frequency 2) :
    ⟪mix24 r x 0,mix24 r x 1⟫_ℂ = 0 := by
  have he : ⟪x 1,x 0⟫_ℂ = 0 := by rw [← inner_conj_symm,ho,map_zero]
  have hf (u v : V) : ⟪odd24 u,even24 v⟫_ℂ = 0 := by
    rw [← inner_conj_symm,orth24,map_zero]
  simp only [mix24,Matrix.cons_val_zero,Matrix.cons_val_one,inner_add_left,inner_sub_right,
    inner_smul_left,inner_smul_right,LinearIsometry.inner_map_map,ho,he,orth24,hf,
    mul_zero,sub_zero,add_zero]

theorem split24_mass {x : Bank21 2} (ho : ⟪x 0,x 1⟫_ℂ = 0) (j : Fin 2) :
    ‖split21 x j‖^2 = (mass21 x 0 + mass21 x 1)/4 := by
  fin_cases j
  · change ‖(2:ℂ)⁻¹ • (x 0+x 1)‖^2 = (‖x 0‖^2 + ‖x 1‖^2)/4
    rw [norm_smul,norm_inv,Complex.norm_ofNat,mul_pow,sq (‖_ + _‖),
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho]
    ring
  · have he : ⟪x 0,-x 1⟫_ℂ = 0 := by rw [inner_neg_right,ho,neg_zero]
    change ‖(2:ℂ)⁻¹ • (x 0-x 1)‖^2 = (‖x 0‖^2 + ‖x 1‖^2)/4
    rw [norm_smul,norm_inv,Complex.norm_ofNat,mul_pow,sub_eq_add_neg,sq (‖_ + _‖),
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ he,norm_neg]
    ring

def Active24 (h l : ℝ) (x : Bank21 2) : Prop :=
  ∀ j, 1/2 ≤ ‖x j‖ ∧
    |l|/2 ≤ ‖field24 h l x j - modal23 (det24 h) x j‖ ∧
    2*|h*l| ≤ ‖block24 h l (block24 (-h) l (x j)) - block24 (-h) l (block24 h l (x j))‖

theorem Continuation24.active (H : Continuation24 Ψ ω ξ ρ (shell24 T v))
    (ho : ∀ b, Orthonormal ℂ (wave20 T v b)) (hz : z ∈ plate24)
    (p : Angles19 d) (q : Angles19 2) :
    Active24 z.2.1 z.2.2 (shell24 T v z p q) := by
  let x := shell24 T v z p q
  have hm : mass21 (merge21 x) = target24 z.1 z.2.1 z.2.2 (angle24 z) :=
    (H.mass z hz p q).trans (mixed_actions24 hz)
  have he : ⟪merge21 x 0,merge21 x 1⟫_ℂ = 0 := by
    unfold x shell24 view24 place24
    rw [merge21_split21]
    exact mix24_orth (state22_orth ho _ _ _) _
  intro j
  have hb : 1/2 ≤ ‖x j‖ := by
    have hu := split24_mass he j
    rw [split21_merge21,hm] at hu
    nlinarith only [hu,(target24_bounds hz 0).1,(target24_bounds hz 1).1,norm_nonneg (x j)]
  refine ⟨hb,?_,?_⟩
  · change _ ≤ ‖modal23 (det24 z.2.1) x j + symbol z.2.2 • flip24 (x j) -
      modal23 (det24 z.2.1) x j‖
    rw [add_sub_cancel_left,norm_smul,symbol,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,flip24_norm]
    linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg z.2.2)]
  rw [block24_commutator]
  change _ ≤ 4 * _ * ‖x j‖
  linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg (z.2.1*z.2.2))]

theorem Continuation24.active_all_time (H : Continuation24 Ψ ω ξ ρ (shell24 T v))
    (ho : ∀ b, Orthonormal ℂ (wave20 T v b)) (hz : z ∈ plate24)
    (t : ℝ) (p : Angles19 d) (q : Angles19 2) :
    Active24 z.2.1 z.2.2 (Ψ z.2 t (p,shell24 T v z p q)).2 := by
  rw [(H.tori z hz).rotate]
  exact H.active ho hz _ _

end KAMDrift.MatrixNF

end
end

/- KAMCross.GlobalModes -/
section

/-! Rigidity of the external drive. For nonzero detuning and exchange, exact
conservation of the bounded Hamiltonian for all initial states forces a
duplicated drive, down to each individual Fourier coefficient. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {a : ℕ → ℝ} {ω : Frequency d} {B : HS} {h l ρ : ℝ}
  {F : MatrixData d} {Φ : Time21 d 2}

private theorem tile_inj24 : Function.Injective (Prod.map (slot23 0) (slot23 0)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  exact Prod.ext ((slot_inj23 0) (congrArg Prod.fst e)) ((slot_inj23 0) (congrArg Prod.snd e))

def compress24 (B : HS) : HS :=
  ⟨B ∘ Prod.map (slot23 0) (slot23 0),
    memℓp_gen (((lp.memℓp B).summable (by norm_num : 0 < (2:ENNReal).toReal)).comp_injective
      tile_inj24)⟩

theorem compress24_bound (B : HS) : ‖compress24 B‖ ≤ ‖B‖ := by
  have ht : 0 < (2:ENNReal).toReal := by norm_num
  apply lp.norm_le_of_tsum_le ht (norm_nonneg _)
  rw [lp.norm_rpow_eq_tsum ht]
  exact tsum_comp_le_tsum_of_inj ((lp.memℓp B).summable ht)
    (fun _ => by positivity) tile_inj24

theorem compress24_wiener (hw : Wiener ρ F) : Wiener ρ (compress24 ∘ F) := by
  apply Summable.of_nonneg_of_le _ _ hw
  · exact fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  exact fun i => mul_le_mul_of_nonneg_left (compress24_bound _) (Real.exp_pos _).le

theorem compress24_anti (ha : Anti F) : Anti (compress24 ∘ F) :=
  fun k n m => ha k (slot23 0 n) (slot23 0 m)

theorem flip24_single (i : ℕ) : flip24 (lp.single 2 i 1) = lp.single 2 (mate24 i) 1 := by
  apply lp.ext
  funext j
  change (lp.single 2 i 1 : V) (mate24 j) = (lp.single 2 (mate24 i) 1 : V) j
  by_cases hj : j = mate24 i
  · rw [hj,mate24_inv i,lp.single_apply_self,lp.single_apply_self]
  rw [lp.single_apply_ne _ _ _ (fun e => hj ((mate24_inv j).symm.trans
    (congrArg mate24 e))),lp.single_apply_ne _ _ _ hj]

theorem duplicate24_of_commute (hh : h ≠ 0)
    (hd : ∀ y, det24 h (mv B y) = mv B (det24 h y))
    (hs : ∀ y, flip24 (mv B y) = mv B (flip24 y)) :
    B = twin23 (compress24 B) := by
  have hz := ((laneDiag23_diag ![h,-h]).commutes_iff B).mp hd
  have he (n m : ℕ) : B (slot23 1 n,slot23 1 m) = B (slot23 0 n,slot23 0 m) := by
    have e := congrArg (fun x : V => x (slot23 0 n)) (hs (lp.single 2 (slot23 1 m) 1))
    simp only [flip24_single,mate24_slot,flip24_slot,mv_single,mul_one,sub_self,sub_zero] at e
    exact e
  apply lp.ext
  funext p
  rcases p with ⟨n,m⟩
  revert n m
  refine at_slots23 fun i n => at_slots23 fun j m => ?_
  rw [twin_slot23]
  change B (slot23 i n,slot23 j m) = if i = j then B (slot23 0 n,slot23 0 m) else 0
  by_cases hij : i = j
  · rw [if_pos hij,hij]
    fin_cases j
    · rfl
    · exact he n m
  rw [if_neg hij]
  apply hz
  rw [Function.comp_apply,Function.comp_apply,side_slot23,side_slot23]
  intro e
  fin_cases i <;> fin_cases j <;> simp at e hij <;> exact hh (by linarith)

theorem compress24_synth (hw : Wiener ρ F) {z : Point d} (hz : z ∈ strip d ρ) :
    synth (compress24 ∘ F) z = compress24 (synth F z) := by
  apply lp.ext
  funext p
  let q := Prod.map (slot23 0) (slot23 0) p
  change synth (compress24 ∘ F) z p = synth F z q
  have hl : synth (compress24 ∘ F) z p =
      ∑' k, plane k z * F k q :=
    (((compress24_wiener hw).summable hz).hasSum.mapL (atSite p)).tsum_eq.symm
  exact hl.trans (((hw.summable hz).hasSum.mapL (atSite q)).tsum_eq)

theorem Flow21.energy24_modes_iff (H : Flow21 ω (a ∘ key23) (synth F) (field24 h l) Φ)
    (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F) (hh : h ≠ 0) (hl : l ≠ 0) :
    (∀ t p, energy24 h l (Φ t p).2 = energy24 h l p.2) ↔
      ∃ G : MatrixData d, Wiener ρ G ∧ Anti G ∧ F = twin23 ∘ G := by
  rw [H.energy24_iff hr hw ha]
  constructor
  · intro hc
    have hf := compress24_wiener hw
    have hs (b : Frequency d) :
        synth F (lift b) = synth (twin23 ∘ (compress24 ∘ F)) (lift b) := by
      have hz := (real_lift b).mem hr
      rw [twin_synth23 hf hz,compress24_synth hw hz]
      exact duplicate24_of_commute hh (hc b).1 ((hc b).2 hl)
    refine ⟨compress24 ∘ F,hf,compress24_anti ha,?_⟩
    funext k
    apply lp.ext
    funext p
    rw [← modes_entry hr hw p k,← modes_entry hr (twin_wiener23 hf) p k]
    unfold modes
    rw [as_integral,as_integral]
    simp only [sectionAt,add_zero,hs]
  · rintro ⟨G,hG,_,rfl⟩ b
    rw [twin_synth23 hG ((real_lift b).mem hr)]
    exact ⟨lane_commutes23 _ _,fun _ => flip24_twin _⟩

end KAMDrift.MatrixNF

end
end

/- KAMCross.Measure -/
section

/-! Joint losses on the original parameter box, including the entire
exchange square. This is a parameter-space statement. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory

def windowSet24 := {p | Window24 p}

theorem volume_window24 : volume windowSet24 = ENNReal.ofReal (1/1024) := by
  let W := Set.Icc (-(1/64):ℝ) (1/64)
  have he : windowSet24 = W ×ˢ W := by
    ext p
    exact and_congr abs_le abs_le
  rw [he,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

variable {d : ℕ} {Ω S : Set (Frequency d)} {C ε : ℝ}
  {J : Set (Frequency d × Frequency 2)} {K : Set (Frequency d × ℝ)}

theorem loss24 {X : Type} [MeasureSpace X] [SigmaFinite (volume (α:=X))]
    {U : Set X} {Y : Set (Frequency d × X)} (hS : Large Ω S C) (hU : volume U = 1)
    (hl : volume ((S ×ˢ U) \ Y) ≤ volume S * ENNReal.ofReal ε) :
    volume (((Ω ×ˢ U) ×ˢ windowSet24) \ (Y ×ˢ windowSet24)) ≤
      (ENNReal.ofReal C + volume S * ENNReal.ofReal ε) * ENNReal.ofReal (1/1024) := by
  have hs : ((Ω ×ˢ U) ×ˢ windowSet24) \ (Y ×ˢ windowSet24) ⊆
      (((Ω \ S) ×ˢ U) ∪ ((S ×ˢ U) \ Y)) ×ˢ windowSet24 := by
    rintro ⟨⟨x,u⟩,p⟩ ⟨⟨⟨hx,hu⟩,hp⟩,hy⟩
    refine ⟨?_,hp⟩
    by_cases h : x ∈ S
    · exact Or.inr ⟨⟨h,hu⟩,fun e => hy ⟨e,hp⟩⟩
    exact Or.inl ⟨⟨hx,h⟩,hu⟩
  refine (measure_mono hs).trans ?_
  rw [Measure.volume_eq_prod,Measure.prod_prod,volume_window24]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine (measure_union_le _ _).trans (add_le_add ?_ hl)
  rw [Measure.volume_eq_prod,Measure.prod_prod,hU,mul_one]
  exact hS.loss

structure Loss24 (Ω S : Set (Frequency d)) (C ε : ℝ)
    (J : Set (Frequency d × Frequency 2)) (K : Set (Frequency d × ℝ)) : Prop where
  square : volume (((Ω ×ˢ cube20 2) ×ˢ windowSet24) \ (J ×ˢ windowSet24)) ≤
    (ENNReal.ofReal C + volume S * ENNReal.ofReal ε) * ENNReal.ofReal (1/1024)
  line : volume (((Ω ×ˢ Set.Icc (1:ℝ) 2) ×ˢ windowSet24) \ (K ×ˢ windowSet24)) ≤
    (ENNReal.ofReal C + volume S * ENNReal.ofReal ε) * ENNReal.ofReal (1/1024)

theorem Region21.joint24 (H : Region21 S ε J K) (hS : Large Ω S C) :
    Loss24 Ω S C ε J K :=
  ⟨loss24 hS (volume_cube20 _) H.loss,loss24 hS (by norm_num [Real.volume_Icc]) H.lineLoss⟩

end KAMDrift.MatrixNF

end
end

/- KAMCross.Bundle -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
variable {F : Frequency d → MatrixData d} {D : Frequency d → HS}
variable {G Q : Frequency d → Point d → V →L[ℂ] V}
variable {ρ γ τ M b c L s t ε δ : ℝ}
variable {J : Set (Frequency d × Frequency 2)} {K : Set (Frequency d × ℝ)}

def Cross24 (ω : Frequency d) (a : ℕ → ℝ) (f : MatrixData d) (φ : ℕ → ℕ)
    (T : Point d → V →L[ℂ] V) (ρ M γ t : ℝ) (J : Set (Frequency d × Frequency 2)) :=
  ∃ (Ψ : Flows24 d) (ξ : Site22 → Frequency 2),
    Dynamics24 ω (a ∘ key23) (synth (twin23 ∘ f)) Ψ ∧ Simul22 ω ξ γ t ∧
    ∀ i : Site22, Function.Injective (φ ∘ i) →
      ∃ (v : Fin 2 → V) (δ : ℝ), Selected20 ω a (synth f) T i ρ M v (ξ i) ∧
        Continuation24 Ψ ω (ξ i) ρ (shell24 T v) ∧
        IsClosedEmbedding (graph24 (shell24 T v)) ∧
        (∀ η : ℝ, 0 < η → IsClosedEmbedding (fun p : ↥(band24 d η) =>
          physicalGraph24 (shell24 T v) p.val)) ∧
        (∀ z ∈ plate24, ∀ t p q, Active24 z.2.1 z.2.2 (Ψ z.2 t (p,shell24 T v z p q)).2) ∧
        (∀ z ∈ plate24, ∀ t p q,
          let e := ‖(Ψ z.2 t (p,shell24 T v z p q)).2 -
            (Ψ 0 t (p,shell24 T v (z.1,0) p q)).2‖
          ‖z.2‖/40 ≤ e ∧ e ≤ 14*|z.2.1| + |z.2.2|) ∧
        0 < δ ∧ δ ≤ γ ∧ ∀ I, (ω,I) ∈ J →
          Free18 (Fin.append (ξ i + root21 I) ω) δ (t+1)

def Bundle24 (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ) (φ : ℕ → ℕ)
    (F : Frequency d → MatrixData d) (G : Frequency d → Point d → V →L[ℂ] V)
    (ρ M γ t ε : ℝ) :=
  ∃ J K, Region21 S ε J K ∧
    (∀ Ω C, Large Ω S C → Loss24 Ω S C ε J K) ∧
    ∀ ω ∈ S, Cross24 ω (A ω ∘ φ) (F ω) φ (G ω) (ρ/2) M γ t J

theorem Atlas20.bundle24 (H : Atlas20 S A φ F D G Q ρ γ τ M b c L s)
    (hr : 0 < ρ) (hf : ∀ x ∈ S, Wiener ρ (F x) ∧ Anti (F x))
    (ht : 2+(d:ℝ) < t) (hst : s ≤ t) (he : 0 < ε) (he' : ε < 1) :
    Bundle24 S A φ F G ρ M γ t ε := by
  obtain ⟨J,K,hJ,hf'⟩ := H.detune ht hst he he'
  refine ⟨J,K,hJ,fun _ _ => hJ.joint24,fun x hx => ?_⟩
  obtain ⟨ξ,hs,hm⟩ := hf' x hx
  obtain ⟨hw,ha⟩ := hf x hx
  obtain ⟨Ψ,hΨ⟩ := dynamics24 hr hw ha x (A x ∘ φ)
  refine ⟨Ψ,ξ,hΨ,hs,fun i hi => ?_⟩
  obtain ⟨v,δ,hv,_,hd,hg,hF⟩ := hm i hi
  have g := H.base.family.flow x hx
  have htori : Continuation24 Ψ x (ξ i) (ρ/2) (shell24 (G x) v) :=
    g.continue24 (fun j => (hv.1 j).1) hv.2 hw hr hΨ
  exact ⟨v,δ,hv,htori,g.graph_embedding24 htori,g.physical_embedding24 htori hv.2.on,
    fun _ hz => htori.active_all_time hv.2.on hz,
    fun _ hz => htori.track_both hv.2.on hz,hd,hg,hF⟩

variable {R₀ : ℝ} {Ω : Set (Frequency (d+1))} {A₀ : Frequency (d+1) → ℕ → ℝ}
  {F₀ : Frequency (d+1) → MatrixData (d+1)}

theorem cross_kam24 (hD : 0 ≤ R₀) (ht : (d:ℝ)+2 < s) (hτ : 13*s ≤ τ)
    (hg : 0 < γ) (hγ : γ ≤ 1/5)
    (hc : IsCompact Ω) (hb : ∀ x ∈ Ω, ∀ j, |x j| ≤ R₀)
    (hv : ENNReal.ofReal (80*pairCost d R₀ s * γ) < volume Ω)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ τ * γ^2)
    (h : Seed19 Ω A₀ F₀ ρ M (γ^2/1024)) (φ : ℕ → ℕ) :
    ∃ S, Large Ω S (80*pairCost d R₀ s * γ) ∧
      ∃ G, ∀ ε : ℝ, 0 < ε → ε < 1 → Bundle24 S A₀ φ F₀ G ρ M γ (s+1) ε := by
  obtain ⟨S,hS,B,T,Q,H,_⟩ := twisted_kam20 hD ht hτ hg hγ hc hb hv hr hm hs h φ
  refine ⟨S,hS,T,fun _ he he' => H.bundle24 hr ?_ (by push_cast; linarith)
    (by linarith) he he'⟩
  intro x hx
  have hw := h.input x (hS.sub hx)
  exact ⟨hw.1,hw.2.1⟩

end KAMDrift.MatrixNF

end
end

/- KAMCross.Example -/
section

noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
open scoped InnerProductSpace

def Witness24 (ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ u : ℝ) (Z : Chart24 2),
    Dynamics24 ω (sizes20 ∘ key23) drive23 Ψ ∧ (ω,u) ∈ K ∧ 0 < δ ∧
    Free18 (Fin.append ν ω) δ 6 ∧
    ∀ h : ℝ × ℝ, Window24 h →
      Torus21 (Ψ h) ω ν (1/2) (Z (same21 u,h)) ∧
      (∀ t p q, Active24 h.1 h.2 (Ψ h t (p,Z (same21 u,h) p q)).2) ∧
      ∀ t p q,
        let e := ‖(Ψ h t (p,Z (same21 u,h) p q)).2 - (Ψ 0 t (p,Z (same21 u,0) p q)).2‖
        ‖h‖/40 ≤ e ∧ e ≤ 14*|h.1| + |h.2|

theorem witness24 {S : Set (Frequency 2)} {ω : Frequency 2}
    {J : Set (Frequency 2 × Frequency 2)} {K : Set (Frequency 2 × ℝ)}
    {T : Point 2 → V →L[ℂ] V}
    (hR : Region21 S (1/100) J K) (hw : ω ∈ S)
    (H : Cross24 ω sizes20 (forcing amplitude20) repeats18 T (1/2) (mass 1 amplitude20)
      (maxGamma 4) 5 J) : Witness24 ω K := by
  obtain ⟨u,hu⟩ := hR.line_nonempty (by norm_num) hw
  obtain ⟨Ψ,ξ,hΨ,_,hi⟩ := H
  obtain ⟨v,δ,_,hc,_,_,ha,ht,hd,_,hf⟩ := hi (sites19 2) (sites19_inj 2)
  have hj := hR.includes _ hu
  have hI : same21 u ∈ cube20 2 := (hR.square hj).2
  refine ⟨Ψ,ξ (sites19 2) + root21 (same21 u),δ,u,shell24 T v,hΨ,hu,hd,?_,?_⟩
  · have hn := hf (same21 u) hj
    rw [show (5:ℝ) + 1 = 6 by norm_num] at hn
    exact hn
  intro h hh
  have hp : (same21 u,h) ∈ plate24 := ⟨hI,hh⟩
  exact ⟨hc.tori (same21 u,h) hp,ha (same21 u,h) hp,ht (same21 u,h) hp⟩

theorem cross_example24 :
    0 < amplitude20 ∧
    (∀ i, Set.Infinite {j | sizes20 j = levels20 i}) ∧
    (∀ θ, ¬ Module.Finite ℂ (LinearMap.range (mv (drive23 (lift θ))).toLinearMap)) ∧
    (∀ h l x, ‖block24 h l (block24 (-h) l x) - block24 (-h) l (block24 h l x)‖ =
      4 * |h*l| * ‖x‖) ∧
    (∀ h l x v, fderiv ℝ (energy24 h l) x v =
      ∑ j, ⟪(-Complex.I) • field24 h l x j,v j⟫_ℝ) ∧
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    (∀ ω ∈ S, ∀ b : Frequency 2, ∀ T : ℝ, T ≠ 0 →
      ¬ Function.Periodic (fun t : ℝ => drive23 (lift (b+t • ω))) T) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss24 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ ω ∈ S, Cross24 ω sizes20 (forcing amplitude20) repeats18 (G ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Witness24 ω K := by
  have hg := maxGamma_pos 4
  have he : 0 < amplitude20 := maxAmplitude18_pos zero_lt_one hg (13*4)
  obtain ⟨hi,hr,S,hS,haper,B,T,Q,h,_⟩ :=
    model19 (a:=levels20) Growth19.cubes (by norm_num : (3:ℝ) < 4) hg le_rfl
      zero_lt_one he le_rfl
  have ha : Function.Injective levels20 := by
    intro i j hij
    by_contra hne
    have hh : ((max i j : ℕ) : ℝ) + 1 ≤ |levels20 i - levels20 j| := Growth19.cubes i j hne
    rw [hij,sub_self,abs_zero] at hh
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) (max i j)]
  obtain ⟨hw,ha',_⟩ := small 1 he
  have H := h.atlas hS.compact hS.positive hg
    (fun _ _ _ _ _ => by rw [sub_self,abs_zero]; positivity)
    (fun _ _ => ha) (fun _ _ => ⟨hw,ha'⟩)
  obtain ⟨J,K,hJ,hL,hF⟩ := H.bundle24 (t:=5) zero_lt_one (fun _ _ => ⟨hw,ha'⟩)
    (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 1/100) (by norm_num)
  have eq (b : Frequency 2) : drive23 (lift b) = twin23 (drive20 (lift b)) :=
    twin_synth23 hw ((real_lift _).mem zero_lt_one)
  refine ⟨he,hi,fun θ => ?_,block24_commutator,
    hamilton24,S,hS,?_,
    T,J,K,hJ,hL _ _ hS,fun x hx => ⟨hF x hx,witness24 hJ hx (hF x hx)⟩⟩
  · rw [eq]
    exact twin_rank23 _ (hr θ)
  intro x hx b t ht hp
  apply (haper x hx).2 b t ht
  intro s
  apply twin_inj23
  change twin23 (drive20 (lift (b + (s+t) • x))) = twin23 (drive20 (lift (b + s • x)))
  rw [← eq,← eq]
  exact hp s

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMCross.Edge -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
open scoped InnerProductSpace

theorem field24_zero (h : ℝ) : field24 h 0 = modal23 (laneDiag23 ![h,-h]) := by
  funext x j
  simp [field24,symbol,det24]

/-- Vary just the exchange. All initial phases on either torus are allowed. -/
theorem Continuation24.fixed_h {d : ℕ} {ω : Frequency d} {T : Point d → V →L[ℂ] V}
    {v : Fin 2 → V} {ρ : ℝ} {ξ I : Frequency 2} {Ψ : Flows24 d}
    (H : Continuation24 Ψ ω ξ ρ (shell24 T v))
    (ho : ∀ b, Orthonormal ℂ (wave20 T v b))
    {h l m : ℝ} (ha : (I,h,l) ∈ plate24) (hb : (I,h,m) ∈ plate24)
    (t : ℝ) (p p' : Angles19 d) (q q' : Angles19 2) :
    |l-m|/40 ≤ ‖(Ψ (h,l) t (p,shell24 T v (I,h,l) p q)).2 -
      (Ψ (h,m) t (p',shell24 T v (I,h,m) p' q')).2‖ := by
  rw [(H.tori _ ha).rotate,(H.tori _ hb).rotate]
  have hi := H.inverse ho ha hb (rotate19 ω p t) (rotate19 ω p' t)
    (rotate19 (ξ + root21 I) q t) (rotate19 (ξ + root21 I) q' t)
  simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero,Real.norm_eq_abs,
    max_eq_right (abs_nonneg (l-m))] at hi
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 40)).mpr (by rw [mul_comm]; exact hi)

namespace TwoAngles

def edge24 : ℝ × ℝ := (1/64,1/64)

theorem Witness24.edge {ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}
    (hw : Witness24 ω K) :
    ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ u : ℝ) (Z : Chart24 2),
      Dynamics24 ω (sizes20 ∘ key23) drive23 Ψ ∧ (ω,u) ∈ K ∧
      0 < δ ∧ Free18 (Fin.append ν ω) δ 6 ∧
      Torus21 (Ψ edge24) ω ν (1/2) (Z (same21 u,edge24)) ∧
      Torus21 (Ψ 0) ω ν (1/2) (Z (same21 u,0)) ∧
      ∀ t p q,
        let x := (Ψ edge24 t (p,Z (same21 u,edge24) p q)).2
        let e := ‖x - (Ψ 0 t (p,Z (same21 u,0) p q)).2‖
        (∀ j, 1/128 ≤ ‖field24 (1/64) (1/64) x j - modal23 (det24 (1/64)) x j‖) ∧
          1/2560 ≤ e ∧ e ≤ 15/64 := by
  obtain ⟨Ψ,ν,δ,u,Z,hΨ,hu,hd,hf,ht⟩ := hw
  obtain ⟨he,ha,hb⟩ := ht edge24 (by norm_num [Window24,edge24])
  refine ⟨Ψ,ν,δ,u,Z,hΨ,hu,hd,hf,he,(ht 0 window24_zero).1,?_⟩
  intro t p q
  refine ⟨fun j => ?_,?_⟩
  · have hn := (ha t p q j).2.1
    change |(1:ℝ)/64|/2 ≤ _ at hn
    rw [show |(1:ℝ)/64|/2 = 1/128 by norm_num] at hn
    exact hn
  have hn := hb t p q
  have heq : ‖edge24‖ = 1/64 := by norm_num [edge24,Prod.norm_def,Real.norm_eq_abs]
  rw [heq] at hn
  change (1:ℝ)/64/40 ≤ _ ∧ _ ≤ 14*|(1:ℝ)/64|+|(1:ℝ)/64| at hn
  rw [show (1:ℝ)/64/40 = 1/2560 by norm_num,
      show 14*|(1:ℝ)/64|+|(1:ℝ)/64| = 15/64 by norm_num] at hn
  exact hn

end TwoAngles
end KAMDrift.MatrixNF

end
end
