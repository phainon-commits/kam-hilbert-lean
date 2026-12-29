import FibreJet41
import Transport41

/-! The angular derivative here keeps the fibre input fixed. Passing the
finite identity to the limit uses the product filter of iteration index
and local time, rather than uniform convergence of all angular derivatives. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}
  {c : Chain40 Ω δ γ γ₀ h e}

set_option maxHeartbeats 800000 in
private theorem target_joint_continuous41 (hf : Continuous f) :
    Continuous (fun z : Point40 d => target41 m ε f z.1 z.2) := by
  have hd : Continuous (fun z : Point40 d => (speed39 m 0,(0:ℝ),4*m*ε*f z.1,(0:ℝ))) :=
    continuous_const.prodMk (continuous_const.prodMk
      ((continuous_const.mul (hf.comp continuous_fst)).prodMk continuous_const))
  have hp := hd.prodMk (continuous_snd : Continuous (fun z : Point40 d => z.2))
  have hcomp := rowField41_continuous.comp hp
  simpa only [Function.comp_def, target41] using! hcomp

theorem Original40.angular_finite41 (o : Original40 c μ m ε f) (hf : Differentiable ℝ f)
    {b : Frequency d} {x : Pair25} (hz : Shell40 m (b,x)) (n : ℕ) (s : ℝ) :
    let a := angle41 Ω b s
    HasDerivAt (fun t => c.physical m (angle41 Ω b t) n x)
      (target41 m ε f a (c.physical m a n x) + c.defect41 m n a x -
        fderiv ℝ (c.physical m a n) x (rowField41 δ 0 0 0 x)) s := by
  let a := angle41 Ω b s
  let F := rowField41 δ 0 0 0 x
  let W := rowField41 δ ((c.corrected n).p a) ((c.corrected n).q a) ((c.corrected n).t a) x
  let T := fun z : Point40 d => c.physical m z.1 n z.2
  have hT : DifferentiableAt ℝ T (a,x) := (c.kick41 m a Ω n).joint x
  have hp : HasDerivAt (fun t => (angle41 Ω b t,x)) (Ω,0) s :=
    (angle41_deriv Ω b s).prodMk (hasDerivAt_const (x := s) (c := x))
  have hd := hT.hasFDerivAt.comp_hasDerivAt s hp
  have hz' : Shell40 m (a,x) := hz
  have hV : fderiv ℝ T (a,x) (Ω,W) = target41 m ε f a (T (a,x)) :=
    o.velocity41 hf hz' n
  have hD (v : Pair25) : fderiv ℝ T (a,x) (0,v) = fderiv ℝ (c.physical m a n) x v :=
    fibre41_deriv hT v
  have hsplit : ((Ω,0) : Point40 d) = (Ω,W) + (0,F-W) - (0,F) := by
    apply Prod.ext
    · change Ω = Ω + 0 - 0
      simp
    · change 0 = W + (F-W) - F
      abel
  change HasDerivAt (fun t => T (angle41 Ω b t,x)) (fderiv ℝ T (a,x) (Ω,0)) s at hd
  rw [hsplit,map_sub,map_add,hV,hD (F-W),hD F] at hd
  exact hd

/-- Directional differentiability of the actual limiting chart along the
external frequency, with its state argument held fixed on the shell. -/
theorem Original40.angular_deriv41 (o : Original40 c μ m ε f) (hh : 0 < h)
    (hf : Differentiable ℝ f) {b : Frequency d} {x : Pair25} (hz : Shell40 m (b,x)) (s : ℝ) :
    let a := angle41 Ω b s
    HasDerivAt (fun t => c.limit41 m (angle41 Ω b t) x)
      (target41 m ε f a (c.limit41 m a x) -
        fderiv ℝ (c.limit41 m a) x (rowField41 δ 0 0 0 x)) s := by
  let a := angle41 Ω b
  let F := rowField41 δ 0 0 0 x
  let v := target41 m ε f (a s) (c.limit41 m (a s) x) - fderiv ℝ (c.limit41 m (a s)) x F
  let vn := fun n t => target41 m ε f (a t) (c.physical m (a t) n x) +
    c.defect41 m n (a t) x - fderiv ℝ (c.physical m (a t) n) x F
  have ha : ContinuousAt a s := (angle41_deriv Ω b s).continuousAt
  have hP := c.physical_point_along_tendsto41 hh m (x := x) ha
  have hT := ((target_joint_continuous41 (m := m) (ε := ε) hf.continuous).tendsto _).comp hP
  have hJ := c.physical_fibre_along_tendsto41 hh m (x := x) ha
  have hc : Continuous (fun D : Pair25 →L[ℝ] Pair25 => D F) := continuous_id.clm_apply continuous_const
  have hF := (hc.tendsto _).comp hJ
  have he : 0 ≤ e := by simpa only [budget40_zero] using (o.sizes 0).p.nn
  have hu := c.defect41_uniform hh he (fun t => (show Shell40 m (a t,x) from hz))
  have hE : Tendsto (fun p : ℕ × ℝ => c.defect41 m p.1 (a p.2) x)
      (atTop ×ˢ 𝓝 s) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun r hr => ?_
    filter_upwards [tendsto_fst.eventually (Metric.tendstoUniformly_iff.mp hu r hr)] with p hp
    rw [dist_comm]
    exact hp p.2
  have hV : Tendsto (fun p : ℕ × ℝ => vn p.1 p.2) (atTop ×ˢ 𝓝 s) (𝓝 v) := by
    simpa only [vn,v,Function.comp_def,add_zero] using (hT.add hE).sub hF
  have hU : TendstoUniformlyOnFilter vn (fun _ => v) atTop (𝓝 s) := by
    refine Metric.tendstoUniformlyOnFilter_iff.mpr fun r hr => ?_
    filter_upwards [Metric.tendsto_nhds.mp hV r hr] with p hp
    rw [dist_comm]
    exact hp
  change HasDerivAt (fun t => c.limit41 m (a t) x) v s
  exact hasDerivAt_of_tendstoUniformlyOnFilter hU
    (Eventually.of_forall (fun p => o.angular_finite41 hf hz p.1 p.2))
    (Eventually.of_forall (fun t => c.physical_tendsto41 hh m (a t) x))

/-- The angular and state terms of the graph equation are now separate. -/
theorem Original40.graph_equation41 (o : Original40 c μ m ε f) (hh : 0 < h)
    (hf : Differentiable ℝ f) {b : Frequency d} {x : Pair25} (hz : Shell40 m (b,x)) (s : ℝ) :
    let a := angle41 Ω b s
    deriv (fun t => c.limit41 m (angle41 Ω b t) x) s +
      fderiv ℝ (c.limit41 m a) x (rowField41 δ 0 0 0 x) =
        target41 m ε f a (c.limit41 m a x) := by
  dsimp only
  rw [(o.angular_deriv41 hh hf hz s).deriv,sub_add_cancel]

end KAMDrift.MatrixNF
