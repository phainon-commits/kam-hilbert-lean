import Back39

/-! Infinite ordered products as global homeomorphisms. The forward
derivative has a symplectic limit. No assumption of a limiting orbit
or limiting inverse is used. -/
noncomputable section
namespace KAMDrift.MatrixNF.Sequence39
open Filter Topology Metric
open scoped InnerProductSpace ContDiff

variable (T : Sequence39) {x y : Pair25} {R : ℝ}

def inverse (x : Pair25) := limUnder atTop (fun n => T.back n x)

theorem back_tends (x : Pair25) : Tendsto (fun n => T.back n x) atTop (𝓝 (T.inverse x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ (T.back_jump (le_refl (total37 x)))
      (T.summable.mul_left _)))

theorem inverse_mass (x : Pair25) : total37 (T.inverse x) = total37 x := by
  have h := (total37_continuous.tendsto _).comp (T.back_tends x)
  simp only [Function.comp_def,back_mass] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem inverse_error (hx : total37 x ≤ R) (n : ℕ) :
    dist (T.inverse x) (T.back n x) ≤
      Real.exp (60 * R * T.size) * (20 * (Real.sqrt R)^3) * T.tail n := by
  rw [dist_comm,tail,← tsum_mul_left]
  exact dist_le_tsum_of_dist_le_of_tendsto _ (T.back_jump hx) (T.summable.mul_left _)
    (T.back_tends x) n

theorem inverse_bound (hx : total37 x ≤ R) (hy : total37 y ≤ R) :
    dist (T.inverse x) (T.inverse y) ≤ Real.exp (60 * R * T.size) * dist x y :=
  le_of_tendsto ((T.back_tends x).dist (T.back_tends y))
    (Eventually.of_forall (T.back_lip hx hy))

theorem inverse_continuous : Continuous T.inverse := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let R := total37 x + 1
  have hx : total37 x < R := by unfold R; linarith
  have h : Tendsto (fun y => Real.exp (60 * R * T.size) * dist y x) (𝓝 x) (𝓝 0) := by
    simpa only [id_eq,dist_self,mul_zero] using
      ((show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id).dist (tendsto_const_nhds (x:=x))).const_mul (Real.exp (60 * R * T.size))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ h
  filter_upwards [(total37_continuous.tendsto x).eventually (ge_mem_nhds hx)] with y hy
  exact T.inverse_bound hy hx.le

theorem inverse_limit (x : Pair25) : T.inverse (T.limit x) = x := by
  have h := (T.inverse_continuous.tendsto _).comp (T.tends x)
  let R := total37 x
  have he : Tendsto (fun n => Real.exp (60 * R * T.size) * (20 * (Real.sqrt R)^3) * T.tail n)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      T.tail_tends.const_mul (Real.exp (60 * R * T.size) * (20 * (Real.sqrt R)^3))
  apply tendsto_nhds_unique h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) (Eventually.of_forall ?_) he
  intro n
  simpa only [left,Function.comp_apply] using T.inverse_error (T.preserved n x).le n

theorem limit_inverse (x : Pair25) : T.limit (T.inverse x) = x := by
  have h := (T.limit_c1.continuous.tendsto _).comp (T.back_tends x)
  let R := total37 x
  have he : Tendsto (fun n => 20 * (Real.sqrt R)^3 * T.tail n) atTop (𝓝 0) := by
    simpa only [mul_zero] using T.tail_tends.const_mul (20 * (Real.sqrt R)^3)
  apply tendsto_nhds_unique h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) (Eventually.of_forall ?_) he
  intro n
  simpa only [right,Function.comp_apply] using T.state_error (T.back_mass n x).le n

def homeo : Pair25 ≃ₜ Pair25 where
  toFun := T.limit
  invFun := T.inverse
  left_inv := T.inverse_limit
  right_inv := T.limit_inverse
  continuous_toFun := T.limit_c1.continuous
  continuous_invFun := T.inverse_continuous

end KAMDrift.MatrixNF.Sequence39
