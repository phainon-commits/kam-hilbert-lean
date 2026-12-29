import Axis40

/-! Uniform displacement and Fréchet derivative bounds in the pair sup norm. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ContDiff

theorem had40_norm (x : Pair25) : ‖had40 x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  exact (norm37_sq _).trans ((had40_total x).trans_le (total37_le x))

theorem had40_sub (x y : Pair25) : had40 (x-y) = had40 x - had40 y := had40L.map_sub x y

theorem axisFlow40_near (s : ℝ) (x : Pair25) :
    ‖axisFlow40 s x - x‖ ≤ 16 * |s| * ‖x‖ ^ 3 := by
  have h : axisFlow40 s x - x = had40 (twist39 s (had40 x) - had40 x) := by
    rw [had40_sub,had40_inv,axisFlow40]
  rw [h]
  calc
    _ ≤ Real.sqrt 2 * (4 * |s| * (Real.sqrt 2 * ‖x‖) ^ 3) := by
      apply (had40_norm _).trans
      gcongr
      apply (twist39_near s _).trans
      gcongr
      exact had40_norm x
    _ = _ := by
      rw [show Real.sqrt 2 * (4 * |s| * (Real.sqrt 2 * ‖x‖) ^ 3) =
        ((Real.sqrt 2)^2)^2 * (4 * |s| * ‖x‖^3) by ring,Real.sq_sqrt (by norm_num)]
      ring

private theorem hsTwistAxis40 (r : ℝ) (x : Pair25) : DifferentiableAt ℝ (twist39 r) x := by
  have h : ContDiff ℝ ω (fun y : Pair25 => twist39 r y) :=
    twist39_family (contDiff_const (c:=r)) contDiff_id
  exact h.differentiable (by simp) x

theorem axisFlow40_linear_near (s : ℝ) (x v : Pair25) :
    ‖fderiv ℝ (axisFlow40 s) x v - v‖ ≤ 48 * |s| * ‖x‖^2 * ‖v‖ := by
  let L := had40L.restrictScalars ℝ
  have hd := L.hasFDerivAt.comp x
    ((hsTwistAxis40 s (had40 x)).hasFDerivAt.comp x L.hasFDerivAt)
  have he : fderiv ℝ (axisFlow40 s) x v - v = had40
      (fderiv ℝ (twist39 s) (had40 x) (had40 v) - had40 v) := by
    rw [had40_sub,had40_inv]
    exact congrArg (fun D : Pair25 →L[ℝ] Pair25 => D v - v) hd.fderiv
  rw [he]
  calc
    _ ≤ Real.sqrt 2 * (12 * |s| * (Real.sqrt 2 * ‖x‖)^2 * (Real.sqrt 2 * ‖v‖)) := by
      apply (had40_norm _).trans
      gcongr
      apply (twist39_linear_near _ _ _).trans
      gcongr <;> exact had40_norm _
    _ = _ := by
      rw [show Real.sqrt 2 * (12 * |s| * (Real.sqrt 2 * ‖x‖)^2 * (Real.sqrt 2 * ‖v‖)) =
        ((Real.sqrt 2)^2)^2 * (12 * |s| * ‖x‖^2 * ‖v‖) by ring,Real.sq_sqrt (by norm_num)]
      ring

theorem axisFlow40_derivative_bound (s : ℝ) (x : Pair25) :
    ‖fderiv ℝ (axisFlow40 s) x - ContinuousLinearMap.id ℝ Pair25‖ ≤
      48 * |s| * ‖x‖^2 := by
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (axisFlow40_linear_near s x)

theorem abs_axis40 (x : Pair25) : |axis39 x| ≤ total37 x := by
  rw [axis39_eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),total37,Fin.sum_univ_two,mass21,mass21]
  nlinarith [abs_real_inner_le_norm (x 0) (x 1),sq_nonneg (‖x 0‖ - ‖x 1‖)]

end KAMDrift.MatrixNF
