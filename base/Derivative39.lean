import State39
import TwistForm39

/-! Operator-norm estimate on the full Hilbert pair. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ContDiff

theorem twist39_linear_near (r : ℝ) (x v : Pair25) :
    ‖fderiv ℝ (twist39 r) x v - v‖ ≤ 12 * |r| * ‖x‖^2 * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply,twist39_fderiv]
  let z := Complex.exp (symbol (r * (sign39 j * mass21 x j)))
  let c := r * (sign39 j * (2 * ⟪x j,v j⟫_ℝ))
  have hz : ‖z‖ = 1 := by simp [z,Complex.norm_exp,symbol]
  have he : ‖z-1‖ ≤ |r| * (4 * ‖x j‖^2) := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,abs_mul,abs_mul,sign39_abs,mass21,abs_of_nonneg (sq_nonneg ‖x j‖)]
  have hc : ‖c‖ ≤ |r| * (4 * (2 * (‖x j‖ * ‖v j‖))) := by
    unfold c
    rw [Real.norm_eq_abs,abs_mul,abs_mul,sign39_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
    exact abs_real_inner_le_norm (x j) (v j)
  change ‖z • (v j + c • (Complex.I • x j)) - v j‖ ≤ _
  rw [smul_add,add_sub_right_comm]
  rw [show z • v j - v j = (z - 1) • v j by rw [sub_smul,one_smul]]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,hz,one_mul,norm_smul,norm_smul,Complex.norm_I,one_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))).trans ?_
  calc
    _ = 12 * |r| * ‖x j‖^2 * ‖v j‖ := by ring
    _ ≤ _ := by gcongr <;> exact norm_le_pi_norm _ _

private theorem hsTwist39 (r : ℝ) (x : Pair25) : DifferentiableAt ℝ (twist39 r) x := by
  have h : ContDiff ℝ ω (fun y : Pair25 => twist39 r y) :=
    twist39_family (contDiff_const (c:=r)) contDiff_id
  exact h.differentiable (by simp) x

private theorem hsMix39 (s : ℝ) (x : Pair25) : DifferentiableAt ℝ (mix39 s) x := by
  have h : ContDiff ℝ ω (fun y : Pair25 => mix39 s y) :=
    mix39_family (contDiff_const (c:=s)) contDiff_id
  exact h.differentiable (by simp) x

theorem mix39_linear_near (s : ℝ) (x v : Pair25) :
    ‖fderiv ℝ (mix39 s) x v - v‖ ≤ 48 * |s| * ‖x‖^2 * ‖v‖ := by
  let L := basis39L.restrictScalars ℝ
  have hd := L.hasFDerivAt.comp x
    ((hsTwist39 s (basis39 x)).hasFDerivAt.comp x L.hasFDerivAt)
  have he : fderiv ℝ (mix39 s) x v - v = basis39
      (fderiv ℝ (twist39 s) (basis39 x) (basis39 v) - basis39 v) := by
    rw [basis39_sub,basis39_inv]
    exact congrArg (fun D : Pair25 →L[ℝ] Pair25 => D v - v) hd.fderiv
  rw [he]
  calc
    _ ≤ Real.sqrt 2 * (12 * |s| * (Real.sqrt 2 * ‖x‖)^2 * (Real.sqrt 2 * ‖v‖)) := by
      apply (basis39_norm _).trans
      gcongr
      apply (twist39_linear_near _ _ _).trans
      gcongr <;> exact basis39_norm _
    _ = _ := by
      rw [show Real.sqrt 2 * (12 * |s| * (Real.sqrt 2 * ‖x‖)^2 * (Real.sqrt 2 * ‖v‖)) =
        ((Real.sqrt 2)^2)^2 * (12 * |s| * ‖x‖^2 * ‖v‖) by ring,Real.sq_sqrt (by norm_num)]
      ring

theorem step39_derivative_bound (r s : ℝ) (x : Pair25) :
    ‖fderiv ℝ (step39 r s) x - ContinuousLinearMap.id ℝ Pair25‖ ≤
      12 * |r| * ‖x‖^2 + 48 * |s| * ‖x‖^2 * (1 + 12 * |r| * ‖x‖^2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  let w := fderiv ℝ (twist39 r) x v
  have hw : ‖w‖ ≤ (1 + 12 * |r| * ‖x‖^2) * ‖v‖ := by
    rw [add_mul,one_mul,add_comm]
    exact (norm_le_norm_sub_add w v).trans (add_le_add_left (twist39_linear_near r x v) _)
  rw [sub_apply,ContinuousLinearMap.id_apply]
  change ‖fderiv ℝ (mix39 s ∘ twist39 r) x v - v‖ ≤ _
  rw [fderiv_comp _ (hsMix39 _ _) (hsTwist39 _ _),ContinuousLinearMap.comp_apply]
  apply (norm_sub_le_norm_sub_add_norm_sub _ w _).trans
  apply (add_le_add (mix39_linear_near s (twist39 r x) w) (twist39_linear_near r x v)).trans
  rw [twist39_norm,add_mul (12 * |r| * ‖x‖^2),add_comm _ (12 * |r| * ‖x‖^2 * ‖v‖),
    mul_assoc (48 * |s| * ‖x‖^2)]
  gcongr

end KAMDrift.MatrixNF
