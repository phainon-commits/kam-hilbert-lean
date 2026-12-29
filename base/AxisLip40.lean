import AxisAtom40

/-! Lipschitz estimates for the derivative of each entrance map on
bounded sets. No compactness of infinite-dimensional balls is needed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ContDiff

private theorem phase40_lip (a b : ℝ) :
    ‖Complex.exp (symbol a) - Complex.exp (symbol b)‖ ≤ |a-b| := by
  have he : Complex.exp (symbol a) - Complex.exp (symbol b) =
      (Complex.exp (symbol (a-b)) - 1) * Complex.exp (symbol b) := by
    rw [sub_mul,one_mul,← Complex.exp_add]
    simp [symbol,← mul_add]
  rw [he,norm_mul,show ‖Complex.exp (symbol b)‖ = 1 by simp [Complex.norm_exp,symbol],mul_one,
    ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem wave40_lip {x y : V} (v : V) {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (a : ℝ) :
    let z := fun u : V => Complex.exp (symbol (a * ‖u‖^2))
    let c := fun u : V => a * (2 * ⟪u,v⟫_ℝ)
    let w := fun u : V => v + c u • (Complex.I • u)
    ‖z x • w x - z y • w y‖ ≤
      (2*|a| *B*(3 + 2*|a| *B^2)) * ‖x-y‖ * ‖v‖ := by
  intro z c w
  have hb := (norm_nonneg _).trans hx
  have hz : ‖z x - z y‖ ≤ 2*|a| *B*‖x-y‖ := by
    refine (phase40_lip _ _).trans ?_
    rw [← mul_sub,sq_sub_sq,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖)]
    calc
      _ ≤ |a| * ((B+B) * ‖x-y‖) := by gcongr; exact abs_norm_sub_norm_le _ _
      _ = _ := by ring
  have hc (u : V) : |c u| ≤ |a| * (2 * (‖u‖ * ‖v‖)) := by
    rw [show c u = a * (2 * ⟪u,v⟫_ℝ) from rfl,abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    gcongr
    exact abs_real_inner_le_norm _ _
  have hw : ‖w x‖ ≤ (1 + 2*|a| *B^2)*‖v‖ := by
    apply (norm_add_le v (c x • (Complex.I • x))).trans
    rw [norm_smul,norm_smul,Complex.norm_I,one_mul,Real.norm_eq_abs]
    calc
      _ ≤ ‖v‖ + (|a| * (2 * (B * ‖v‖))) * B := by gcongr; exact (hc _).trans (by gcongr)
      _ = _ := by ring
  have hd : ‖w x - w y‖ ≤ 4*|a| *B*‖x-y‖*‖v‖ := by
    have he : w x - w y =
        c (x-y) • (Complex.I • x) + c y • (Complex.I • (x-y)) := by
      have hm : c (x-y) = c x - c y := by simp only [c,inner_sub_left,mul_sub]
      simp only [w,hm,sub_smul,smul_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs,Complex.norm_I,one_mul]
    calc
      _ ≤ (|a| * (2 * (‖x-y‖ * ‖v‖))) * B + (|a| * (2 * (B * ‖v‖))) * ‖x-y‖ := by
        gcongr
        · exact hc _
        · exact (hc _).trans (by gcongr)
      _ = _ := by ring
  rw [show z x • w x - z y • w y =
      (z x-z y) • w x + z y • (w x - w y) by rw [sub_smul,smul_sub]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,show ‖z y‖ = 1 from (show ∀ t : ℝ, ‖Complex.exp (symbol t)‖ = 1 by intro t; simp [Complex.norm_exp,symbol]) _,one_mul]
  exact (add_le_add (mul_le_mul hz hw (norm_nonneg _) (by positivity)) hd).trans_eq (by ring)

theorem twist39_deriv_lip40 (r : ℝ) {x y : Pair25} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖fderiv ℝ (twist39 r) x - fderiv ℝ (twist39 r) y‖ ≤
      (8*|r| *B*(3 + 8*|r| *B^2)) * ‖x-y‖ := by
  have hb := (norm_nonneg _).trans hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [sub_apply,Pi.sub_apply,twist39_fderiv,twist39_fderiv]
  have h := wave40_lip (v j) ((norm_le_pi_norm x j).trans hx) ((norm_le_pi_norm y j).trans hy)
    (r*sign39 j)
  simp only [abs_mul,sign39_abs,mul_assoc] at h
  simp only [mass21,mul_assoc]
  apply h.trans
  rw [show ‖x j - y j‖ = ‖(x-y) j‖ from rfl]
  calc
    _ ≤ 2 * (|r| * (4 * (B * ((3 + 2 * (|r| * (4 * B^2))) * (‖x-y‖ * ‖v‖))))) := by
      gcongr <;> exact norm_le_pi_norm _ _
    _ = _ := by ring

end KAMDrift.MatrixNF
