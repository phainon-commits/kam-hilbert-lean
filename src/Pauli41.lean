import Seed41

/-! Three self-adjoint Pauli directions on the complex Hilbert pair. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ComplexConjugate ContDiff

variable {d : ℕ} {μ δ E p q t : ℝ} {x : Pair25} {b : Frequency d}

def swap41 : Pair25 →L[ℂ] Pair25 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 1,ContinuousLinearMap.proj 0]

def diag41 : Pair25 →L[ℂ] Pair25 :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0,-ContinuousLinearMap.proj 1]

def cross41 : Pair25 →L[ℂ] Pair25 :=
  ContinuousLinearMap.pi ![Complex.I • ContinuousLinearMap.proj 1,
    (-Complex.I) • ContinuousLinearMap.proj 0]

theorem swap41_eval (x : Pair25) : swap41 x = ![x 1,x 0] := by
  funext j
  fin_cases j <;> rfl

theorem diag41_eval (x : Pair25) : diag41 x = ![x 0,-x 1] := by
  funext j
  fin_cases j <;> rfl

theorem cross41_eval (x : Pair25) : cross41 x = ![Complex.I • x 1,(-Complex.I) • x 0] := by
  funext j
  fin_cases j <;> rfl

theorem swap41_bound (x : Pair25) : ‖swap41 x‖ ≤ ‖x‖ := by
  rw [swap41_eval,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  fin_cases j
  · exact norm_le_pi_norm x 1
  · exact norm_le_pi_norm x 0

theorem diag41_bound (x : Pair25) : ‖diag41 x‖ ≤ ‖x‖ := by
  rw [diag41_eval,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  fin_cases j
  · exact norm_le_pi_norm x 0
  · simpa using norm_le_pi_norm x 1

theorem cross41_bound (x : Pair25) : ‖cross41 x‖ ≤ ‖x‖ := by
  rw [cross41_eval,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro j
  fin_cases j
  · simpa [norm_smul] using norm_le_pi_norm x 1
  · simpa [norm_smul] using norm_le_pi_norm x 0

def rowField41 (δ p q t : ℝ) (x : Pair25) : Pair25 :=
  Complex.I • ((1/2:ℝ) • ((p-δ) • swap41 x + q • diag41 x + t • cross41 x))

theorem rowField41_continuous : Continuous (fun z : (ℝ × ℝ × ℝ × ℝ) × Pair25 =>
    rowField41 z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2) := by
  unfold rowField41
  fun_prop

theorem rowField41_sub (δ p q t : ℝ) (x y : Pair25) :
    rowField41 δ p q t x - rowField41 δ p q t y = rowField41 δ p q t (x-y) := by
  simp only [rowField41,map_sub,smul_sub,smul_add]
  abel

theorem rowField41_shift (δ p q t : ℝ) (x : Pair25) :
    rowField41 δ p q t x - rowField41 δ 0 0 0 x = rowField41 0 p q t x := by
  simp only [rowField41,sub_smul,zero_smul,smul_zero,smul_sub,smul_add]
  abel

theorem rowField41_bound (δ p q t : ℝ) (x : Pair25) :
    ‖rowField41 δ p q t x‖ ≤ (1/2:ℝ) * (|p-δ|+|q|+|t|) * ‖x‖ := by
  rw [rowField41,norm_smul,Complex.norm_I,one_mul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_smul,Real.norm_eq_abs,add_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (swap41_bound x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (diag41_bound x) (abs_nonneg _)))
      (mul_le_mul_of_nonneg_left (cross41_bound x) (abs_nonneg _))

theorem rowField41_lip (δ p q t : ℝ) (x y : Pair25) :
    ‖rowField41 δ p q t x - rowField41 δ p q t y‖ ≤ (|δ|+|p|+|q|+|t|)*‖x-y‖ := by
  rw [rowField41_sub]
  refine (rowField41_bound _ _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  linarith [abs_sub p δ,abs_nonneg (p-δ),abs_nonneg q,abs_nonneg t]

theorem rowField41_le (δ : ℝ) (hp : |p| ≤ E) (hq : |q| ≤ E) (ht : |t| ≤ E) (x : Pair25) :
    ‖rowField41 δ p q t x - rowField41 δ 0 0 0 x‖ ≤ 2*E*‖x‖ := by
  rw [rowField41_shift]
  refine (rowField41_bound _ _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [sub_zero]
  linarith [abs_nonneg p]

end KAMDrift.MatrixNF
