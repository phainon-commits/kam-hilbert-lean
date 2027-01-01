import Base41

/-! A finite Schur multiplier estimate using square summability in each row. -/

noncomputable section
namespace KAMEndpoint
open scoped BigOperators

def finiteMatVec (J : Finset ℕ) (X : ℕ → ℕ → ℂ) (v : ℕ → ℂ) (i : ℕ) : ℂ :=
  ∑ j ∈ J, X i j * v j

def schurProduct (F : ℕ → ℕ → ℝ) (X : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ :=
  (F i j : ℂ) * X i j

private theorem schur_row_sq (J : Finset ℕ) (F : ℕ → ℕ → ℝ) (X : ℕ → ℕ → ℂ)
    (v : ℕ → ℂ) (i : ℕ) :
    ‖finiteMatVec J (schurProduct F X) v i‖^2 ≤
      (∑ j ∈ J, |F i j|^2) * (∑ j ∈ J, ‖X i j‖^2 * ‖v j‖^2) := by
  have hnorm : ‖finiteMatVec J (schurProduct F X) v i‖ ≤
      ∑ j ∈ J, |F i j| * ‖X i j * v j‖ := by
    simpa only [finiteMatVec, schurProduct, mul_assoc, norm_mul, Complex.norm_real,
      Real.norm_eq_abs] using
      norm_sum_le J (fun j => (F i j : ℂ) * (X i j * v j))
  calc
    _ ≤ (∑ j ∈ J, |F i j| * ‖X i j * v j‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ j ∈ J, |F i j|^2) * (∑ j ∈ J, ‖X i j * v j‖^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq J (fun j => |F i j|) (fun j => ‖X i j * v j‖)
    _ = _ := by simp only [norm_mul, mul_pow]

/-- A uniform square bound on the rows of the multiplier, together with
column norm bounds for the original matrix, controls every finite compression. -/
theorem schur_finite_bound_of_columns (I J : Finset ℕ) (F : ℕ → ℕ → ℝ)
    (X : ℕ → ℕ → ℂ) (v : ℕ → ℂ) (C B : ℝ)
    (hF : ∀ i ∈ I, (∑ j ∈ J, |F i j|^2) ≤ C^2)
    (hX : ∀ j ∈ J, (∑ i ∈ I, ‖X i j‖^2) ≤ B^2) :
    (∑ i ∈ I, ‖finiteMatVec J (schurProduct F X) v i‖^2) ≤
      (C*B)^2 * ∑ j ∈ J, ‖v j‖^2 := by
  calc
    _ ≤ ∑ i ∈ I, C^2 * (∑ j ∈ J, ‖X i j‖^2 * ‖v j‖^2) := by
      apply Finset.sum_le_sum
      intro i hi
      refine (schur_row_sq J F X v i).trans (mul_le_mul_of_nonneg_right (hF i hi) ?_)
      exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = C^2 * ∑ j ∈ J, (∑ i ∈ I, ‖X i j‖^2) * ‖v j‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply congrArg (fun u : ℝ => C^2 * u)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
    _ ≤ C^2 * ∑ j ∈ J, B^2 * ‖v j‖^2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hX j hj) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_pow]; ring

private def basisVector (a j : ℕ) : ℂ := if j = a then 1 else 0

private theorem finiteMatVec_basis (J : Finset ℕ) (X : ℕ → ℕ → ℂ) {a : ℕ}
    (ha : a ∈ J) (i : ℕ) : finiteMatVec J X (basisVector a) i = X i a := by
  unfold finiteMatVec
  calc
    _ = X i a * basisVector a a :=
      Finset.sum_eq_single_of_mem a ha (fun j _ hja => by simp [basisVector, hja])
    _ = X i a := by simp [basisVector]

private theorem basisVector_sq_sum (J : Finset ℕ) {a : ℕ} (ha : a ∈ J) :
    (∑ j ∈ J, ‖basisVector a j‖^2) = 1 := by
  calc
    _ = ‖basisVector a a‖^2 :=
      Finset.sum_eq_single_of_mem a ha (fun j _ hja => by simp [basisVector, hja])
    _ = 1 := by simp [basisVector]

/-- The Schur multiplier estimate from a bound on the original finite
matrix action. Testing the latter on coordinate vectors bounds its columns. -/
theorem schur_finite_bound (I J : Finset ℕ) (F : ℕ → ℕ → ℝ) (X : ℕ → ℕ → ℂ)
    (v : ℕ → ℂ) (C B : ℝ)
    (hF : ∀ i ∈ I, (∑ j ∈ J, |F i j|^2) ≤ C^2)
    (hX : ∀ u : ℕ → ℂ, (∑ i ∈ I, ‖finiteMatVec J X u i‖^2) ≤
      B^2 * ∑ j ∈ J, ‖u j‖^2) :
    (∑ i ∈ I, ‖finiteMatVec J (schurProduct F X) v i‖^2) ≤
      (C*B)^2 * ∑ j ∈ J, ‖v j‖^2 := by
  apply schur_finite_bound_of_columns I J F X v C B hF
  intro j hj
  simpa only [finiteMatVec_basis J X hj, basisVector_sq_sum J hj, mul_one] using
    hX (basisVector j)

/-- The corresponding norm bound with nonnegative constants. -/
theorem schur_finite_norm_le (I J : Finset ℕ) (F : ℕ → ℕ → ℝ) (X : ℕ → ℕ → ℂ)
    (v : ℕ → ℂ) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hF : ∀ i ∈ I, (∑ j ∈ J, |F i j|^2) ≤ C^2)
    (hX : ∀ u : ℕ → ℂ, (∑ i ∈ I, ‖finiteMatVec J X u i‖^2) ≤
      B^2 * ∑ j ∈ J, ‖u j‖^2) :
    Real.sqrt (∑ i ∈ I, ‖finiteMatVec J (schurProduct F X) v i‖^2) ≤
      (C*B) * Real.sqrt (∑ j ∈ J, ‖v j‖^2) := by
  have h := Real.sqrt_le_sqrt (schur_finite_bound I J F X v C B hF hX)
  rw [Real.sqrt_mul (sq_nonneg (C*B)), Real.sqrt_sq (mul_nonneg hC hB)] at h
  exact h

end KAMEndpoint
