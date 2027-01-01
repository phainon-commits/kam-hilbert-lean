import EndpointRows
import EndpointSchur

/-! Uniform truncation estimates for the critical spatial inverse and its
variation along a scalar ray of frequencies. -/

noncomputable section
namespace KAMEndpoint
open scoped BigOperators

def finiteAction (I J : Finset ℕ) (X : ℕ → ℕ → ℂ) (B : ℝ) : Prop :=
  ∀ u : ℕ → ℂ, (∑ i ∈ I, ‖finiteMatVec J X u i‖^2) ≤
    B^2 * ∑ j ∈ J, ‖u j‖^2

theorem schur_envelope {I J : Finset ℕ} {X : ℕ → ℕ → ℂ} {F : ℕ → ℕ → ℝ} {C B : ℝ}
    (hF : ∀ i j, |F i j| ≤ C/(1+indexDistance i j)) (hX : finiteAction I J X B) :
    finiteAction I J (schurProduct F X) (3*C*B) := by
  intro v
  exact schur_finite_bound I J F X v (3*C) B (fun i _ => row_square_bound hF i J) hX

variable {I J : Finset ℕ} {a w : ℕ → ℝ} {c b ω α β B : ℝ}
  {Z : ℕ → ℕ → ℝ} {X : ℕ → ℕ → ℂ}

theorem critical_inverse (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i)
    (hgap : GapCondition a w c) (hb : |ω| ≤ b) (hα : 1 ≤ α)
    (hZ : ∀ i j, |Z i j| ≤ max (w i) (w j) + |ω|) (hX : finiteAction I J X B) :
    finiteAction I J (schurProduct (fun i j => Z i j * lowInverse a w c b ω α i j) X)
      (3*(4/c+2)*B) := by
  apply schur_envelope _ hX
  intro i j
  rw [abs_mul]
  exact lowInverse_weighted hc hw hw₁ hgap hb hα (abs_nonneg _) (hZ i j)

theorem critical_inverse_diff (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i)
    (hgap : GapCondition a w c) (hb : |ω| ≤ b) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (hZ : ∀ i j, |Z i j| ≤ max (w i) (w j) + |ω|) (hX : finiteAction I J X B) :
    finiteAction I J (schurProduct (fun i j => Z i j *
      (lowInverse a w c b ω α i j - lowInverse a w c b ω β i j)) X)
      (3*((8/c+4)*|α-β|)*B) := by
  apply schur_envelope _ hX
  intro i j
  rw [abs_mul, ← div_mul_eq_mul_div]
  exact lowInverse_weighted_sub hc hw hw₁ hgap hb hα hβ (abs_nonneg _) (hZ i j)

end KAMEndpoint

