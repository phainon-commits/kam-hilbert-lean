import ModeAxisBox
import EndpointDivisor

/-! Dimension-free square sums for the low Fourier inverse. -/

noncomputable section
namespace KAMEndpoint
open KAMModeSums
open scoped BigOperators

private def invSq (a : ℤ) : ℝ := 1 / (1 + |(a : ℝ)|)^2

private theorem invSq_bound (A : Finset ℤ) : (∑ a ∈ A, invSq a) ≤ 5 := by
  let K := ∑ a ∈ A, a.natAbs
  have hs : A ⊆ symbolBox K := by
    intro a ha
    apply mem_symbolBox_of_natAbs_le
    exact Finset.single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) ha
  have hsymm (a : ℤ) : invSq (-a) = invSq a := by simp [invSq]
  have hpartial : (∑ n ∈ Finset.range K, 1 / (index n)^2) ≤ (2 : ℝ) :=
    (finite_power_bound 1 (by decide) (Finset.range K)).trans_eq (by norm_num)
  have hp (n : ℕ) : invSq (positiveSymbol n) ≤ 1 / (index n)^2 := by
    have ha : (positiveSymbol n : ℝ) = index n := by
      change (((n+1 : ℕ) : ℤ) : ℝ) = index n
      simp [index]
    rw [invSq, ha, abs_of_pos (index_pos n)]
    apply one_div_le_one_div_of_le (pow_pos (index_pos n) 2)
    exact pow_le_pow_left₀ (index_pos n).le (by linarith) 2
  calc
    _ ≤ ∑ a ∈ symbolBox K, invSq a :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun a _ _ => by unfold invSq; positivity)
    _ = 1 + 2 * ∑ n ∈ Finset.range K, invSq (positiveSymbol n) := by
      rw [sum_symbolBox_symmetric K _ hsymm]
      norm_num [invSq]
    _ ≤ 1 + 2 * 2 := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun n _ => hp n).trans hpartial) (by norm_num))
    _ = 5 := by norm_num

theorem row_envelope (i : ℕ) (J : Finset ℕ) :
    (∑ j ∈ J, 1 / (1 + indexDistance i j)^2) ≤ (5 : ℝ) := by
  let f : ℕ → ℤ := fun j => (i:ℤ) - (j:ℤ)
  have hf : Function.Injective f := by
    intro x y h
    dsimp only [f] at h
    omega
  calc
    _ = ∑ j ∈ J, invSq (f j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [invSq, f, Int.cast_sub, Int.cast_natCast, indexDistance]
    _ = ∑ a ∈ J.image f, invSq a := (Finset.sum_image hf.injOn).symm
    _ ≤ 5 := invSq_bound _

theorem row_square_bound {F : ℕ → ℕ → ℝ} {C : ℝ}
    (h : ∀ i j, |F i j| ≤ C / (1 + indexDistance i j)) (i : ℕ) (J : Finset ℕ) :
    (∑ j ∈ J, |F i j|^2) ≤ (3*C)^2 := by
  calc
    _ ≤ ∑ j ∈ J, (C / (1 + indexDistance i j))^2 :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
    _ = C^2 * ∑ j ∈ J, 1 / (1 + indexDistance i j)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [div_pow, ← mul_div_assoc, mul_one]
    _ ≤ C^2 * 5 := mul_le_mul_of_nonneg_left (row_envelope i J) (sq_nonneg C)
    _ ≤ (3*C)^2 := by nlinarith only [sq_nonneg C]

end KAMEndpoint

