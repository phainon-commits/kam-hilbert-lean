import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Derivative bounds from an absolute coefficient budget on a larger disc. -/
noncomputable section
open scoped BigOperators

namespace KAMScalarCertificate

theorem geometric_derivative_factor {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u < 1) (n : ℕ) :
    ((n:ℝ)+1)*u^n ≤ 1/(1-u) := by
  have hg := summable_geometric_of_lt_one hu₀ hu₁
  calc
    _ = ∑ _j ∈ Finset.range (n+1), u^n := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    _ ≤ ∑ j ∈ Finset.range (n+1), u^j := by
      exact Finset.sum_le_sum fun j hj =>
        pow_le_pow_of_le_one hu₀ hu₁.le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ ≤ ∑' j : ℕ, u^j := hg.sum_le_tsum _ (fun j _ => pow_nonneg hu₀ j)
    _ = _ := by rw [tsum_geometric_of_lt_one hu₀ hu₁,one_div]

theorem weighted_derivative_factor {S Z : ℝ} (hS : 0 ≤ S) (hSZ : S < Z) (n : ℕ) :
    ((n:ℝ)+1)*S^n ≤ Z^(n+1)/(Z-S) := by
  have hZ : 0 < Z := hS.trans_lt hSZ
  have hq := geometric_derivative_factor (div_nonneg hS hZ.le) ((div_lt_one hZ).mpr hSZ) n
  calc
    _ = ((n:ℝ)+1)*(S/Z)^n*Z^n := by
      rw [mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hZ.ne')]
    _ ≤ (1/(1-S/Z))*Z^n := mul_le_mul_of_nonneg_right hq (pow_nonneg hZ.le _)
    _ = _ := by
      have he : 1-S/Z = (Z-S)/Z := by rw [sub_div,div_self hZ.ne']
      rw [he,div_div_eq_mul_div,one_mul,pow_succ]
      ring

set_option maxHeartbeats 800000 in
/-- A nonnegative coefficient envelope on radius Z bounds differentiation on the
smaller radius S. The shift m also accounts for dividing the remainder by b^m. -/
theorem shifted_derivative_coefficient_sum {f : ℕ → ℝ} {S Z T : ℝ} (m : ℕ)
    (hS : 0 ≤ S) (hSZ : S < Z) (hf₀ : ∀ n, 0 ≤ f n)
    (hf : Summable (fun n : ℕ => f n*Z^n)) (hT : (∑' n : ℕ, f n*Z^n) ≤ T) :
    Summable (fun n : ℕ => ((n:ℝ)+1)*f (n+(m+1))*S^n) ∧
      (∑' n : ℕ, ((n:ℝ)+1)*f (n+(m+1))*S^n) ≤ T/(Z^m*(Z-S)) := by
  have hZ : 0 < Z := hS.trans_lt hSZ
  have hgap : 0 < Z-S := sub_pos.mpr hSZ
  let D := Z^m*(Z-S)
  have hD : 0 < D := mul_pos (pow_pos hZ m) hgap
  let large (n : ℕ) := f (n+(m+1))*Z^(n+(m+1))
  let small (n : ℕ) := ((n:ℝ)+1)*f (n+(m+1))*S^n
  have hlarge : Summable large := (summable_nat_add_iff (m+1)).2 hf
  have hsum : (∑' n, large n) ≤ T := by
    have hpref : 0 ≤ ∑ n ∈ Finset.range (m+1), f n*Z^n :=
      Finset.sum_nonneg fun n _ => mul_nonneg (hf₀ n) (pow_nonneg hZ.le n)
    have he := hf.sum_add_tsum_nat_add (m+1)
    change (∑ n ∈ Finset.range (m+1), f n*Z^n) + (∑' n, large n) = _ at he
    calc
      _ ≤ (∑ n ∈ Finset.range (m+1), f n*Z^n) + (∑' n, large n) := le_add_of_nonneg_left hpref
      _ ≤ _ := he.trans_le hT
  have hmajor (n : ℕ) : small n ≤ large n/D := by
    have hexp : Z^(n+(m+1)) = Z^(n+1)*Z^m := by
      rw [← pow_add,show n+(m+1) = n+1+m by omega]
    calc
      _ = f (n+(m+1))*(((n:ℝ)+1)*S^n) := by dsimp only [small]; ring
      _ ≤ f (n+(m+1))*(Z^(n+1)/(Z-S)) :=
        mul_le_mul_of_nonneg_left (weighted_derivative_factor hS hSZ n) (hf₀ _)
      _ = _ := by
        apply (eq_div_iff hD.ne').mpr
        dsimp only [D,large]
        calc
          _ = f (n+(m+1))*(Z^(n+1)/(Z-S)*(Z-S))*Z^m := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hgap.ne',hexp,mul_assoc]
  have hlargeD : Summable (fun n => large n/D) := hlarge.div_const D
  have hsmall : Summable small := hlargeD.of_nonneg_of_le
    (fun n => mul_nonneg (mul_nonneg (by positivity) (hf₀ _)) (pow_nonneg hS _)) hmajor
  refine ⟨hsmall,?_⟩
  calc
    _ ≤ ∑' n, large n/D := hsmall.tsum_le_tsum hmajor hlargeD
    _ = (∑' n, large n)/D := tsum_div_const
    _ ≤ _ := div_le_div_of_nonneg_right hsum hD.le

theorem high_order_derivative_budgets {f : ℕ → ℝ} (hf₀ : ∀ n, 0 ≤ f n)
    (hf : Summable (fun n : ℕ => f n*((201/1000:ℝ)^2)^n))
    (hT : (∑' n : ℕ, f n*((201/1000:ℝ)^2)^n) ≤ 1/1000000) :
    (∑' n : ℕ, ((n:ℝ)+1)*f (n+1)*(1/25)^n) ≤ 1/401 ∧
      (∑' n : ℕ, ((n:ℝ)+1)*f (n+2)*(1/25)^n) ≤ 1000000/16200801 := by
  have hS : (0:ℝ) ≤ 1/25 := by norm_num
  have hSZ : (1/25:ℝ) < (201/1000)^2 := by norm_num
  have h₀ := (shifted_derivative_coefficient_sum 0 hS hSZ hf₀ hf hT).2
  have h₁ := (shifted_derivative_coefficient_sum 1 hS hSZ hf₀ hf hT).2
  constructor
  · exact h₀.trans_eq (by norm_num)
  · exact h₁.trans_eq (by norm_num)

theorem high_order_divided_remainder_margin :
    (58:ℝ)/100 < 3537/5488 - 1000000/16200801 := by norm_num

end KAMScalarCertificate
