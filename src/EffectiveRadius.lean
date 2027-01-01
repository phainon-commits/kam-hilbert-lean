import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A radius estimate from a weighted action correction and an unweighted drift. -/
noncomputable section
open scoped BigOperators

namespace KAMEffective

private theorem abs_sub_max_zero_le {x y : ℝ} (hx : 0 ≤ x) :
    |x - max 0 y| ≤ |x - y| := by
  by_cases hy : 0 ≤ y
  · rw [max_eq_right hy]
  · have hy' : y ≤ 0 := le_of_lt (lt_of_not_ge hy)
    rw [max_eq_left hy', sub_zero, abs_of_nonneg hx,
      abs_of_nonneg (sub_nonneg.mpr (hy'.trans hx))]
    linarith only [hy']

private theorem square_sub_le_abs_square_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x - y)^2 ≤ |x^2 - y^2| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hy h 2))]
    nlinarith only [mul_nonneg hy (sub_nonneg.mpr h)]
  · rw [abs_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx h 2))]
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr h)]

private theorem radius_triangle (x y z : ℝ) : |x - z| ≤ |x - y| + |y - z| := by
  rw [show x - z = (x - y) + (y - z) by ring]
  exact abs_add_le _ _

/-- A pointwise radius bound that charges the drift linearly and the weighted
correction quadratically. -/
theorem radius_sq_le {a b r v e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) (hbal : a^2 - b^2 = 2 * (v + e)) :
    (a - r)^2 ≤ 12 * (b - r)^2 + 48 * (|v| / r)^2 + 6 * |e| := by
  let c := Real.sqrt (max 0 (b^2 + 2 * v))
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : c^2 = max 0 (b^2 + 2 * v) := Real.sq_sqrt (le_max_left _ _)
  have he : |a^2 - c^2| ≤ 2 * |e| := by
    rw [hc_sq]
    calc
      _ ≤ |a^2 - (b^2 + 2 * v)| := abs_sub_max_zero_le (sq_nonneg _)
      _ = _ := by
        rw [show a^2 - (b^2 + 2 * v) = 2 * e by linarith only [hbal],
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hv : |c^2 - b^2| ≤ 2 * |v| := by
    rw [abs_sub_comm, hc_sq]
    calc
      _ ≤ |b^2 - (b^2 + 2 * v)| := abs_sub_max_zero_le (sq_nonneg _)
      _ = _ := by
        rw [show b^2 - (b^2 + 2 * v) = -(2 * v) by ring,
          abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have he_sq : (a - c)^2 ≤ 2 * |e| := (square_sub_le_abs_square_sub ha hc).trans he
  have hcr : |c - r| ≤ 2 * |b - r| + 4 * (|v| / r) := by
    by_cases h : r / 2 ≤ b + c
    · have hprod : |c - b| * (b + c) = |c^2 - b^2| := by
        rw [show c^2 - b^2 = (c - b) * (b + c) by ring,
          abs_mul, abs_of_nonneg (add_nonneg hb hc)]
      have hm := mul_le_mul_of_nonneg_left h (abs_nonneg (c - b))
      rw [hprod] at hm
      have hcb : |c - b| ≤ 4 * |v| / r := by
        apply (le_div_iff₀ hr).2
        linarith only [hm, hv]
      have ht := radius_triangle c b r
      rw [mul_div_assoc] at hcb
      linarith only [ht, hcb, abs_nonneg (b - r)]
    · have hsum : b + c < r / 2 := lt_of_not_ge h
      have hb' : b - r ≤ 0 := by linarith only [hsum, hc, hr]
      have hc' : c - r ≤ 0 := by linarith only [hsum, hb, hr]
      have hv' : 0 ≤ 4 * (|v| / r) := by positivity
      rw [abs_of_nonpos hc', abs_of_nonpos hb']
      linarith only [hsum, hc, hv']
  let x := |a - c|
  let y := 2 * |b - r|
  let z := 4 * (|v| / r)
  have har : |a - r| ≤ x + y + z := by
    dsimp [x, y, z]
    linarith only [radius_triangle a c r, hcr]
  calc
    (a - r)^2 ≤ (x + y + z)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (a - r)) har 2
    _ ≤ 3 * (x^2 + y^2 + z^2) := by
      nlinarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
    _ ≤ _ := by
      dsimp [x, y, z]
      simp only [mul_pow, sq_abs]
      linarith only [he_sq]

/-- Sum the pointwise bound using the total weighted correction and total
unweighted drift. -/
theorem radius_tsum_le {ι : Type*} {a b r v e : ι → ℝ} {A V E : ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hr : ∀ j, 0 < r j)
    (hbal : ∀ j, (a j)^2 - (b j)^2 = 2 * (v j + e j))
    (hsA : Summable (fun j => (b j - r j)^2))
    (hsV : Summable (fun j => |v j| / r j)) (hsE : Summable (fun j => |e j|))
    (hA : (∑' j, (b j - r j)^2) ≤ A^2) (hV : (∑' j, |v j| / r j) ≤ V)
    (hE : (∑' j, |e j|) ≤ E) :
    Summable (fun j => (a j - r j)^2) ∧
      (∑' j, (a j - r j)^2) ≤ 12 * A^2 + 48 * V^2 + 6 * E := by
  classical
  let p (j : ι) := |v j| / r j
  have hp (j : ι) : 0 ≤ p j := div_nonneg (abs_nonneg _) (hr j).le
  have hVp : (∑' j, p j) ≤ V := hV
  have hV₀ : 0 ≤ V := (tsum_nonneg hp).trans hVp
  have hsingle (j : ι) : p j ≤ V := by
    have hs : Summable p := hsV
    have hle : p j ≤ ∑' i, p i := by
      simpa only [Finset.sum_singleton] using
        hs.sum_le_tsum ({j} : Finset ι) (fun i _ => hp i)
    exact hle.trans hVp
  have hpoint (j : ι) : (a j - r j)^2 ≤
      12 * (b j - r j)^2 + (48 * V) * p j + 6 * |e j| := by
    have hsq : (p j)^2 ≤ V * p j := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (hsingle j) (hp j)
    have hrad : (a j - r j)^2 ≤ 12 * (b j - r j)^2 + 48 * (p j)^2 + 6 * |e j| :=
      radius_sq_le (ha j) (hb j) (hr j) (hbal j)
    linarith only [hrad, mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 48)]
  have hmajor : HasSum (fun j => 12 * (b j - r j)^2 + (48 * V) * p j + 6 * |e j|)
      (12 * (∑' j, (b j - r j)^2) + (48 * V) * (∑' j, p j) + 6 * (∑' j, |e j|)) :=
    ((hsA.hasSum.mul_left 12).add (hsV.hasSum.mul_left (48 * V))).add (hsE.hasSum.mul_left 6)
  have hout := Summable.of_nonneg_of_le (fun j => sq_nonneg (a j - r j)) hpoint hmajor.summable
  refine ⟨hout, (hout.tsum_le_tsum hpoint hmajor.summable).trans ?_⟩
  rw [hmajor.tsum_eq]
  have hVterm : (48 * V) * (∑' j, p j) ≤ 48 * V^2 :=
    (mul_le_mul_of_nonneg_left hVp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 48) hV₀)).trans_eq
      (by ring)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num)) hVterm)
    (mul_le_mul_of_nonneg_left hE (by norm_num))

end KAMEffective
