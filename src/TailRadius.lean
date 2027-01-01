import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Radial differences under increments at two points on the same nonnegative ray. -/

open scoped BigOperators

namespace KAMPure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial difference changes by the difference of the increments and a
term measuring the radial rescaling of the reference increment. -/
theorem tail_radius_same_ray (z Z v V : E) (t : ℝ) (ht : 0 ≤ t)
    (hz : z = t • Z) :
    |(‖z + v‖ - ‖Z + V‖) - (‖z‖ - ‖Z‖)| ≤ ‖v - V‖ + 2 * |t - 1| * ‖V‖ := by
  subst z
  have hscale (x : E) : ‖t • x‖ = t * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  have hsplit : (t • Z + v) - t • (Z + V) = (v - V) + (1 - t) • V := by
    rw [smul_add, sub_smul, one_smul]
    abel
  have hstep : |‖t • Z + v‖ - ‖t • (Z + V)‖| ≤ ‖v - V‖ + |t - 1| * ‖V‖ := by
    calc
      _ ≤ ‖(t • Z + v) - t • (Z + V)‖ := abs_norm_sub_norm_le _ _
      _ = ‖(v - V) + (1 - t) • V‖ := by rw [hsplit]
      _ ≤ _ := by
        simpa only [norm_smul, Real.norm_eq_abs, abs_sub_comm 1 t] using
          norm_add_le (v - V) ((1 - t) • V)
  have href : |‖Z + V‖ - ‖Z‖| ≤ ‖V‖ := by
    simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (Z + V) Z
  have hdecomp : (‖t • Z + v‖ - ‖Z + V‖) - (‖t • Z‖ - ‖Z‖) =
      (‖t • Z + v‖ - ‖t • (Z + V)‖) + (t - 1) * (‖Z + V‖ - ‖Z‖) := by
    rw [hscale Z, hscale (Z + V)]
    ring
  rw [hdecomp]
  calc
    _ ≤ |‖t • Z + v‖ - ‖t • (Z + V)‖| + |(t - 1) * (‖Z + V‖ - ‖Z‖)| :=
      abs_add_le _ _
    _ ≤ (‖v - V‖ + |t - 1| * ‖V‖) + |t - 1| * ‖V‖ := by
      rw [abs_mul]
      exact add_le_add hstep (mul_le_mul_of_nonneg_left href (abs_nonneg _))
    _ = _ := by ring

/-- A relative reference increment gives a bound in terms of the state
difference. The estimate includes zero states and uses no division. -/
theorem tail_radius_same_ray_of_relative (z Z v V : E) (t c : ℝ) (ht : 0 ≤ t)
    (hz : z = t • Z) (hV : ‖V‖ ≤ c * ‖Z‖) :
    |(‖z + v‖ - ‖Z + V‖) - (‖z‖ - ‖Z‖)| ≤ ‖v - V‖ + 2 * c * ‖z - Z‖ := by
  have hvec : z - Z = (t - 1) • Z := by
    rw [hz, sub_smul, one_smul]
  have hdist : ‖z - Z‖ = |t - 1| * ‖Z‖ := by
    rw [hvec, norm_smul, Real.norm_eq_abs]
  have hfactor : 0 ≤ 2 * |t - 1| := mul_nonneg (by norm_num) (abs_nonneg _)
  refine (tail_radius_same_ray z Z v V t ht hz).trans (add_le_add_left ?_ _)
  calc
    2 * |t - 1| * ‖V‖ ≤ (2 * |t - 1|) * (c * ‖Z‖) :=
      mul_le_mul_of_nonneg_left hV hfactor
    _ = 2 * c * ‖z - Z‖ := by rw [hdist]; ring

omit [NormedSpace ℝ E] in
/-- A squared radial difference is bounded by the absolute difference of the
squared radii. -/
theorem tail_radius_sq_le (z Z : E) :
    |‖z‖ - ‖Z‖| ^ 2 ≤ |‖z‖ ^ 2 - ‖Z‖ ^ 2| := by
  have hsum : |‖z‖ - ‖Z‖| ≤ ‖z‖ + ‖Z‖ := by
    rw [sub_eq_add_neg]
    simpa only [abs_neg, abs_of_nonneg (norm_nonneg z), abs_of_nonneg (norm_nonneg Z)]
      using abs_add_le ‖z‖ (-‖Z‖)
  calc
    |‖z‖ - ‖Z‖| ^ 2 = |‖z‖ - ‖Z‖| * |‖z‖ - ‖Z‖| := pow_two _
    _ ≤ |‖z‖ - ‖Z‖| * (‖z‖ + ‖Z‖) := mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = |‖z‖ ^ 2 - ‖Z‖ ^ 2| := by
      rw [show ‖z‖ ^ 2 - ‖Z‖ ^ 2 = (‖z‖ - ‖Z‖) * (‖z‖ + ‖Z‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg Z))]

omit [NormedSpace ℝ E] in
/-- The comparison of squared radii can be summed with arbitrary nonnegative
finite weights. -/
theorem sum_weighted_tail_radius_sq_le {ι : Type*} (s : Finset ι) (weight : ι → ℝ)
    (z Z : ι → E) (hw : ∀ i ∈ s, 0 ≤ weight i) :
    (∑ i ∈ s, weight i * |‖z i‖ - ‖Z i‖| ^ 2) ≤
      ∑ i ∈ s, weight i * |‖z i‖ ^ 2 - ‖Z i‖ ^ 2| := by
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (tail_radius_sq_le (z i) (Z i)) (hw i hi)

/-- The relative increment estimate also gives a squared radial error bound. -/
theorem tail_radius_same_ray_sq_le (z Z v V : E) (t c : ℝ) (ht : 0 ≤ t)
    (hz : z = t • Z) (hV : ‖V‖ ≤ c * ‖Z‖) :
    |(‖z + v‖ - ‖Z + V‖) - (‖z‖ - ‖Z‖)| ^ 2 ≤
      2 * ‖v - V‖ ^ 2 + 8 * c ^ 2 * ‖z - Z‖ ^ 2 := by
  calc
    _ ≤ (‖v - V‖ + 2 * c * ‖z - Z‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (tail_radius_same_ray_of_relative z Z v V t c ht hz hV) 2
    _ ≤ _ := by
      nlinarith only [sq_nonneg (‖v - V‖ - 2 * c * ‖z - Z‖)]

/-- The same squared transfer holds on every finite weighted coordinate set. -/
theorem sum_weighted_tail_radius_same_ray_sq_le {ι : Type*}
    (s : Finset ι) (weight t : ι → ℝ) (z Z v V : ι → E) (c : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ weight i) (ht : ∀ i ∈ s, 0 ≤ t i)
    (hz : ∀ i ∈ s, z i = t i • Z i) (hV : ∀ i ∈ s, ‖V i‖ ≤ c * ‖Z i‖) :
    (∑ i ∈ s, weight i * |(‖z i + v i‖ - ‖Z i + V i‖) - (‖z i‖ - ‖Z i‖)| ^ 2) ≤
      ∑ i ∈ s, weight i * (2 * ‖v i - V i‖ ^ 2 + 8 * c ^ 2 * ‖z i - Z i‖ ^ 2) := by
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (tail_radius_same_ray_sq_le (z i) (Z i) (v i) (V i) (t i) c (ht i hi) (hz i hi) (hV i hi))
    (hw i hi)

end KAMPure
