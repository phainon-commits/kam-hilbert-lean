import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative reciprocal power sums, with mode labels starting at one. -/
noncomputable section
open scoped BigOperators

namespace KAMModeSums

def index (j : ℕ) : ℝ := (j:ℝ)+1

theorem index_one_le (j : ℕ) : 1 ≤ index j := by
  unfold index
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg j
  linarith only [hj]

theorem index_pos (j : ℕ) : 0 < index j := zero_lt_one.trans_le (index_one_le j)

private theorem reciprocal_power_step {x : ℝ} {q : ℕ} (hx : 0 < x) (hq : 0 < q) :
    1/(x+1)^(q+1) ≤ (1/x^q-1/(x+1)^q)/(q:ℝ) := by
  have hx' : 0 < x+1 := by linarith only [hx]
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hbern := one_add_mul_le_pow (a := 1/x)
    (by linarith only [div_nonneg zero_le_one hx.le]) q
  have hrel : 1+(q:ℝ)/(x+1) ≤ ((x+1)/x)^q := by
    calc
      _ ≤ 1+(q:ℝ)/x := add_le_add le_rfl (div_le_div_of_nonneg_left hq'.le hx (by linarith))
      _ = 1+(q:ℝ)*(1/x) := by ring
      _ ≤ (1+1/x)^q := hbern
      _ = _ := by
        have he : (1:ℝ)+1/x = (x+1)/x := by
          field_simp [hx.ne']
          all_goals ring
        rw [he]
  have hs : 1/(x+1)^q + (q:ℝ)/(x+1)^(q+1) ≤ 1/x^q := by
    calc
      _ = (1+(q:ℝ)/(x+1))/(x+1)^q := by
        rw [pow_succ]
        field_simp [hx'.ne']
        all_goals ring
      _ ≤ ((x+1)/x)^q/(x+1)^q := div_le_div_of_nonneg_right hrel (pow_nonneg hx'.le _)
      _ = _ := by
        rw [div_pow]
        field_simp [hx.ne',hx'.ne']
        all_goals ring
  apply (le_div_iff₀ hq').2
  have he : 1/(x+1)^(q+1)*(q:ℝ) = (q:ℝ)/(x+1)^(q+1) := by ring
  rw [he]
  linarith only [hs]

theorem power_prefix (q : ℕ) (hq : 0 < q) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), 1/(index j)^(q+1)) ≤
      1+(1-1/(index n)^q)/(q:ℝ) := by
  induction n with
  | zero => simp [index]
  | succ n ih =>
    have he : index (n+1) = index n+1 := by simp only [index,Nat.cast_add,Nat.cast_one]
    calc
      _ = (∑ j ∈ Finset.range (n+1), 1/(index j)^(q+1)) + 1/(index (n+1))^(q+1) := by
        rw [Finset.sum_range_succ]
      _ ≤ (1+(1-1/(index n)^q)/(q:ℝ)) +
          (1/(index n)^q-1/(index (n+1))^q)/(q:ℝ) := by
        apply add_le_add ih
        simpa only [he] using reciprocal_power_step (index_pos n) hq
      _ = _ := by ring

theorem finite_power_bound (q : ℕ) (hq : 0 < q) (s : Finset ℕ) :
    (∑ j ∈ s, 1/(index j)^(q+1)) ≤ 1+1/(q:ℝ) := by
  obtain ⟨n,hn⟩ := s.exists_nat_subset_range
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), 1/(index j)^(q+1) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (hn.trans (Finset.range_subset_range.mpr (Nat.le_succ n))) (fun j _ _ => by
          exact div_nonneg zero_le_one (pow_nonneg (index_pos j).le _))
    _ ≤ 1+(1-1/(index n)^q)/(q:ℝ) := power_prefix q hq n
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right
      (sub_le_self _ (div_nonneg zero_le_one (pow_nonneg (index_pos n).le _))) hq'.le)

theorem index_power_sum (q : ℕ) (hq : 0 < q) :
    Summable (fun j => 1/(index j)^(q+1)) ∧
      (∑' j, 1/(index j)^(q+1)) ≤ 1+1/(q:ℝ) := by
  have h₀ (j : ℕ) : 0 ≤ 1/(index j)^(q+1) :=
    div_nonneg zero_le_one (pow_nonneg (index_pos j).le _)
  have hb (n : ℕ) := finite_power_bound q hq (Finset.range n)
  exact ⟨summable_of_sum_range_le h₀ hb,Real.tsum_le_of_sum_range_le h₀ hb⟩

theorem index_square_sum_le (s : Finset ℕ) : (∑ j ∈ s, (1/index j)^2) ≤ 2 := by
  calc
    _ = ∑ j ∈ s, 1/(index j)^2 := by simp only [div_pow,one_pow]
    _ ≤ 1+1/(1:ℝ) := finite_power_bound 1 (by decide) s
    _ = 2 := by norm_num

end KAMModeSums
