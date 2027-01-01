import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Row formulas and square sum bounds for the tridiagonal chain. -/

noncomputable section

open scoped BigOperators

namespace KAMPure

/-- The physical position of coordinate n when the sequence starts at zero. -/
def chainWeight (n : ℕ) : ℝ := (n : ℝ) + 1

/-- The coefficient of the edge from n to n + 1 in the skew operator. -/
def chainKappa (n : ℕ) : ℝ := chainWeight n / (2 * chainWeight n + 1)

def chainA (u : ℕ → ℝ) (n : ℕ) : ℝ := chainWeight n ^ 2 * u n

def chainK (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => chainKappa 0 * u 1
  | n + 1 => chainKappa (n + 1) * u (n + 2) - chainKappa n * u n

def chainV (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => chainWeight 0 * u 1
  | n + 1 => chainWeight (n + 1) * u (n + 2) + chainWeight n * u n

private theorem chain_weight_succ (n : ℕ) : chainWeight (n + 1) = chainWeight n + 1 := by
  exact congrArg (fun x : ℝ => x + 1) (Nat.cast_succ n)

private theorem chain_weight_nonneg (n : ℕ) : 0 ≤ chainWeight n := by
  unfold chainWeight
  positivity

private theorem chain_kappa_gap (n : ℕ) :
    chainKappa n * (chainWeight (n + 1) ^ 2 - chainWeight n ^ 2) = chainWeight n := by
  rw [chain_weight_succ]
  unfold chainKappa
  have h : 2 * chainWeight n + 1 ≠ 0 := ne_of_gt (by linarith [chain_weight_nonneg n])
  rw [show (chainWeight n + 1)^2 - chainWeight n^2 = 2 * chainWeight n + 1 by ring]
  exact div_mul_cancel₀ _ h

/-- The first commutator, including the first row of the half-infinite chain. -/
theorem chain_first_commutator (u : ℕ → ℝ) (n : ℕ) :
    chainK (chainA u) n - chainA (chainK u) n = chainV u n := by
  cases n with
  | zero =>
    calc
      _ = (chainKappa 0 * (chainWeight 1 ^ 2 - chainWeight 0 ^ 2)) * u 1 := by
        simp only [chainK, chainA]
        ring
      _ = _ := by
        rw [chain_kappa_gap 0]
        rfl
  | succ n =>
    calc
      _ = (chainKappa (n + 1) * (chainWeight (n + 2) ^ 2 - chainWeight (n + 1) ^ 2)) *
            u (n + 2) +
          (chainKappa n * (chainWeight (n + 1) ^ 2 - chainWeight n ^ 2)) * u n := by
        simp only [chainK, chainA]
        ring
      _ = _ := by
        rw [chain_kappa_gap (n + 1), chain_kappa_gap n]
        rfl

def chainDiag : ℕ → ℝ
  | 0 => 2 * (chainWeight 0 * chainKappa 0)
  | n + 1 => 2 * (chainWeight (n + 1) * chainKappa (n + 1) - chainWeight n * chainKappa n)

def chainOff (n : ℕ) : ℝ :=
  chainWeight (n + 1) * chainKappa n - chainWeight n * chainKappa (n + 1)

def chainLower : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => chainOff n

def chainDownTwo (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => u n

def chainSecond (u : ℕ → ℝ) (n : ℕ) : ℝ := chainK (chainV u) n - chainV (chainK u) n

/-- Only the main diagonal and the second upper and lower diagonals remain. -/
theorem chain_second_commutator (u : ℕ → ℝ) (n : ℕ) :
    chainSecond u n =
      chainDiag n * u n + chainOff n * u (n + 2) + chainLower n * chainDownTwo u n := by
  cases n with
  | zero =>
    simp only [chainSecond, chainK, chainV, chainDiag, chainOff, chainLower, chainDownTwo]
    ring
  | succ n =>
    cases n with
    | zero =>
      simp only [chainSecond, chainK, chainV, chainDiag, chainOff, chainLower, chainDownTwo]
      ring
    | succ n =>
      simp only [chainSecond, chainK, chainV, chainDiag, chainOff, chainLower, chainDownTwo]
      ring

theorem chain_diag_succ (n : ℕ) :
    chainDiag (n + 1) =
      1 - 1 / ((2 * chainWeight n + 1) * (2 * (chainWeight n + 1) + 1)) := by
  simp only [chainDiag, chainKappa, chain_weight_succ]
  have h₀ : 2 * chainWeight n + 1 ≠ 0 := ne_of_gt (by linarith [chain_weight_nonneg n])
  have h₁ : 2 * (chainWeight n + 1) + 1 ≠ 0 := ne_of_gt (by linarith [chain_weight_nonneg n])
  field_simp [h₀, h₁]
  ring

theorem chain_off_formula (n : ℕ) :
    chainOff n = (2 * chainWeight n * (chainWeight n + 1)) /
      ((2 * chainWeight n + 1) * (2 * (chainWeight n + 1) + 1)) := by
  simp only [chainOff, chainKappa, chain_weight_succ]
  have h₀ : 2 * chainWeight n + 1 ≠ 0 := ne_of_gt (by linarith [chain_weight_nonneg n])
  have h₁ : 2 * (chainWeight n + 1) + 1 ≠ 0 := ne_of_gt (by linarith [chain_weight_nonneg n])
  rw [← mul_div_assoc, ← mul_div_assoc, div_sub_div _ _ h₀ h₁]
  congr 1
  ring

theorem chain_diag_bounds (n : ℕ) : 0 ≤ chainDiag n ∧ chainDiag n ≤ 1 := by
  cases n with
  | zero => norm_num [chainDiag, chainWeight, chainKappa]
  | succ n =>
    rw [chain_diag_succ]
    have h₀ : 1 ≤ 2 * chainWeight n + 1 := by linarith [chain_weight_nonneg n]
    have h₁ : 1 ≤ 2 * (chainWeight n + 1) + 1 := by linarith [chain_weight_nonneg n]
    have hden := one_le_mul_of_one_le_of_one_le h₀ h₁
    have hpos := lt_of_lt_of_le zero_lt_one hden
    have hnonneg := div_nonneg (zero_le_one : (0 : ℝ) ≤ 1) hpos.le
    have hle : 1 / ((2 * chainWeight n + 1) * (2 * (chainWeight n + 1) + 1)) ≤ 1 :=
      (div_le_iff₀ hpos).2 (by simpa only [one_mul] using hden)
    exact ⟨sub_nonneg.mpr hle, sub_le_self _ hnonneg⟩

theorem chain_off_bounds (n : ℕ) : 0 ≤ chainOff n ∧ chainOff n ≤ 1 / 2 := by
  rw [chain_off_formula]
  have hn := chain_weight_nonneg n
  have h₀ : 0 < 2 * chainWeight n + 1 := by linarith
  have h₁ : 0 < 2 * (chainWeight n + 1) + 1 := by linarith
  have hpos := mul_pos h₀ h₁
  constructor
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn) (by linarith)) hpos.le
  · apply (div_le_iff₀ hpos).2
    nlinarith only [hn]

theorem chain_lower_bounds (n : ℕ) : 0 ≤ chainLower n ∧ chainLower n ≤ 1 / 2 := by
  cases n with
  | zero => norm_num [chainLower]
  | succ n =>
    cases n with
    | zero => norm_num [chainLower]
    | succ n => exact chain_off_bounds n

/-- An absolute row estimate with zero inputs below the first coordinate. -/
theorem chain_second_abs_bound (u : ℕ → ℝ) (n : ℕ) :
    |chainSecond u n| ≤ |u n| + (1 / 2) * |u (n + 2)| + (1 / 2) * |chainDownTwo u n| := by
  rw [chain_second_commutator]
  calc
    _ ≤ |chainDiag n * u n| + |chainOff n * u (n + 2)| +
          |chainLower n * chainDownTwo u n| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (chain_diag_bounds n).1,
        abs_mul, abs_of_nonneg (chain_off_bounds n).1,
        abs_mul, abs_of_nonneg (chain_lower_bounds n).1]
      have hd := mul_le_mul_of_nonneg_right (chain_diag_bounds n).2 (abs_nonneg (u n))
      have ho := mul_le_mul_of_nonneg_right (chain_off_bounds n).2 (abs_nonneg (u (n + 2)))
      have hl := mul_le_mul_of_nonneg_right (chain_lower_bounds n).2
        (abs_nonneg (chainDownTwo u n))
      exact add_le_add (add_le_add (by simpa only [one_mul] using hd) ho) hl

theorem chain_second_row_square_bound (u : ℕ → ℝ) (n : ℕ) :
    chainSecond u n ^ 2 ≤ 2 * u n ^ 2 + u (n + 2) ^ 2 + chainDownTwo u n ^ 2 := by
  calc
    chainSecond u n ^ 2 = |chainSecond u n| ^ 2 := (sq_abs _).symm
    _ ≤ (|u n| + (1 / 2) * |u (n + 2)| + (1 / 2) * |chainDownTwo u n|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (chain_second_abs_bound u n) 2
    _ ≤ 2 * |u n| ^ 2 + |u (n + 2)| ^ 2 + |chainDownTwo u n| ^ 2 := by
      nlinarith only [sq_nonneg (|u n| - (|u (n + 2)| + |chainDownTwo u n|) / 2),
        sq_nonneg (|u (n + 2)| - |chainDownTwo u n|)]
    _ = _ := by simp only [sq_abs]

private theorem chain_down_two_sum (u : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 2), chainDownTwo u n ^ 2) =
      ∑ n ∈ Finset.range N, u n ^ 2 := by
  rw [Nat.add_comm N 2, Finset.sum_range_add (fun n => chainDownTwo u n ^ 2) 2 N]
  have hzero : (∑ n ∈ Finset.range 2, chainDownTwo u n ^ 2) = 0 := by
    norm_num [Finset.sum_range_succ, chainDownTwo]
  rw [hzero, zero_add]
  apply Finset.sum_congr rfl
  intro n _
  rw [Nat.add_comm 2 n]
  rfl

/-- The square sum of the first N output rows costs at most four times the
square sum of the first N + 2 input rows. -/
theorem chain_second_finite_square_bound (u : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range N, chainSecond u n ^ 2) ≤
      4 * ∑ n ∈ Finset.range (N + 2), u n ^ 2 := by
  have hbase : (∑ n ∈ Finset.range N, u n ^ 2) ≤ ∑ n ∈ Finset.range (N + 2), u n ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_add_right N 2)) (fun n _ _ => sq_nonneg (u n))
  have hup : (∑ n ∈ Finset.range N, u (n + 2) ^ 2) ≤ ∑ n ∈ Finset.range (N + 2), u n ^ 2 := by
    rw [Nat.add_comm N 2, Finset.sum_range_add (fun n => u n ^ 2) 2 N]
    have heq : (∑ n ∈ Finset.range N, u (n + 2) ^ 2) = ∑ n ∈ Finset.range N, u (2 + n) ^ 2 := by
      apply Finset.sum_congr rfl
      intro n _
      rw [Nat.add_comm n 2]
    rw [heq]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ => sq_nonneg (u n))
  have hdown : (∑ n ∈ Finset.range N, chainDownTwo u n ^ 2) ≤
      ∑ n ∈ Finset.range (N + 2), u n ^ 2 :=
    calc
      _ ≤ ∑ n ∈ Finset.range (N + 2), chainDownTwo u n ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.le_add_right N 2)) (fun n _ _ => sq_nonneg (chainDownTwo u n))
      _ = ∑ n ∈ Finset.range N, u n ^ 2 := chain_down_two_sum u N
      _ ≤ _ := hbase
  calc
    _ ≤ ∑ n ∈ Finset.range N, (2 * u n ^ 2 + u (n + 2) ^ 2 + chainDownTwo u n ^ 2) :=
      Finset.sum_le_sum fun n _ => chain_second_row_square_bound u n
    _ = 2 * (∑ n ∈ Finset.range N, u n ^ 2) + (∑ n ∈ Finset.range N, u (n + 2) ^ 2) +
        (∑ n ∈ Finset.range N, chainDownTwo u n ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith only [hbase, hup, hdown]

end KAMPure
