import PosteriorDivisors
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-! Exact Pell frequency gaps for the two-frequency spectrum. -/
noncomputable section
open Filter KAMGeneral.Band KAMGeneral.Divisor KAMInfinite KAMDrift.MatrixNF
open scoped Topology

namespace KAMWinding

def pellUnit : ℝ := 17 - 12 * Real.sqrt 2

def pellPower (n : ℕ) : ℝ := pellUnit^n

def pellConjugate (n : ℕ) : ℝ := (17 + 12 * Real.sqrt 2)^n

def pellGap (n : ℕ) : ℝ := pellPower n / 2

private theorem sqrt_two_sq : (Real.sqrt 2)^2 = 2 :=
  Real.sq_sqrt (by norm_num)

private theorem pellUnit_mul : pellUnit * (17 + 12 * Real.sqrt 2) = 1 := by
  unfold pellUnit
  linear_combination (-144 : ℝ) * sqrt_two_sq

theorem pellUnit_pos : 0 < pellUnit := by
  have hc : (0 : ℝ) ≤ 17 + 12 * Real.sqrt 2 := by positivity
  by_contra! h
  have hm := mul_nonpos_of_nonpos_of_nonneg h hc
  rw [pellUnit_mul] at hm
  norm_num at hm

theorem pellUnit_lt_quarter : pellUnit < 1/4 := by
  have hc : (4 : ℝ) < 17 + 12 * Real.sqrt 2 := by
    linarith only [Real.sqrt_nonneg 2]
  by_contra! h
  have hm := mul_le_mul_of_nonneg_right h (le_trans (by norm_num : (0 : ℝ) ≤ 4) hc.le)
  rw [pellUnit_mul] at hm
  linarith only [hm, hc]

theorem pellPower_pos (n : ℕ) : 0 < pellPower n := pow_pos pellUnit_pos n

theorem pellConjugate_pos (n : ℕ) : 0 < pellConjugate n := by
  unfold pellConjugate
  positivity

theorem pellPower_mul_conjugate (n : ℕ) : pellPower n * pellConjugate n = 1 := by
  simpa only [pellPower, pellConjugate, mul_pow, one_pow] using
    congrArg (fun x : ℝ => x^n) pellUnit_mul

theorem pellPower_lattice (n : ℕ) :
    ∃ a b : ℤ, pellPower n = 1 + 4 * ((a : ℝ) + (b : ℝ) * Real.sqrt 2) ∧
      pellConjugate n = 1 + 4 * ((a : ℝ) - (b : ℝ) * Real.sqrt 2) := by
  induction n with
  | zero => exact ⟨0, 0, by norm_num [pellPower], by norm_num [pellConjugate]⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb⟩ := ih
    have hA : pellPower (n+1) = pellPower n * pellUnit := by
      rw [pellPower, pow_succ, pellPower]
    have hB : pellConjugate (n+1) = pellConjugate n * (17 + 12 * Real.sqrt 2) := by
      rw [pellConjugate, pow_succ, pellConjugate]
    refine ⟨4 + 17*a - 24*b, -3 - 12*a + 17*b, ?_, ?_⟩
    · rw [hA, ha, pellUnit]
      push_cast
      linear_combination (-48 * (b : ℝ)) * sqrt_two_sq
    · rw [hB, hb]
      push_cast
      linear_combination (-48 * (b : ℝ)) * sqrt_two_sq

theorem pellGap_pos (n : ℕ) : 0 < pellGap n := div_pos (pellPower_pos n) (by norm_num)

theorem pellGap_tendsto_zero : Tendsto pellGap atTop (𝓝 (0 : ℝ)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one pellUnit_pos.le
    (pellUnit_lt_quarter.trans (by norm_num : (1 : ℝ)/4 < 1))
  change Tendsto (fun n : ℕ => pellUnit^n / 2) atTop (𝓝 (0 : ℝ))
  simpa only [zero_div] using h.div_const (2 : ℝ)

theorem pellGap_mem_lattice (n : ℕ) :
    ∃ a b : ℤ, pellGap n = 1/2 + 2 * ((a : ℝ) + (b : ℝ) * Real.sqrt 2) := by
  obtain ⟨a, b, h, _⟩ := pellPower_lattice n
  refine ⟨a, b, ?_⟩
  unfold pellGap
  rw [h]
  ring

/-- The shifted quadratic norm is a nonzero odd integer after scaling by four. -/
theorem half_integer_norm_lower (k l a b : ℤ) :
    (1 : ℝ)/4 ≤
      |(k : ℝ) + (l : ℝ) * Real.sqrt 2 - (1/2 + (a : ℝ) + (b : ℝ) * Real.sqrt 2)| *
      |(k : ℝ) - (l : ℝ) * Real.sqrt 2 - (1/2 + (a : ℝ) - (b : ℝ) * Real.sqrt 2)| := by
  let A : ℤ := 2*(k-a)-1
  let B : ℤ := 2*(l-b)
  have hodd : A^2 - 2*B^2 = 2*(2*(k-a)^2 - 2*(k-a) - B^2) + 1 := by
    dsimp [A]
    ring
  have hn : A^2 - 2*B^2 ≠ 0 := by
    rw [hodd]
    omega
  have hi : (1 : ℤ) ≤ |A^2-2*B^2| := by
    have hp := abs_pos.mpr hn
    omega
  have hr : (1 : ℝ) ≤ |(A : ℝ)^2 - 2*(B : ℝ)^2| := by exact_mod_cast hi
  let x := (k : ℝ) + (l : ℝ) * Real.sqrt 2 - (1/2 + (a : ℝ) + (b : ℝ) * Real.sqrt 2)
  let y := (k : ℝ) - (l : ℝ) * Real.sqrt 2 - (1/2 + (a : ℝ) - (b : ℝ) * Real.sqrt 2)
  have hx : x = ((A : ℝ) + (B : ℝ) * Real.sqrt 2)/2 := by
    dsimp [x, A, B]
    push_cast
    ring
  have hy : y = ((A : ℝ) - (B : ℝ) * Real.sqrt 2)/2 := by
    dsimp [y, A, B]
    push_cast
    ring
  have hprod : x*y = ((A : ℝ)^2 - 2*(B : ℝ)^2)/4 := by
    rw [hx, hy]
    linear_combination (-(B : ℝ)^2/4) * sqrt_two_sq
  change (1 : ℝ)/4 ≤ |x| * |y|
  rw [← abs_mul, hprod, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  exact div_le_div_of_nonneg_right hr (by norm_num)

private theorem sqrt_two_le_two : Real.sqrt 2 ≤ 2 := by
  nlinarith only [sqrt_two_sq, sq_nonneg (Real.sqrt 2 - 2)]

theorem abs_shifted_conjugate_le (k l : ℤ) {η : ℝ} (hη : 0 ≤ η) :
    |(k : ℝ) - (l : ℝ) * Real.sqrt 2 - η| ≤ 2 * (|(k : ℝ)| + |(l : ℝ)|) + η := by
  calc
    _ ≤ |(k : ℝ) - (l : ℝ) * Real.sqrt 2| + |η| := abs_sub _ _
    _ ≤ (|(k : ℝ)| + |(l : ℝ) * Real.sqrt 2|) + |η| :=
      add_le_add (abs_sub _ _) le_rfl
    _ = |(k : ℝ)| + |(l : ℝ)| * Real.sqrt 2 + η := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hη]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left sqrt_two_le_two (abs_nonneg (l : ℝ))
      linarith only [h, abs_nonneg (k : ℝ)]

private theorem silver_pair_ne {k l : ℤ} (h : k ≠ 0 ∨ l ≠ 0) :
    (k : ℝ) + (l : ℝ) * Real.sqrt 2 ≠ 0 := by
  let m : Mode 2 := ![k, l]
  have hm : m ≠ 0 := by
    intro he
    rcases h with hk | hl
    · exact hk (by simpa [m] using congrFun he (0 : Fin 2))
    · exact hl (by simpa [m] using congrFun he (1 : Fin 2))
  simpa [silver40_mode, m] using silver40_free.mode_ne37 (by norm_num) hm

private theorem length_pos {k l : ℤ} (h : k ≠ 0 ∨ l ≠ 0) :
    0 < |(k : ℝ)| + |(l : ℝ)| := by
  rcases h with hk | hl
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr hk') (abs_nonneg _)
  · have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr hl')

private theorem silver_linear_lower {k l : ℤ} (h : k ≠ 0 ∨ l ≠ 0) :
    (1 : ℝ)/(2 * (|(k : ℝ)| + |(l : ℝ)|)) ≤ |(k : ℝ) + (l : ℝ) * Real.sqrt 2| := by
  have hL := length_pos h
  have hs := (div_le_iff₀ (abs_pos.mpr (silver_pair_ne h))).1 (KAMPosterior.silver_inverse_bound h)
  apply (div_le_iff₀ (mul_pos (by norm_num) hL)).2
  calc
    _ ≤ _ := hs
    _ ≤ (2 * (|(k : ℝ)| + |(l : ℝ)|)) * |(k : ℝ) + (l : ℝ) * Real.sqrt 2| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sqrt_two_le_two hL.le) (abs_nonneg _)
    _ = _ := mul_comm _ _

theorem pellGap_sub_divisor (n : ℕ) {k l : ℤ} (h : k ≠ 0 ∨ l ≠ 0) :
    (1 : ℝ)/(12 * (|(k : ℝ)| + |(l : ℝ)|)) ≤
      |(k : ℝ) + (l : ℝ) * Real.sqrt 2 - pellGap n| := by
  let L := |(k : ℝ)| + |(l : ℝ)|
  let x := (k : ℝ) + (l : ℝ) * Real.sqrt 2
  have hL : 0 < L := length_pos h
  change (1 : ℝ)/(12*L) ≤ |x - pellGap n|
  apply (div_le_iff₀ (mul_pos (by norm_num) hL)).2
  by_cases hsmall : pellGap n ≤ 1/(4*L)
  · have hbase : 1/(2*L) ≤ |x| := silver_linear_lower h
    have htri : |x| ≤ |x - pellGap n| + pellGap n := by
      simpa only [sub_add_cancel, abs_of_pos (pellGap_pos n)] using
        abs_add_le (x - pellGap n) (pellGap n)
    have h₁ := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hL)).1 hbase
    have h₂ := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hL)).1 hsmall
    have h₃ := mul_le_mul_of_nonneg_right htri hL.le
    nlinarith only [h₁, h₂, h₃]
  · let η := pellConjugate n / 2
    have hη : 0 ≤ η := (div_pos (pellConjugate_pos n) (by norm_num)).le
    have hηprod : pellGap n * η = 1/4 := by
      unfold pellGap η
      linear_combination pellPower_mul_conjugate n / 4
    have hlarge := (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hL)).1
      (lt_of_not_ge hsmall)
    have hηL : η ≤ L := by
      apply le_of_mul_le_mul_left _ (pellGap_pos n)
      nlinarith only [hlarge, hηprod]
    obtain ⟨a, b, ha, hb⟩ := pellPower_lattice n
    have hx' : pellGap n = 1/2 + ((2*a : ℤ) : ℝ) + ((2*b : ℤ) : ℝ)*Real.sqrt 2 := by
      rw [pellGap, ha]
      push_cast
      ring
    have hy' : η = 1/2 + ((2*a : ℤ) : ℝ) - ((2*b : ℤ) : ℝ)*Real.sqrt 2 := by
      dsimp [η]
      rw [hb]
      push_cast
      ring
    have hn := half_integer_norm_lower k l (2*a) (2*b)
    rw [← hx', ← hy'] at hn
    have hconj : |(k : ℝ) - (l : ℝ)*Real.sqrt 2 - η| ≤ 3*L := by
      have hc : |(k : ℝ) - (l : ℝ)*Real.sqrt 2 - η| ≤ 2*L + η :=
        abs_shifted_conjugate_le k l hη
      linarith only [hc, hηL]
    have hm : (1 : ℝ)/4 ≤ |x - pellGap n| * (3*L) :=
      hn.trans (mul_le_mul_of_nonneg_left hconj (abs_nonneg _))
    nlinarith only [hm]

/-- Both signed Pell gaps obey the same estimate at every nonzero mode. -/
theorem pellGap_uniform_divisors (n : ℕ) {k l : ℤ} (h : k ≠ 0 ∨ l ≠ 0) :
    (1 : ℝ)/(12 * (|(k : ℝ)| + |(l : ℝ)|)) ≤ |(k : ℝ) + (l : ℝ)*Real.sqrt 2 - pellGap n| ∧
    (1 : ℝ)/(12 * (|(k : ℝ)| + |(l : ℝ)|)) ≤ |(k : ℝ) + (l : ℝ)*Real.sqrt 2 + pellGap n| := by
  refine ⟨pellGap_sub_divisor n h, ?_⟩
  have hn := pellGap_sub_divisor n (h.imp neg_ne_zero.mpr neg_ne_zero.mpr)
  have he : -(k : ℝ) + -(l : ℝ)*Real.sqrt 2 - pellGap n =
      -((k : ℝ) + (l : ℝ)*Real.sqrt 2 + pellGap n) := by ring
  simpa only [Int.cast_neg, he, abs_neg] using hn

end KAMWinding
