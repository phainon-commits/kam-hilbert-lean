import WindingPell
import Seed41

/-! Distinct Pell winding labels with a uniform frozen-divisor certificate. -/
noncomputable section
open Set KAMGeneral.Band KAMGeneral.Divisor KAMInfinite KAMDrift.MatrixNF

namespace KAMWinding

def pellLabel (n : ℕ) : ℝ := 1/2 + 2 * pellPower (n+1)

private theorem pellUnit_lt_one : pellUnit < 1 :=
  pellUnit_lt_quarter.trans (by norm_num)

theorem pellLabel_mem_Icc (n : ℕ) : pellLabel n ∈ Icc (1/2) 1 := by
  have hpow : pellUnit^n ≤ 1 := pow_le_one₀ pellUnit_pos.le pellUnit_lt_one.le
  have hsucc : pellPower (n+1) ≤ pellUnit := by
    rw [pellPower, pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow pellUnit_pos.le
  constructor
  · unfold pellLabel
    linarith only [pellPower_pos (n+1)]
  · unfold pellLabel
    linarith only [hsucc, pellUnit_lt_quarter]

theorem pellLabel_winding (n : ℕ) : ∃ k : Mode 2,
    pellLabel n = 1/2 + 2 * mode k silver40 := by
  obtain ⟨a, b, ha, _⟩ := pellPower_lattice (n+1)
  refine ⟨![1+4*a, 4*b], ?_⟩
  rw [pellLabel, ha, silver40_mode]
  simp
  ring

theorem pellLabel_injective : Function.Injective pellLabel := by
  have hanti : StrictAnti pellLabel := by
    apply strictAnti_nat_of_succ_lt
    intro n
    have hpow : pellPower (n+1+1) < pellPower (n+1) := by
      unfold pellPower
      rw [pow_succ pellUnit (n+1)]
      simpa only [pellPower, mul_one] using mul_lt_mul_of_pos_left pellUnit_lt_one (pellPower_pos (n+1))
    unfold pellLabel
    linarith only [hpow]
  exact hanti.injective

private theorem half_label_divisor (k l : ℤ) :
    (1 : ℝ)/8 ≤
      |(k : ℝ) + (l : ℝ)*Real.sqrt 2 - 1/2| * (|(k : ℝ)| + |(l : ℝ)| + 1) := by
  let L := |(k : ℝ)| + |(l : ℝ)| + 1
  have hn := half_integer_norm_lower k l 0 0
  norm_num only [Int.cast_zero, zero_mul, add_zero, sub_zero] at hn
  have hc : |(k : ℝ) - (l : ℝ)*Real.sqrt 2 - 1/2| ≤ 2*L := by
    have ht := abs_shifted_conjugate_le k l (by norm_num : (0 : ℝ) ≤ 1/2)
    dsimp [L]
    linarith only [ht]
  have hm : (1 : ℝ)/4 ≤ |(k : ℝ) + (l : ℝ)*Real.sqrt 2 - 1/2| * (2*L) :=
    hn.trans (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
  change (1 : ℝ)/8 ≤ |(k : ℝ) + (l : ℝ)*Real.sqrt 2 - 1/2| * L
  nlinarith only [hm]

private theorem pellLabel_sub_divisor (n : ℕ) (k l : ℤ) :
    (1 : ℝ)/264 ≤
      |(k : ℝ) + (l : ℝ)*Real.sqrt 2 - pellLabel n| * (|(k : ℝ)| + |(l : ℝ)| + 1) := by
  let L := |(k : ℝ)| + |(l : ℝ)| + 1
  let x := (k : ℝ) + (l : ℝ)*Real.sqrt 2
  let h := 2*pellPower (n+1)
  have hL : 0 ≤ L := by
    dsimp [L]
    positivity
  have hp : 0 < h := mul_pos (by norm_num) (pellPower_pos (n+1))
  change (1 : ℝ)/264 ≤ |x - (1/2+h)| * L
  by_cases hsmall : h*L ≤ 1/16
  · have hsum : (x - (1/2+h)) + h = x - 1/2 := by ring
    have htri : |x - 1/2| ≤ |x - (1/2+h)| + h := by
      simpa only [hsum, abs_of_pos hp] using abs_add_le (x - (1/2+h)) h
    have ht := mul_le_mul_of_nonneg_right htri hL
    have hb : (1 : ℝ)/8 ≤ |x - 1/2| * L := half_label_divisor k l
    nlinarith only [hb, ht, hsmall]
  · let η := 2*pellConjugate (n+1)
    have hη : 0 < η := mul_pos (by norm_num) (pellConjugate_pos (n+1))
    have hprod : h*η = 4 := by
      dsimp [h, η]
      linear_combination 4 * pellPower_mul_conjugate (n+1)
    have hηL : η ≤ 64*L := by
      apply le_of_mul_le_mul_left _ hp
      nlinarith only [hprod, lt_of_not_ge hsmall]
    have hconj : |(k : ℝ) - (l : ℝ)*Real.sqrt 2 - (1/2+η)| ≤ 66*L := by
      have hη' : 0 ≤ (1 : ℝ)/2 + η := by linarith only [hη]
      have ht := abs_shifted_conjugate_le k l hη'
      dsimp [L] at hηL ⊢
      linarith only [ht, hηL, abs_nonneg (k : ℝ), abs_nonneg (l : ℝ)]
    obtain ⟨a, b, ha, hb⟩ := pellPower_lattice (n+1)
    have hx' : (1 : ℝ)/2+h = 1/2 + ((2+8*a : ℤ) : ℝ) + ((8*b : ℤ) : ℝ)*Real.sqrt 2 := by
      dsimp [h]
      rw [ha]
      push_cast
      ring
    have hy' : (1 : ℝ)/2+η = 1/2 + ((2+8*a : ℤ) : ℝ) - ((8*b : ℤ) : ℝ)*Real.sqrt 2 := by
      dsimp [η]
      rw [hb]
      push_cast
      ring
    have hn := half_integer_norm_lower k l (2+8*a) (8*b)
    rw [← hx', ← hy'] at hn
    have hm : (1 : ℝ)/4 ≤ |x - (1/2+h)| * (66*L) :=
      hn.trans (mul_le_mul_of_nonneg_left hconj (abs_nonneg _))
    nlinarith only [hm]

private theorem pellLabel_plus_divisor (n : ℕ) (k l : ℤ) :
    (1 : ℝ)/264 ≤
      |(k : ℝ) + (l : ℝ)*Real.sqrt 2 + pellLabel n| * (|(k : ℝ)| + |(l : ℝ)| + 1) := by
  have hn := pellLabel_sub_divisor n (-k) (-l)
  have he : -(k : ℝ) + -(l : ℝ)*Real.sqrt 2 - pellLabel n =
      -((k : ℝ) + (l : ℝ)*Real.sqrt 2 + pellLabel n) := by ring
  simpa only [Int.cast_neg, he, abs_neg] using hn

/-- A single positive constant certifies every winding label, including the zero Fourier mode. -/
theorem pellLabel_safe (n : ℕ) : Safe38 silver40 (pellLabel n) (1/1000) := by
  intro j hj k
  have hL : 1 ≤ length₁ k + 1 := by linarith only [length31_nonneg k]
  have hlen : |(k 0 : ℝ)| + |(k 1 : ℝ)| + 1 = length₁ k + 1 := by
    simp [length₁, Fin.sum_univ_two]
  have hlo : (1 : ℝ)/264 ≤ |divisor38 k silver40 (pellLabel n) j| * (length₁ k + 1) := by
    rcases sq_eq_one_iff.mp hj with rfl | rfl
    · simpa only [divisor38, silver40_mode, one_mul, hlen] using
        pellLabel_plus_divisor n (k 0) (k 1)
    · simpa only [divisor38, silver40_mode, neg_one_mul, sub_eq_add_neg, hlen] using
        pellLabel_sub_divisor n (k 0) (k 1)
  calc
    (3 : ℝ)*(1/1000) ≤ 1/264 := by norm_num
    _ ≤ _ := hlo
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_self_pow₀ hL (by norm_num : (6 : ℕ) ≠ 0)) (abs_nonneg _)

end KAMWinding
