import PositiveIndexSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The product small-divisor weight grows subexponentially in the weighted Fourier mass. -/
noncomputable section
open scoped BigOperators

namespace KAMModeSums

def factor (j : ℕ) (a : ℤ) : ℝ := 1+(index j)^12 * |(a:ℝ)|^2

def modeMass (s : Finset ℕ) (k : ℕ → ℤ) : ℝ :=
  ∑ j ∈ s, (index j)^10 * |(k j:ℝ)|

def modeDivisor (s : Finset ℕ) (k : ℕ → ℤ) : ℝ :=
  ∏ j ∈ s, factor j (k j)

theorem factor_one_le (j : ℕ) (a : ℤ) : 1 ≤ factor j a := by
  exact le_add_of_nonneg_right
    (mul_nonneg (pow_nonneg (index_pos j).le _) (sq_nonneg _))

theorem factor_pos (j : ℕ) (a : ℤ) : 0 < factor j a :=
  zero_lt_one.trans_le (factor_one_le j a)

theorem factor_neg (j : ℕ) (a : ℤ) : factor j (-a) = factor j a := by
  simp [factor]

theorem modeMass_nonneg (s : Finset ℕ) (k : ℕ → ℤ) : 0 ≤ modeMass s k :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (pow_nonneg (index_pos j).le _) (abs_nonneg _)

theorem modeDivisor_one_le (s : Finset ℕ) (k : ℕ → ℤ) : 1 ≤ modeDivisor s k :=
  Finset.one_le_prod fun j _ => factor_one_le j (k j)

theorem modeDivisor_pos (s : Finset ℕ) (k : ℕ → ℤ) : 0 < modeDivisor s k :=
  zero_lt_one.trans_le (modeDivisor_one_le s k)

theorem log_one_add_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log (1+x) ≤ 2 * Real.sqrt x := by
  have hs := Real.sqrt_nonneg x
  have hpos : 0 < 1+x := by linarith only [hx]
  have hpos' : 0 < 1+Real.sqrt x := by linarith only [hs]
  calc
    _ ≤ Real.log ((1+Real.sqrt x)^2) :=
      Real.log_le_log hpos (by nlinarith only [hs, Real.sq_sqrt hx])
    _ = 2 * Real.log (1+Real.sqrt x) := by simp only [Real.log_pow, Nat.cast_ofNat]
    _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos hpos']

private theorem log_one_add_sq_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1+x^2) ≤ 4 * Real.sqrt x := by
  have hpos : 0 < 1+x^2 := by positivity
  calc
    _ ≤ Real.log ((1+x)^2) := Real.log_le_log hpos (by nlinarith only [hx])
    _ = 2 * Real.log (1+x) := by simp only [Real.log_pow, Nat.cast_ofNat]
    _ ≤ _ := by linarith only [log_one_add_sqrt hx]

private theorem mode_sqrt_le (j : ℕ) (a : ℤ) :
    Real.sqrt ((index j)^6 * |(a:ℝ)|) ≤
      (1/index j) * Real.sqrt ((index j)^10 * |(a:ℝ)|) := by
  have hj := index_pos j
  have ha : 0 ≤ (index j)^6 * |(a:ℝ)| := mul_nonneg (pow_nonneg hj.le _) (abs_nonneg _)
  have hb : 0 ≤ (index j)^10 * |(a:ℝ)| := mul_nonneg (pow_nonneg hj.le _) (abs_nonneg _)
  rw [one_div_mul_eq_div]
  apply (le_div_iff₀ hj).2
  apply (Real.le_sqrt (mul_nonneg (Real.sqrt_nonneg _) hj.le) hb).2
  rw [mul_pow, Real.sq_sqrt ha]
  calc
    _ = (index j)^8 * |(a:ℝ)| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (index_one_le j) (by decide))
      (abs_nonneg _)

theorem mode_factor_log_bound (j : ℕ) (a : ℤ) :
    Real.log (factor j a) ≤
      4 * ((1/index j) * Real.sqrt ((index j)^10 * |(a:ℝ)|)) := by
  have he : factor j a = 1+((index j)^6 * |(a:ℝ)|)^2 := by unfold factor; ring
  have ha : 0 ≤ (index j)^6 * |(a:ℝ)| :=
    mul_nonneg (pow_nonneg (index_pos j).le _) (abs_nonneg _)
  rw [he]
  exact (log_one_add_sq_sqrt ha).trans
    (mul_le_mul_of_nonneg_left (mode_sqrt_le j a) (by norm_num))

theorem modeDivisor_log (s : Finset ℕ) (k : ℕ → ℤ) :
    Real.log (modeDivisor s k) = ∑ j ∈ s, Real.log (factor j (k j)) := by
  unfold modeDivisor
  exact Real.log_prod (fun j _ => (factor_pos j (k j)).ne')

theorem mode_log_growth (s : Finset ℕ) (k : ℕ → ℤ) :
    Real.log (modeDivisor s k) ≤ 8 * Real.sqrt (modeMass s k) := by
  let f (j : ℕ) := 1/index j
  let g (j : ℕ) := Real.sqrt ((index j)^10 * |(k j:ℝ)|)
  have hg : (∑ j ∈ s, (g j)^2) = modeMass s k := by
    apply Finset.sum_congr rfl
    intro j _
    exact Real.sq_sqrt (mul_nonneg (pow_nonneg (index_pos j).le _) (abs_nonneg _))
  have hf : Real.sqrt (∑ j ∈ s, (f j)^2) ≤ 2 := by
    refine (Real.sqrt_le_sqrt (index_square_sum_le s)).trans ?_
    exact (Real.sqrt_le_iff).2 (by norm_num)
  rw [modeDivisor_log]
  calc
    _ ≤ ∑ j ∈ s, 4 * (f j * g j) := Finset.sum_le_sum fun j _ =>
      mode_factor_log_bound j (k j)
    _ = 4 * ∑ j ∈ s, f j * g j := (Finset.mul_sum _ _ _).symm
    _ ≤ 4 * (Real.sqrt (∑ j ∈ s, (f j)^2) * Real.sqrt (modeMass s k)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← hg]
      exact Real.sum_mul_le_sqrt_mul_sqrt s f g
    _ ≤ _ := by
      have hs := mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg (modeMass s k))
      linarith only [hs]

theorem mode_exponential_growth (s : Finset ℕ) (k : ℕ → ℤ) :
    modeDivisor s k ≤ Real.exp (8 * Real.sqrt (modeMass s k)) := by
  have h := Real.exp_le_exp.mpr (mode_log_growth s k)
  simpa only [Real.exp_log (modeDivisor_pos s k)] using h

theorem mode_inverse_small_divisor (s : Finset ℕ) (k : ℕ → ℤ) {γ Ω : ℝ} (hγ : 0 < γ)
    (hnr : γ/modeDivisor s k ≤ |Ω|) :
    1 / |Ω| ≤ Real.exp (8 * Real.sqrt (modeMass s k))/γ := by
  have hD := modeDivisor_pos s k
  calc
    _ ≤ 1/(γ/modeDivisor s k) := one_div_le_one_div_of_le (div_pos hγ hD) hnr
    _ = modeDivisor s k/γ := by rw [div_div_eq_mul_div, one_mul]
    _ ≤ _ := div_le_div_of_nonneg_right (mode_exponential_growth s k) hγ.le

theorem mode_loss_growth (s : Finset ℕ) (k : ℕ → ℤ) :
    modeDivisor s k + modeMass s k * (modeDivisor s k)^2 ≤
      Real.exp (20 * Real.sqrt (modeMass s k)) := by
  let D := modeDivisor s k
  let M := modeMass s k
  have hD : 1 ≤ D := modeDivisor_one_le s k
  have hM : 0 ≤ M := modeMass_nonneg s k
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hM' : 0 < 1+M := by linarith only [hM]
  have hD₂ : D^2 ≤ Real.exp (16 * Real.sqrt M) := by
    have h := pow_le_pow_left₀ hD0 (mode_exponential_growth s k) 2
    change D^2 ≤ Real.exp (8 * Real.sqrt M)^2 at h
    have he : Real.exp (8 * Real.sqrt M)^2 = Real.exp (16 * Real.sqrt M) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    exact h.trans_eq he
  have hM₂ : 1+M ≤ Real.exp (2 * Real.sqrt M) := by
    have h := Real.exp_le_exp.mpr (log_one_add_sqrt hM)
    simpa only [Real.exp_log hM'] using h
  change D + M * D^2 ≤ _
  calc
    _ ≤ (1+M) * D^2 := by
      have h := mul_le_mul_of_nonneg_right hD hD0
      nlinarith only [h]
    _ ≤ Real.exp (2 * Real.sqrt M) * Real.exp (16 * Real.sqrt M) :=
      mul_le_mul hM₂ hD₂ (sq_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [Real.sqrt_nonneg M]

end KAMModeSums
