import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The quadratic spectral shift and the cubic gap of the displacement chain. -/

noncomputable section

namespace KAMSpring

def springDenominator (x : ℝ) : ℝ := 4 * x^3 + 6 * x^2 + 4 * x + 1

/-- The squared edge coefficient divided by the fourth-power spectral gap. -/
def springRatio (x : ℝ) : ℝ := (2 * x^2 * (x + 1))^2 / ((x + 1)^4 - x^4)

/-- The remainder after polynomial division of the edge ratio. -/
def springRatioRemainder (x : ℝ) : ℝ :=
  ((3 / 2 : ℝ) * x^3 + (5 / 2 : ℝ) * x^2 + (3 / 4 : ℝ) * x) / springDenominator x

private theorem spring_denominator_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < springDenominator x := by
  unfold springDenominator
  positivity

theorem spring_ratio_decomposition {x : ℝ} (hx : 0 ≤ x) :
    springRatio x = x^3 + x^2 / 2 - 3 * x / 4 + springRatioRemainder x := by
  have hden := (spring_denominator_pos hx).ne'
  unfold springRatio springRatioRemainder
  rw [show (x + 1)^4 - x^4 = springDenominator x by unfold springDenominator; ring]
  apply (div_eq_iff hden).2
  rw [add_mul, div_mul_cancel₀ _ hden]
  unfold springDenominator
  ring

theorem spring_ratio_remainder_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ springRatioRemainder x ∧ springRatioRemainder x ≤ 1/2 := by
  have hden := spring_denominator_pos hx
  unfold springRatioRemainder
  constructor
  · exact div_nonneg (by positivity) hden.le
  · apply (div_le_iff₀ hden).2
    unfold springDenominator
    nlinarith only [hx, sq_nonneg x, pow_nonneg hx 3]

/-- The second-order coefficient in the spring frequency expansion. -/
def springDetuning (x : ℝ) : ℝ := (springRatio x - springRatio (x - 1)) / (2 * x^2)

/-- The same coefficient written using the second commutator diagonal. -/
theorem spring_detuning_diagonal {x : ℝ} (hx : 0 < x) :
    2 * (springRatio x - springRatio (x - 1)) / (4 * x^2) = springDetuning x := by
  unfold springDetuning
  field_simp [hx.ne'] <;> ring

theorem spring_detuning_bounds {x : ℝ} (hx : 3 ≤ x) :
    1 ≤ springDetuning x ∧ springDetuning x ≤ 3/2 := by
  have hx₀ : 0 ≤ x := by linarith only [hx]
  have hx₁ : 0 ≤ x - 1 := by linarith only [hx]
  have hden : 0 < 2 * x^2 := by
    have hp : 0 < x := by linarith only [hx]
    positivity
  have hcur := spring_ratio_remainder_bounds hx₀
  have hprev := spring_ratio_remainder_bounds hx₁
  have hdiff : springRatio x - springRatio (x - 1) =
      3 * x^2 - 2 * x - 1/4 +
        (springRatioRemainder x - springRatioRemainder (x - 1)) := by
    rw [spring_ratio_decomposition hx₀, spring_ratio_decomposition hx₁]
    ring
  unfold springDetuning
  constructor
  · apply (le_div_iff₀ hden).2
    rw [hdiff]
    have hpoly : 0 ≤ (x - 3) * (x + 1) :=
      mul_nonneg (sub_nonneg.mpr hx) (by linarith only [hx])
    nlinarith only [hcur.1, hprev.2, hpoly]
  · apply (div_le_iff₀ hden).2
    rw [hdiff]
    nlinarith only [hcur.2, hprev.1, hx]

private theorem pythagorean_leg_lt {a b c : ℕ} (ha : 0 < a)
    (hpyth : a^2 + b^2 = c^2) : b < c := by
  have hsq : (a : ℝ)^2 + (b : ℝ)^2 = (c : ℝ)^2 := by exact_mod_cast hpyth
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  by_contra hn
  have hle : c ≤ b := le_of_not_gt hn
  have hle' : (c : ℝ) ≤ (b : ℝ) := by exact_mod_cast hle
  have hb := pow_le_pow_left₀ (Nat.cast_nonneg c) hle' 2
  nlinarith only [hsq, pow_pos ha' 2, hb]

private theorem pythagorean_leg_ge_three {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hpyth : a^2 + b^2 = c^2) : 3 ≤ a := by
  have hswap : b^2 + a^2 = c^2 := (add_comm _ _).trans hpyth
  have ha_lt := pythagorean_leg_lt hb hswap
  have hb_lt := pythagorean_leg_lt ha hpyth
  have hsq : (a : ℝ)^2 + (b : ℝ)^2 = (c : ℝ)^2 := by exact_mod_cast hpyth
  have hca : (a : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr ha_lt)
  have hcb : (b : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hb_lt)
  have hsa := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (a : ℝ) + 1) hca 2
  have hsb := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (b : ℝ) + 1) hcb 2
  by_contra hn
  have ha_le : a ≤ 2 := Nat.le_of_lt_succ (lt_of_not_ge hn)
  have ha_le' : (a : ℝ) ≤ 2 := by exact_mod_cast ha_le
  have hsmall : (a : ℝ)^2 ≤ 4 := by
    calc
      _ ≤ (2 : ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg a) ha_le' 2
      _ = _ := by norm_num
  have hb₂' : (b : ℝ) < 2 := by nlinarith only [hsq, hsb, hsmall]
  have hb₂ : b < 2 := by exact_mod_cast hb₂'
  have hb₁ : b = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hb₂) (Nat.succ_le_iff.mpr hb)
  have hb₁' : (b : ℝ) = 1 := by exact_mod_cast hb₁
  have ha₁ : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr ha)
  rw [hb₁'] at hsq
  nlinarith only [hsq, hsa, ha₁]

theorem pythagorean_sides_ge_three {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hpyth : a^2 + b^2 = c^2) : 3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c := by
  have hswap : b^2 + a^2 = c^2 := (add_comm _ _).trans hpyth
  have ha₃ := pythagorean_leg_ge_three ha hb hpyth
  exact ⟨ha₃, pythagorean_leg_ge_three hb ha hswap,
    ha₃.trans (pythagorean_leg_lt hb hswap).le⟩

theorem pythagorean_detuning_ge_half {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hpyth : a^2 + b^2 = c^2) :
    (1 : ℝ)/2 ≤ springDetuning a + springDetuning b - springDetuning c := by
  obtain ⟨ha₃, hb₃, hc₃⟩ := pythagorean_sides_ge_three ha hb hpyth
  have ha₃' : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha₃
  have hb₃' : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb₃
  have hc₃' : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc₃
  linarith only [(spring_detuning_bounds ha₃').1, (spring_detuning_bounds hb₃').1,
    (spring_detuning_bounds hc₃').2]

/-- The quadratic drift separates a cubic Pythagorean relation on the negative side. -/
theorem pythagorean_frequency_le {a b c : ℕ} {ε : ℝ} {μ r : ℕ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hpyth : a^2 + b^2 = c^2)
    (hμ : ∀ j, μ j = (j : ℝ)^2 - ε^2 * springDetuning j + r j)
    (hr : ∀ j, |r j| ≤ ε^2/12) :
    μ a + μ b - μ c ≤ -(ε^2/4) := by
  have hsq : (a : ℝ)^2 + (b : ℝ)^2 = (c : ℝ)^2 := by exact_mod_cast hpyth
  have hshift := mul_le_mul_of_nonneg_left (pythagorean_detuning_ge_half ha hb hpyth)
    (sq_nonneg ε)
  have hrem : r a + r b - r c ≤ ε^2/4 := by
    linarith only [(abs_le.mp (hr a)).2, (abs_le.mp (hr b)).2, (abs_le.mp (hr c)).1]
  calc
    μ a + μ b - μ c =
        -(ε^2 * (springDetuning a + springDetuning b - springDetuning c)) +
          (r a + r b - r c) := by
      rw [hμ a, hμ b, hμ c]
      linear_combination hsq
    _ ≤ -(ε^2 * (1/2 : ℝ)) + ε^2/4 := add_le_add (neg_le_neg hshift) hrem
    _ = _ := by ring

theorem pythagorean_frequency_abs_ge {a b c : ℕ} {ε : ℝ} {μ r : ℕ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hpyth : a^2 + b^2 = c^2)
    (hμ : ∀ j, μ j = (j : ℝ)^2 - ε^2 * springDetuning j + r j)
    (hr : ∀ j, |r j| ≤ ε^2/12) :
    ε^2/4 ≤ |μ a + μ b - μ c| := by
  have hle := pythagorean_frequency_le ha hb hpyth hμ hr
  have hneg : -(ε^2/4) ≤ 0 := neg_nonpos.mpr (by positivity)
  rw [abs_of_nonpos (hle.trans hneg)]
  linarith only [hle]

/-- A nonzero integer square gap survives the uniform comparison with the square spectrum. -/
theorem non_pythagorean_frequency_abs_ge {a b c : ℕ} {μ : ℕ → ℝ}
    (hne : a^2 + b^2 ≠ c^2) (hclose : ∀ j, |μ j - (j : ℝ)^2| ≤ 1/8) :
    (5 : ℝ)/8 ≤ |μ a + μ b - μ c| := by
  let X := (a : ℝ)^2 + (b : ℝ)^2 - (c : ℝ)^2
  let Y := μ a + μ b - μ c
  have hX : 1 ≤ |X| := by
    have hgap : (1 : ℝ) ≤ |((a^2 + b^2 : ℕ) : ℝ) - ((c^2 : ℕ) : ℝ)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have hs : (((a^2 + b^2 : ℕ) : ℝ) + 1) ≤ ((c^2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.succ_le_iff.mpr h)
        rw [abs_of_nonpos (by linarith only [hs])]
        linarith only [hs]
      · have hs : (((c^2 : ℕ) : ℝ) + 1) ≤ ((a^2 + b^2 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.succ_le_iff.mpr h)
        rw [abs_of_nonneg (by linarith only [hs])]
        linarith only [hs]
    simpa only [X, Nat.cast_add, Nat.cast_pow] using hgap
  have hdiff : |Y - X| ≤ (3 : ℝ)/8 := by
    let e (j : ℕ) := μ j - (j : ℝ)^2
    rw [show Y - X = e a + e b - e c by dsimp [Y, X, e]; ring]
    have he (j : ℕ) : |e j| ≤ 1/8 := hclose j
    linarith only [abs_sub (e a + e b) (e c), abs_add_le (e a) (e b), he a, he b, he c]
  have htri := abs_sub Y (Y - X)
  rw [show Y - (Y - X) = X by ring] at htri
  change (5 : ℝ)/8 ≤ |Y|
  linarith only [hX, hdiff, htri]

end KAMSpring
