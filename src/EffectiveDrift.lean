import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exponential drift budget and its prefix displacement consequence. -/

open Set

namespace KAMEffective

/-- The allowed time times the uniform drift majorant is at most the squared radius. -/
theorem drift_budget {R : ℕ} {T U C A σ : ℝ}
    (hR : 16 ≤ R) (hU : 1 ≤ U) (hT : T ≤ Real.exp ((R : ℝ) * U / 8))
    (hCA : C * A ≤ U / 32) (hσ : 0 ≤ σ) (hσU : σ ≤ Real.exp (-15 * U / 32)) :
    T * (2 * Real.exp (C * (R : ℝ) * A) * σ ^ (R + 1)) ≤ (Real.exp (-U)) ^ 2 := by
  have hR0 : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
  have hR16 : (16 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hRU : 16 * U ≤ (R : ℝ) * U :=
    mul_le_mul_of_nonneg_right hR16 (zero_le_one.trans hU)
  have hlinear : C * (R : ℝ) * A ≤ (R : ℝ) * U / 32 := by
    calc
      _ = (R : ℝ) * (C * A) := by ring
      _ ≤ (R : ℝ) * (U / 32) := mul_le_mul_of_nonneg_left hCA hR0
      _ = _ := by ring
  have hpow : σ ^ (R + 1) ≤ Real.exp (((R + 1 : ℕ) : ℝ) * (-15 * U / 32)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hσ hσU _
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  have htwo0 : (0 : ℝ) ≤ 2 := by norm_num
  have hdrift :
      2 * Real.exp (C * (R : ℝ) * A) * σ ^ (R + 1) ≤
        Real.exp 1 * Real.exp ((R : ℝ) * U / 32) *
          Real.exp (((R + 1 : ℕ) : ℝ) * (-15 * U / 32)) := by
    have hleft : 2 * Real.exp (C * (R : ℝ) * A) ≤
        Real.exp 1 * Real.exp ((R : ℝ) * U / 32) :=
      mul_le_mul htwo (Real.exp_le_exp.mpr hlinear) (Real.exp_pos _).le (Real.exp_pos _).le
    exact mul_le_mul hleft hpow (pow_nonneg hσ _)
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  calc
    _ ≤ Real.exp ((R : ℝ) * U / 8) * (2 * Real.exp (C * (R : ℝ) * A) * σ ^ (R + 1)) :=
      mul_le_mul_of_nonneg_right hT
        (mul_nonneg (mul_nonneg htwo0 (Real.exp_pos _).le) (pow_nonneg hσ _))
    _ ≤ Real.exp ((R : ℝ) * U / 8) *
          (Real.exp 1 * Real.exp ((R : ℝ) * U / 32) *
            Real.exp (((R + 1 : ℕ) : ℝ) * (-15 * U / 32))) :=
      mul_le_mul_of_nonneg_left hdrift (Real.exp_pos _).le
    _ = Real.exp ((R : ℝ) * U / 8 + 1 + (R : ℝ) * U / 32 +
          ((R + 1 : ℕ) : ℝ) * (-15 * U / 32)) := by
      simp only [Real.exp_add]
      ring
    _ ≤ Real.exp (-U + -U) := by
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_add, Nat.cast_one]
      nlinarith only [hRU, hU]
    _ = _ := by rw [Real.exp_add, pow_two]

/-- A norm bound for the derivative controls the displacement of every prefix. -/
theorem drift_prefix_displacement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {R : ℕ} {T U C A σ : ℝ}
    (hR : 16 ≤ R) (hU : 1 ≤ U) (hT : T ≤ Real.exp ((R : ℝ) * U / 8))
    (hCA : C * A ≤ U / 32) (hσ : 0 ≤ σ) (hσU : σ ≤ Real.exp (-15 * U / 32))
    (hder : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (f' t) (Icc 0 T) t)
    (hbound : ∀ t ∈ Icc 0 T, ‖f' t‖ ≤ 2 * Real.exp (C * (R : ℝ) * A) * σ ^ (R + 1)) :
    ∀ t ∈ Icc 0 T, ‖f t - f 0‖ ≤ (Real.exp (-U)) ^ 2 := by
  let M := 2 * Real.exp (C * (R : ℝ) * A) * σ ^ (R + 1)
  have hM : 0 ≤ M :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (pow_nonneg hσ _)
  intro t ht
  have hmean : ‖f t - f 0‖ ≤ M * t := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := M) hder
      (fun x hx => hbound x (Ico_subset_Icc_self hx)) t ht
    simpa only [sub_zero] using h
  calc
    _ ≤ M * t := hmean
    _ ≤ M * T := mul_le_mul_of_nonneg_left ht.2 hM
    _ = T * M := mul_comm _ _
    _ ≤ _ := drift_budget hR hU hT hCA hσ hσU

end KAMEffective
