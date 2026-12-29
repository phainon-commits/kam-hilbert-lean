import Wiener40
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Sine and cosine in the real Fourier algebra.  After their constant or linear
terms, the same geometric series controls both tails on a half-unit ball. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ρ σ B C : ℝ} {f g : Frequency d → ℝ}

private theorem Wiener40.trigTail (hf : Wiener40 ρ f B) (hr : 0 < ρ) (ht : B ≤ 1/2)
    (k : ℕ → ℕ) (hk : ∀ n, n + 2 ≤ k n) :
    Wiener40 ρ (fun b => ∑' n : ℕ, (-1)^(n+1) * f b ^ k n / (k n).factorial) (2*B^2) := by
  have hb := hf.nn
  have ht' : B ≤ 1 := by linarith
  have h (n : ℕ) : Wiener40 ρ (fun b => (-1)^(n+1) * f b ^ k n / (k n).factorial)
      (B^2 * (1/2)^n) := by
    have hfac : (1 : ℝ) ≤ (k n).factorial := by
      exact_mod_cast (show 1 ≤ (k n).factorial from Nat.factorial_pos _)
    have hc : |(-1:ℝ)^(n+1) / (k n).factorial| ≤ 1 := by
      rw [abs_div,abs_neg_one_pow,abs_of_nonneg (Nat.cast_nonneg _)]
      exact div_le_self zero_le_one hfac
    have hpow : B ^ k n ≤ B^2 * (1/2)^n := by
      refine (pow_le_pow_of_le_one hb ht' (hk n)).trans ?_
      rw [Nat.add_comm n 2,pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb ht n) (sq_nonneg _)
    refine (((hf.pow (k n) hr).scale ((-1)^(n+1) / (k n).factorial)).mono ?_).congr ?_
    · exact (mul_le_of_le_one_left (pow_nonneg hb _) hc).trans hpow
    · intro b
      exact div_mul_eq_mul_div _ _ _
  have hs := hasSum_geometric_two.mul_left (B^2)
  exact (Wiener40.tsum h hs.summable hr).mono (hs.tsum_eq.trans (mul_comm _ _)).le

theorem Wiener40.cos_sub (hf : Wiener40 ρ f B) (hr : 0 < ρ) (ht : B ≤ 1/2) :
    Wiener40 ρ (fun b => Real.cos (f b) - 1) (2*B^2) := by
  refine (hf.trigTail hr ht (fun n => 2 * (n + 1)) (by intro n; omega)).congr ?_
  intro b
  simpa using ((hasSum_nat_add_iff' 1).mpr (Real.hasSum_cos (f b))).tsum_eq

theorem Wiener40.sin_sub (hf : Wiener40 ρ f B) (hr : 0 < ρ) (ht : B ≤ 1/2) :
    Wiener40 ρ (fun b => Real.sin (f b) - f b) (2*B^2) := by
  refine (hf.trigTail hr ht (fun n => 2 * (n + 1) + 1) (by intro n; omega)).congr ?_
  intro b
  simpa using ((hasSum_nat_add_iff' 1).mpr (Real.hasSum_sin (f b))).tsum_eq

theorem Wiener40.cos (hf : Wiener40 ρ f B) (hr : 0 < ρ) (ht : B ≤ 1/2) :
    Wiener40 ρ (fun b => Real.cos (f b)) 2 := by
  have h := (hf.cos_sub hr ht).add (wiener40_const d ρ 1) hr
  refine (h.mono ?_).congr ?_
  · rw [abs_one]
    nlinarith [hf.nn]
  · intro b
    exact sub_add_cancel _ _

theorem Wiener40.sin (hf : Wiener40 ρ f B) (hr : 0 < ρ) (ht : B ≤ 1/2) :
    Wiener40 ρ (fun b => Real.sin (f b)) (2*B) := by
  have h := (hf.sin_sub hr ht).add hf hr
  refine (h.mono ?_).congr ?_
  · nlinarith [hf.nn]
  · intro b
    exact sub_add_cancel _ _

end KAMDrift.MatrixNF
