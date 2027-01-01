import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fourier oscillation estimates with a finite low range and an infinite tail. -/

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace KAMPure

/-- The weighted absolute tail, viewed as a function on the full index type. -/
def weightedFourierTail {ι : Type*} [DecidableEq ι]
    (low : Finset ι) (w : ι → ℝ) (f : ι → ℂ) (k : ι) : ℝ :=
  if k ∈ low then 0 else w k * ‖f k‖

/-- Derive absolute summability from low-mode gaps and a summable weighted tail. -/
theorem tail_fourier_coefficient_sum {ι : Type*} [DecidableEq ι]
    {low : Finset ι} {f : ι → ℂ} {ω w : ι → ℝ} {A B D T : ℝ}
    (hB : 0 < B) (hT : 0 < T)
    (hgap : ∀ k ∈ low, B⁻¹ ≤ |ω k|)
    (hder : ∀ k ∈ low, ‖(ω k : ℂ) * f k‖ ≤ D)
    (hw : ∀ k ∉ low, T ≤ w k)
    (htail : Summable (weightedFourierTail low w f))
    (hA : (∑' k, weightedFourierTail low w f k) ≤ A) :
    Summable (fun k => ‖f k‖) ∧
      (∑' k, ‖f k‖) ≤ (low.card : ℝ) * B * D + A / T := by
  let mid (k : ι) : ℝ := if k ∈ low then B * D else 0
  have hmid : Summable mid := by
    apply summable_of_ne_finset_zero (s := low)
    intro k hk
    simp [mid, hk]
  have hmid_sum : (∑' k, mid k) = (low.card : ℝ) * B * D := by
    calc
      _ = ∑ k ∈ low, mid k := tsum_eq_sum (s := low) (fun k hk => by simp [mid, hk])
      _ = ∑ _k ∈ low, B * D := by
        apply Finset.sum_congr rfl
        intro k hk
        simp only [mid, if_pos hk]
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hscaled : Summable (fun k => weightedFourierTail low w f k / T) :=
    htail.div_const T
  have hmajor (k : ι) : ‖f k‖ ≤ mid k + weightedFourierTail low w f k / T := by
    by_cases hk : k ∈ low
    · simp only [mid, weightedFourierTail, if_pos hk, zero_div, add_zero]
      have hmul : |ω k| * ‖f k‖ ≤ D := by
        simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hder k hk
      calc
        ‖f k‖ = B * (B⁻¹ * ‖f k‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
        _ ≤ B * (|ω k| * ‖f k‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hgap k hk) (norm_nonneg _)) hB.le
        _ ≤ B * D := mul_le_mul_of_nonneg_left hmul hB.le
    · simp only [mid, weightedFourierTail, if_neg hk, zero_add]
      apply (le_div_iff₀ hT).2
      rw [mul_comm ‖f k‖ T]
      exact mul_le_mul_of_nonneg_right (hw k hk) (norm_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg (f k)) hmajor (hmid.add hscaled)
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' k, (mid k + weightedFourierTail low w f k / T) :=
      hs.tsum_le_tsum hmajor (hmid.add hscaled)
    _ = (low.card : ℝ) * B * D + (∑' k, weightedFourierTail low w f k) / T := by
      rw [hmid.tsum_add hscaled, hmid_sum, tsum_div_const]
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right hA hT.le)

/-- Two phase substitutions in the same Fourier series have the stated
oscillation bound. The constant mode is supplied separately. -/
theorem tail_fourier_oscillation {ι : Type*} [DecidableEq ι]
    {low : Finset ι} {f : ι → ℂ} {ω w : ι → ℝ} {A B D T : ℝ}
    (c : ℂ) (p q : ι → ℂ)
    (hp : ∀ k, ‖p k‖ ≤ 1) (hq : ∀ k, ‖q k‖ ≤ 1)
    (hB : 0 < B) (hT : 0 < T)
    (hgap : ∀ k ∈ low, B⁻¹ ≤ |ω k|)
    (hder : ∀ k ∈ low, ‖(ω k : ℂ) * f k‖ ≤ D)
    (hw : ∀ k ∉ low, T ≤ w k)
    (htail : Summable (weightedFourierTail low w f))
    (hA : (∑' k, weightedFourierTail low w f k) ≤ A) :
    ‖(c + ∑' k, f k * p k) - (c + ∑' k, f k * q k)‖ ≤
      2 * ((low.card : ℝ) * B * D + A / T) := by
  obtain ⟨hs, hsum⟩ := tail_fourier_coefficient_sum hB hT hgap hder hw htail hA
  have heval (v : ι → ℂ) (hv : ∀ k, ‖v k‖ ≤ 1) :
      ‖∑' k, f k * v k‖ ≤ (low.card : ℝ) * B * D + A / T := by
    have hterm (k : ι) : ‖f k * v k‖ ≤ ‖f k‖ := by
      rw [norm_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hv k) (norm_nonneg (f k))
    have hvsum := Summable.of_nonneg_of_le (fun k => norm_nonneg (f k * v k)) hterm hs
    exact (norm_tsum_le_tsum_norm hvsum).trans ((hvsum.tsum_le_tsum hterm hs).trans hsum)
  have hc : (c + ∑' k, f k * p k) - (c + ∑' k, f k * q k) =
      (∑' k, f k * p k) - ∑' k, f k * q k := by ring
  rw [hc]
  exact (norm_sub_le _ _).trans (by linarith only [heval p hp, heval q hq])

/-- Once a derivative coefficient is identified by integration against its
phase, a uniform bound on the derivative controls the frequency-weighted coefficient. -/
theorem tail_derivative_coefficient_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {g phase : α → ℂ}
    {ω D : ℝ} {f : ℂ}
    (hg : ∀ x, ‖g x‖ ≤ D) (hp : ∀ x, ‖phase x‖ ≤ 1)
    (hcoefficient : Complex.I * ((ω : ℂ) * f) = ∫ x, g x * phase x ∂μ) :
    ‖(ω : ℂ) * f‖ ≤ D := by
  have hpoint (x : α) : ‖g x * phase x‖ ≤ D := by
    rw [norm_mul]
    have hm : ‖g x‖ * ‖phase x‖ ≤ ‖g x‖ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hp x) (norm_nonneg (g x))
    exact hm.trans (hg x)
  calc
    _ = ‖Complex.I * ((ω : ℂ) * f)‖ := by
      symm
      rw [norm_mul, Complex.norm_I, one_mul]
    _ = ‖∫ x, g x * phase x ∂μ‖ := congrArg norm hcoefficient
    _ ≤ D := by
      simpa only [probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hpoint)

end KAMPure
