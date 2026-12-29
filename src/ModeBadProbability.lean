import ModeResonance
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ProductMeasure

/-! Measurable nonresonance events and the countable union estimate. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Set

namespace KAMModeSums

def unitIntervalLaw : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unitIntervalLaw := by
  constructor
  rw [unitIntervalLaw, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

def resonanceEvent (γ : ℝ) (k : ℕ →₀ ℤ) : Set (ℕ → ℝ) :=
  {ξ | k ≠ 0 ∧ |modeFrequency k.support k ξ| < γ/modeDivisor k.support k}

def badResonanceParameters (γ : ℝ) : Set (ℕ → ℝ) := ⋃ k, resonanceEvent γ k

def goodResonanceParameters (γ : ℝ) : Set (ℕ → ℝ) := (badResonanceParameters γ)ᶜ

theorem measurable_modeFrequency (s : Finset ℕ) (k : ℕ → ℤ) :
    Measurable (modeFrequency s k) := by
  unfold modeFrequency
  apply Finset.measurable_sum
  intro j _
  have hj : Measurable (fun ξ : ℕ → ℝ => ξ j) := measurable_pi_apply j
  exact measurable_const.mul (measurable_const.add ((measurable_const.add hj).div measurable_const))

theorem measurable_resonanceEvent (γ : ℝ) (k : ℕ →₀ ℤ) :
    MeasurableSet (resonanceEvent γ k) := by
  by_cases hk : k = 0
  · simp [resonanceEvent,hk]
  · have hconst : Measurable (fun _ : ℕ → ℝ => γ/modeDivisor k.support k) := measurable_const
    have ha : Measurable (fun ξ => |modeFrequency k.support k ξ|) :=
      (show Continuous (fun x : ℝ => |x|) from continuous_id.abs).measurable.comp
        (measurable_modeFrequency k.support k)
    have hs : resonanceEvent γ k =
        {ξ | |modeFrequency k.support k ξ| < γ/modeDivisor k.support k} := by
      ext ξ
      exact and_iff_right hk
    rw [hs]
    exact measurableSet_lt ha hconst

theorem measurable_badResonanceParameters (γ : ℝ) :
    MeasurableSet (badResonanceParameters γ) :=
  MeasurableSet.iUnion (measurable_resonanceEvent γ)

theorem measurable_goodResonanceParameters (γ : ℝ) :
    MeasurableSet (goodResonanceParameters γ) :=
  (measurable_badResonanceParameters γ).compl

theorem mem_goodResonanceParameters {γ : ℝ} {ξ : ℕ → ℝ} :
    ξ ∈ goodResonanceParameters γ ↔
      ∀ k : ℕ →₀ ℤ, k ≠ 0 → γ/modeDivisor k.support k ≤ |modeFrequency k.support k ξ| := by
  change ξ ∉ (⋃ k, resonanceEvent γ k) ↔ _
  simp only [Set.mem_iUnion,not_exists]
  constructor
  · intro h k hk
    exact le_of_not_gt fun hlt => h k ⟨hk,hlt⟩
  · intro h k hk
    exact (not_lt_of_ge (h k hk.1)) hk.2

theorem resonance_union_measure_bound (μ : Measure (ℕ → ℝ)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hmode : ∀ k : ℕ →₀ ℤ, μ (resonanceEvent γ k) ≤ ENNReal.ofReal (2*γ*latticeWeight k)) :
    μ (badResonanceParameters γ) ≤ ENNReal.ofReal ((8*Real.exp (48/11))*γ) := by
  have hn (k : ℕ →₀ ℤ) : 0 ≤ 2*γ*latticeWeight k :=
    mul_nonneg (mul_nonneg (by norm_num) hγ) (latticeWeight_nonneg k)
  calc
    _ ≤ ∑' k, μ (resonanceEvent γ k) := measure_iUnion_le (resonanceEvent γ)
    _ ≤ ∑' k, ENNReal.ofReal (2*γ*latticeWeight k) := ENNReal.tsum_le_tsum hmode
    _ = ENNReal.ofReal (∑' k, 2*γ*latticeWeight k) :=
      (ENNReal.ofReal_tsum_of_nonneg hn (lattice_weight_summable.1.mul_left (2*γ))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (lattice_cutoff_sum hγ)

theorem unitIntervalLaw_le_of_pairwise_distance (s : Set ℝ) (w : ℝ)
    (hs : ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ w) :
    unitIntervalLaw s ≤ ENNReal.ofReal w := by
  calc
    _ ≤ volume s := Measure.restrict_apply_le _ _
    _ ≤ Metric.ediam s := Real.volume_le_diam s
    _ ≤ _ := by
      apply Metric.ediam_le_iff.mpr
      intro x hx y hy
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (hs x hx y hy)

theorem resonance_section_measure (γ : ℝ) (k : ℕ →₀ ℤ) (ξ : ℕ → ℝ)
    {i : ℕ} (hi : i ∈ k.support) :
    unitIntervalLaw ((fun u => Function.update ξ i u) ⁻¹' resonanceEvent γ k) ≤
      ENNReal.ofReal (2*γ * ((index i)^8/(modeDivisor k.support k * |(k i:ℝ)|))) := by
  apply unitIntervalLaw_le_of_pairwise_distance
  intro u hu v hv
  exact resonance_slice_width k.support k ξ hi (Finsupp.mem_support_iff.mp hi) hu.2.le hv.2.le

/-- Tonelli bounds an event by a uniform bound for its sections in the first coordinate. -/
theorem measure_preimage_le_of_uniform_sections {Y Z : Type*}
    [MeasurableSpace Y] [MeasurableSpace Z] (ν : Measure Y) [IsProbabilityMeasure ν]
    (μ : Measure Z) {e : ℝ × Y → Z} (he : MeasurePreserving e (unitIntervalLaw.prod ν) μ)
    {S : Set Z} (hS : MeasurableSet S) {w : ℝ≥0∞}
    (hsections : ∀ y, unitIntervalLaw ((fun u => e (u,y)) ⁻¹' S) ≤ w) :
    μ S ≤ w := by
  have hset : MeasurableSet (e ⁻¹' S) := he.measurable hS
  rw [← he.map_eq, Measure.map_apply he.measurable hS, Measure.prod_apply_symm hset]
  calc
    _ ≤ ∫⁻ _ : Y, w ∂ν := lintegral_mono hsections
    _ = w := by rw [lintegral_const, measure_univ, mul_one]

end KAMModeSums
