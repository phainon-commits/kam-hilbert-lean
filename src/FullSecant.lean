import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite mode transversality on an actual action sampling line. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace KAMFull

/-- Error from moving just the reference coordinate `i` by the sampling increment. -/
def ReferenceError {ι : Type*} [DecidableEq ι]
    (B : Set ℝ) (s : Finset ι) (η : ℝ → ι → ℝ) (i : ι) : Prop :=
  ∀ ⦃u v⦄, u ∈ B → v ∈ B →
    (∑ j ∈ s, |η u j - η v j - (if j = i then u - v else 0)|) ≤ |u - v| / 2

/-- The mode frequency on the sampling line, including its constant term. -/
def referenceFrequency {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (η : ℝ → ι → ℝ) (a t : ℝ) : ℝ :=
  a + ∑ j ∈ s, d j * η t j

def referenceWindow {ι : Type*} (B : Set ℝ) (s : Finset ι) (d : ι → ℝ)
    (η : ℝ → ι → ℝ) (a h : ℝ) : Set ℝ :=
  {t ∈ B | |referenceFrequency s d η a t| < h}

/-- A maximal absolute mode weight retains at least half its slope under the reference error. -/
theorem reference_secant {ι : Type*} [DecidableEq ι]
    {B : Set ℝ} {s : Finset ι} {d : ι → ℝ} {η : ℝ → ι → ℝ}
    {i : ι} {a u v : ℝ} (hi : i ∈ s) (hmax : ∀ j ∈ s, |d j| ≤ |d i|)
    (herr : ReferenceError B s η i) (hu : u ∈ B) (hv : v ∈ B) :
    (|d i| / 2) * |u - v| ≤ |referenceFrequency s d η a u - referenceFrequency s d η a v| := by
  let e (j : ι) := η u j - η v j - (if j = i then u - v else 0)
  have he : (∑ j ∈ s, |e j|) ≤ |u - v| / 2 := herr hu hv
  have hweighted : |∑ j ∈ s, d j * e j| ≤ |d i| * (|u - v| / 2) := by
    calc
      _ ≤ ∑ j ∈ s, |d j * e j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ s, |d i| * |e j| := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hmax j hj) (abs_nonneg _)
      _ = |d i| * (∑ j ∈ s, |e j|) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left he (abs_nonneg _)
  have hsingle : (∑ j ∈ s, d j * (if j = i then u - v else 0)) = d i * (u - v) := by
    calc
      _ = d i * (if i = i then u - v else 0) :=
        Finset.sum_eq_single_of_mem i hi (fun j _ hj => by simp [hj])
      _ = _ := by simp
  have hsplit : referenceFrequency s d η a u - referenceFrequency s d η a v =
      d i * (u - v) + ∑ j ∈ s, d j * e j := by
    calc
      _ = (∑ j ∈ s, d j * η u j) - (∑ j ∈ s, d j * η v j) := by
        unfold referenceFrequency
        ring
      _ = ∑ j ∈ s, (d j * (if j = i then u - v else 0) + d j * e j) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [e]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, hsingle]
  let E := ∑ j ∈ s, d j * e j
  have htriangle : |d i| * |u - v| ≤ |d i * (u - v) + E| + |E| := by
    have h := abs_sub (d i * (u - v) + E) E
    rwa [show d i * (u - v) + E - E = d i * (u - v) by ring, abs_mul] at h
  change |E| ≤ |d i| * (|u - v| / 2) at hweighted
  rw [hsplit]
  change (|d i| / 2) * |u - v| ≤ |d i * (u - v) + E|
  nlinarith only [hweighted, htriangle]

/-- The Lebesgue outer measure of a bad window is bounded by its diameter. -/
theorem reference_window_volume {ι : Type*} [DecidableEq ι]
    {B : Set ℝ} {s : Finset ι} {d : ι → ℝ} {η : ℝ → ι → ℝ}
    {i : ι} {a h : ℝ} (hi : i ∈ s) (hmax : ∀ j ∈ s, |d j| ≤ |d i|)
    (hpos : 0 < |d i|) (herr : ReferenceError B s η i) :
    volume (referenceWindow B s d η a h) ≤ ENNReal.ofReal (4 * h / |d i|) := by
  calc
    _ ≤ Metric.ediam (referenceWindow B s d η a h) := Real.volume_le_diam _
    _ ≤ _ := by
      apply Metric.ediam_le_iff.mpr
      intro u hu v hv
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      apply (le_div_iff₀ hpos).mpr
      have hlo := reference_secant (a := a) hi hmax herr hu.1 hv.1
      have hu' : |referenceFrequency s d η a u| < h := hu.2
      have hv' : |referenceFrequency s d η a v| < h := hv.2
      have hhi := abs_sub (referenceFrequency s d η a u) (referenceFrequency s d η a v)
      nlinarith only [hlo, hu', hv', hhi]

/-- Countable subadditivity for a family of reference windows. -/
theorem reference_windows_volume {ι κ : Type*} [DecidableEq ι] [Countable κ]
    {B : κ → Set ℝ} {s : κ → Finset ι} {d : κ → ι → ℝ} {η : κ → ℝ → ι → ℝ}
    {i : κ → ι} {a h : κ → ℝ} (hi : ∀ k, i k ∈ s k)
    (hmax : ∀ k j, j ∈ s k → |d k j| ≤ |d k (i k)|)
    (hpos : ∀ k, 0 < |d k (i k)|) (herr : ∀ k, ReferenceError (B k) (s k) (η k) (i k)) :
    volume (⋃ k, referenceWindow (B k) (s k) (d k) (η k) (a k) (h k)) ≤
      ∑' k, ENNReal.ofReal (4 * h k / |d k (i k)|) := by
  calc
    _ ≤ ∑' k, volume (referenceWindow (B k) (s k) (d k) (η k) (a k) (h k)) :=
      measure_iUnion_le _
    _ ≤ _ := ENNReal.tsum_le_tsum fun k => reference_window_volume
      (hi k) (hmax k) (hpos k) (herr k)

end KAMFull
