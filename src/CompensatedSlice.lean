import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Area bounds for bad windows along lines of constant coordinate sum. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace KAMFull

/-- The sum coordinate and the first coordinate. -/
def compensatedCoordinates (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2, p.1)

/-- The original point corresponding to a sum coordinate and a first coordinate. -/
def compensatedPoint (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, p.1 - p.2)

/-- The forward change of variables is a shear followed by a swap. -/
theorem measurePreserving_compensatedCoordinates :
    MeasurePreserving compensatedCoordinates volume volume := by
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).comp
    (measurePreserving_prod_add (volume : Measure ℝ) (volume : Measure ℝ))

/-- The inverse change of variables preserves product Lebesgue measure. -/
theorem measurePreserving_compensatedPoint :
    MeasurePreserving compensatedPoint volume volume := by
  exact measurePreserving_prod_sub_swap (volume : Measure ℝ) (volume : Measure ℝ)

/-- A measurable set of bounded slice diameter has area at most the
length of its sum-coordinate range times the slice-diameter bound. -/
theorem compensated_slice_volume {S : Set (ℝ × ℝ)} {u v D : ℝ}
    (hS : MeasurableSet S) (hD : 0 ≤ D)
    (hr : ∀ p ∈ S, p.1 + p.2 ∈ Icc u v)
    (hdiam : ∀ p ∈ S, ∀ q ∈ S, p.1 + p.2 = q.1 + q.2 → |p.1 - q.1| ≤ D) :
    volume S ≤ ENNReal.ofReal ((v - u) * D) := by
  classical
  let A : Set (ℝ × ℝ) := compensatedPoint ⁻¹' S
  have hA : MeasurableSet A := hS.preimage measurePreserving_compensatedPoint.measurable
  have hpoint (r : ℝ) :
      (volume : Measure ℝ) (Prod.mk r ⁻¹' A) ≤
        (Icc u v).indicator (fun _ => ENNReal.ofReal D) r := by
    by_cases hmem : r ∈ Icc u v
    · rw [Set.indicator_of_mem hmem]
      calc
        _ ≤ Metric.ediam (Prod.mk r ⁻¹' A) := Real.volume_le_diam _
        _ ≤ _ := by
          apply Metric.ediam_le_iff.mpr
          intro s hs t ht
          rw [edist_dist, Real.dist_eq]
          apply ENNReal.ofReal_le_ofReal
          exact hdiam (s, r - s) hs (t, r - t) ht (by
            change s + (r - s) = t + (r - t)
            ring)
    · have hempty : (Prod.mk r ⁻¹' A) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro s hs
        have hs' : (s, r - s) ∈ S := hs
        have hsum := hr (s, r - s) hs'
        exact hmem ⟨by linarith only [hsum.1], by linarith only [hsum.2]⟩
      simp [hempty, hmem]
  calc
    volume S = volume A :=
      (measurePreserving_compensatedPoint.measure_preimage hS.nullMeasurableSet).symm
    _ = ∫⁻ r : ℝ, (volume : Measure ℝ) (Prod.mk r ⁻¹' A) := by
      rw [Measure.volume_eq_prod, Measure.prod_apply hA]
    _ ≤ ∫⁻ r : ℝ, (Icc u v).indicator (fun _ => ENNReal.ofReal D) r :=
      lintegral_mono hpoint
    _ = ENNReal.ofReal ((v - u) * D) := by
      rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
        ENNReal.ofReal_mul' hD, mul_comm (ENNReal.ofReal D)]

/-- In a rectangle with side lengths a and b, the sum coordinate ranges
over an interval of length a + b. -/
theorem compensated_rectangle_volume {S : Set (ℝ × ℝ)} {x y a b D : ℝ}
    (hS : MeasurableSet S) (hD : 0 ≤ D)
    (hbox : S ⊆ Icc x (x + a) ×ˢ Icc y (y + b))
    (hdiam : ∀ p ∈ S, ∀ q ∈ S, p.1 + p.2 = q.1 + q.2 → |p.1 - q.1| ≤ D) :
    volume S ≤ ENNReal.ofReal ((a + b) * D) := by
  have hr : ∀ p ∈ S, p.1 + p.2 ∈ Icc (x + y) ((x + a) + (y + b)) := by
    intro p hp
    have hm := hbox hp
    exact ⟨add_le_add hm.1.1 hm.2.1, add_le_add hm.1.2 hm.2.2⟩
  have hw : ((x + a) + (y + b)) - (x + y) = a + b := by ring
  simpa only [hw] using compensated_slice_volume hS hD hr hdiam

/-- A frequency window with half the reference slope along each
constant-sum slice has area at most the rectangle sum-width times
the window diameter. -/
theorem compensated_window_volume {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {x y a b k h : ℝ} (hS : MeasurableSet S)
    (hbox : S ⊆ Icc x (x + a) ×ˢ Icc y (y + b))
    (hk : 0 < |k|) (hh : 0 ≤ h) (hsmall : ∀ p ∈ S, |f p| < h)
    (hsecant : ∀ p ∈ S, ∀ q ∈ S, p.1 + p.2 = q.1 + q.2 →
      (|k| / 2) * |p.1 - q.1| ≤ |f p - f q|) :
    volume S ≤ ENNReal.ofReal ((a + b) * (4 * h / |k|)) := by
  have hD : 0 ≤ 4 * h / |k| := div_nonneg (by linarith only [hh]) hk.le
  apply compensated_rectangle_volume hS hD hbox
  intro p hp q hq hsum
  apply (le_div_iff₀ hk).mpr
  have hlo := hsecant p hp q hq hsum
  have hhi := abs_sub (f p) (f q)
  have hp' := hsmall p hp
  have hq' := hsmall q hq
  nlinarith only [hlo, hhi, hp', hq']

/-- The signed reference approximation on equal-sum slices implies
the half-slope hypothesis used by the area bound. -/
theorem compensated_window_volume_of_error {S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {x y a b k h : ℝ} (hS : MeasurableSet S)
    (hbox : S ⊆ Icc x (x + a) ×ˢ Icc y (y + b))
    (hk : 0 < |k|) (hh : 0 ≤ h) (hsmall : ∀ p ∈ S, |f p| < h)
    (herr : ∀ p ∈ S, ∀ q ∈ S, p.1 + p.2 = q.1 + q.2 →
      |f p - f q - k * (p.1 - q.1)| ≤ (|k| / 2) * |p.1 - q.1|) :
    volume S ≤ ENNReal.ofReal ((a + b) * (4 * h / |k|)) := by
  apply compensated_window_volume hS hbox hk hh hsmall
  intro p hp q hq hsum
  have ht : |k| * |p.1 - q.1| ≤ |f p - f q| + |f p - f q - k * (p.1 - q.1)| := by
    have htriangle := abs_sub (f p - f q) (f p - f q - k * (p.1 - q.1))
    rwa [sub_sub_cancel, abs_mul] at htriangle
  have he := herr p hp q hq hsum
  nlinarith only [ht, he]

end KAMFull
