import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

/-! Transfer a frequency-label measure bound to a physical interval. -/

open MeasureTheory Set

namespace KAMDrift.MatrixNF

/-- A displacement bound loses at most `M` at each endpoint. The exceptional labels
contribute at most their outer measure times the Lipschitz constant. -/
theorem label_transfer (a b : ℝ) {S : Set ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hclose : ∀ x ∈ Icc a b ∩ S, |f x - x| ≤ M)
    (hlip : ∀ x ∈ Icc a b ∩ S, ∀ y ∈ Icc a b ∩ S, |f x - f y| ≤ 2 * |x - y|) :
    volume (Icc a b \ f '' (Icc a b ∩ S)) ≤ ENNReal.ofReal (2 * M) + 2 * volume (Sᶜ) := by
  classical
  have hLipschitz : LipschitzOnWith 2 f (Icc a b ∩ S) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Real.dist_eq, NNReal.coe_two] using hlip x hx y hy
  obtain ⟨F, hF, hEq⟩ := hLipschitz.extend_real
  let g (x : ℝ) : ℝ := min (max (x - M) (F x)) (x + M)
  have hshift (c : ℝ) : LipschitzWith 2 (fun x : ℝ => x + c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hx : |x - y| ≤ 2 * |x - y| := by linarith only [abs_nonneg (x - y)]
    simpa only [Real.dist_eq, add_sub_add_right_eq_sub, NNReal.coe_two] using hx
  have hsub : LipschitzWith 2 (fun x : ℝ => x - M) := by
    simpa only [sub_eq_add_neg] using hshift (-M)
  have hg : LipschitzWith 2 g := by
    simpa only [g, max_self] using (hsub.max hF).min (hshift M)
  have hgLower (x : ℝ) : x - M ≤ g x :=
    le_min (le_max_left _ _) (by linarith only [hM])
  have hgUpper (x : ℝ) : g x ≤ x + M := min_le_right _ _
  have hgEq : EqOn g f (Icc a b ∩ S) := by
    intro x hx
    have h := abs_le.mp (hclose x hx)
    have hlow : x - M ≤ f x := by linarith only [h.1]
    have hhigh : f x ≤ x + M := by linarith only [h.2]
    dsimp [g]
    rw [← hEq hx, max_eq_right hlow, min_eq_left hhigh]
  have hcover : Icc a b \ f '' (Icc a b ∩ S) ⊆
      (Icc a (a + M) ∪ Icc (b - M) b) ∪ g '' Sᶜ := by
    intro y hy
    by_cases hleft : y ≤ a + M
    · exact Or.inl (Or.inl ⟨hy.1.1, hleft⟩)
    by_cases hright : b - M ≤ y
    · exact Or.inl (Or.inr ⟨hright, hy.1.2⟩)
    have hy' : y ∈ Icc (g a) (g b) :=
      ⟨(hgUpper a).trans (le_of_lt (lt_of_not_ge hleft)),
        (le_of_lt (lt_of_not_ge hright)).trans (hgLower b)⟩
    obtain ⟨x, hx, hxy⟩ :=
      intermediate_value_Icc (hy.1.1.trans hy.1.2) hg.continuous.continuousOn hy'
    refine Or.inr ⟨x, ?_, hxy⟩
    intro hxS
    exact hy.2 ⟨x, ⟨hx, hxS⟩, (hgEq ⟨hx,hxS⟩).symm.trans hxy⟩
  have hImage : volume (g '' Sᶜ) ≤ 2 * volume (Sᶜ) := by
    simpa only [hausdorffMeasure_real, ENNReal.rpow_one, ENNReal.coe_two] using
      hg.hausdorffMeasure_image_le (d := 1) zero_le_one (Sᶜ)
  have hEnds : volume (Icc a (a + M)) + volume (Icc (b - M) b) =
      ENNReal.ofReal (2 * M) := by
    have hleft : a + M - a = M := by linarith
    have hright : b - (b - M) = M := by linarith
    simp only [Real.volume_Icc, hleft, hright, two_mul, ENNReal.ofReal_add hM hM]
  calc
    volume (Icc a b \ f '' (Icc a b ∩ S)) ≤
        volume ((Icc a (a + M) ∪ Icc (b - M) b) ∪ g '' Sᶜ) := measure_mono hcover
    _ ≤ volume (Icc a (a + M) ∪ Icc (b - M) b) + volume (g '' Sᶜ) := measure_union_le _ _
    _ ≤ (volume (Icc a (a + M)) + volume (Icc (b - M) b)) + 2 * volume (Sᶜ) :=
      add_le_add (measure_union_le _ _) hImage
    _ = _ := by rw [hEnds]

end KAMDrift.MatrixNF
