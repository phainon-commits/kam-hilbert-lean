import EndpointDivisor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Spectral gaps and individual Melnikov windows on a restricted parameter set. -/
noncomputable section
open MeasureTheory Set

namespace KAMEndpoint

structure SpectralCorrection (w : ℕ → ℝ) (c : ℝ) (B : Set ℝ)
    (d : ℕ → ℝ → ℝ) : Prop where
  value : ∀ i {α}, α ∈ B → |d i α| ≤ (c/8)*w i
  secant : ∀ i {α β}, α ∈ B → β ∈ B → |d i α-d i β| ≤ (c/8)*w i*|α-β|

def shiftedEigenvalue (a : ℕ → ℝ) (d : ℕ → ℝ → ℝ) (i : ℕ) (α : ℝ) : ℝ :=
  α*a i + d i α

def melnikovWindow (B : Set ℝ) (a : ℕ → ℝ) (d : ℕ → ℝ → ℝ)
    (ω r : ℝ) (i j : ℕ) : Set ℝ :=
  {α ∈ B | |ω - shiftedEigenvalue a d i α + shiftedEigenvalue a d j α| < r}

private theorem abs_add_lower (x y : ℝ) : |x| - |y| ≤ |x+y| := by
  have h := abs_sub (x+y) y
  rw [show x+y-y = x by ring] at h
  linarith only [h]

private theorem max_weight_gap {a w : ℕ → ℝ} {c : ℝ} {i j : ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i) (hgap : GapCondition a w c)
    (hij : i ≠ j) : c*max (w i) (w j) ≤ |a i-a j| := by
  have hW : 0 ≤ max (w i) (w j) := zero_le_one.trans ((hw₁ i).trans (le_max_left _ _))
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (one_le_indexDistance hij) hc.le) hW
  have h' : c*max (w i) (w j) ≤ c*indexDistance i j*max (w i) (w j) := by
    simpa only [mul_one] using h
  exact h'.trans (absolute_gap hw hgap i j)

theorem shiftedEigenvalue_gap {a w : ℕ → ℝ} {d : ℕ → ℝ → ℝ} {c α : ℝ}
    {B : Set ℝ} {i j : ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i) (hgap : GapCondition a w c)
    (hd : SpectralCorrection w c B d) (hα : α ∈ B) (hα₁ : 1 ≤ α) (hij : i ≠ j) :
    (c/2)*max (w i) (w j) ≤ |shiftedEigenvalue a d i α - shiftedEigenvalue a d j α| := by
  let W := max (w i) (w j)
  have hW : 0 ≤ W := zero_le_one.trans ((hw₁ i).trans (le_max_left _ _))
  have hc₈ : 0 ≤ c/8 := div_nonneg hc.le (by norm_num)
  have hi := mul_le_mul_of_nonneg_left (le_max_left (w i) (w j)) hc₈
  have hj := mul_le_mul_of_nonneg_left (le_max_right (w i) (w j)) hc₈
  have herr : |d i α-d j α| ≤ (c/4)*W := by
    have ht := abs_sub (d i α) (d j α)
    have hu := (hd.value i hα).trans hi
    have hv := (hd.value j hα).trans hj
    change |d i α-d j α| ≤ (c/4)*max (w i) (w j)
    nlinarith only [ht, hu, hv]
  have hlin : c*W ≤ |α*(a i-a j)| := by
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hα₁)]
    exact (max_weight_gap hc hw hw₁ hgap hij).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hα₁ (abs_nonneg (a i-a j)))
  have he : shiftedEigenvalue a d i α - shiftedEigenvalue a d j α =
      α*(a i-a j) + (d i α-d j α) := by
    unfold shiftedEigenvalue
    ring
  rw [he]
  change (c/2)*W ≤ _
  have hlower := abs_add_lower (α*(a i-a j)) (d i α-d j α)
  nlinarith only [hlin, herr, hlower, mul_nonneg hc.le hW]

/-- Two-point transversality on the actual parameter set. -/
theorem shiftedEigenvalue_gap_secant {a w : ℕ → ℝ} {d : ℕ → ℝ → ℝ} {c α β : ℝ}
    {B : Set ℝ} {i j : ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i) (hgap : GapCondition a w c)
    (hd : SpectralCorrection w c B d) (hα : α ∈ B) (hβ : β ∈ B) (hij : i ≠ j) :
    (c/2)*max (w i) (w j)*|α-β| ≤
      |(shiftedEigenvalue a d i α-shiftedEigenvalue a d j α) -
        (shiftedEigenvalue a d i β-shiftedEigenvalue a d j β)| := by
  let W := max (w i) (w j)
  let e := (d i α-d i β) - (d j α-d j β)
  have hW : 0 ≤ W := zero_le_one.trans ((hw₁ i).trans (le_max_left _ _))
  have hc₈ : 0 ≤ c/8 := div_nonneg hc.le (by norm_num)
  have hi := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left (w i) (w j)) hc₈) (abs_nonneg (α-β))
  have hj := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right (w i) (w j)) hc₈) (abs_nonneg (α-β))
  have herr : |e| ≤ (c/4)*W*|α-β| := by
    have ht := abs_sub (d i α-d i β) (d j α-d j β)
    have hu := (hd.secant i hα hβ).trans hi
    have hv := (hd.secant j hα hβ).trans hj
    change |(d i α-d i β) - (d j α-d j β)| ≤ (c/4)*max (w i) (w j)*|α-β|
    nlinarith only [ht, hu, hv]
  have hlin : c*W*|α-β| ≤ |(α-β)*(a i-a j)| := by
    rw [abs_mul, mul_comm |α-β|]
    exact mul_le_mul_of_nonneg_right (max_weight_gap hc hw hw₁ hgap hij) (abs_nonneg _)
  have he : (shiftedEigenvalue a d i α-shiftedEigenvalue a d j α) -
      (shiftedEigenvalue a d i β-shiftedEigenvalue a d j β) = (α-β)*(a i-a j) + e := by
    unfold shiftedEigenvalue
    dsimp [e]
    ring
  rw [he]
  change (c/2)*W*|α-β| ≤ _
  have hlower := abs_add_lower ((α-β)*(a i-a j)) e
  nlinarith only [hlin, herr, hlower, mul_nonneg (mul_nonneg hc.le hW) (abs_nonneg (α-β))]

theorem melnikov_window_weight_bound {a w : ℕ → ℝ} {d : ℕ → ℝ → ℝ}
    {c α ω r : ℝ} {B : Set ℝ} {i j : ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i) (hgap : GapCondition a w c)
    (hd : SpectralCorrection w c B d) (hB : ∀ α ∈ B, 1 ≤ α) (hij : i ≠ j)
    (hr : r ≤ c/4) (hα : α ∈ melnikovWindow B a d ω r i j) :
    max (w i) (w j) ≤ 4*|ω|/c := by
  have hlo := shiftedEigenvalue_gap hc hw hw₁ hgap hd hα.1 (hB α hα.1) hij
  have hW : 1 ≤ max (w i) (w j) := (hw₁ i).trans (le_max_left _ _)
  have hW₁ := mul_le_mul_of_nonneg_left hW (div_nonneg hc.le (by norm_num : (0 : ℝ) ≤ 4))
  have ht := abs_sub ω (ω-shiftedEigenvalue a d i α+shiftedEigenvalue a d j α)
  rw [show ω-(ω-shiftedEigenvalue a d i α+shiftedEigenvalue a d j α) =
    shiftedEigenvalue a d i α-shiftedEigenvalue a d j α by ring] at ht
  have hres : |ω-shiftedEigenvalue a d i α+shiftedEigenvalue a d j α| < r := hα.2
  apply (le_div_iff₀ hc).2
  nlinarith only [hlo, hW₁, ht, hres, hr]

theorem melnikov_window_diameter {a w : ℕ → ℝ} {d : ℕ → ℝ → ℝ}
    {c α β ω r : ℝ} {B : Set ℝ} {i j : ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i) (hgap : GapCondition a w c)
    (hd : SpectralCorrection w c B d) (hij : i ≠ j)
    (hα : α ∈ melnikovWindow B a d ω r i j) (hβ : β ∈ melnikovWindow B a d ω r i j) :
    |α-β| ≤ 4*r/c := by
  let D (t : ℝ) := shiftedEigenvalue a d i t - shiftedEigenvalue a d j t
  have hα' : |ω-D α| < r := by
    rw [show ω-D α = ω-shiftedEigenvalue a d i α+shiftedEigenvalue a d j α by
      dsimp [D]
      ring]
    exact hα.2
  have hβ' : |ω-D β| < r := by
    rw [show ω-D β = ω-shiftedEigenvalue a d i β+shiftedEigenvalue a d j β by
      dsimp [D]
      ring]
    exact hβ.2
  have hlo : (c/2)*max (w i) (w j)*|α-β| ≤ |D α-D β| :=
    shiftedEigenvalue_gap_secant hc hw hw₁ hgap hd hα.1 hβ.1 hij
  have ht := abs_sub (ω-D β) (ω-D α)
  rw [show (ω-D β)-(ω-D α) = D α-D β by ring] at ht
  have hW : 1 ≤ max (w i) (w j) := (hw₁ i).trans (le_max_left _ _)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hW (div_nonneg hc.le (by norm_num : (0 : ℝ) ≤ 2)))
    (abs_nonneg (α-β))
  apply (le_div_iff₀ hc).2
  nlinarith only [hlo, ht, hα', hβ', hm]

/-- Lebesgue outer measure of one window, with no regularity assumptions on the parameter set. -/
theorem melnikov_window_volume {a w : ℕ → ℝ} {d : ℕ → ℝ → ℝ}
    {c ω r : ℝ} {B : Set ℝ} {i j : ℕ}
    (hc : 0 < c) (hw : Monotone w) (hw₁ : ∀ i, 1 ≤ w i) (hgap : GapCondition a w c)
    (hd : SpectralCorrection w c B d) (hij : i ≠ j) :
    volume (melnikovWindow B a d ω r i j) ≤ ENNReal.ofReal (8*r/c) := by
  by_cases hn : (melnikovWindow B a d ω r i j).Nonempty
  · obtain ⟨α₀, hα₀⟩ := hn
    have hsub : melnikovWindow B a d ω r i j ⊆ Icc (α₀-4*r/c) (α₀+4*r/c) := by
      intro α hα
      have h := abs_le.mp (melnikov_window_diameter hc hw hw₁ hgap hd hij hα hα₀)
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
    calc
      _ ≤ volume (Icc (α₀-4*r/c) (α₀+4*r/c)) := measure_mono hsub
      _ = _ := by
        rw [Real.volume_Icc, show (α₀+4*r/c)-(α₀-4*r/c) = 8*r/c by ring]
  · have he : melnikovWindow B a d ω r i j = ∅ := by
      ext α
      constructor
      · intro hα
        exact (hn ⟨α, hα⟩).elim
      · simp
    rw [he, measure_empty]
    exact zero_le _

end KAMEndpoint
