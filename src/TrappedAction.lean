import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Trapping for a single perturbed action, with a lower bound on the missed action interval. -/

noncomputable section

open MeasureTheory Set

namespace KAMSharp

/-- The one-mode Hamiltonian, up to an additive constant. Here c is the physical angle cosine. -/
def energy (ε I c : ℝ) : ℝ :=
  (I - 3 / 2) ^ 2 / 2 + ε * Real.sqrt (2 * I) * c

/-- A physical action interval centered at the unperturbed resonance. -/
def trappedWindow (ε : ℝ) : Set ℝ :=
  Icc (3 / 2 - Real.sqrt ε / 2) (3 / 2 + Real.sqrt ε / 2)

theorem trapped_window_subset {ε : ℝ} (hε : ε ≤ 1 / 4) :
    trappedWindow ε ⊆ Icc (1 : ℝ) 2 := by
  have hs : Real.sqrt ε ≤ 1 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith only [hε]⟩
  intro I hI
  exact ⟨by linarith only [hI.1, hs], by linarith only [hI.2, hs]⟩

theorem energy_neg_on_trapped_window {ε I c : ℝ} (hε : 0 < ε) (hεmax : ε ≤ 1 / 4)
    (hI : I ∈ trappedWindow ε) (hc : c ≤ -(1 / 2)) :
    energy ε I c < 0 := by
  have hIone : 1 ≤ I := (trapped_window_subset hεmax hI).1
  have hprod :
      0 ≤ (Real.sqrt ε / 2 - (I - 3 / 2)) * (Real.sqrt ε / 2 + (I - 3 / 2)) :=
    mul_nonneg (by linarith only [hI.2]) (by linarith only [hI.1])
  have hquad : (I - 3 / 2) ^ 2 / 2 ≤ ε / 8 := by
    nlinarith only [hprod, Real.sq_sqrt hε.le]
  have hroot : 1 ≤ Real.sqrt (2 * I) := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * I by linarith only [hIone])
  have hscaled : ε ≤ ε * Real.sqrt (2 * I) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hroot hε.le
  have hmul := mul_le_mul_of_nonneg_left hc
    (mul_nonneg hε.le (Real.sqrt_nonneg (2 * I)))
  have hpert : ε * Real.sqrt (2 * I) * c ≤ -ε / 2 := by
    nlinarith only [hmul, hscaled]
  unfold energy
  linarith only [hquad, hpert, hε]

/-- Negative energy excludes zero action, where the polar angle has no meaning. -/
theorem action_pos_of_energy_neg {ε I c : ℝ} (hI : 0 ≤ I) (hE : energy ε I c < 0) :
    0 < I := by
  by_contra! h
  have hzero : I = 0 := le_antisymm h hI
  norm_num [energy, hzero] at hE

theorem energy_nonneg_of_cos_nonneg {ε I c : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c) :
    0 ≤ energy ε I c :=
  add_nonneg (div_nonneg (sq_nonneg _) (by norm_num))
    (mul_nonneg (mul_nonneg hε (Real.sqrt_nonneg _)) hc)

/-- Every point on the same negative-energy level avoids the angles with nonnegative cosine. -/
theorem cos_neg_of_same_energy {ε I c I' c' : ℝ} (hε : 0 ≤ ε)
    (hE : energy ε I c < 0) (heq : energy ε I' c' = energy ε I c) :
    c' < 0 := by
  by_contra! hc'
  have hE' : energy ε I' c' < 0 := by rwa [heq]
  exact (not_lt_of_ge (energy_nonneg_of_cos_nonneg hε hc')) hE'

theorem volume_trapped_window (ε : ℝ) :
    volume (trappedWindow ε) = ENNReal.ofReal (Real.sqrt ε) := by
  rw [trappedWindow, Real.volume_Icc]
  have hwidth : (3 / 2 + Real.sqrt ε / 2) - (3 / 2 - Real.sqrt ε / 2) = Real.sqrt ε := by
    linarith
  rw [hwidth]

/-- At any fixed physical cosine at most minus one half, any collection of initial
actions with access to a nonnegative cosine on its energy level must miss at least
this much of the unit-length action interval. The bound uses outer measure. -/
theorem volume_missed_ge_sqrt {ε c : ℝ} {A : Set ℝ}
    (hε : 0 < ε) (hεmax : ε ≤ 1 / 4) (hc : c ≤ -(1 / 2))
    (hreach : ∀ I ∈ A, ∃ I' c' : ℝ, 0 ≤ I' ∧ 0 ≤ c' ∧ energy ε I' c' = energy ε I c) :
    ENNReal.ofReal (Real.sqrt ε) ≤ volume (Icc (1 : ℝ) 2 \ A) := by
  rw [← volume_trapped_window ε]
  apply measure_mono
  intro I hI
  refine ⟨trapped_window_subset hεmax hI, ?_⟩
  intro hIA
  obtain ⟨I', c', _, hc', heq⟩ := hreach I hIA
  exact (not_lt_of_ge hc')
    (cos_neg_of_same_energy hε.le (energy_neg_on_trapped_window hε hεmax hI hc) heq)

end KAMSharp
