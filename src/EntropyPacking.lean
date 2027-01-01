import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! Interval packing and the inverse cost of finite sets of Fourier modes. -/

noncomputable section
open scoped BigOperators

namespace KAMEntropy

/-- A finite set with gaps at least `d` uses at least `d` units of interval per gap. -/
theorem finset_card_of_separated (s : Finset ℝ) {lo hi d : ℝ}
    (hinterval : lo ≤ hi) (hrange : ∀ x ∈ s, x ∈ Set.Icc lo hi)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ |x - y|) :
    ((s.card - 1 : ℕ) : ℝ) * d ≤ hi - lo := by
  by_cases hs : 0 < s.card
  · let v : Fin s.card ↪o ℝ := s.orderEmbOfFin rfl
    have hv_mem (i : Fin s.card) : v i ∈ s := s.orderEmbOfFin_mem rfl i
    have hwalk : ∀ (j : ℕ) (hj : j < s.card),
        (j : ℝ) * d ≤ v ⟨j, hj⟩ - v ⟨0, hs⟩ := by
      intro j
      induction j with
      | zero =>
        intro hj
        simp
      | succ j ih =>
        intro hj
        have hj' : j < s.card := (Nat.lt_succ_self j).trans hj
        let i : Fin s.card := ⟨j, hj'⟩
        let i' : Fin s.card := ⟨j.succ, hj⟩
        have hii' : i < i' := Nat.lt_succ_self j
        have hvlt : v i < v i' := v.strictMono hii'
        have hgap : d ≤ v i' - v i := by
          simpa only [abs_of_nonneg (sub_nonneg.mpr hvlt.le)] using
            hsep (v i') (hv_mem i') (v i) (hv_mem i) (ne_of_gt hvlt)
        calc
          (j.succ : ℝ) * d = (j : ℝ) * d + d := by rw [Nat.cast_succ, add_mul, one_mul]
          _ ≤ (v i - v ⟨0, hs⟩) + (v i' - v i) := add_le_add (ih hj') hgap
          _ = v i' - v ⟨0, hs⟩ := by ring
    have hlast : s.card - 1 < s.card := Nat.sub_lt hs (Nat.succ_pos 0)
    have hlo := hrange (v ⟨0, hs⟩) (hv_mem ⟨0, hs⟩)
    have hhi := hrange (v ⟨s.card - 1, hlast⟩) (hv_mem ⟨s.card - 1, hlast⟩)
    exact (hwalk _ hlast).trans (sub_le_sub hhi.2 hlo.1)
  · have hzero : s.card = 0 := le_antisymm (le_of_not_gt hs) (Nat.zero_le _)
    simpa only [hzero, Nat.zero_sub, Nat.cast_zero, zero_mul] using sub_nonneg.mpr hinterval

/-- Positive separation lets a finite set of labels be counted through its real values. -/
theorem label_card_of_separated {α : Type*} (s : Finset α) (f : α → ℝ) {lo hi d : ℝ}
    (hinterval : lo ≤ hi) (hd : 0 < d) (hrange : ∀ x ∈ s, f x ∈ Set.Icc lo hi)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ |f x - f y|) :
    ((s.card - 1 : ℕ) : ℝ) * d ≤ hi - lo := by
  classical
  have hinj : Set.InjOn f (s : Set α) := by
    intro x hx y hy heq
    by_contra hxy
    have h := hsep x hx y hy hxy
    rw [heq, sub_self, abs_zero] at h
    exact (not_le_of_gt hd) h
  have h := finset_card_of_separated (s.image f) (d := d) hinterval
    (hrange := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      exact hrange x hx)
    (hsep := by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      exact hsep x hx y hy (fun hxy => huv (congrArg f hxy)))
  simpa only [Finset.card_image_of_injOn hinj] using h

/-- Interval packing on the symmetric interval of radius `B`. -/
theorem label_card_of_abs_le {α : Type*} (s : Finset α) (f : α → ℝ) {B d : ℝ}
    (hB : 0 ≤ B) (hd : 0 < d) (hrange : ∀ x ∈ s, |f x| ≤ B)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ |f x - f y|) :
    ((s.card - 1 : ℕ) : ℝ) * d ≤ 2 * B := by
  calc
    _ ≤ B - -B := label_card_of_separated s f ((neg_nonpos.mpr hB).trans hB) hd
      (fun x hx => abs_le.mp (hrange x hx)) hsep
    _ = 2 * B := by ring

/-- The real frequency of a mode on a finite set of coordinates. -/
def modeDot {ι : Type*} [Fintype ι] (Ω : ι → ℝ) (k : ι → ℤ) : ℝ :=
  ∑ i, (k i : ℝ) * Ω i

theorem modeDot_sub {ι : Type*} [Fintype ι] (Ω : ι → ℝ) (k l : ι → ℤ) :
    modeDot Ω (k - l) = modeDot Ω k - modeDot Ω l := by
  unfold modeDot
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply, Int.cast_sub, sub_mul]

/-- Differences of modes of cost at most `t` have cost at most `2*t`. -/
theorem mode_card_of_gap {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℤ)) (Ω : ι → ℝ) (L : (ι → ℤ) → ℝ) {t B d : ℝ}
    (hB : 0 ≤ B) (hd : 0 < d) (hs : ∀ k ∈ s, L k ≤ t)
    (htriangle : ∀ k l, L (k - l) ≤ L k + L l)
    (hrange : ∀ k, L k ≤ t → |modeDot Ω k| ≤ B)
    (hgap : ∀ k, k ≠ 0 → L k ≤ 2 * t → d ≤ |modeDot Ω k|) :
    ((s.card - 1 : ℕ) : ℝ) * d ≤ 2 * B := by
  refine label_card_of_abs_le s (modeDot Ω) hB hd (fun k hk => hrange k (hs k hk)) ?_
  intro k hk l hl hkl
  have hcost : L (k - l) ≤ 2 * t := by
    calc
      L (k - l) ≤ L k + L l := htriangle k l
      _ ≤ t + t := add_le_add (hs k hk) (hs l hl)
      _ = 2 * t := (two_mul t).symm
  rw [← modeDot_sub Ω k l]
  exact hgap (k - l) (sub_ne_zero.mpr hkl) hcost

/-- Counting modes bounds any reciprocal upper bound for their nonzero differences. -/
theorem mode_card_of_inverse_bound {ι : Type*} [Fintype ι]
    (s : Finset (ι → ℤ)) (Ω : ι → ℝ) (L : (ι → ℤ) → ℝ) {t B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 < R) (hs : ∀ k ∈ s, L k ≤ t)
    (htriangle : ∀ k l, L (k - l) ≤ L k + L l)
    (hrange : ∀ k, L k ≤ t → |modeDot Ω k| ≤ B)
    (hnz : ∀ k, k ≠ 0 → L k ≤ 2 * t → modeDot Ω k ≠ 0)
    (hcost : ∀ k, k ≠ 0 → L k ≤ 2 * t → |modeDot Ω k|⁻¹ ≤ R) :
    ((s.card - 1 : ℕ) : ℝ) ≤ 2 * B * R := by
  refine (mul_inv_le_iff₀ hR).mp ?_
  refine mode_card_of_gap s Ω L hB (inv_pos.mpr hR) hs htriangle hrange ?_
  intro k hk hLt
  have hkpos : 0 < |modeDot Ω k| := abs_pos.mpr (hnz k hk hLt)
  apply (inv_le_inv₀ hkpos (inv_pos.mpr hR)).mp
  simpa only [inv_inv] using hcost k hk hLt

end KAMEntropy
