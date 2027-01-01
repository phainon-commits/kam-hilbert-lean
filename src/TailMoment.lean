import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Integer power moments of a finite mode and a relative remainder estimate. -/

open scoped BigOperators

namespace KAMPure

/-- The moment of a finite integer combination at the specified power. -/
def tailMoment {ι : Type*} [Fintype ι] (offset coeff : ι → ℤ) (r : ℕ) : ℤ :=
  ∑ i, coeff i * offset i ^ r

theorem exists_nonzero_tail_moment_fin {n : ℕ} (offset coeff : Fin n → ℤ)
    (hoffset : Function.Injective offset) (hcoeff : ∃ i, coeff i ≠ 0) :
    ∃ r < n, tailMoment offset coeff r ≠ 0 := by
  classical
  by_contra h
  have hzero (r : Fin n) : tailMoment offset coeff (r : ℕ) = 0 := by
    by_contra hr
    exact h ⟨(r : ℕ), r.isLt, hr⟩
  have hc : coeff = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hoffset hzero
  obtain ⟨i, hi⟩ := hcoeff
  exact hi (congrFun hc i)

/-- Distinct integer offsets detect a nonzero combination before the support count. -/
theorem exists_nonzero_tail_moment {ι : Type*} [Fintype ι] (offset coeff : ι → ℤ)
    (hoffset : Function.Injective offset) (hcoeff : ∃ i, coeff i ≠ 0) :
    ∃ r < Fintype.card ι, tailMoment offset coeff r ≠ 0 := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨i, hi⟩ := hcoeff
  have hc : ∃ j, (coeff ∘ e.symm) j ≠ 0 := by
    refine ⟨e i, ?_⟩
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi
  obtain ⟨r, hr, hm⟩ := exists_nonzero_tail_moment_fin (offset ∘ e.symm) (coeff ∘ e.symm)
    (hoffset.comp e.symm.injective) hc
  have heq : tailMoment (offset ∘ e.symm) (coeff ∘ e.symm) r = tailMoment offset coeff r :=
    e.symm.sum_comp (fun j => coeff j * offset j ^ r)
  exact ⟨r, hr, heq ▸ hm⟩

/-- The first nonzero moment comes before the support count, and every smaller
moment vanishes. -/
theorem exists_first_nonzero_tail_moment {ι : Type*} [Fintype ι] (offset coeff : ι → ℤ)
    (hoffset : Function.Injective offset) (hcoeff : ∃ i, coeff i ≠ 0) :
    ∃ r < Fintype.card ι, tailMoment offset coeff r ≠ 0 ∧
      ∀ s < r, tailMoment offset coeff s = 0 := by
  obtain ⟨r, hr, hm⟩ := exists_nonzero_tail_moment offset coeff hoffset hcoeff
  have h : ∃ s, tailMoment offset coeff s ≠ 0 := ⟨r, hm⟩
  refine ⟨Nat.find h, (Nat.find_min' h hm).trans_lt hr, Nat.find_spec h, ?_⟩
  intro s hs
  by_contra hn
  exact (Nat.not_le_of_lt hs) (Nat.find_min' h hn)

/-- The finite-support form only assumes distinct offsets on the actual support. -/
theorem exists_first_nonzero_tail_moment_finset {ι : Type*} (s : Finset ι)
    (offset coeff : ι → ℤ) (hoffset : Set.InjOn offset (s : Set ι))
    (hcoeff : ∃ i ∈ s, coeff i ≠ 0) :
    ∃ r < s.card, (∑ i ∈ s, coeff i * offset i ^ r) ≠ 0 ∧
      ∀ m < r, (∑ i ∈ s, coeff i * offset i ^ m) = 0 := by
  classical
  have hf : Function.Injective (fun i : s => offset i) := by
    intro i j hij
    exact Subtype.ext (hoffset i.property j.property hij)
  have hc : ∃ i : s, coeff i ≠ 0 := by
    obtain ⟨i, hi, hne⟩ := hcoeff
    exact ⟨⟨i, hi⟩, hne⟩
  obtain ⟨r, hr, hne, hprev⟩ := exists_first_nonzero_tail_moment
    (fun i : s => offset i) (fun i : s => coeff i) hf hc
  refine ⟨r, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_coe] using hr
  · rw [← Finset.sum_coe_sort s (fun i => coeff i * offset i ^ r)]
    exact hne
  · intro m hm
    rw [← Finset.sum_coe_sort s (fun i => coeff i * offset i ^ m)]
    exact hprev m hm

/-- A remainder bounded by half the leading term leaves a frequency gap at
least half the coefficient times the nonnegative scale. -/
theorem tail_frequency_lower_of_relative_remainder (moment : ℤ)
    (c scale remainder freq : ℝ) (hm : moment ≠ 0) (hscale : 0 ≤ scale)
    (hexp : freq = c * (moment : ℝ) * scale + remainder)
    (hrem : |remainder| ≤ |c * (moment : ℝ) * scale| / 2) :
    |c| / 2 * scale ≤ |freq| := by
  have hcast : ((1 : ℤ) : ℝ) ≤ ((|moment| : ℤ) : ℝ) :=
    Int.cast_le.mpr (Int.one_le_abs hm)
  have hmabs : (1 : ℝ) ≤ |(moment : ℝ)| := by
    simpa only [Int.cast_one, Int.cast_abs] using hcast
  have hbound : |c| * scale ≤ |c * (moment : ℝ) * scale| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hscale]
    have hm' := mul_le_mul_of_nonneg_left hmabs (abs_nonneg c)
    exact mul_le_mul_of_nonneg_right (by simpa only [mul_one] using hm') hscale
  have hlead : freq - remainder = c * (moment : ℝ) * scale := by
    rw [hexp, add_sub_cancel_right]
  have htriangle : |c * (moment : ℝ) * scale| ≤ |freq| + |remainder| := by
    rw [← hlead, sub_eq_add_neg]
    simpa only [abs_neg] using abs_add_le freq (-remainder)
  calc
    |c| / 2 * scale = |c| * scale / 2 := by rw [div_mul_eq_mul_div]
    _ ≤ |c * (moment : ℝ) * scale| / 2 :=
      div_le_div_of_nonneg_right hbound (by norm_num)
    _ ≤ |freq| := by linarith only [htriangle, hrem]

end KAMPure
