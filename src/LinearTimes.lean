import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exceptional times for the quadratic sequence of edge phases. -/

noncomputable section

namespace KAMPure

/-- The phase of the edge at physical position j. -/
def linearEdgePhase (h t : ℝ) (j : ℕ) : ℝ :=
  ((j : ℝ) ^ 2 + (j : ℝ) + h) * t

/-- Membership in the integer multiples of pi. -/
def linearPiMultiple (x : ℝ) : Prop :=
  ∃ m : ℤ, (m : ℝ) * Real.pi = x

private theorem linear_edge_even (j : ℕ) :
    ∃ n : ℕ, (j : ℝ) ^ 2 + (j : ℝ) = 2 * (n : ℝ) := by
  obtain ⟨n, hn⟩ := Nat.even_mul_succ_self j
  have hc : (j : ℝ) * ((j : ℝ) + 1) = (n : ℝ) + (n : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      congrArg (fun a : ℕ => (a : ℝ)) hn
  refine ⟨n, ?_⟩
  calc
    (j : ℝ) ^ 2 + (j : ℝ) = (j : ℝ) * ((j : ℝ) + 1) := by ring
    _ = (n : ℝ) + (n : ℝ) := hc
    _ = 2 * (n : ℝ) := by ring

/-- The three first edges recover the two integer constraints, which then force
the sine of every edge to vanish. -/
theorem linear_all_edges_zero_iff (h t : ℝ) :
    (∀ j : ℕ, 1 ≤ j → Real.sin (linearEdgePhase h t j) = 0) ↔
      linearPiMultiple (2 * t) ∧ linearPiMultiple (h * t) := by
  constructor
  · intro hall
    obtain ⟨a, ha⟩ := Real.sin_eq_zero_iff.mp (hall 1 (by decide))
    obtain ⟨b, hb⟩ := Real.sin_eq_zero_iff.mp (hall 2 (by decide))
    obtain ⟨c, hc⟩ := Real.sin_eq_zero_iff.mp (hall 3 (by decide))
    norm_num [linearEdgePhase] at ha hb hc
    let m : ℤ := c - 2 * b + a
    have hm : (m : ℝ) * Real.pi = 2 * t := by
      calc
        _ = (c : ℝ) * Real.pi - 2 * ((b : ℝ) * Real.pi) + (a : ℝ) * Real.pi := by
          simp only [m, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
          ring
        _ = _ := by rw [hc, hb, ha]; ring
    refine ⟨⟨m, hm⟩, ⟨a - m, ?_⟩⟩
    rw [Int.cast_sub, sub_mul, ha, hm]
    ring
  · rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ j _
    obtain ⟨n, hn⟩ := linear_edge_even j
    apply Real.sin_eq_zero_iff.mpr
    refine ⟨(n : ℤ) * m + k, ?_⟩
    calc
      _ = (n : ℝ) * ((m : ℝ) * Real.pi) + (k : ℝ) * Real.pi := by
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
        ring
      _ = _ := by
        rw [hm, hk, linearEdgePhase, hn]
        ring

theorem linear_time_eq_zero_of_irrational {h t : ℝ} (hirr : Irrational h)
    (hall : ∀ j : ℕ, 1 ≤ j → Real.sin (linearEdgePhase h t j) = 0) : t = 0 := by
  by_contra ht
  obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := (linear_all_edges_zero_iff h t).mp hall
  have hm0 : m ≠ 0 := by
    intro hzero
    have hh : 2 * t = 0 := by simpa only [hzero, Int.cast_zero, zero_mul] using hm.symm
    exact ht ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hratio : h = (((2 * k : ℤ) : ℝ) / (m : ℝ)) := by
    apply (eq_div_iff hmR).mpr
    apply mul_right_cancel₀ Real.pi_ne_zero
    calc
      (h * (m : ℝ)) * Real.pi = h * ((m : ℝ) * Real.pi) := by ring
      _ = 2 * (h * t) := by rw [hm]; ring
      _ = _ := by
        rw [← hk, Int.cast_mul, Int.cast_ofNat]
        ring
  exact hirr.ne_rational (2 * k) m hratio

theorem linear_all_edges_zero_iff_of_irrational {h t : ℝ} (hirr : Irrational h) :
    (∀ j : ℕ, 1 ≤ j → Real.sin (linearEdgePhase h t j) = 0) ↔ t = 0 := by
  refine ⟨linear_time_eq_zero_of_irrational hirr, ?_⟩
  intro ht j _
  simp [linearEdgePhase, ht]

theorem linear_exists_nonzero_time_of_rational {h : ℝ} (hrat : ¬ Irrational h) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ j : ℕ, 1 ≤ j → Real.sin (linearEdgePhase h t j) = 0 := by
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hrat
  let t : ℝ := (q.den : ℝ) * Real.pi
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  refine ⟨t, mul_ne_zero hden Real.pi_ne_zero, (linear_all_edges_zero_iff h t).mpr ?_⟩
  constructor
  · refine ⟨2 * (q.den : ℤ), ?_⟩
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, t]
    ring
  · refine ⟨q.num, ?_⟩
    have hq' : h = (q.num : ℝ) / (q.den : ℝ) := by rw [hq, Rat.cast_def]
    have hprod := (eq_div_iff hden).mp hq'
    calc
      (q.num : ℝ) * Real.pi = (h * (q.den : ℝ)) * Real.pi := by rw [hprod]
      _ = h * t := by dsimp [t]; ring

theorem linear_exists_nonzero_time_iff (h : ℝ) :
    (∃ t : ℝ, t ≠ 0 ∧ ∀ j : ℕ, 1 ≤ j → Real.sin (linearEdgePhase h t j) = 0) ↔
      ¬ Irrational h := by
  refine ⟨?_, linear_exists_nonzero_time_of_rational⟩
  rintro ⟨t, ht, hall⟩ hirr
  exact ht (linear_time_eq_zero_of_irrational hirr hall)

/-- At an integer multiple of pi the position-dependent phase is a whole period. -/
theorem linear_edge_sin_int_mul_pi (h : ℝ) (m : ℤ) (j : ℕ) :
    Real.sin (linearEdgePhase h ((m : ℝ) * Real.pi) j) =
      Real.sin ((m : ℝ) * Real.pi * h) := by
  obtain ⟨n, hn⟩ := linear_edge_even j
  have hp : linearEdgePhase h ((m : ℝ) * Real.pi) j =
      (m : ℝ) * Real.pi * h + ((m * (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [linearEdgePhase, hn, Int.cast_mul, Int.cast_natCast]
    ring
  rw [hp, Real.sin_add_int_mul_two_pi]

theorem linear_edge_abs_sin_int_mul_pi (h : ℝ) (m : ℤ) (j : ℕ) :
    |Real.sin (linearEdgePhase h ((m : ℝ) * Real.pi) j)| =
      |Real.sin ((m : ℝ) * Real.pi * h)| :=
  congrArg abs (linear_edge_sin_int_mul_pi h m j)

end KAMPure
