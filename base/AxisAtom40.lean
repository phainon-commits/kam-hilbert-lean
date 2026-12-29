import AxisTriple40

/-! Elementary factors in pullback order. Keeping the three rotations
separate yields a common derivative majorant linear in their times. -/
noncomputable section
namespace KAMDrift.MatrixNF
open scoped ContDiff

def atom40 (j : Fin 3) (r : ℝ) : Pair25 → Pair25 :=
  ![mix39 r,twist39 r,axisFlow40 r] j

theorem atom40_total (j : Fin 3) (r : ℝ) (x : Pair25) :
    total37 (atom40 j r x) = total37 x := by
  fin_cases j
  · exact mix39_total r x
  · exact twist39_total r x
  · exact axisFlow40_total r x

theorem atom40_cancel (j : Fin 3) (r : ℝ) (x : Pair25) :
    atom40 j r (atom40 j (-r) x) = x := by
  fin_cases j
  · change mix39 r (mix39 (-r) x) = x
    rw [mix39_pair,add_neg_cancel,mix39_zero]
  · change twist39 r (twist39 (-r) x) = x
    rw [twist39_pair,add_neg_cancel,twist39_zero]
  · change axisFlow40 r (axisFlow40 (-r) x) = x
    rw [axisFlow40_pair,add_neg_cancel,axisFlow40_zero]

theorem atom40_cancel' (j : Fin 3) (r : ℝ) (x : Pair25) :
    atom40 j (-r) (atom40 j r x) = x := by
  simpa only [neg_neg] using atom40_cancel j (-r) x

theorem atom40_smooth (j : Fin 3) (r : ℝ) : ContDiff ℝ ω (atom40 j r) := by
  fin_cases j
  · exact mix39_family (contDiff_const (c:=r)) contDiff_id
  · exact twist39_family (contDiff_const (c:=r)) contDiff_id
  · have ht := axisFlow40_smooth.comp ((contDiff_const (c:=r)).prodMk
      (contDiff_id (𝕜:=ℝ) (E:=Pair25) (n:=ω)))
    simp only [Function.comp_def,id_eq] at ht
    exact ht

theorem atom40_symp (j : Fin 3) (r : ℝ) (x u v : Pair25) :
    pairing21 ((-Complex.I) • fderiv ℝ (atom40 j r) x u) (fderiv ℝ (atom40 j r) x v) =
      pairing21 ((-Complex.I) • u) v := by
  fin_cases j
  · have he : step39 0 r = mix39 r := by funext y; rw [step39,twist39_zero]
    have h := symplectic39 0 r x u v
    rw [he] at h
    exact h
  · exact twist39_symplectic r x u v
  · exact axisFlow40_symplectic r x u v

theorem atom40_near (j : Fin 3) (r : ℝ) (x : Pair25) :
    ‖atom40 j r x - x‖ ≤ 16 * |r| * ‖x‖^3 := by
  fin_cases j
  · exact mix39_near r x
  · exact (twist39_near r x).trans (by gcongr; norm_num)
  · exact axisFlow40_near r x

theorem atom40_linear (j : Fin 3) (r : ℝ) (x v : Pair25) :
    ‖fderiv ℝ (atom40 j r) x v - v‖ ≤ 48 * |r| * ‖x‖^2 * ‖v‖ := by
  fin_cases j
  · exact mix39_linear_near r x v
  · exact (twist39_linear_near r x v).trans (by gcongr; norm_num)
  · exact axisFlow40_linear_near r x v

structure Sequence40 where
  j : ℕ → Fin 3
  a : ℕ → ℝ
  c : ℕ → ℝ
  ha : ∀ i, |a i| ≤ c i
  summable : Summable c

private theorem repeat40_sum {c : ℕ → ℝ} (hn : ∀ n, 0 ≤ c n) (hc : Summable c) :
    Summable (fun n : ℕ => c (n / 3)) := by
  have hs : Summable (fun p : ℕ × Fin 3 => c p.1) := by
    refine (summable_prod_of_nonneg fun p => hn _).mpr ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    simpa [tsum_fintype] using hc.mul_left 3
  exact (Nat.divModEquiv 3).summable_iff.mpr hs

def tripleSequence40 (r s t c : ℕ → ℝ) (hr : ∀ n, |r n| ≤ c n)
    (hs : ∀ n, |s n| ≤ c n) (ht : ∀ n, |t n| ≤ c n) (hc : Summable c) : Sequence40 where
  j n := Fin.ofNat 3 n
  a n := ![s (n/3),r (n/3),t (n/3)] (Fin.ofNat 3 n)
  c n := c (n/3)
  ha n := by
    generalize Fin.ofNat 3 n = j
    fin_cases j
    · exact hs _
    · exact hr _
    · exact ht _
  summable := repeat40_sum (fun n => (abs_nonneg _).trans (hr n)) hc

end KAMDrift.MatrixNF
