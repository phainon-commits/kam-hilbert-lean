import WienerBasic40

/-! Countable superposition of Fourier signals.  The flattened series is absolutely
summable before we reindex its evaluations. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ρ σ B C : ℝ} {f g : Frequency d → ℝ}

theorem Wiener40.summable {ι : Type*} {F : ι → Frequency d → ℝ} {A : ι → ℝ}
    (h : ∀ n, Wiener40 ρ (F n) (A n)) (hsum : Summable A) (hr : 0 < ρ)
    (b : Frequency d) : Summable fun n => F n b := by
  apply Summable.of_norm_bounded hsum
  intro n
  rw [Real.norm_eq_abs]
  exact (h n).bound hr b

theorem Wiener40.tsum {ι : Type*} [Countable ι] {F : ι → Frequency d → ℝ} {A : ι → ℝ}
    (h : ∀ n, Wiener40 ρ (F n) (A n)) (hsum : Summable A) (hr : 0 < ρ) :
    Wiener40 ρ (fun b => ∑' n, F n b) (∑' n, A n) := by
  cases isEmpty_or_nonempty ι with
  | inl _ => simpa using wiener40_const d ρ 0
  | inr _ =>
    choose S hs he hc using h
    obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι × ℕ)
    let w (p : ι × ℕ) := |(S p.1).u p.2| * stripWeight ρ ((S p.1).k p.2)
    let T : Signal32 d := ⟨fun i => (S (e i).1).k (e i).2,
      fun i => (S (e i).1).u (e i).2,fun i => (S (e i).1).shift (e i).2⟩
    have hC : Summable (fun n => (S n).cost ρ) :=
      hsum.of_nonneg_of_le (fun n => (S n).cost_nonneg ρ) hc
    have hw : Summable w :=
      (summable_prod_of_nonneg (f:=w)
        (fun p => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)).mpr
          ⟨fun n => (hs n).weighted.summable,hC⟩
    have hT : T.Good ρ := e.summable_iff.mpr hw
    refine ⟨T,hT,?_,?_⟩
    · intro b
      let v := fun p : ι × ℕ => (S p.1).wave p.2 (base25 b)
      have hv : Summable v := (e.summable_iff (f:=v)).mp (hT.wave_sum hr (base25 b))
      calc T.val (base25 b)
        _ = ∑' p, v p := e.tsum_eq v
        _ = ∑' (n) (j), v (n,j) := hv.tsum_prod
        _ = ∑' n, F n b := tsum_congr fun n => he n b
    · exact ((e.tsum_eq w).trans hw.tsum_prod).le.trans (hC.tsum_le_tsum hc hsum)

theorem Wiener40.add (hf : Wiener40 ρ f B) (hg : Wiener40 ρ g C) (hr : 0 < ρ) :
    Wiener40 ρ (fun b => f b + g b) (B + C) := by
  let F (i : Bool) := if i then g else f
  let A (i : Bool) := if i then C else B
  have h : ∀ i, Wiener40 ρ (F i) (A i) := by
    intro i
    cases i
    · exact hf
    · exact hg
  simpa only [tsum_bool,F,A,if_true,Bool.false_eq_true,if_false] using
    Wiener40.tsum h (hasSum_fintype A).summable hr

theorem Wiener40.sub (hf : Wiener40 ρ f B) (hg : Wiener40 ρ g C) (hr : 0 < ρ) :
    Wiener40 ρ (fun b => f b - g b) (B + C) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg hr

end KAMDrift.MatrixNF

