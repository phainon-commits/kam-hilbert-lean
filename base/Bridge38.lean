import Side38
import Shift38

/-! Relate the augmented scalar equation to the shifted inverses and
control the loss of a second frequency selection along the action line. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor MeasureTheory
variable {d : ℕ} {γ ρ δ ε : ℝ} {ω : Frequency d}

theorem Free18.safe38 (h : Free18 (add38 ω δ) γ 6) : Safe38 ω δ γ := by
  intro j hj k
  have ht (i : ℤ) (hi : i = 1 ∨ i = -1) : 3*γ ≤ |divisor38 k ω δ (i:ℝ)| * (length₁ k + 1)^6 := by
    let S := tone37 k 0
    have ha := h _ (S.side38_ne (j:=i) (by omega) 0)
    have he : |(i:ℝ)| = 1 := by rcases hi with rfl | rfl <;> simp
    rw [S.side38_mode,S.side38_length,he] at ha
    norm_num at ha
    exact ha
  rcases sq_eq_one_iff.mp hj with rfl | rfl
  · simpa using ht 1 (Or.inl rfl)
  · simpa using ht (-1) (Or.inr rfl)

theorem Signal32.sidePrim38_factor (S : Signal32 d) (ω : Frequency d) (δ : ℝ) (j : ℤ) :
    S.sidePrim38 j ω δ = ((S.div38 ω δ (j:ℝ) 1).quad38).side38 j := by
  have he : ∀ i, mode ((S.side38 j).k i) (add38 ω δ) = divisor38 (S.k i) ω δ (j:ℝ) :=
    fun i => S.side38_mode j i ω δ
  simp only [sidePrim38,primitive37,he,div38,quad38,pow_one]
  rfl

theorem line38_inter_le {X : Type} [MeasurableSpace X] (μ : Measure X) (D A B : Set X) :
    μ (D \ (A ∩ B)) ≤ μ (D \ A) + μ (D \ B) := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  by_cases ha : x ∈ A
  · exact Or.inr ⟨hx.1,fun hb => hx.2 ⟨ha,hb⟩⟩
  exact Or.inl ⟨hx.1,ha⟩

theorem Region21.refine38 {S : Set (Frequency 2)} {J : Set (Frequency 2 × Frequency 2)}
    {K : Set (Frequency 2 × ℝ)} (hR : Region21 S (1/100) J K) (hc : IsCompact S)
    (hg : 0 < γ) (hw : ∀ ω ∈ S, Free18 ω γ 6) (he : 0 < ε) (ht : ε < 99/100) :
    ∃ (a : ℝ) (L : Set (Frequency 2 × ℝ)), 0 < a ∧ L ⊆ K ∧ Region21 S (1/100 + ε) J L ∧
      ∀ p ∈ L, Free18 (add38 p.1 (gap21 (same21 p.2))) a 6 ∧ Safe38 p.1 (gap21 (same21 p.2)) a := by
  have hS : 0 < volume S := by
    have h := hR.linePositive.trans_le (measure_mono hR.line)
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc] at h
    norm_num at h
    exact h
  obtain ⟨δ,U,hd,_,hu,hL,hf,hG⟩ := common_line21 (t:=5)
    (ξ := fun _ : Unit => fun _ : Frequency 2 => (0 : Frequency 2)) hc hg
    (fun _ => continuousOn_const) (fun x hx => line_loss21 (by norm_num)
      (by norm_num; exact hw x hx)) ε he
  have hAdd : ENNReal.ofReal (1/100 + ε) =
      ENNReal.ofReal (1/100) + ENNReal.ofReal ε := ENNReal.ofReal_add (by norm_num) he.le
  have hloss : volume ((S ×ˢ Set.Icc (1:ℝ) 2) \ (K ∩ U)) ≤ volume S * ENNReal.ofReal (1/100+ε) := by
    rw [hAdd,mul_add]
    exact (line38_inter_le _ _ _ _).trans (add_le_add hR.lineLoss hL)
  have hm : ENNReal.ofReal (1/100) ≤ ENNReal.ofReal (1/100 + ε) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨δ () / 64,K ∩ U,div_pos (hd ()).1 (by norm_num),Set.inter_subset_left,?_,?_⟩
  · refine ⟨hR.square,hR.compact,hR.positive,hR.loss.trans (mul_le_mul_right hm _),
      fun x hx => (hR.sections x hx).trans hm,fun _ hp => hR.line hp.1,
      hR.lineCompact.inter_right hu.isClosed,product_pos_line21 hc hS (by linarith) hloss,
      hloss,?_,fun p hp => hR.includes p hp.1⟩
    intro x hx
    rw [hAdd,Set.preimage_inter]
    exact (line38_inter_le _ _ _ _).trans (add_le_add (hR.lineSections x hx) (hf x hx))
  · intro p hp
    have ha := hG p hp.2 ()
    rw [zero_add,show (5:ℝ) + 1 = 6 by norm_num] at ha
    exact ⟨ha.gap38,ha.gap38.safe38⟩

end KAMDrift.MatrixNF
