import ChainDefs40

/-! A direction depending on the initial mass may have a transverse component.
Reserve one quarter of the admissible distance for this initial tilt, and
another quarter for all later rotations. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ} {P Q : Row40 d}

private def massRotationBudget40 (a : ℝ) (n : ℕ) :=
  1/4 + 128 * ∑ i ∈ Finset.range n, a / (128:ℝ)^i

private theorem massRotationBudget40_step (a : ℝ) (n : ℕ) :
    massRotationBudget40 a (n+1) = massRotationBudget40 a n + 128*(a/(128:ℝ)^n) := by
  rw [massRotationBudget40,Finset.sum_range_succ,mul_add,massRotationBudget40,add_assoc]

private theorem massRotationBudget40_half (hh : 0 < h) (hg : 0 < γ) (hg0 : 0 < γ₀)
    (he : 0 ≤ e) (ht : 8192*64*(1+|δ|)*toll40 γ γ₀ (h/2)^2*e ≤ 1) (n : ℕ) :
    massRotationBudget40 (toll40 γ γ₀ (h/2)*e) n ≤ 1/2 := by
  let L := toll40 γ γ₀ (h/2)
  have hL : 1 ≤ L := toll40_one hg hg0 (by positivity)
  have ha : 0 ≤ L*e := mul_nonneg (zero_le_one.trans hL) he
  have hb := (majorant40_sum (L*e)).sum_le_tsum (Finset.range n) (fun i _ => by positivity)
  have hsmall : 1024 * L * e ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ he) ht
    calc
      _ ≤ 1024 * L^2 := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg δ]) (sq_nonneg _)
  unfold massRotationBudget40
  have hsum := mul_le_mul_of_nonneg_left (hb.trans (majorant40_le ha)) (by norm_num : (0:ℝ) ≤ 128)
  linarith only [hsmall,hsum]

private structure MassStage40 (d : ℕ) (γ γ₀ h e : ℝ) (n : ℕ) where
  P : Row40 d
  Q : Row40 d
  p : Size40 (width40 h n) P (budget40 e n/16)
  q : Size40 (width40 h n) (centered40 Q) (massRotationBudget40 (toll40 γ γ₀ (h/2)*e) n)

private theorem massAdvance40 (hh : 0 < h) (hs : Safe38 Ω δ γ) (hg : 0 < γ)
    (h0 : Free18 Ω γ₀ 6) (hg0 : 0 < γ₀) (he : 0 ≤ e)
    (ht : 8192*64*(1+|δ|)*toll40 γ γ₀ (h/2)^2*e ≤ 1)
    (n : ℕ) (x : MassStage40 d γ γ₀ h e n) :
    ∃ (G : Row40 d) (ζ : ℝ),
      Size40 (width40 h (n+1)) G (toll40 γ γ₀ (h/2)*e/(128:ℝ)^n) ∧
      |ζ| ≤ budget40 e n/8 ∧
      Solve40 Ω δ (axpy40 x.P ζ x.Q) G 0 ∧
      Size40 (width40 h (n+1)) (update40 δ (axpy40 x.P ζ x.Q) G) (budget40 e (n+1)/16) ∧
      Size40 (width40 h (n+1)) (centered40 (rotate40 x.Q G))
        (massRotationBudget40 (toll40 γ γ₀ (h/2)*e) (n+1)) := by
  have hr := hh.trans (width40_lt hh (n+1))
  have hstep := width40_step hh n
  have hj := massRotationBudget40_half hh hg hg0 he ht n
  obtain ⟨G,ζ,hζ,hsolve,hP,hG⟩ := x.p.counter hr hstep hs hg h0 hg0 (x.q.relax le_rfl hj)
  have hL := toll40_one hg hg0 (sub_pos.mpr hstep)
  have hc := toll40_budget hg hg0 hh he n
  have hn := budget40_nn he n
  have hmaj := budget40_half hg hg0 hh he (abs_nonneg δ) ht n
  have hT := mul_le_mul_of_nonneg_right hL hn
  have hG' := hG.relax le_rfl (show _ ≤ toll40 γ γ₀ (h/2)*e/(128:ℝ)^n by
    linarith only [hc,hT,hn])
  refine ⟨G,ζ,hG',by linarith only [hζ],hsolve,?_,?_⟩
  · have hP' := hP.relax hstep.le
      (le_mul_of_one_le_left (by positivity) hL)
    have hhalf : toll40 γ γ₀ (width40 h n - width40 h (n+1)) * (4*(budget40 e n/16)) ≤ 1/2 :=
      by linarith only [hc,hmaj]
    refine (hP'.update hG hr hhalf δ).relax le_rfl ?_
    have hnext := budget40_next hg hg0 hh he (le_refl |δ|) ht n
    linarith only [hnext]
  · rw [massRotationBudget40_step]
    exact (x.q.relax hstep.le le_rfl).rotate hG' hr hj hmaj

theorem Size40.massChain (hp : Size40 (2*h) P (e/16))
    (hq : Size40 (2*h) (centered40 Q) (1/4)) (hh : 0 < h)
    (hs : Safe38 Ω δ γ) (hg : 0 < γ) (h0 : Free18 Ω γ₀ 6) (hg0 : 0 < γ₀)
    (ht : 8192*64*(1+|δ|)*toll40 γ γ₀ (h/2)^2*e ≤ 1) :
    ∃ c : Chain40 Ω δ γ γ₀ h e, c.P 0 = P ∧ c.Q 0 = Q := by
  have he : 0 ≤ e := by linarith [hp.p.nn]
  have hp₀ : Size40 (width40 h 0) P (budget40 e 0/16) := by
    rw [width40_zero,budget40_zero]
    exact hp
  have hq₀ : Size40 (width40 h 0) (centered40 Q)
      (massRotationBudget40 (toll40 γ γ₀ (h/2)*e) 0) := by
    simpa [massRotationBudget40,width40_zero] using hq
  let init : MassStage40 d γ γ₀ h e 0 := ⟨P,Q,hp₀,hq₀⟩
  choose G ζ g small solve nextP nextQ using massAdvance40 hh hs hg h0 hg0 he ht
  let step (n : ℕ) (x : MassStage40 d γ γ₀ h e n) : MassStage40 d γ γ₀ h e (n+1) :=
    ⟨_,_,nextP n x,nextQ n x⟩
  let X : ∀ n, MassStage40 d γ γ₀ h e n :=
    Nat.rec (motive := fun n => MassStage40 d γ γ₀ h e n) init step
  let c : Chain40 Ω δ γ γ₀ h e :=
    { P := fun n => (X n).P
      Q := fun n => (X n).Q
      G := fun n => G n (X n)
      ζ := fun n => ζ n (X n)
      p := fun n => (X n).p
      q := fun n => (X n).q.relax le_rfl (massRotationBudget40_half hh hg hg0 he ht n)
      g := fun n => g n (X n)
      small := fun n => small n (X n)
      solve := fun n => solve n (X n)
      stepP := fun _ => rfl
      stepQ := fun _ => rfl }
  exact ⟨c,rfl,rfl⟩

end KAMDrift.MatrixNF

