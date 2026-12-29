import Control40
import Scalar40

/-! Two signed frequency shifts invert the transverse pair. The remaining
scalar equation removes precisely the stationary part of the axial signal. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ρ σ E γ γ₀ δ : ℝ} {P : Row40 d} {Ω : Frequency d}
  {S : Signal32 d}

theorem Signal32.Good.wiener40_coeff (hS : S.Good ρ) (hE : S.cost ρ ≤ E)
    (hs : 0 < σ) (ht : σ < ρ) (h : Safe38 Ω δ γ) (hg : 0 < γ) :
    Wiener40 σ (alpha39 S Ω δ) (loss38 γ (ρ-σ) 1 * E) ∧
    Wiener40 σ (beta39 S Ω δ) (loss38 γ (ρ-σ) 1 * E) := by
  have hL : 0 ≤ loss38 γ (ρ-σ) 1 := by
    have := sub_pos.mpr ht
    unfold loss38
    positivity
  have hW (j : ℝ) (hj : j^2 = 1) :
      Wiener40 σ (fun u => (S.div38 Ω δ j 1).quad38.val (base25 u)) (loss38 γ (ρ-σ) 1 * E) ∧
      Wiener40 σ (fun u => (S.div38 Ω δ j 1).val (base25 u)) (loss38 γ (ρ-σ) 1 * E) := by
    obtain ⟨hD,hc⟩ := hS.div38 h hg hj ht 1
    have he := hc.trans (mul_le_mul_of_nonneg_left hE hL)
    exact ⟨⟨_,hD.quad38,fun _ => rfl,he⟩,⟨_,hD,fun _ => rfl,he⟩⟩
  obtain ⟨ha,hb⟩ := hW 1 (by norm_num)
  obtain ⟨hc,hd⟩ := hW (-1) (by norm_num)
  constructor
  · refine (((ha.add hc hs).scale (1/2)).congr ?_).mono ?_
    · intro u; unfold alpha39; ring
    · rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; exact le_of_eq (by ring)
  · refine (((hb.sub hd hs).scale (1/2)).congr ?_).mono ?_
    · intro u; unfold beta39; ring
    · rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; exact le_of_eq (by ring)

private theorem costSplit40 (hE : 0 ≤ E) (ht : σ < ρ) (hg : 0 < γ) (hg0 : 0 < γ₀) :
    loss38 γ (ρ-σ) 1 * E + loss38 γ (ρ-σ) 1 * E ≤ toll40 γ γ₀ (ρ-σ) * E ∧
    (720 / (ρ-σ)^6 * E) / (3*γ₀) ≤ toll40 γ γ₀ (ρ-σ) * E := by
  have := sub_pos.mpr ht
  have hL : 0 ≤ loss38 γ (ρ-σ) 1 * E := by unfold loss38; positivity
  have hZ : 0 ≤ 720 / (ρ-σ)^6 / (3*γ₀) * E := by positivity
  unfold toll40
  rw [show (720 / (ρ-σ)^6 * E) / (3*γ₀) = 720 / (ρ-σ)^6 / (3*γ₀) * E by ring]
  constructor <;> linarith

private theorem Size40.transverse (hP : Size40 ρ P E) (hs : 0 < σ) (ht : σ < ρ)
    (h : Safe38 Ω δ γ) (hg : 0 < γ) (hg0 : 0 < γ₀)
    {C : Frequency d → ℝ} {k : ℝ}
    (hc : Differentiable ℝ C) (hC : ∀ u, fderiv ℝ C u Ω = P.p u - k)
    (hB : Wiener40 σ C (toll40 γ γ₀ (ρ-σ) * E)) :
    ∃ G : Row40 d, Solve40 Ω δ P G k ∧ Size40 σ G (toll40 γ γ₀ (ρ-σ) * E) := by
  have hr := hs.trans ht
  obtain ⟨Q,hQ,eQ,cQ⟩ := hP.q
  obtain ⟨T,hT,eT,cT⟩ := hP.t
  have hA := coeff39_diff hQ hr h hg
  have hB' := coeff39_diff hT hr h hg
  have hU := hQ.wiener40_coeff cQ hs ht h hg
  have hV := hT.wiener40_coeff cT hs ht h hg
  have hL := (costSplit40 hP.p.nn ht hg hg0).1
  refine ⟨⟨fun u => alpha39 Q Ω δ u - beta39 T Ω δ u,
    fun u => beta39 Q Ω δ u + alpha39 T Ω δ u,C⟩,
    ⟨hA.1.sub hB'.2,hA.2.add hB'.1,hc,?_,?_,hC⟩,
    ⟨(hU.1.sub hV.2 hs).mono hL,(hU.2.add hV.1 hs).mono hL,hB⟩⟩
  · intro u
    dsimp only
    rw [fderiv_fun_sub (hA.1 u) (hB'.2 u),sub_apply,← eQ u,
      (coeff39_rates hT hr h hg u).2]
    linear_combination (coeff39_rates hQ hr h hg u).1
  · intro u
    dsimp only
    rw [fderiv_fun_add (hA.2 u) (hB'.1 u),add_apply,← eT u,
      (coeff39_rates hQ hr h hg u).2]
    linear_combination (coeff39_rates hT hr h hg u).1

theorem Size40.solve (hP : Size40 ρ P E) (hs : 0 < σ) (ht : σ < ρ)
    (h : Safe38 Ω δ γ) (hg : 0 < γ) (h0 : Free18 Ω γ₀ 6) (hg0 : 0 < γ₀) :
    ∃ (G : Row40 d) (k : ℝ), Solve40 Ω δ P G k ∧ |k| ≤ E ∧
      Size40 σ G (toll40 γ γ₀ (ρ-σ) * E) := by
  obtain ⟨U,hU,eU,cU⟩ := hP.p
  obtain ⟨T,k,hT,hc,hk,_,hR⟩ := hU.scalar40 hs ht h0 hg0
  have hC : Wiener40 σ (fun u => T.val (base25 u)) (toll40 γ γ₀ (ρ-σ) * E) := by
    refine ⟨T,hT,fun _ => rfl,hc.trans (le_trans ?_ (costSplit40 hP.p.nn ht hg hg0).2)⟩
    have := sub_pos.mpr ht
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cU (by positivity)) (by positivity)
  obtain ⟨G,hG,hB⟩ := hP.transverse hs ht h hg hg0 (k:=k) (hT.val39_diff hs)
    (fun u => by rw [hR,eU]) hC
  exact ⟨G,k,hG,hk.trans cU,hB⟩

theorem Size40.solve_zero (hP : Size40 ρ P E) (hs : 0 < σ) (ht : σ < ρ)
    (h : Safe38 Ω δ γ) (hg : 0 < γ) (_h0 : Free18 Ω γ₀ 6) (hg0 : 0 < γ₀)
    (hp : P.p = fun _ => 0) :
    ∃ G : Row40 d, Solve40 Ω δ P G 0 ∧ Size40 σ G (toll40 γ γ₀ (ρ-σ) * E) := by
  refine hP.transverse hs ht h hg hg0 (C := fun _ => 0) (differentiable_const _) ?_
    ((wiener40_const d σ 0).mono ?_)
  · intro u; simp [hp]
  rw [abs_zero]
  have := hP.p.nn
  have ht' := sub_pos.mpr ht
  unfold toll40 loss38
  positivity

end KAMDrift.MatrixNF
