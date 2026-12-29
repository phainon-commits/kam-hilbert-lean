import Control40
import Trig40

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ρ σ E T : ℝ} {P G : Row40 d}

theorem Size40.relax (h : Size40 ρ P E) (hs : σ ≤ ρ) (he : E ≤ T) :
    Size40 σ P T := ⟨(h.p.narrow hs).mono he,(h.q.narrow hs).mono he,(h.t.narrow hs).mono he⟩

theorem Size40.update (hP : Size40 σ P T) (hG : Size40 σ G T)
    (hr : 0 < σ) (ht : T ≤ 1/2) (δ : ℝ) :
    Size40 σ (update40 δ P G) (64*(1+|δ|)*T^2) := by
  have h₁ := mul_le_mul_of_nonneg_right ht (sq_nonneg T)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (abs_nonneg δ)
  have h₃ := mul_nonneg (abs_nonneg δ) (sq_nonneg T)
  have h₄ := sq_nonneg T
  have c := hP.p.sub (wiener40_const d σ δ) hr
  have ca := hG.p.cos hr ht
  have sa := hG.p.sin hr ht
  have da := hG.p.cos_sub hr ht
  have db := hG.q.cos_sub hr ht
  have sb := hG.q.sin hr ht
  have hB : Wiener40 σ (fun u => bump40 δ (P.p u) (P.q u) (G.q u)) (4*(1+|δ|)*T^2) := by
    apply ((c.mul db hr).sub (hP.q.mul sb hr) hr).mono
    linarith only [h₁,h₃,h₄]
  have hD : Wiener40 σ (update40 δ P G).p (16*(1+|δ|)*T^2) := by
    apply (((c.mul da hr).add (hB.mul ca hr) hr).sub ((hG.p.scale δ).mul sa hr) hr).mono
    linarith only [h₁,h₃,h₄]
  have hR : Wiener40 σ (fun u => nextR40 δ (P.p u) (P.q u) (G.q u)) (16*(1+|δ|)*T^2) := by
    apply (((hP.p.mul sb hr).sub ((hG.q.sin_sub hr ht).scale δ) hr).add (hP.q.mul db hr) hr).mono
    linarith only [h₁,h₃,h₄]
  have hI : Wiener40 σ
      (fun u => nextI40 δ (P.p u) (P.q u) (G.p u) (G.q u)) (16*(1+|δ|)*T^2) := by
    apply (((((hG.p.sin_sub hr ht).scale δ).sub (hP.p.mul sa hr) hr).sub
      (hB.mul sa hr) hr).sub ((hG.p.scale δ).mul da hr) hr).mono
    linarith only [h₁,h₂,h₃,h₄]
  have sc := hG.t.sin hr ht
  have cc := hG.t.cos hr ht
  refine ⟨hD.mono ?_,((hR.mul cc hr).sub (hI.mul sc hr) hr).mono ?_,
    ((hR.mul sc hr).add (hI.mul cc hr) hr).mono ?_⟩ <;>
    linarith only [h₁,h₂,h₃,h₄]

end KAMDrift.MatrixNF
