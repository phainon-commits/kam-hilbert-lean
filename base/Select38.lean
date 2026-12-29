import Bridge38
import Torus38
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def Chosen38 (ω : Frequency 2) (u a : ℝ) :=
  Safe38 ω (gap21 (same21 u)) a ∧
  ∃ (Ψ : Flows24 2) (ξ : Frequency 2) (δ : ℝ) (Z : Chart24 2),
    Dynamics24 ω levels25 drive23 Ψ ∧ Family37 ω (ξ + root21 (same21 u)) δ Ψ Z u ∧
    ∀ h, Window24 h → ∀ p q, Profile38 (Z (same21 u,h) p q) (same21 u,h)

theorem choose38 {ε : ℝ} (hp : 0 < ε) (he' : ε < 99/100) :
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ J K L a, Region21 S (1/100) J K ∧ L ⊆ K ∧ Region21 S (1/100+ε) J L ∧
      0 < a ∧ ∀ p ∈ L, Chosen38 p.1 p.2 a := by
  have hg := maxGamma_pos 4
  have he : 0 < amplitude20 := maxAmplitude18_pos zero_lt_one hg (13*4)
  obtain ⟨_,_,S,hS,_,_,T,_,h,_⟩ :=
    model19 (a:=levels20) Growth19.cubes (by norm_num : (3:ℝ) < 4) hg le_rfl
      zero_lt_one he le_rfl
  have ha : Function.Injective levels20 := by
    intro i j hij
    by_contra hne
    have hh : ((max i j : ℕ) : ℝ) + 1 ≤ |levels20 i - levels20 j| := Growth19.cubes i j hne
    rw [hij,sub_self,abs_zero] at hh
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) (max i j)]
  obtain ⟨hw,ha',_⟩ := small 1 he
  have H := h.atlas hS.compact hS.positive hg
    (fun _ _ _ _ _ => by rw [sub_self,abs_zero]; positivity)
    (fun _ _ => ha) (fun _ _ => ⟨hw,ha'⟩)
  obtain ⟨J,K,hJ,_,hF⟩ := H.bundle24 (t:=5) zero_lt_one (fun _ _ => ⟨hw,ha'⟩)
    (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 1/100) (by norm_num)
  have hx (ω) (hw : ω ∈ S) : Free18 ω (maxGamma 4) 6 :=
    free_raise20 hg (h.free ω hw) (by norm_num)
  obtain ⟨a,L,hpos,hsub,hreg,hgap⟩ := hJ.refine38 hS.compact hg hx hp he'
  refine ⟨S,hS,J,K,L,a,hJ,hsub,hreg,hpos,?_⟩
  rintro ⟨ω,u⟩ hu
  exact ⟨(hgap _ hu).2,selected38 hJ (hsub hu) (hF ω (hJ.line (hsub hu)).1)⟩

end KAMDrift.MatrixNF.TwoAngles
