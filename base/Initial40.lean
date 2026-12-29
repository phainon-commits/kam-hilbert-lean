import Iterate40
import SilverChain40

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ}

/-- Four times the part of the physical energy left after removing the
common, invariant terms. The source has no dependence on the chosen shell. -/
def seedEnergy40 (ε : ℝ) (f : Frequency d → ℝ) (z : Point40 d) :=
  4 * (rootEnergy21 z.2 - pot39 (total37 z.2) 0 + ε*f z.1*contrastEnergy38 z.2)

theorem seedEnergy40_model {f : Frequency d → ℝ} (hf : Differentiable ℝ f) (μ ε : ℝ) :
    Model40 μ (speed39 μ 0) (sourceRow40 μ ε f) (seedEnergy40 ε f) := by
  obtain ⟨hm,hd,hr,_⟩ := obs40_diff d
  let A (z : Point40 d) := -Real.sqrt 2*(total37 z.2-μ) + ((2+Real.sqrt 2)/2)*axis39 z.2
  let B (z : Point40 d) := 4*ε*f z.1*(total37 z.2-μ)
  have ha : Differentiable ℝ A := ((hm.sub (differentiable_const _)).const_mul _).add
      (hd.const_mul _)
  have hb : Differentiable ℝ B := ((hf.comp differentiable_fst).const_mul _).mul
      (hm.sub (differentiable_const _))
  have h₁ := flat40_mul (μ:=μ) ha hd (fun z hz => by simp [A,hz.1,hz.2.1]) (fun _ hz => hz.2.1)
  have h₂ := flat40_mul (μ:=μ) hb hr (fun z hz => by simp [B,hz.1]) (fun _ hz => hz.2.2.1)
  unfold Model40
  convert h₁.add h₂ using 1
  funext z
  simp only [seedEnergy40,pot39_eq,pot39,contrastEnergy38,rowValue40,speed39,val40,sourceRow40,A,B]
  ring

end KAMDrift.MatrixNF
