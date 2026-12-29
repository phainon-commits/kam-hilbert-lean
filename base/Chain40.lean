import MassChain40

/-! Construction of the infinite fixed-gap iteration.  Specialize the general
initial direction to the constant axial term. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ} {P : Row40 d}

theorem Size40.chain (hp : Size40 (2*h) P (e/16)) (hh : 0 < h)
    (hs : Safe38 Ω δ γ) (hg : 0 < γ) (h0 : Free18 Ω γ₀ 6) (hg0 : 0 < γ₀)
    (ht : 8192*64*(1+|δ|)*toll40 γ γ₀ (h/2)^2*e ≤ 1) :
    ∃ c : Chain40 Ω δ γ γ₀ h e, c.P 0 = P ∧ c.Q 0 = unit40 d := by
  have hz := (wiener40_const d (2*h) 0).mono (C:=1/4) (by norm_num)
  have hq : Size40 (2*h) (centered40 (unit40 d)) (1/4) := by
    refine ⟨hz.congr ?_,hz.congr ?_,hz.congr ?_⟩ <;> intro u <;> simp [centered40,axpy40,unit40]
  exact hp.massChain hq hh hs hg h0 hg0 ht

end KAMDrift.MatrixNF
