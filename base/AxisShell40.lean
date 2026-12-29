import AxisChain40

/-! Preservation of the balanced shell in the actual pullback limit.
Convergence on this mass level alone suffices. -/
noncomputable section
namespace KAMDrift.MatrixNF.Chain40
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ} (c : Chain40 Ω δ γ γ₀ h e)

theorem physical_limit_shell {μ : ℝ} {b : Frequency d} {x : Pair25} {F : Pair25 → Pair25}
    (hf : TendstoUniformlyOn (c.physical μ b) F atTop {y | total37 y ≤ μ})
    (hx : Shell40 μ (b,x)) : Shell40 μ (b,F x) := by
  have ht := (obs39_smooth.continuous.tendsto _).comp (hf.tendsto_at (x:=x) hx.1.le)
  have h (n : ℕ) : obs39 (c.physical μ b n x) = (μ,0,0,0) := by
    obtain ⟨hm,hd,hr,hi⟩ := c.physical_shell hx n
    exact Prod.ext hm (Prod.ext hd (Prod.ext hr hi))
  simp only [Function.comp_def,h] at ht
  have he : obs39 (F x) = (μ,0,0,0) := tendsto_nhds_unique ht tendsto_const_nhds
  simpa only [obs39,Prod.mk.injEq,Shell40] using he

end KAMDrift.MatrixNF.Chain40
