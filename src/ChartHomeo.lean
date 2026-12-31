import Return41

noncomputable section
namespace KAMDrift.MatrixNF.Chain40
open KAMGeneral.Band KAMGeneral.Divisor Topology

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ}

/-- The normalizing chart and its jointly continuous inverse on the lifted space. -/
def chartHomeo41 (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h) (m : ℝ) :
    Point40 d ≃ₜ Point40 d where
  toFun := c.chart41 m
  invFun := c.unchart41 hh m
  left_inv := c.unchart41_chart41 hh m
  right_inv := c.chart41_unchart41 hh m
  continuous_toFun := c.chart41_continuous hh m
  continuous_invFun := c.unchart41_continuous hh m

end KAMDrift.MatrixNF.Chain40
