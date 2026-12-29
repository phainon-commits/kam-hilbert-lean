import ModeResonance
import ModeAngleBounds
import CountableDivisor

namespace KAMModeSums

theorem mode_weighted_inverse_loss (s : Finset ℕ) (k : ℕ → ℤ) {α γ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) :
    ((modeDivisor s k + modeMass s k * (modeDivisor s k)^2)/γ) *
        Real.exp (-α * modeMass s k) ≤ KAMCountable.inverseCost α/γ :=
  KAMCountable.weighted_inverse_loss hα (modeMass_nonneg s k) hγ (mode_loss_growth s k)

end KAMModeSums
