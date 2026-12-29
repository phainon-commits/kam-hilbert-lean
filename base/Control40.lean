import Row40
import Wiener40

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ}

structure Size40 (ρ : ℝ) (P : Row40 d) (E : ℝ) : Prop where
  p : Wiener40 ρ P.p E
  q : Wiener40 ρ P.q E
  t : Wiener40 ρ P.t E

structure Solve40 (Ω : Frequency d) (δ : ℝ) (P G : Row40 d) (k : ℝ) : Prop where
  da : Differentiable ℝ G.p
  db : Differentiable ℝ G.q
  dc : Differentiable ℝ G.t
  ha : ∀ u, fderiv ℝ G.p u Ω = P.q u - δ * G.q u
  hb : ∀ u, fderiv ℝ G.q u Ω = P.t u + δ * G.p u
  hc : ∀ u, fderiv ℝ G.t u Ω = P.p u - k

def toll40 (γ γ₀ h : ℝ) : ℝ :=
  1 + 2 * loss38 γ h 1 + 720/h^6/(3*γ₀)

end KAMDrift.MatrixNF
