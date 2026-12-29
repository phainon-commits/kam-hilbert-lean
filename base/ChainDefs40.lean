import CounterSolve40
import Schedule40
import Rotate40

/-! A fixed-gap sequence of Hamiltonian rows, counterterm directions and
generators. Both updates are enforced at every index. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

structure Chain40 {d : ℕ} (Ω : Frequency d) (δ γ γ₀ h e : ℝ) where
  P : ℕ → Row40 d
  Q : ℕ → Row40 d
  G : ℕ → Row40 d
  ζ : ℕ → ℝ
  p : ∀ n, Size40 (width40 h n) (P n) (budget40 e n/16)
  q : ∀ n, Size40 (width40 h n) (centered40 (Q n)) (1/2)
  g : ∀ n, Size40 (width40 h (n+1)) (G n) (toll40 γ γ₀ (h/2)*e/(128:ℝ)^n)
  small : ∀ n, |ζ n| ≤ budget40 e n/8
  solve : ∀ n, Solve40 Ω δ (axpy40 (P n) (ζ n) (Q n)) (G n) 0
  stepP : ∀ n, P (n+1) = update40 δ (axpy40 (P n) (ζ n) (Q n)) (G n)
  stepQ : ∀ n, Q (n+1) = rotate40 (Q n) (G n)

end KAMDrift.MatrixNF
