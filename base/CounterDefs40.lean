import Control40

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def unit40 (d : ℕ) : Row40 d := ⟨fun _ => 1,fun _ => 0,fun _ => 0⟩

def axpy40 {d : ℕ} (P : Row40 d) (ζ : ℝ) (Q : Row40 d) : Row40 d :=
  ⟨fun u => P.p u + ζ*Q.p u,fun u => P.q u + ζ*Q.q u,fun u => P.t u + ζ*Q.t u⟩

def centered40 {d : ℕ} (Q : Row40 d) := axpy40 Q (-1) (unit40 d)

end KAMDrift.MatrixNF
