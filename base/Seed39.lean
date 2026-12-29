import KAMGram

/-! A factorization of the first frozen generator into two explicitly
integrable signed quartic Hamiltonians in fixed unitary frames. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def twist39 (r : ℝ) (x : Pair25) : Pair25 :=
  ![Complex.exp (symbol (r*(4*mass21 x 0))) • x 0,
    Complex.exp (symbol (r*(-4*mass21 x 1))) • x 1]

def basis39 (x : Pair25) : Pair25 :=
  let a : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  ![a • (x 0 + Complex.I • x 1), a • ((-Complex.I) • x 0 - x 1)]

def mix39 (s : ℝ) (x : Pair25) := basis39 (twist39 s (basis39 x))

def step39 (r s : ℝ) (x : Pair25) := mix39 s (twist39 r x)

def undo39 (r s : ℝ) (x : Pair25) := twist39 (-r) (mix39 (-s) x)

def shadow39 (x : Pair25) := contrastEnergy38 (basis39 x)

end KAMDrift.MatrixNF
