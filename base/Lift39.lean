import Seed39

noncomputable section
namespace KAMDrift.MatrixNF

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def action39 (F G : E → ℝ) (b : E) (x : Pair25) (A : E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  A + contrastEnergy38 x • fderiv ℝ F b +
    shadow39 (twist39 (F b) x) • fderiv ℝ G b

def map39 (F G : E → ℝ) (p : E × Pair25) := step39 (F p.1) (G p.1) p.2

def primitive39 (F G : E → ℝ) (p : E × Pair25) : ℝ :=
  F p.1 * contrastEnergy38 p.2 + G p.1 * shadow39 (twist39 (F p.1) p.2)

end KAMDrift.MatrixNF
