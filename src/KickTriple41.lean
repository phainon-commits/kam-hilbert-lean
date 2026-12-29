import KickAtom41

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b w : E}
  {T U : E × Pair25 → Pair25} {K L : Pair25 → ℝ}

variable {F G H : E → ℝ}

theorem hadKick41 (b w : E) : Kick41 b w (fun p => had40 p.2) (fun _ => 0) :=
  kick41_frame b w (had40L.restrictScalars ℝ) had40_inv had40_symp

theorem basisKick41 (b w : E) : Kick41 b w (fun p => basis39 p.2) (fun _ => 0) :=
  kick41_frame b w (basis39L.restrictScalars ℝ) basis39_inv basis39_symp

theorem axisKick41 (hh : DifferentiableAt ℝ H b) (w : E) :
    Kick41 b w (axisMap40 H) (fun y => axisEnergy40 y * fderiv ℝ H b w) := by
  have ha := hadKick41 b w
  have ht := ha.comp ((twistKick41 hh w).comp ha)
  exact ht.congr fun x => by simp only [zero_add,add_zero,had40_contrast]

theorem stepKick41 (hf : DifferentiableAt ℝ F b) (hg : DifferentiableAt ℝ G b) (w : E) :
    Kick41 b w (map39 F G) (fun y => contrastEnergy38 y * fderiv ℝ F b w +
      shadow39 (twist39 (F b) y) * fderiv ℝ G b w) := by
  have ha := basisKick41 b w
  have ht := (ha.comp ((twistKick41 hg w).comp ha)).comp (twistKick41 hf w)
  exact ht.congr fun x => by simp only [zero_add,add_zero,shadow39]

theorem tripleKick41 (hf : DifferentiableAt ℝ F b) (hg : DifferentiableAt ℝ G b)
    (hh : DifferentiableAt ℝ H b) (w : E) :
    Kick41 b w (tripleMap40 F G H) (fun y => tripleAction40 F G H b y 0 w) := by
  have ht := (stepKick41 hf hg w).comp (axisKick41 hh w)
  exact ht.congr fun x => by
    simp only [tripleAction40,action39,axisAction40,add_apply,smul_apply,
      smul_eq_mul,zero_add,add_assoc]

theorem tripleAction41 (F G H : E → ℝ) (b : E) (x : Pair25) (A : E →L[ℝ] ℝ) (w : E) :
    tripleAction40 F G H b x A w = A w + tripleAction40 F G H b x 0 w := by
  simp only [tripleAction40,action39,axisAction40,add_apply,zero_add,add_assoc]

end KAMDrift.MatrixNF
