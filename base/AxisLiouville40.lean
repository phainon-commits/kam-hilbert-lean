import AxisTriple40

/-! Exact Liouville identity for the three consecutive lifted maps. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ComplexConjugate ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {b : E} {X : E → Pair25}

variable {G H : E → ℝ}

private theorem tripleDiff40 (hf : DifferentiableAt ℝ F b) (hg : DifferentiableAt ℝ G b)
    (x : Pair25) :
    DifferentiableAt ℝ (map39 F G) (b,x) ∧ DifferentiableAt ℝ (primitive39 F G) (b,x) := by
  have h₁ := (hf.hasFDerivAt.comp (b,x) (hasFDerivAt_fst (𝕜 := ℝ))).differentiableAt
  have h₂ := (hg.hasFDerivAt.comp (b,x) (hasFDerivAt_fst (𝕜 := ℝ))).differentiableAt
  have hx := (hasFDerivAt_snd (𝕜 := ℝ) (p := (b,x))).differentiableAt
  have hi := basis39_comp (twist39_comp h₁ hx)
  exact ⟨basis39_comp (twist39_comp h₂ hi),
    (h₁.mul ((contrastHamilton38 _).differentiableAt.comp (b,x) hx)).add
      (h₂.mul ((contrastHamilton38 _).differentiableAt.comp (b,x) hi))⟩

theorem tripleLiouville40 (hf : DifferentiableAt ℝ F b) (hg : DifferentiableAt ℝ G b)
    (hh : DifferentiableAt ℝ H b) (x : Pair25) (A : E →L[ℝ] ℝ) (w : E) (v : Pair25) :
    tripleAction40 F G H b x A w + pairing21 ((-Complex.I) • tripleMap40 F G H (b,x))
      (fderiv ℝ (tripleMap40 F G H) (b,x) (w,v)) / 2 =
    A w + pairing21 ((-Complex.I) • x) v / 2 -
      fderiv ℝ (triplePrimitive40 F G H) (b,x) (w,v) := by
  let y := axisMap40 H (b,x)
  let z := fderiv ℝ (axisMap40 H) (b,x) (w,v)
  let B := axisAction40 H b x A
  have h₀ := (hasFDerivAt_fst (𝕜 := ℝ) (p := (b,x)))
  have h₁ := (hh.hasFDerivAt.comp (b,x) h₀).differentiableAt
  have hx := (hasFDerivAt_snd (𝕜 := ℝ) (p := (b,x))).differentiableAt
  have hm : DifferentiableAt ℝ (axisMap40 H) (b,x) :=
    had40_comp (twist39_comp h₁ (had40_comp hx))
  have hp : DifferentiableAt ℝ (axisPrimitive40 H) (b,x) :=
    h₁.mul ((axisHamilton40 _).differentiableAt.comp (b,x) hx)
  have hd := h₀.prodMk hm.hasFDerivAt
  obtain ⟨hM,hP⟩ := tripleDiff40 hf hg y
  have he : fderiv ℝ (tripleMap40 F G H) (b,x) (w,v) =
      fderiv ℝ (map39 F G) (b,y) (w,z) :=
    congrArg (fun D : (E × Pair25) →L[ℝ] Pair25 => D (w,v))
      (hM.hasFDerivAt.comp (g:=map39 F G) (g':=fderiv ℝ (map39 F G) (b,y)) (b,x) hd).fderiv
  have hi : fderiv ℝ (triplePrimitive40 F G H) (b,x) (w,v) =
      fderiv ℝ (axisPrimitive40 H) (b,x) (w,v) + fderiv ℝ (primitive39 F G) (b,y) (w,z) :=
    congrArg (fun D : (E × Pair25) →L[ℝ] ℝ => D (w,v))
      (hp.hasFDerivAt.fun_add (hP.hasFDerivAt.comp (g:=primitive39 F G) (g':=fderiv ℝ (primitive39 F G) (b,y)) (b,x) hd)).fderiv
  rw [he,hi]
  change action39 F G b y B w + pairing21 ((-Complex.I) • map39 F G (b,y))
      (fderiv ℝ (map39 F G) (b,y) (w,z)) / 2 = _
  rw [liouville39 hf hg y B w z]
  have hl : B w + pairing21 ((-Complex.I) • y) z / 2 =
      A w + pairing21 ((-Complex.I) • x) v / 2 -
        fderiv ℝ (axisPrimitive40 H) (b,x) (w,v) := axisFlow40_liouville hh x A w v
  rw [hl,sub_sub]


end KAMDrift.MatrixNF
