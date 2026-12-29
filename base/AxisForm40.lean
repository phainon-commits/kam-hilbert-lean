import Axis40

/-! The exact flow of M D. The same time parameter corrects the lifted action.
The pullback identity holds along arbitrary differentiable families. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ComplexConjugate ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {b : E} {X : E → Pair25}

theorem had40_symp (u v : Pair25) :
    pairing21 ((-Complex.I) • had40 u) (had40 v) =
      pairing21 ((-Complex.I) • u) v := by
  rw [← had40_smul,had40_pairing]

theorem had40_chain (hx : DifferentiableAt ℝ X b) (v : E) :
    fderiv ℝ (fun p => had40 (X p)) b v = had40 (fderiv ℝ X b v) := by
  have hd := (had40L.restrictScalars ℝ).hasFDerivAt.comp b hx.hasFDerivAt
  exact congrArg (fun D : E →L[ℝ] Pair25 => D v) hd.fderiv

theorem had40_comp (hx : DifferentiableAt ℝ X b) :
    DifferentiableAt ℝ (fun p => had40 (X p)) b :=
  ((had40L.restrictScalars ℝ).differentiableAt).comp b hx

def axisEnergy40 (x : Pair25) := total37 x * axis39 x

theorem had40_contrast (x : Pair25) : contrastEnergy38 (had40 x) = axisEnergy40 x := by
  rw [contrastEnergy38,had40_total,had40_re,axisEnergy40]

theorem axisFlow40_energy (r : ℝ) (x : Pair25) :
    axisEnergy40 (axisFlow40 r x) = axisEnergy40 x := by
  rw [axisEnergy40,axisFlow40_total,axisFlow40_axis,axisEnergy40]

def axisField40 (x : Pair25) := had40 (contrastField38 (had40 x))

theorem axisHamilton40 (x : Pair25) :
    HasFDerivAt axisEnergy40 (pairing21 ((-Complex.I) • axisField40 x)) x := by
  have hh : HasFDerivAt had40 (had40L.restrictScalars ℝ) x :=
    (had40L.restrictScalars ℝ).hasFDerivAt
  have hd := (contrastHamilton38 (had40 x)).comp x hh
  have he : contrastEnergy38 ∘ had40 = axisEnergy40 := funext had40_contrast
  rw [he] at hd
  have hd' : pairing21 ((-Complex.I) • axisField40 x) =
      (pairing21 ((-Complex.I) • contrastField38 (had40 x))).comp
        (had40L.restrictScalars ℝ) := by
    apply ContinuousLinearMap.ext
    intro v
    change pairing21 ((-Complex.I) • axisField40 x) v =
      pairing21 ((-Complex.I) • contrastField38 (had40 x)) (had40 v)
    simpa only [axisField40,had40_inv] using had40_symp (contrastField38 (had40 x)) (had40 v)
  rw [hd']
  exact hd

theorem axisFlow40_deriv (x : Pair25) (r : ℝ) :
    HasDerivAt (fun s => axisFlow40 s x) (axisField40 (axisFlow40 r x)) r := by
  rw [axisField40,axisFlow40,had40_inv]
  exact (had40L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt r (twist39_deriv (had40 x) r)

theorem axisFlow40_smooth : ContDiff ℝ ω (fun p : ℝ × Pair25 => axisFlow40 p.1 p.2) :=
  (had40L.restrictScalars ℝ).contDiff.comp
    (twist39_smooth.comp (contDiff_fst.prodMk ((had40L.restrictScalars ℝ).contDiff.comp contDiff_snd)))

theorem axisFlow40_symplectic (r : ℝ) (x u v : Pair25) :
    pairing21 ((-Complex.I) • fderiv ℝ (axisFlow40 r) x u)
      (fderiv ℝ (axisFlow40 r) x v) = pairing21 ((-Complex.I) • u) v := by
  have h₂ : DifferentiableAt ℝ had40 x := had40_comp differentiableAt_id
  have h₃ := twist39_comp (differentiableAt_const r) h₂
  unfold axisFlow40
  rw [had40_chain h₃,had40_chain h₃,had40_symp,twist39_symp_comp r h₂]
  have hd : HasFDerivAt had40 (had40L.restrictScalars ℝ) x :=
    (had40L.restrictScalars ℝ).hasFDerivAt
  rw [hd.fderiv]
  exact had40_symp _ _

theorem axisFlow40_pullback (hf : DifferentiableAt ℝ F b)
    (hx : DifferentiableAt ℝ X b) (v : E) :
    pairing21 ((-Complex.I) • axisFlow40 (F b) (X b))
      (fderiv ℝ (fun p => axisFlow40 (F p) (X p)) b v) / 2 =
    pairing21 ((-Complex.I) • X b) (fderiv ℝ X b v) / 2 -
      fderiv ℝ (fun p => F p * axisEnergy40 (X p)) b v -
      axisEnergy40 (X b) * fderiv ℝ F b v := by
  have h₂ := had40_comp hx
  have h₃ := twist39_comp hf h₂
  unfold axisFlow40
  rw [had40_chain h₃,had40_symp,twist39_pullback hf h₂,had40_chain hx,had40_symp]
  simp only [had40_contrast]

def axisAction40 (F : E → ℝ) (b : E) (x : Pair25) (A : E →L[ℝ] ℝ) :=
  A + axisEnergy40 x • fderiv ℝ F b

def axisMap40 (F : E → ℝ) (p : E × Pair25) := axisFlow40 (F p.1) p.2

def axisPrimitive40 (F : E → ℝ) (p : E × Pair25) := F p.1 * axisEnergy40 p.2

theorem axisFlow40_liouville (hf : DifferentiableAt ℝ F b) (x : Pair25) (A : E →L[ℝ] ℝ)
    (w : E) (v : Pair25) :
    axisAction40 F b x A w + pairing21 ((-Complex.I) • axisMap40 F (b,x))
      (fderiv ℝ (axisMap40 F) (b,x) (w,v)) / 2 =
    A w + pairing21 ((-Complex.I) • x) v / 2 -
      fderiv ℝ (axisPrimitive40 F) (b,x) (w,v) := by
  have hf' := hf.hasFDerivAt.comp (b,x) (hasFDerivAt_fst (𝕜 := ℝ))
  have he := axisFlow40_pullback hf'.differentiableAt
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (b,x))).differentiableAt (w,v)
  rw [hf'.fderiv,hasFDerivAt_snd.fderiv] at he
  unfold axisMap40 axisPrimitive40
  simp only [axisAction40,add_apply,smul_apply,smul_eq_mul]
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply] at he
  rw [he]
  change A w + axisEnergy40 x * fderiv ℝ F b w + (pairing21 ((-Complex.I) • x) v / 2 - _ - axisEnergy40 x * fderiv ℝ F b w) = _
  ring

end KAMDrift.MatrixNF
