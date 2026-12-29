import TwistForm39
import Lift39
import Basis39

/-! The ordered pair of exact rotations preserves the fibre symplectic
form. The action shift and its primitive depend on the intermediate point. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : E → ℝ} {b : E}
  {X : E → Pair25}

theorem basis39_symp (u v : Pair25) :
    pairing21 ((-Complex.I) • basis39 u) (basis39 v) =
      pairing21 ((-Complex.I) • u) v := by
  rw [← basis39_smul,basis39_pairing]

theorem basis39_chain (hx : DifferentiableAt ℝ X b) (v : E) :
    fderiv ℝ (fun p => basis39 (X p)) b v = basis39 (fderiv ℝ X b v) := by
  have hd := (basis39L.restrictScalars ℝ).hasFDerivAt.comp b hx.hasFDerivAt
  exact congrArg (fun D : E →L[ℝ] Pair25 => D v) hd.fderiv

theorem twist39_comp (hf : DifferentiableAt ℝ F b) (hx : DifferentiableAt ℝ X b) :
    DifferentiableAt ℝ (fun p => twist39 (F p) (X p)) b :=
  ((twist39_smooth.differentiable (by simp)) _).comp b (hf.prodMk hx)

theorem basis39_comp (hx : DifferentiableAt ℝ X b) :
    DifferentiableAt ℝ (fun p => basis39 (X p)) b :=
  ((basis39L.restrictScalars ℝ).differentiableAt).comp b hx

theorem twist39_symp_comp (r : ℝ) (hx : DifferentiableAt ℝ X b) (u v : E) :
    pairing21 ((-Complex.I) • fderiv ℝ (fun p => twist39 r (X p)) b u)
      (fderiv ℝ (fun p => twist39 r (X p)) b v) =
      pairing21 ((-Complex.I) • fderiv ℝ X b u) (fderiv ℝ X b v) := by
  have ht : DifferentiableAt ℝ (twist39 r) (X b) :=
    twist39_comp (differentiableAt_const r) differentiableAt_id
  have hd := ht.hasFDerivAt.comp b hx.hasFDerivAt
  change pairing21 ((-Complex.I) • fderiv ℝ ((twist39 r) ∘ X) b u)
    (fderiv ℝ ((twist39 r) ∘ X) b v) = _
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    twist39_symplectic]

theorem symplectic39 (r s : ℝ) (x u v : Pair25) :
    pairing21 ((-Complex.I) • fderiv ℝ (step39 r s) x u) (fderiv ℝ (step39 r s) x v) =
      pairing21 ((-Complex.I) • u) v := by
  have h₁ : DifferentiableAt ℝ (twist39 r) x :=
    twist39_comp (differentiableAt_const r) differentiableAt_id
  have h₂ := basis39_comp h₁
  have h₃ := twist39_comp (differentiableAt_const s) h₂
  unfold step39 mix39
  rw [basis39_chain h₃,basis39_chain h₃,basis39_symp,twist39_symp_comp s h₂,
    basis39_chain h₁,basis39_chain h₁,basis39_symp,twist39_symplectic]

theorem liouville39 (hf : DifferentiableAt ℝ F b) (hg : DifferentiableAt ℝ G b)
    (x : Pair25) (A : E →L[ℝ] ℝ) (w : E) (v : Pair25) :
    action39 F G b x A w + pairing21 ((-Complex.I) • map39 F G (b,x))
      (fderiv ℝ (map39 F G) (b,x) (w,v)) / 2 =
    A w + pairing21 ((-Complex.I) • x) v / 2 -
      fderiv ℝ (primitive39 F G) (b,x) (w,v) := by
  have hf' := hf.hasFDerivAt.comp (b,x) (hasFDerivAt_fst (𝕜 := ℝ))
  have hg' := hg.hasFDerivAt.comp (b,x) (hasFDerivAt_fst (𝕜 := ℝ))
  have hx := (hasFDerivAt_snd (𝕜 := ℝ) (p := (b,x))).differentiableAt
  have h₁ := twist39_comp hf'.differentiableAt hx
  have h₂ := basis39_comp h₁
  have h₃ := twist39_comp hg'.differentiableAt h₂
  have hd₁ := hf'.fun_mul ((contrastHamilton38 _).comp (b,x) hx.hasFDerivAt)
  have hd₂ := hg'.fun_mul ((contrastHamilton38 _).comp (b,x) h₂.hasFDerivAt)
  have hd := hd₁.fun_add hd₂
  have hq := twist39_pullback hg'.differentiableAt h₂ (w,v)
  rw [hg'.fderiv] at hq
  have hp := twist39_liouville hf x A w v
  simp only [Function.comp_apply] at h₁ h₂ h₃ hq
  unfold map39 step39 mix39
  rw [basis39_chain h₃,basis39_symp,hq,basis39_chain h₁,basis39_symp]
  have hh : fderiv ℝ (primitive39 F G) (b,x) =
      fderiv ℝ (fun p : E × Pair25 => F p.1 * contrastEnergy38 p.2) (b,x) +
      fderiv ℝ (fun p : E × Pair25 => G p.1 * shadow39 (twist39 (F p.1) p.2)) (b,x) :=
    hd.fderiv.trans (congrArg₂ (· + ·) hd₁.fderiv.symm hd₂.fderiv.symm)
  rw [hh]
  simp only [action39,add_apply,smul_apply,smul_eq_mul,shadow39,ContinuousLinearMap.comp_apply] at hp ⊢
  rw [show (ContinuousLinearMap.fst ℝ E Pair25) (w,v) = w from rfl]
  linarith only [hp]

end KAMDrift.MatrixNF
