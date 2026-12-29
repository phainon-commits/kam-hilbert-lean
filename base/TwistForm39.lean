import Twist39

/-! Symplecticity and a primitive for the mixed action-angle pullback. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {b : E}

theorem twist39_chain {X : E → Pair25} (hf : DifferentiableAt ℝ F b)
    (hx : DifferentiableAt ℝ X b) (v : E) (j : Fin 2) :
    fderiv ℝ (fun p => twist39 (F p) (X p)) b v j =
      Complex.exp (symbol (F b * (sign39 j * mass21 (X b) j))) •
        (fderiv ℝ X b v j + (F b * (sign39 j * (2 * ⟪X b j,fderiv ℝ X b v j⟫_ℝ)) +
          sign39 j * mass21 (X b) j * fderiv ℝ F b v) • (Complex.I • X b j)) := by
  let P : Pair25 →L[ℝ] V := ContinuousLinearMap.proj j
  have hu : HasFDerivAt (fun p => X p j) (P.comp (fderiv ℝ X b)) b :=
    P.hasFDerivAt.comp b hx.hasFDerivAt
  have hm : HasFDerivAt (fun p => mass21 (X p) j)
      ((2:ℝ) • (innerSL ℝ (X b j)).comp (P.comp (fderiv ℝ X b))) b := by
    convert! hu.norm_sq using 1
    ext z
    change (2:ℝ) • ⟪X b j,fderiv ℝ X b z j⟫_ℝ = (2:ℕ) • ⟪X b j,fderiv ℝ X b z j⟫_ℝ
    rw [smul_eq_mul,two_smul,two_mul]
  have hg := (Complex.ofRealCLM.hasFDerivAt.comp b
    (hf.hasFDerivAt.fun_mul (hm.const_mul (sign39 j)))).const_mul Complex.I
  have hd := hg.cexp.smul hu
  have hs : DifferentiableAt ℝ (fun p => twist39 (F p) (X p)) b :=
    ((twist39_smooth.differentiable (by simp)) _).comp b (hf.prodMk hx)
  have he := P.hasFDerivAt.comp b hs.hasFDerivAt
  rw [show P ∘ (fun p => twist39 (F p) (X p)) = fun p =>
        Complex.exp (symbol (F p * (sign39 j * mass21 (X p) j))) • X p j
      by funext p; exact twist39_apply _ _ _] at he
  refine Eq.trans (congrArg (fun D : E →L[ℝ] V => D v) (he.unique hd)) ?_
  simp only [P,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    Function.comp_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,
    innerSL_apply_apply,Complex.ofRealCLM_apply,smul_eq_mul,smul_add,smul_smul,symbol]
  have H (a : ℝ) (y : V) : a • y = (a:ℂ) • y := by
    exact (Complex.coe_smul a y).symm
  rw [H,smul_smul,smul_smul]
  congr 2
  push_cast
  ring!

theorem twist39_shear (x u v : V) (a b t : ℝ) :
    ⟪(-Complex.I) • (Complex.exp (symbol t) • (u + a • (Complex.I • x))),
      Complex.exp (symbol t) • (v + b • (Complex.I • x))⟫_ℝ =
      ⟪(-Complex.I) • u,v⟫_ℝ + a * ⟪x,v⟫_ℝ - b * ⟪x,u⟫_ℝ := by
  have hp := pairing37_phase (Complex.exp (symbol t))
    (by simp [Complex.norm_exp,symbol])
    ((-Complex.I) • ((fun _ : Fin 2 => u) + a • (Complex.I • (fun _ : Fin 2 => x))))
    ((fun _ : Fin 2 => v) + b • (Complex.I • (fun _ : Fin 2 => x)))
  have hs := pairing37_shear (fun _ => x) (fun _ => u) (fun _ => v) a b
  simp only [pairing21_apply,Fin.sum_univ_two,Pi.smul_apply,Pi.add_apply] at hp hs
  rw [smul_comm (-Complex.I) (Complex.exp _)]
  linarith only [hp,hs]


theorem twist39_fderiv (r : ℝ) (x v : Pair25) (j : Fin 2) :
    fderiv ℝ (twist39 r) x v j =
      Complex.exp (symbol (r * (sign39 j * mass21 x j))) •
        (v j + (r * (sign39 j * (2 * ⟪x j,v j⟫_ℝ))) • (Complex.I • x j)) := by
  have hz : fderiv ℝ (fun _ : Pair25 => r) x = 0 := (hasFDerivAt_const r x).fderiv
  simpa only [id_eq,fderiv_id,ContinuousLinearMap.id_apply,hz,
    zero_apply,mul_zero,add_zero] using!
    (twist39_chain (F:=fun _ : Pair25 => r) (X:=id) (b:=x)
      (differentiableAt_const _) differentiableAt_id v j)

theorem twist39_symplectic (r : ℝ) (x u v : Pair25) :
    pairing21 ((-Complex.I) • fderiv ℝ (twist39 r) x u) (fderiv ℝ (twist39 r) x v) =
    pairing21 ((-Complex.I) • u) v := by
  rw [pairing21_apply,pairing21_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply,Pi.smul_apply,twist39_fderiv,twist39_fderiv,twist39_shear]
  ring

theorem twist39_pullback {X : E → Pair25} (hf : DifferentiableAt ℝ F b)
    (hx : DifferentiableAt ℝ X b) (v : E) :
    pairing21 ((-Complex.I) • twist39 (F b) (X b))
      (fderiv ℝ (fun p => twist39 (F p) (X p)) b v) / 2 =
    pairing21 ((-Complex.I) • X b) (fderiv ℝ X b v) / 2 -
      fderiv ℝ (fun p => F p * contrastEnergy38 (X p)) b v -
      contrastEnergy38 (X b) * fderiv ℝ F b v := by
  have h (j : Fin 2) (q : ℝ) :=
    twist39_shear (X b j) (X b j) (fderiv ℝ X b v j) 0 q (F b * (sign39 j * mass21 (X b) j))
  simp only [zero_smul,add_zero,zero_mul,real_inner_self_eq_norm_sq] at h
  have hm := (contrastHamilton38 (X b)).comp b hx.hasFDerivAt
  have hd := hf.hasFDerivAt.fun_mul hm
  rw [show (fun p => F p * contrastEnergy38 (X p)) =
        (fun p => F p * (contrastEnergy38 ∘ X) p) from rfl,hd.fderiv]
  simp only [smul_apply,add_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    pairing21_apply,Pi.smul_apply,twist39_chain hf hx,twist39_apply,h,
    field39_apply,grad_symbol22,real_inner_smul_left,Function.comp_apply,
    contrastEnergy38_eq,Fin.sum_univ_two]
  norm_num [sign39,mass21]
  ring

theorem twist39_liouville (hf : DifferentiableAt ℝ F b) (x : Pair25) (A : E →L[ℝ] ℝ)
    (w : E) (v : Pair25) :
    (A + contrastEnergy38 x • fderiv ℝ F b) w + pairing21 ((-Complex.I) • twist39 (F b) x)
      (fderiv ℝ (fun p : E × Pair25 => twist39 (F p.1) p.2) (b,x) (w,v)) / 2 =
    A w + pairing21 ((-Complex.I) • x) v / 2 -
      fderiv ℝ (fun p : E × Pair25 => F p.1 * contrastEnergy38 p.2) (b,x) (w,v) := by
  have hf' := hf.hasFDerivAt.comp (b,x) (hasFDerivAt_fst (𝕜 := ℝ))
  have he := twist39_pullback hf'.differentiableAt
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (b,x))).differentiableAt (w,v)
  rw [hf'.fderiv,hasFDerivAt_snd.fderiv] at he
  simp only [add_apply,smul_apply,smul_eq_mul]
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply] at he
  rw [he]
  change A w + contrastEnergy38 x * fderiv ℝ F b w + (pairing21 ((-Complex.I) • x) v / 2 - _ - contrastEnergy38 x * fderiv ℝ F b w) = _
  ring

end KAMDrift.MatrixNF
