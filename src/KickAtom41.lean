import KickCore41

/-! Elementary time-dependent factors. The terms from differentiating
the masses cancel in the mixed pairing, while differentiating the time
function produces the action shift with a positive sign. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b w : E}
  {T U : E × Pair25 → Pair25} {K L : Pair25 → ℝ}

theorem kick41_frame (b w : E) (A : Pair25 →L[ℝ] Pair25) (hi : Function.Involutive A)
    (hs : ∀ u v, pairing21 ((-Complex.I) • A u) (A v) = pairing21 ((-Complex.I) • u) v) :
    Kick41 b w (fun p => A p.2) (fun _ => 0) := by
  have hd (x : Pair25) := A.hasFDerivAt.comp (b,x)
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (b,x)))
  refine ⟨fun x => (hd x).differentiableAt,A.differentiable,?_,differentiable_const _,?_⟩
  · intro x
    change Function.Surjective (fderiv ℝ A x)
    rw [A.hasFDerivAt.fderiv]
    exact hi.surjective
  · intro x u v
    have he : fderiv ℝ (fun p : E × Pair25 => A p.2) (b,x) (w,u) = A u :=
      congrArg (fun J : E × Pair25 →L[ℝ] Pair25 => J (w,u)) (hd x).fderiv
    rw [he,(hasFDerivAt_const _ _).fderiv,zero_apply,add_zero]
    change pairing21 ((-Complex.I) • A u) (fderiv ℝ A x v) = _
    rw [A.hasFDerivAt.fderiv,hs]

private theorem twistOnto41 (r : ℝ) (x : Pair25) :
    Function.Surjective (fderiv ℝ (twist39 r) x) := by
  have hd (s : ℝ) (y : Pair25) : DifferentiableAt ℝ (twist39 s) y :=
    twist39_comp (differentiableAt_const s) differentiableAt_id
  let y := twist39 r x
  have he : twist39 (-r) y = x := by simp [y,twist39_pair,twist39_zero]
  have ha : twist39 r ∘ twist39 (-r) = id := by
    funext z
    simp [twist39_pair,twist39_zero]
  have hh := (hd r (twist39 (-r) y)).hasFDerivAt.comp y (hd (-r) y).hasFDerivAt
  rw [he,ha] at hh
  intro v
  refine ⟨fderiv ℝ (twist39 (-r)) y v,?_⟩
  rw [← ContinuousLinearMap.comp_apply,hh.unique (hasFDerivAt_id y)]
  rfl

private theorem twistJoint41 {F : E → ℝ} (hf : DifferentiableAt ℝ F b)
    (x : Pair25) (w : E) (u : Pair25) (j : Fin 2) :
    fderiv ℝ (fun p : E × Pair25 => twist39 (F p.1) p.2) (b,x) (w,u) j =
      Complex.exp (symbol (F b * (sign39 j * mass21 x j))) •
        (u j + (F b * (sign39 j * (2 * ⟪x j,u j⟫_ℝ)) +
          sign39 j * mass21 x j * fderiv ℝ F b w) • (Complex.I • x j)) := by
  have hf' := hf.hasFDerivAt.comp (b,x) (hasFDerivAt_fst (𝕜 := ℝ))
  have ht := twist39_chain hf'.differentiableAt
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (b,x))).differentiableAt (w,u) j
  rw [hf'.fderiv,hasFDerivAt_snd.fderiv] at ht
  exact ht

theorem twistKick41 {F : E → ℝ} (hf : DifferentiableAt ℝ F b) (w : E) :
    Kick41 b w (fun p => twist39 (F p.1) p.2)
      (fun x => contrastEnergy38 x * fderiv ℝ F b w) := by
  refine ⟨fun x => twist39_comp (hf.comp (b,x) differentiableAt_fst) differentiableAt_snd,
    fun _ => twist39_comp (differentiableAt_const (F b)) differentiableAt_id,twistOnto41 (F b),
    fun x => (contrastHamilton38 x).differentiableAt.mul_const (fderiv ℝ F b w),?_⟩
  intro x u v
  have ha := (contrastHamilton38 x).mul_const (fderiv ℝ F b w)
  rw [ha.fderiv]
  change pairing21 ((-Complex.I) • fderiv ℝ (fun p : E × Pair25 => twist39 (F p.1) p.2)
    (b,x) (w,u)) (fderiv ℝ (twist39 (F b)) x v) = _
  simp only [pairing21_apply,Pi.smul_apply,twistJoint41 hf,twist39_fderiv,twist39_shear,
    smul_apply,smul_eq_mul,field39_apply,grad_symbol22,real_inner_smul_left,
    Fin.sum_univ_two]
  ring

end KAMDrift.MatrixNF
