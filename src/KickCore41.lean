import KickDefs41

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b w : E}
  {T U : E × Pair25 → Pair25} {K L : Pair25 → ℝ}

theorem Kick41.comp (hT : Kick41 b w T K) (hU : Kick41 b w U L) :
    Kick41 b w (fun p => T (p.1,U p)) (fun y => L y + K (U (b,y))) := by
  let A := fun y => U (b,y)
  let B := fun y => T (b,y)
  have hU' (x : Pair25) := (hasFDerivAt_fst (𝕜 := ℝ) (p := (b,x))).prodMk
    (hU.joint x).hasFDerivAt
  have hj (x : Pair25) := (hT.joint (A x)).hasFDerivAt.comp
    (g := T) (g' := fderiv ℝ T (b,A x)) (b,x) (hU' x)
  have hf (x : Pair25) := (hT.fibre (A x)).hasFDerivAt.comp
    (g := B) (g' := fderiv ℝ B (A x)) x (hU.fibre x).hasFDerivAt
  have hk (x : Pair25) := (hU.action x).hasFDerivAt.fun_add
    ((hT.action (A x)).hasFDerivAt.comp x (hU.fibre x).hasFDerivAt)
  refine ⟨fun x => (hj x).differentiableAt,fun x => (hf x).differentiableAt,?_,
    fun x => (hk x).differentiableAt,?_⟩
  · intro x
    change Function.Surjective (fderiv ℝ (B ∘ A) x)
    rw [(hf x).fderiv]
    exact (hT.surj (A x)).comp (hU.surj x)
  · intro x u v
    have he : fderiv ℝ (fun p => T (p.1,U p)) (b,x) (w,u) =
        fderiv ℝ T (b,A x) (w,fderiv ℝ U (b,x) (w,u)) :=
      congrArg (fun J : E × Pair25 →L[ℝ] Pair25 => J (w,u)) (hj x).fderiv
    have hv : fderiv ℝ (fun y => T (b,U (b,y))) x v =
        fderiv ℝ B (A x) (fderiv ℝ A x v) :=
      congrArg (fun J : Pair25 →L[ℝ] Pair25 => J v) (hf x).fderiv
    have hm : fderiv ℝ (fun y => L y + K (U (b,y))) x v =
        fderiv ℝ L x v + fderiv ℝ K (A x) (fderiv ℝ A x v) :=
      congrArg (fun J : Pair25 →L[ℝ] ℝ => J v) (hk x).fderiv
    rw [he,hv,hm]
    unfold B
    rw [hT.eq]
    unfold A
    rw [hU.eq,add_assoc]

theorem Kick41.congr {K' : Pair25 → ℝ} (h : Kick41 b w T K) (e : ∀ x, K x = K' x) :
    Kick41 b w T K' := (funext e : K = K') ▸ h

theorem kick41_id (b w : E) : Kick41 b w (fun p => p.2) (fun _ => 0) := by
  refine ⟨fun _ => differentiableAt_snd,differentiable_id,?_,differentiable_const _,?_⟩
  · intro x
    change Function.Surjective (fderiv ℝ (@id Pair25) x)
    rw [fderiv_id]
    exact Function.surjective_id
  · intro x u v
    rw [hasFDerivAt_snd.fderiv,(hasFDerivAt_const _ _).fderiv,zero_apply,add_zero]
    exact congrArg (pairing21 ((-Complex.I) • u))
      (congrArg (fun J : Pair25 →L[ℝ] Pair25 => J v) (hasFDerivAt_id x).fderiv)

end KAMDrift.MatrixNF
