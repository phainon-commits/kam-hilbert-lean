import Seed41

/-! A time dependent fibre map transports the symplectic pairing
against vertical tangent vectors by an exact derivative. The associated
action is scalar because the base direction w is held fixed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b w : E}
  {T U : E × Pair25 → Pair25} {K L : Pair25 → ℝ}

structure Kick41 (b w : E) (T : E × Pair25 → Pair25) (K : Pair25 → ℝ) : Prop where
  joint (x : Pair25) : DifferentiableAt ℝ T (b,x)
  fibre : Differentiable ℝ (fun y => T (b,y))
  surj (x : Pair25) : Function.Surjective (fderiv ℝ (fun y => T (b,y)) x)
  action : Differentiable ℝ K
  eq (x u v : Pair25) : pairing21 ((-Complex.I) • fderiv ℝ T (b,x) (w,u))
      (fderiv ℝ (fun y => T (b,y)) x v) =
    pairing21 ((-Complex.I) • u) v + fderiv ℝ K x v

end KAMDrift.MatrixNF
