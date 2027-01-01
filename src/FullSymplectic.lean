import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring

/-!
# Exact one-form identity for a common phase

For a real parameter, apply the common phase to one complex inner product
space and a frame preserving the complex inner product to the other.
The identities below use operator-norm differentiable curves of bounded maps.
-/

open scoped InnerProductSpace

noncomputable section

namespace KAMFeedback

section Values

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The canonical one-form evaluated on a state and a velocity. -/
def liouvilleValue (y dy : E) : ℝ :=
  -(inner ℂ y dy).im / 2

/-- The action of the whole group of coordinates. -/
def groupAction (y : E) : ℝ :=
  (inner ℂ y y).re / 2

theorem groupAction_eq_norm (y : E) : groupAction y = ‖y‖ ^ 2 / 2 := by
  rw [groupAction]
  exact congrArg (fun r : ℝ => r / 2) (inner_self_eq_norm_sq (𝕜 := ℂ) y)

/-- The complex multiplier determined by a common angle. -/
def commonPhase (γ : ℝ) : ℂ :=
  Complex.exp ((γ : ℂ) * Complex.I)

private theorem inner_same_unit_smul {p : ℂ} (hp : ‖p‖ = 1) (y dy : E) :
    inner ℂ (p • y) (p • dy) = inner ℂ y dy := by
  have hc : star p * p = 1 := by
    simpa only [Complex.star_def, hp, Complex.ofReal_one, one_pow] using Complex.conj_mul' p
  change (starRingEnd ℂ) p * p = 1 at hc
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, hc, one_mul]

/-- The tangential contribution from an angle changing at rate r. -/
theorem liouville_common_phase (y dy : E) (γ r : ℝ) :
    liouvilleValue (commonPhase γ • y)
      ((((r : ℂ) * Complex.I) * commonPhase γ) • y + commonPhase γ • dy) =
      liouvilleValue y dy - groupAction y * r := by
  have hp : ‖commonPhase γ‖ = 1 := Complex.norm_exp_ofReal_mul_I γ
  rw [mul_smul]
  unfold liouvilleValue groupAction
  rw [inner_add_right, inner_smul_right, inner_same_unit_smul hp y y,
    inner_same_unit_smul hp y dy, Complex.add_im, mul_assoc, Complex.im_ofReal_mul,
    Complex.I_mul_im]
  ring

end Values

section Curves

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

/-- The imaginary part of the frame pairing gives the compensating angle. -/
def frameAngle (S B : F →L[ℝ] F) (v : F) : ℝ :=
  (inner ℂ (S v) (B v)).im / 2

/-- The normal correction from a family with velocity r times B. -/
theorem liouville_frame (S B : F →L[ℝ] F) (v dv : F) (r : ℝ)
    (hS : ∀ a b : F, inner ℂ (S a) (S b) = inner ℂ a b) :
    liouvilleValue (S v) (r • B v + S dv) =
      liouvilleValue v dv - r * frameAngle S B v := by
  have hr : r • B v = (r : ℂ) • B v := RCLike.real_smul_eq_coe_smul r (B v)
  rw [hr]
  unfold liouvilleValue frameAngle
  rw [inner_add_right, inner_smul_right, hS v dv, Complex.add_im, Complex.im_ofReal_mul]
  ring

omit [IsScalarTower ℝ ℂ E] in
/-- The derivative of the group action along a curve. -/
theorem hasDerivAt_groupAction {y : ℝ → E} {dy : E} {t : ℝ}
    (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => groupAction (y s)) (inner ℂ (y t) dy).re t := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hy.inner ℂ hy)
  have hs : (inner ℂ dy (y t)).re = (inner ℂ (y t) dy).re := inner_re_symm (𝕜 := ℂ) dy (y t)
  have he : (inner ℂ (y t) dy + inner ℂ dy (y t)).re / 2 =
      (inner ℂ (y t) dy).re := by
    rw [Complex.add_re, hs]
    ring
  rw [← he]
  exact h.div_const 2

/-- The derivative of the real-angle multiplier. -/
theorem hasDerivAt_commonPhase {g : ℝ → ℝ} {dg t : ℝ} (hg : HasDerivAt g dg t) :
    HasDerivAt (fun s => commonPhase (g s))
      (((dg : ℂ) * Complex.I) * commonPhase (g t)) t := by
  have h : HasDerivAt (fun s => (g s : ℂ)) (dg : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hg
  exact (Complex.hasDerivAt_exp ((g t : ℂ) * Complex.I)).scomp t (h.mul_const Complex.I)

omit [IsScalarTower ℝ ℂ F] in
/-- The pairing of two normal curves gives the derivative of the frame angle. -/
theorem hasDerivAt_frame_pairing {u b : ℝ → F} {du db : F} {t : ℝ}
    (hu : HasDerivAt u du t) (hb : HasDerivAt b db t) :
    HasDerivAt (fun s => (inner ℂ (u s) (b s)).im / 2)
      ((inner ℂ (u t) db + inner ℂ du (b t)).im / 2) t := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hu.inner ℂ hb)
  exact h.div_const 2

private theorem hasDerivAt_complex_smul {c : ℝ → ℂ} {y : ℝ → E}
    {dc : ℂ} {dy : E} {t : ℝ} (hc : HasDerivAt c dc t) (hy : HasDerivAt y dy t) :
    HasDerivAt (fun s => c s • y s) (dc • y t + c t • dy) t := by
  have h := (hc.hasFDerivAt.smul hy.hasFDerivAt).hasDerivAt
  change HasDerivAt (fun s => c s • y s)
    (c t • ((1 : ℝ) • dy) + ((1 : ℝ) • dc) • y t) t at h
  simpa only [one_smul, add_comm] using h

set_option maxHeartbeats 1800000 in
/-- Along any differentiable pair of curves, the pullback of the sum of the
canonical one-forms differs by the derivative of the action-angle pairing.
The frame preserves the complex inner product at the current action. -/
theorem full_symplectic_curve {y : ℝ → E} {v : ℝ → F}
    {S B : ℝ → F →L[ℝ] F} {dy : E} {dv : F} {B' : F →L[ℝ] F} {t : ℝ}
    (hy : HasDerivAt y dy t) (hv : HasDerivAt v dv t)
    (hS : HasDerivAt S (B (groupAction (y t))) (groupAction (y t)))
    (hB : HasDerivAt B B' (groupAction (y t)))
    (hunitary : ∀ a b : F,
      inner ℂ (S (groupAction (y t)) a) (S (groupAction (y t)) b) = inner ℂ a b) :
    let q := fun s => groupAction (y s)
    let γ := fun s => frameAngle (S (q s)) (B (q s)) (v s)
    let z := fun s => commonPhase (γ s) • y s
    let u := fun s => S (q s) (v s)
    liouvilleValue (z t) (deriv z t) + liouvilleValue (u t) (deriv u t) =
      liouvilleValue (y t) dy + liouvilleValue (v t) dv -
        deriv (fun s => q s * γ s) t := by
  let q := fun s => groupAction (y s)
  let dq := (inner ℂ (y t) dy).re
  let u := fun s => S (q s) (v s)
  let b := fun s => B (q s) (v s)
  let du := dq • B (q t) (v t) + S (q t) dv
  let db := dq • B' (v t) + B (q t) dv
  let γ := fun s => frameAngle (S (q s)) (B (q s)) (v s)
  let dγ := (inner ℂ (u t) db + inner ℂ du (b t)).im / 2
  let z := fun s => commonPhase (γ s) • y s
  change liouvilleValue (z t) (deriv z t) + liouvilleValue (u t) (deriv u t) =
    liouvilleValue (y t) dy + liouvilleValue (v t) dv -
      deriv (fun s => q s * γ s) t
  have hq : HasDerivAt q dq t := hasDerivAt_groupAction hy
  have hu : HasDerivAt u du t := (hS.scomp t hq).clm_apply hv
  have hb : HasDerivAt b db t := (hB.scomp t hq).clm_apply hv
  have hγ : HasDerivAt γ dγ t := hasDerivAt_frame_pairing hu hb
  have hz : HasDerivAt z
      ((((dγ : ℂ) * Complex.I) * commonPhase (γ t)) • y t + commonPhase (γ t) • dy) t :=
    hasDerivAt_complex_smul (hasDerivAt_commonPhase hγ) hy
  have hp : HasDerivAt (fun s => q s * γ s) (dq * γ t + q t * dγ) t := hq.mul hγ
  rw [hz.deriv, hu.deriv, hp.deriv]
  change
    liouvilleValue (commonPhase (γ t) • y t)
      ((((dγ : ℂ) * Complex.I) * commonPhase (γ t)) • y t + commonPhase (γ t) • dy) +
        liouvilleValue (S (q t) (v t)) (dq • B (q t) (v t) + S (q t) dv) =
      liouvilleValue (y t) dy + liouvilleValue (v t) dv - (dq * γ t + q t * dγ)
  rw [liouville_common_phase, liouville_frame (S (q t)) (B (q t)) (v t) dv dq hunitary]
  change (liouvilleValue (y t) dy - q t * dγ) +
    (liouvilleValue (v t) dv - dq * γ t) =
    liouvilleValue (y t) dy + liouvilleValue (v t) dv - (dq * γ t + q t * dγ)
  ring

end Curves
end KAMFeedback
