import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-! Weighted adjoints and the block identities of the automatic reduction. -/

namespace KAMPure

section StarRing

variable {R : Type*} [Ring R] [StarRing R]

/-- Conjugate the given adjoint by a weight and its supplied inverse. -/
def weightedSharp (W WInv X : R) : R := WInv * star X * W

theorem weightedSharp_add (W WInv X Y : R) :
    weightedSharp W WInv (X + Y) = weightedSharp W WInv X + weightedSharp W WInv Y := by
  unfold weightedSharp
  rw [star_add]
  noncomm_ring

theorem weightedSharp_one {W WInv : R} (hInvW : WInv * W = 1) :
    weightedSharp W WInv 1 = 1 := by
  simp only [weightedSharp, star_one, mul_one, hInvW]

theorem weightedSharp_mul {W WInv : R} (hWInv : W * WInv = 1) (X Y : R) :
    weightedSharp W WInv (X * Y) = weightedSharp W WInv Y * weightedSharp W WInv X := by
  unfold weightedSharp
  rw [star_mul]
  calc
    _ = WInv * star Y * (W * WInv) * star X * W := by
      simp only [hWInv, mul_one, mul_assoc]
    _ = _ := by noncomm_ring

theorem weightedSharp_involutive {W WInv : R} (hW : star W = W)
    (hWInv : W * WInv = 1) (hInvW : WInv * W = 1) (X : R) :
    weightedSharp W WInv (weightedSharp W WInv X) = X := by
  have hLeft : star WInv * W = 1 := by
    simpa only [star_mul, hW, star_one] using congrArg star hWInv
  have hInv : star WInv = WInv := by
    calc
      star WInv = star WInv * (W * WInv) := by rw [hWInv, mul_one]
      _ = (star WInv * W) * WInv := by rw [mul_assoc]
      _ = WInv := by rw [hLeft, one_mul]
  unfold weightedSharp
  simp only [star_mul, star_star, hW, hInv]
  calc
    _ = (WInv * W) * X * (WInv * W) := by noncomm_ring
    _ = X := by simp only [hInvW, one_mul, mul_one]

/-- The weighted adjoint can be supplied to a theorem expecting a star ring. -/
@[instance_reducible] def weightedStarRing (W WInv : R) (hW : star W = W)
    (hWInv : W * WInv = 1) (hInvW : WInv * W = 1) : StarRing R where
  star := weightedSharp W WInv
  star_involutive := weightedSharp_involutive hW hWInv hInvW
  star_mul := weightedSharp_mul hWInv
  star_add := weightedSharp_add W WInv

/-- The skew block of the pulled-back symplectic form. -/
def frameSkew (A B : R) : R := star A * B - star B * A

/-- The twist block in the moving frame. -/
def frameTwist (C Y : R) : R := C * Y * star C

/-- Apply the product rule to the skew block and use the Hamiltonian block relations. -/
theorem frame_skew_rate {A B X Y Z LA LB E₁ E₂ : R}
    (hY : star Y = Y) (hZ : star Z = Z)
    (hLA : LA = X * A + Y * B - E₁)
    (hLB : LB = Z * A - star X * B - E₂) :
    star LA * B + star A * LB - star LB * A - star B * LA =
      -(star E₁ * B) - star A * E₂ + star E₂ * A + star B * E₁ := by
  simp only [hLA, hLB, star_sub, star_add, star_mul, star_star, hY, hZ]
  noncomm_ring

/-- The first column of the reduced operator is the transformed tangent defect. -/
theorem reduced_first_column {A B C X Y Z LA LB E₁ E₂ : R}
    (hLA : LA = X * A + Y * B - E₁)
    (hLB : LB = Z * A - star X * B - E₂) :
    C * (X * A + Y * B - LA) = C * E₁ ∧
      -(star A * B * C) * (X * A + Y * B - LA) +
        star A * (Z * A - star X * B - LB) = -(star A * B * C) * E₁ + star A * E₂ := by
  have h₁ : X * A + Y * B - LA = E₁ := by rw [hLA]; noncomm_ring
  have h₂ : Z * A - star X * B - LB = E₂ := by rw [hLB]; noncomm_ring
  constructor
  · rw [h₁]
  · rw [h₁, h₂]

theorem reduced_upper_right (C Y : R) : C * (Y * star C) = frameTwist C Y := by
  simp only [frameTwist, mul_assoc]

/-- The lower-right block comes from the inverse product rule and the tangent defect. -/
theorem reduced_lower_right {A B C X Y LA LCsharp E₁ : R}
    (hAC : A * C = 1) (hY : star Y = Y)
    (hLA : LA = X * A + Y * B - E₁)
    (hProduct : star LA * star C + star A * LCsharp = 0) :
    -(star A * B * C) * (Y * star C) + star A * (-(star X) * star C - LCsharp) =
      -(frameSkew A B) * frameTwist C Y - star E₁ * star C := by
  have hLC : -(star A * LCsharp) = star LA * star C := by
    calc
      _ = -(star LA * star C + star A * LCsharp) + star LA * star C := by abel
      _ = _ := by rw [hProduct, neg_zero, zero_add]
  have hLAsharp : star LA = star A * star X + star B * Y - star E₁ := by
    simp only [hLA, star_sub, star_add, star_mul, hY]
  have hcancel : star B * A * frameTwist C Y = star B * Y * star C := by
    unfold frameTwist
    calc
      _ = star B * (A * C) * Y * star C := by noncomm_ring
      _ = _ := by rw [hAC, mul_one]
  calc
    _ = -(star A * B) * frameTwist C Y - star A * star X * star C +
          (-(star A * LCsharp)) := by unfold frameTwist; noncomm_ring
    _ = -(star A * B) * frameTwist C Y + star B * Y * star C - star E₁ * star C := by
      rw [hLC, hLAsharp]
      noncomm_ring
    _ = _ := by
      rw [← hcancel]
      unfold frameSkew
      noncomm_ring

/-- Use the inverse rate determined by a supplied two-sided inverse. -/
theorem reduced_lower_right_inverse_rate {A B C X Y LA E₁ : R}
    (hAC : A * C = 1) (hCA : C * A = 1) (hY : star Y = Y)
    (hLA : LA = X * A + Y * B - E₁) :
    -(star A * B * C) * (Y * star C) +
      star A * (-(star X) * star C - star (-(C * LA * C))) =
        -(frameSkew A B) * frameTwist C Y - star E₁ * star C := by
  have hInverseRate : -(C * LA * C) * A + C * LA = 0 := by
    calc
      _ = -(C * LA * (C * A)) + C * LA := by noncomm_ring
      _ = _ := by rw [hCA, mul_one, neg_add_cancel]
  have h := congrArg star hInverseRate
  have hProduct : star LA * star C + star A * star (-(C * LA * C)) = 0 := by
    simpa only [star_add, star_mul, star_zero, add_comm] using h
  exact reduced_lower_right hAC hY hLA hProduct

/-- Apply the lower-right block identity with the conjugated adjoint. -/
theorem weighted_reduced_lower_right {W WInv A B C X Y LA LCsharp E₁ : R}
    (hW : star W = W) (hWInv : W * WInv = 1) (hInvW : WInv * W = 1)
    (hAC : A * C = 1) (hY : weightedSharp W WInv Y = Y)
    (hLA : LA = X * A + Y * B - E₁)
    (hProduct : weightedSharp W WInv LA * weightedSharp W WInv C +
      weightedSharp W WInv A * LCsharp = 0) :
    let sharp := weightedSharp W WInv
    (-(sharp A * B * C) * (Y * sharp C) + sharp A * (-(sharp X) * sharp C - LCsharp) =
      -(sharp A * B - sharp B * A) * (C * Y * sharp C) - sharp E₁ * sharp C) := by
  exact @reduced_lower_right R _ (weightedStarRing W WInv hW hWInv hInvW)
    A B C X Y LA LCsharp E₁ hAC hY hLA hProduct

end StarRing

end KAMPure
