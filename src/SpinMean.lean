import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The averaged equations use a periodic derivation only through its product
rule and the vanishing mean of a total derivative. -/
noncomputable section

namespace KAMSpin

structure MeanDerivative (A : Type*) [CommRing A] (mean : A →+ ℝ) where
  d : A →+ A
  product : ∀ u v : A, d (u*v) = d u*v + u*d v
  mean_zero : ∀ u : A, mean (d u) = 0

namespace MeanDerivative

variable {A : Type*} [CommRing A] {mean : A →+ ℝ}

theorem parts (L : MeanDerivative A mean) (u v : A) :
    mean (L.d u*v) = -mean (u*L.d v) := by
  have h := L.mean_zero (u*v)
  rw [L.product,map_add] at h
  linarith only [h]

theorem cross (L D : MeanDerivative A mean) (hcomm : ∀ u : A, L.d (D.d u) = D.d (L.d u))
    (u v : A) : mean (D.d u*L.d v) = mean (D.d v*L.d u) := by
  have h := L.parts (D.d u) v
  rw [hcomm u] at h
  have k := D.parts (L.d u) v
  rw [mul_comm (L.d u) (D.d v)] at k
  linarith only [h,k]

theorem mean_const_times (D : MeanDerivative A mean) {ν : A} (hν : D.d ν = 0) (v : A) :
    mean (D.d v*ν) = 0 := by
  rw [mul_comm (D.d v) ν]
  simpa only [D.product,hν,zero_mul,zero_add] using D.mean_zero (ν*v)

end MeanDerivative

/-- Lower component of `N⁻¹ E`, with `p=1+uα` and `q=vα`. Its source is
`E=(H_y-ν-Lu,-H_φ-Lv)`. -/
def normalComponent {A : Type*} [CommRing A] (uα vα uL vL ν Hφ Hy : A) : A :=
  (1+uα)*(-Hφ-vL) - vα*(Hy-(ν+uL))

theorem normalComponent_expand {A : Type*} [CommRing A] {uα vα uL vL ν Hφ Hy Hα : A}
    (hchain : Hα = Hφ*(1+uα) + Hy*vα) :
    normalComponent uα vα uL vL ν Hφ Hy = -Hα - vL - uα*vL + vα*(ν+uL) := by
  rw [hchain]
  unfold normalComponent
  ring

theorem mean_normalComponent {A : Type*} [CommRing A] {mean : A →+ ℝ}
    (L D : MeanDerivative A mean) (hcomm : ∀ u : A, L.d (D.d u) = D.d (L.d u))
    {ν : A} (hν : D.d ν = 0) (u v H Hφ Hy : A)
    (hchain : D.d H = Hφ*(1+D.d u) + Hy*D.d v) :
    mean (normalComponent (D.d u) (D.d v) (L.d u) (L.d v) ν Hφ Hy) = 0 := by
  rw [normalComponent_expand hchain]
  simp only [mul_add,map_add,map_sub,map_neg,D.mean_zero,L.mean_zero,
    D.mean_const_times hν,L.cross D hcomm u v] <;> ring

/-- The explicit external-angle force has zero average on an exact invariant
graph. Here `K` is the composite Hamiltonian and `Kθ` freezes the state. -/
theorem mean_actionForce {A : Type*} [CommRing A] {mean : A →+ ℝ}
    (L D : MeanDerivative A mean) (hcomm : ∀ u : A, L.d (D.d u) = D.d (L.d u))
    {ν : A} (hν : D.d ν = 0) (u v K Kθ : A)
    (hchain : D.d K = Kθ - L.d v*D.d u + (ν+L.d u)*D.d v) : mean Kθ = 0 := by
  have hf : Kθ = D.d K + L.d v*D.d u - (ν+L.d u)*D.d v := by
    rw [hchain]
    ring
  rw [hf,add_mul,mul_comm (L.d v) (D.d u),mul_comm ν (D.d v),mul_comm (L.d u) (D.d v)]
  simp only [map_add,map_sub,D.mean_zero,D.mean_const_times hν,L.cross D hcomm u v] <;> ring

def zeroMeanShift (source coefficient : ℝ) : ℝ := -source / coefficient

theorem zeroMeanShift_spec (source coefficient : ℝ) (h : coefficient ≠ 0) :
    source + coefficient*zeroMeanShift source coefficient = 0 := by
  unfold zeroMeanShift
  field_simp [h] <;> ring

end KAMSpin
