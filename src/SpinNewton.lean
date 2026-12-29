import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Entrywise real matrix identities for the Newton correction in (9)–(10). -/
noncomputable section

namespace KAMSpin

structure Matrix2 where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

namespace Matrix2

theorem eq_of_entries {A B : Matrix2} (ha : A.a = B.a) (hb : A.b = B.b)
    (hc : A.c = B.c) (hd : A.d = B.d) : A = B := by
  rcases A with ⟨a,b,c,d⟩
  rcases B with ⟨a',b',c',d'⟩
  change a = a' at ha
  change b = b' at hb
  change c = c' at hc
  change d = d' at hd
  subst a'
  subst b'
  subst c'
  subst d'
  rfl

def mul (A B : Matrix2) : Matrix2 :=
  ⟨A.a*B.a+A.b*B.c, A.a*B.b+A.b*B.d, A.c*B.a+A.d*B.c, A.c*B.b+A.d*B.d⟩

def add (A B : Matrix2) : Matrix2 := ⟨A.a+B.a,A.b+B.b,A.c+B.c,A.d+B.d⟩

def sub (A B : Matrix2) : Matrix2 := ⟨A.a-B.a,A.b-B.b,A.c-B.c,A.d-B.d⟩

def act (A : Matrix2) (x : ℝ × ℝ) : ℝ × ℝ := ⟨A.a*x.1+A.b*x.2,A.c*x.1+A.d*x.2⟩

def determinant (A : Matrix2) : ℝ := A.a*A.d-A.b*A.c

end Matrix2

def frame (p q : ℝ) : Matrix2 := ⟨p,0,q,p⁻¹⟩

def frameInv (p q : ℝ) : Matrix2 := ⟨p⁻¹,0,-q,p⟩

def frameDerivative (p dp dq : ℝ) : Matrix2 := ⟨dp,0,dq,-dp/p^2⟩

theorem reciprocalDerivative_eq {p dp dr : ℝ} (hp : p ≠ 0) (h : dp*p⁻¹+p*dr = 0) :
    dr = -dp/p^2 := by
  have hleft : p*(dp*p⁻¹) = dp := by
    rw [mul_left_comm p dp,mul_inv_cancel₀ hp,mul_one]
  have he := congrArg (fun z : ℝ => p*z) h
  change p*(dp*p⁻¹+p*dr) = p*0 at he
  rw [mul_add,hleft,mul_zero] at he
  exact (eq_div_iff (pow_ne_zero 2 hp)).2 (by nlinarith only [he])

theorem frame_determinant {p q : ℝ} (hp : p ≠ 0) : (frame p q).determinant = 1 := by
  simp only [frame,Matrix2.determinant,zero_mul,sub_zero]
  exact mul_inv_cancel₀ hp

theorem frame_inverse {p q : ℝ} (hp : p ≠ 0) :
    (frameInv p q).mul (frame p q) = ⟨1,0,0,1⟩ ∧
    (frame p q).mul (frameInv p q) = ⟨1,0,0,1⟩ := by
  constructor <;> apply Matrix2.eq_of_entries <;>
    simp only [frame,frameInv,Matrix2.mul] <;> field_simp [hp] <;> ring

/-- If `B` is the state Jacobian, these are the components of `Eα`.
`(dp,dq)` is `L(p,q)` for the first column `(p,q)` of the frame. -/
def defectDerivative (B : Matrix2) (p q dp dq : ℝ) : ℝ × ℝ :=
  ⟨B.a*p+B.b*q-dp,B.c*p+B.d*q-dq⟩

def triangle (T : ℝ) : Matrix2 := ⟨0,T,0,0⟩

def defectMatrix (p q : ℝ) (Eα : ℝ × ℝ) : Matrix2 :=
  ⟨Eα.1/p,0,p*Eα.2-q*Eα.1,-(Eα.1/p)⟩

/-- This is the Jacobian of `(H_y,-H_φ)` with the mixed partials identified. -/
def hamiltonianJacobian (Hφφ Hφy Hyy : ℝ) : Matrix2 := ⟨Hφy,Hyy,-Hφφ,-Hφy⟩

theorem hamiltonian_trace (Hφφ Hφy Hyy : ℝ) :
    (hamiltonianJacobian Hφφ Hφy Hyy).a + (hamiltonianJacobian Hφφ Hφy Hyy).d = 0 := by
  unfold hamiltonianJacobian
  ring

theorem automaticReduction (B : Matrix2) {p : ℝ} (hp : p ≠ 0) (q dp dq : ℝ)
    (htrace : B.a+B.d = 0) :
    (frameInv p q).mul ((B.mul (frame p q)).sub (frameDerivative p dp dq)) =
      (triangle (B.b/p^2)).add (defectMatrix p q (defectDerivative B p q dp dq)) := by
  have hd : B.d = -B.a := by linarith only [htrace]
  apply Matrix2.eq_of_entries <;>
    simp only [Matrix2.mul,Matrix2.sub,Matrix2.add,frame,frameInv,frameDerivative,triangle,
      defectMatrix,defectDerivative,hd] <;> field_simp [hp] <;> ring

theorem automaticReduction_hamiltonian (Hφφ Hφy Hyy : ℝ) {p : ℝ} (hp : p ≠ 0) (q dp dq : ℝ) :
    let B := hamiltonianJacobian Hφφ Hφy Hyy
    (frameInv p q).mul ((B.mul (frame p q)).sub (frameDerivative p dp dq)) =
      (triangle (Hyy/p^2)).add (defectMatrix p q (defectDerivative B p q dp dq)) :=
  automaticReduction (hamiltonianJacobian Hφφ Hφy Hyy) hp q dp dq
    (hamiltonian_trace Hφφ Hφy Hyy)

def vectorAdd (x y : ℝ × ℝ) : ℝ × ℝ := ⟨x.1+y.1,x.2+y.2⟩

def vectorSub (x y : ℝ × ℝ) : ℝ × ℝ := ⟨x.1-y.1,x.2-y.2⟩

def coordinateCorrection (B : Matrix2) (p q : ℝ) (E ξ : ℝ × ℝ) : ℝ × ℝ :=
  vectorAdd ((frameInv p q).act E) ((triangle (B.b/p^2)).act ξ)

/-- The product rule for `L(Nξ)` contributes both `LN ξ` and `N(Lξ)`.
The scalar equations prescribe `Lξ = N⁻¹ E + (T ξ₂,0)`. -/
theorem correction_residual (B : Matrix2) {p : ℝ} (hp : p ≠ 0) (q dp dq : ℝ)
    (htrace : B.a+B.d = 0) (E ξ Lξ : ℝ × ℝ)
    (hlinear : Lξ = coordinateCorrection B p q E ξ) :
    let N := frame p q
    let LN := frameDerivative p dp dq
    vectorSub (vectorAdd E (B.act (N.act ξ))) (vectorAdd (LN.act ξ) (N.act Lξ)) =
      N.act ((defectMatrix p q (defectDerivative B p q dp dq)).act ξ) := by
  dsimp only
  have hd : B.d = -B.a := by linarith only [htrace]
  rw [hlinear]
  apply Prod.ext <;>
    simp only [coordinateCorrection,frame,frameInv,frameDerivative,defectMatrix,
      defectDerivative,triangle,Matrix2.act,vectorAdd,vectorSub,hd] <;>
    field_simp [hp] <;> ring

/-- A trace-free nonzero-defect example detects incorrectly dropping (9)'s residual. -/
theorem residual_cannot_be_dropped :
    let B : Matrix2 := ⟨1,2,3,-1⟩
    (frameInv 1 0).mul ((B.mul (frame 1 0)).sub (frameDerivative 1 0 0)) ≠ triangle 2 := by
  dsimp only
  intro h
  have ha := congrArg Matrix2.a h
  norm_num [Matrix2.mul,Matrix2.sub,frame,frameInv,frameDerivative,triangle] at ha

end KAMSpin
