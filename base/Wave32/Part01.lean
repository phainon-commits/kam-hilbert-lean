import Base32
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Pairing

/- KAMWave.Core -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open scoped InnerProductSpace

abbrev Space25 := lp (fun _ : ℕ => ℂ) 2
def atom25 (i : ℕ) : Space25 := lp.single 2 i 1
def beam25 (i j : ℕ) := atom25 i + atom25 j
def avg25 (i j : ℕ) (x : ℕ → ℂ) := (x i + x j)/2
def turn25 (i j : ℕ) (z : ℂ) (x : Space25) : Space25 :=
  x + ((z-1)*avg25 i j x) • beam25 i j
def push25 (i j : ℕ) (z dz : ℂ) (x v : ℕ → ℂ) (k : ℕ) :=
  v k + ((z-1)*avg25 i j v + dz*avg25 i j x) * beam25 i j k

structure Phase25 (d : ℕ) where
  val : (Fin d → Circle) → Circle
  rate : (Fin d → ℝ) → (Fin d → Circle) → ℝ
  cont : Continuous val
  deriv : ∀ (ω b : Fin d → ℝ) (t : ℝ),
    let p := fun j => Circle.exp ((b+t • ω) j)
    HasDerivAt (fun s : ℝ => (val (fun j => Circle.exp ((b+s • ω) j)) : ℂ))
      (Complex.I * (rate ω p : ℂ) * (val p : ℂ)) t

/-- The original entire-extension condition is separate from real dynamics. -/
def Phase25.Entire {d : ℕ} (U : Phase25 d) : Prop :=
  ∃ E : (Fin d → ℂ) → ℂ, Differentiable ℂ E ∧
    ∀ b : Fin d → ℝ, E (fun j => b j) = U.val (fun j => Circle.exp (b j))

end KAMDrift.MatrixNF

end
end

/- KAMWave.Jets -/
section

/-! The finite coordinate change acts on first derivatives without
requiring the velocity to belong to the Hilbert space. -/
noncomputable section
namespace KAMDrift.MatrixNF

theorem push25_deriv (i j : ℕ) {t : ℝ} {z : ℝ → ℂ} {dz : ℂ}
    {x : ℝ → Space25} {v : ℕ → ℂ} (hz : HasDerivAt z dz t)
    (hx : ∀ k, HasDerivAt (fun s => x s k) (v k) t) (k : ℕ) :
    HasDerivAt (fun s => turn25 i j (z s) (x s) k) (push25 i j (z t) dz (x t) v k) t := by
  have ha : HasDerivAt (fun s => avg25 i j (x s)) (avg25 i j v) t :=
    ((hx i).add (hx j)).div_const 2
  simp only [turn25,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,push25]
  rw [add_comm ((z t-1)*avg25 i j v)]
  exact (hx k).add (((hz.sub_const 1).mul ha).mul_const (beam25 i j k))

theorem push25_mul {i j : ℕ} (h : i ≠ j) (z w dz dw : ℂ) (x : Space25) (v : ℕ → ℂ) :
    push25 i j z dz (turn25 i j w x) (push25 i j w dw x v) =
      push25 i j (z*w) (dz*w+z*dw) x v := by
  have hi : beam25 i j i = 1 := by
    rw [beam25,atom25,atom25,lp.coeFn_add,Pi.add_apply,lp.single_apply_self,
      lp.single_apply_ne _ _ _ h,add_zero]
  have hj : beam25 i j j = 1 := by
    rw [beam25,atom25,atom25,lp.coeFn_add,Pi.add_apply,lp.single_apply_self,
      lp.single_apply_ne _ _ _ h.symm,zero_add]
  have h1 : avg25 i j (turn25 i j w x) = w * avg25 i j x := by
    simp only [avg25,turn25,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,hi,hj]
    ring
  have h2 : avg25 i j (push25 i j w dw x v) = w * avg25 i j v + dw * avg25 i j x := by
    simp only [avg25,push25,hi,hj]
    ring
  funext k
  rw [push25,h1,h2,push25,push25]
  ring

theorem push25_id (i j : ℕ) (x : Space25) (v : ℕ → ℂ) :
    push25 i j 1 0 x v = v := by
  funext k
  simp [push25]

theorem phase25_inv_deriv {d : ℕ} (C : Phase25 d) (ω b : Fin d → ℝ) (t : ℝ) :
    let p := fun j => Circle.exp ((b+t • ω) j)
    HasDerivAt (fun s : ℝ => (((C.val (fun j => Circle.exp ((b+s • ω) j)))⁻¹ : Circle) : ℂ))
      (-(Complex.I * (C.rate ω p : ℂ)) * ((C.val p)⁻¹ : Circle)) t := by
  intro p
  have h := (C.val p).coe_ne_zero
  convert! (C.deriv ω b t).inv h using 1
  change -(Complex.I * (C.rate ω p : ℂ)) * (C.val p : ℂ)⁻¹ =
    -(Complex.I * (C.rate ω p : ℂ) * (C.val p : ℂ))/(C.val p : ℂ)^2
  field_simp

end KAMDrift.MatrixNF

end
end

/- KAMWave.Unit -/
section

/-! The two-coordinate phase plate. Its distinguished line is spanned
by the sum of the two coordinate vectors. No smallness is needed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open scoped InnerProductSpace
variable {i j : ℕ}

theorem beam25_left (h : i ≠ j) : beam25 i j i = 1 := by
  rw [beam25,atom25,atom25,lp.coeFn_add,Pi.add_apply,lp.single_apply_self,
    lp.single_apply_ne _ _ _ h,add_zero]

theorem beam25_right (h : i ≠ j) : beam25 i j j = 1 := by
  rw [beam25,atom25,atom25,lp.coeFn_add,Pi.add_apply,lp.single_apply_self,
    lp.single_apply_ne _ _ _ h.symm,zero_add]

theorem beam25_off {k : ℕ} (hi : k ≠ i) (hj : k ≠ j) : beam25 i j k = 0 := by
  rw [beam25,atom25,atom25,lp.coeFn_add,Pi.add_apply,
    lp.single_apply_ne _ _ _ hi,lp.single_apply_ne _ _ _ hj,add_zero]

theorem turn25_apply (i j : ℕ) (z : ℂ) (x : Space25) (k : ℕ) :
    turn25 i j z x k = x k + (z-1)*avg25 i j x*beam25 i j k := rfl

theorem turn25_off {k : ℕ} (hi : k ≠ i) (hj : k ≠ j) (z : ℂ) (x : Space25) :
    turn25 i j z x k = x k := by
  rw [turn25_apply,beam25_off hi hj,mul_zero,add_zero]

theorem avg25_turn (h : i ≠ j) (z : ℂ) (x : Space25) :
    avg25 i j (turn25 i j z x) = z * avg25 i j x := by
  simp only [avg25,turn25_apply,beam25_left h,beam25_right h]
  ring

theorem turn25_mul (h : i ≠ j) (z w : ℂ) (x : Space25) :
    turn25 i j z (turn25 i j w x) = turn25 i j (z*w) x := by
  apply lp.ext
  funext k
  rw [turn25_apply,avg25_turn h,turn25_apply,turn25_apply]
  ring

theorem turn25_one (i j : ℕ) (x : Space25) : turn25 i j 1 x = x := by
  simp [turn25]

theorem turn25_hol (i j : ℕ) :
    Differentiable ℂ (fun p : ℂ × Space25 => turn25 i j p.1 p.2) := by
  have hd (k : ℕ) : Differentiable ℂ (fun p : ℂ × Space25 => p.2 k) :=
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).differentiable.comp differentiable_snd
  have hv : Differentiable ℂ (fun p : ℂ × Space25 => avg25 i j p.2) := by
    simp only [avg25,div_eq_mul_inv]
    exact ((hd i).add (hd j)).mul (differentiable_const _)
  exact differentiable_snd.add (((differentiable_fst.sub (differentiable_const (1:ℂ))).mul
    hv).smul (differentiable_const (beam25 i j)))

theorem turn25_joint (i j : ℕ) :
    Continuous (fun p : ℂ × Space25 => turn25 i j p.1 p.2) :=
  (turn25_hol i j).continuous

def turn25_clm (i j : ℕ) (z : ℂ) : Space25 →L[ℂ] Space25 where
  toFun := turn25 i j z
  map_add' x y := by
    apply lp.ext
    funext k
    simp only [turn25_apply,avg25,lp.coeFn_add,Pi.add_apply]
    ring
  map_smul' c x := by
    apply lp.ext
    funext k
    simp only [turn25_apply,avg25,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
  cont := (turn25_joint i j).comp ((continuous_const (y:=z)).prodMk continuous_id)

theorem turn25_clm_apply (i j : ℕ) (z : ℂ) (x : Space25) :
    turn25_clm i j z x = turn25 i j z x := rfl

def proj25 (i j : ℕ) (x : Space25) := avg25 i j x • beam25 i j

theorem inner_beam25 (i j : ℕ) (x : Space25) : ⟪beam25 i j,x⟫_ℂ = x i + x j := by
  rw [beam25,atom25,atom25,inner_add_left,lp.inner_single_left,lp.inner_single_left]
  change x i * star (1:ℂ) + x j * star (1:ℂ) = _
  rw [star_one,mul_one,mul_one]

theorem proj25_orth (h : i ≠ j) (x : Space25) :
    ⟪proj25 i j x,x-proj25 i j x⟫_ℂ = 0 := by
  rw [proj25,inner_smul_left,inner_sub_right,inner_smul_right,inner_beam25,inner_beam25,
    beam25_left h,beam25_right h]
  unfold avg25
  ring

theorem turn25_split (i j : ℕ) (z : ℂ) (x : Space25) :
    turn25 i j z x = z • proj25 i j x + (x-proj25 i j x) := by
  rw [turn25,← smul_smul,← proj25,sub_smul,one_smul]
  abel

theorem turn25_norm_sq (h : i ≠ j) (z : ℂ) (x : Space25) :
    ‖turn25 i j z x‖^2 = ‖z‖^2 * ‖proj25 i j x‖^2 + ‖x-proj25 i j x‖^2 := by
  have ho : ⟪z • proj25 i j x,x-proj25 i j x⟫_ℂ = 0 := by
    rw [inner_smul_left,proj25_orth h,mul_zero]
  rw [turn25_split,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,
    ← sq,← sq,norm_smul,mul_pow]

theorem proj25_pythagoras (h : i ≠ j) (x : Space25) :
    ‖x‖^2 = ‖proj25 i j x‖^2 + ‖x-proj25 i j x‖^2 := by
  simpa only [turn25_one,norm_one,one_pow,one_mul] using turn25_norm_sq h 1 x

theorem turn25_norm (h : i ≠ j) (z : Circle) (x : Space25) :
    ‖turn25 i j (z:ℂ) x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [turn25_norm_sq h,Circle.norm_coe,one_pow,one_mul,← proj25_pythagoras h]

theorem turn25_dist (h : i ≠ j) (z : Circle) (x y : Space25) :
    ‖turn25 i j (z:ℂ) x - turn25 i j (z:ℂ) y‖ = ‖x-y‖ := by
  rw [← turn25_clm_apply,← turn25_clm_apply,← map_sub,turn25_clm_apply,turn25_norm h]

theorem turn25_displacement (i j : ℕ) (z : ℂ) (x : Space25) :
    ‖turn25 i j z x - x‖ = ‖z-1‖ * ‖proj25 i j x‖ := by
  rw [turn25,add_sub_cancel_left,← smul_smul,← proj25,norm_smul]

theorem turn25_close (h : i ≠ j) (z : ℂ) (x : Space25) :
    ‖turn25 i j z x - x‖ ≤ ‖z-1‖ * ‖x‖ := by
  rw [turn25_displacement]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith only [proj25_pythagoras h x,sq_nonneg (‖x-proj25 i j x‖),norm_nonneg x]

end KAMDrift.MatrixNF

end
end

/- KAMWave.Parallel -/
section

/-! A single phase simultaneously applied to the symmetric modes of
arbitrarily many disjoint pairs. Fixed points receive the phase directly. -/
noncomputable section
namespace KAMDrift.MatrixNF
open scoped InnerProductSpace

variable (f : ℕ → ℕ) (h : Function.Involutive f)

def parPerm25 : Space25 →ₗᵢ[ℂ] Space25 :=
  copy23 f h.injective f h (fun _ => True)
    (fun n => iff_of_true trivial ⟨f n,h n⟩)

theorem parPerm25_apply (x : Space25) (k : ℕ) : parPerm25 f h x k = x (f k) := rfl

theorem parPerm25_inv (x : Space25) : parPerm25 f h (parPerm25 f h x) = x := by
  apply lp.ext
  funext k
  rw [parPerm25_apply,parPerm25_apply,h k]

def parProj25 : Space25 →L[ℂ] Space25 :=
  (2:ℂ)⁻¹ • (ContinuousLinearMap.id ℂ Space25 + (parPerm25 f h).toContinuousLinearMap)

theorem parProj25_apply (x : Space25) (k : ℕ) : parProj25 f h x k = avg25 k (f k) x := by
  change (2:ℂ)⁻¹ * (x k + x (f k)) = (x k + x (f k))/2
  ring

theorem parProj25_even (x : Space25) :
    parPerm25 f h (parProj25 f h x) = parProj25 f h x := by
  apply lp.ext
  funext k
  rw [parPerm25_apply,parProj25_apply,parProj25_apply,h k,avg25,avg25,add_comm]

theorem parProj25_odd (x : Space25) :
    parPerm25 f h (x-parProj25 f h x) = -(x-parProj25 f h x) := by
  rw [map_sub,parProj25_even]
  apply lp.ext
  funext k
  simp only [lp.coeFn_neg,lp.coeFn_sub,Pi.neg_apply,Pi.sub_apply,parPerm25_apply,parProj25_apply,avg25]
  ring

theorem parProj25_orth (x : Space25) :
    ⟪parProj25 f h x,x-parProj25 f h x⟫_ℂ = 0 := by
  have e := (parPerm25 f h).inner_map_map (parProj25 f h x) (x-parProj25 f h x)
  rw [parProj25_even,parProj25_odd,inner_neg_right] at e
  linear_combination -(1/2 : ℂ) * e

def par25 (z : ℂ) (x : Space25) := x + (z-1) • parProj25 f h x

theorem par25_apply (z : ℂ) (x : Space25) (k : ℕ) :
    par25 f h z x k = x k + (z-1)*avg25 k (f k) x := by
  rw [par25,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,parProj25_apply]

theorem par25_avg (z : ℂ) (x : Space25) (k : ℕ) :
    avg25 k (f k) (par25 f h z x) = z * avg25 k (f k) x := by
  simp only [avg25,par25_apply,h k]
  ring

theorem par25_mul (z w : ℂ) (x : Space25) :
    par25 f h z (par25 f h w x) = par25 f h (z*w) x := by
  apply lp.ext
  funext k
  rw [par25_apply,par25_avg,par25_apply,par25_apply]
  ring

theorem par25_one (x : Space25) : par25 f h 1 x = x := by
  simp [par25]

theorem par25_hol :
    Differentiable ℂ (fun p : ℂ × Space25 => par25 f h p.1 p.2) :=
  differentiable_snd.add ((differentiable_fst.sub (differentiable_const (1:ℂ))).smul
    ((parProj25 f h).differentiable.comp differentiable_snd))

theorem par25_joint :
    Continuous (fun p : ℂ × Space25 => par25 f h p.1 p.2) :=
  (par25_hol f h).continuous

def par25_clm (z : ℂ) : Space25 →L[ℂ] Space25 :=
  ContinuousLinearMap.id ℂ Space25 + (z-1) • parProj25 f h

theorem par25_clm_apply (z : ℂ) (x : Space25) :
    par25_clm f h z x = par25 f h z x := rfl

theorem par25_split (z : ℂ) (x : Space25) :
    par25 f h z x = z • parProj25 f h x + (x-parProj25 f h x) := by
  rw [par25,sub_smul,one_smul]
  abel

theorem par25_norm_sq (z : ℂ) (x : Space25) :
    ‖par25 f h z x‖^2 = ‖z‖^2 * ‖parProj25 f h x‖^2 + ‖x-parProj25 f h x‖^2 := by
  have ho : ⟪z • parProj25 f h x,x-parProj25 f h x⟫_ℂ = 0 := by
    rw [inner_smul_left,parProj25_orth,mul_zero]
  rw [par25_split,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,
    ← sq,← sq,norm_smul,mul_pow]

theorem parProj25_pythagoras (x : Space25) :
    ‖x‖^2 = ‖parProj25 f h x‖^2 + ‖x-parProj25 f h x‖^2 := by
  simpa only [par25_one,norm_one,one_pow,one_mul] using par25_norm_sq f h 1 x

theorem par25_norm (z : Circle) (x : Space25) :
    ‖par25 f h (z:ℂ) x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [par25_norm_sq,Circle.norm_coe,one_pow,one_mul,← parProj25_pythagoras]

theorem par25_close (z : ℂ) (x : Space25) :
    ‖par25 f h z x - x‖ ≤ ‖z-1‖ * ‖x‖ := by
  rw [par25,add_sub_cancel_left,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  nlinarith only [parProj25_pythagoras f h x,sq_nonneg (‖x-parProj25 f h x‖),norm_nonneg x]

end KAMDrift.MatrixNF

end
end

/- KAMWave.ParallelJets -/
section

/-! Coordinate derivatives under a simultaneous phase change on the orbits
of an involution. No Hilbert norm of the velocity is required. -/
noncomputable section
namespace KAMDrift.MatrixNF

def parPush25 (f : ℕ → ℕ) (z dz : ℂ) (x v : ℕ → ℂ) (k : ℕ) :=
  v k + ((z-1)*avg25 k (f k) v + dz*avg25 k (f k) x)

theorem parPush25_deriv (f : ℕ → ℕ) (h : Function.Involutive f)
    {t : ℝ} {z : ℝ → ℂ} {dz : ℂ} {x : ℝ → Space25} {v : ℕ → ℂ}
    (hz : HasDerivAt z dz t) (hx : ∀ k, HasDerivAt (fun s => x s k) (v k) t) (k : ℕ) :
    HasDerivAt (fun s => par25 f h (z s) (x s) k)
      (parPush25 f (z t) dz (x t) v k) t := by
  have ha : HasDerivAt (fun s => avg25 k (f k) (x s)) (avg25 k (f k) v) t :=
    ((hx k).add (hx (f k))).div_const 2
  simp only [par25_apply,parPush25]
  rw [add_comm ((z t-1)*avg25 k (f k) v)]
  exact (hx k).add ((hz.sub_const 1).mul ha)

theorem parPush25_mul (f : ℕ → ℕ) (h : Function.Involutive f)
    (z w dz dw : ℂ) (x : Space25) (v : ℕ → ℂ) :
    parPush25 f z dz (par25 f h w x) (parPush25 f w dw x v) =
      parPush25 f (z*w) (dz*w+z*dw) x v := by
  funext k
  have hvelocity : avg25 k (f k) (parPush25 f w dw x v) =
      w * avg25 k (f k) v + dw * avg25 k (f k) x := by
    simp only [avg25,parPush25,h k]
    ring
  rw [parPush25,par25_avg,hvelocity,parPush25,parPush25]
  ring

theorem parPush25_id (f : ℕ → ℕ) (x : Space25) (v : ℕ → ℂ) :
    parPush25 f 1 0 x v = v := by
  funext k
  simp [parPush25]

end KAMDrift.MatrixNF

end
end

/- KAMWave.Mask -/
section

/-! Local and simultaneous rotations, including infinitely many pairs. -/
noncomputable section
namespace KAMDrift.MatrixNF

inductive Mask25
  | pair (i j : ℕ) (hne : i ≠ j)
  | bank (f : ℕ → ℕ) (h : Function.Involutive f)

namespace Mask25
variable (M : Mask25)

def turn : Mask25 → ℂ → Space25 → Space25
  | .pair i j _ => turn25 i j
  | .bank f h => par25 f h

def push : Mask25 → ℂ → ℂ → (ℕ → ℂ) → (ℕ → ℂ) → ℕ → ℂ
  | .pair i j _ => push25 i j
  | .bank f _ => parPush25 f

def clm : Mask25 → ℂ → Space25 →L[ℂ] Space25
  | .pair i j _ => turn25_clm i j
  | .bank f h => par25_clm f h

theorem clm_apply (z : ℂ) (x : Space25) : M.clm z x = M.turn z x := by
  cases M with
  | pair i j _ => exact turn25_clm_apply i j z x
  | bank f h => exact par25_clm_apply f h z x

theorem mul (z w : ℂ) (x : Space25) : M.turn z (M.turn w x) = M.turn (z*w) x := by
  cases M with
  | pair _ _ h => exact turn25_mul h z w x
  | bank f h => exact par25_mul f h z w x

theorem one (x : Space25) : M.turn 1 x = x := by
  cases M with
  | pair i j _ => exact turn25_one i j x
  | bank f h => exact par25_one f h x

theorem hol : Differentiable ℂ (fun p : ℂ × Space25 => M.turn p.1 p.2) := by
  cases M with
  | pair i j _ => exact turn25_hol i j
  | bank f h => exact par25_hol f h

theorem joint : Continuous (fun p : ℂ × Space25 => M.turn p.1 p.2) := by
  cases M with
  | pair i j _ => exact turn25_joint i j
  | bank f h => exact par25_joint f h

theorem isometry (z : Circle) (x : Space25) : ‖M.turn z x‖ = ‖x‖ := by
  cases M with
  | pair _ _ h => exact turn25_norm h z x
  | bank f h => exact par25_norm f h z x

theorem close (z : ℂ) (x : Space25) : ‖M.turn z x - x‖ ≤ ‖z-1‖ * ‖x‖ := by
  cases M with
  | pair _ _ h => exact turn25_close h z x
  | bank f h => exact par25_close f h z x

theorem deriv {t : ℝ} {z : ℝ → ℂ} {dz : ℂ}
    {x : ℝ → Space25} {v : ℕ → ℂ} (hz : HasDerivAt z dz t)
    (hx : ∀ k, HasDerivAt (fun s => x s k) (v k) t) (k : ℕ) :
    HasDerivAt (fun s => M.turn (z s) (x s) k) (M.push (z t) dz (x t) v k) t := by
  cases M with
  | pair i j _ => exact push25_deriv i j hz hx k
  | bank f h => exact parPush25_deriv f h hz hx k

theorem push_mul (z w dz dw : ℂ) (x : Space25) (v : ℕ → ℂ) :
    M.push z dz (M.turn w x) (M.push w dw x v) = M.push (z*w) (dz*w+z*dw) x v := by
  cases M with
  | pair _ _ h => exact push25_mul h z w dz dw x v
  | bank f h => exact parPush25_mul f h z w dz dw x v

theorem push_id (x : Space25) (v : ℕ → ℂ) : M.push 1 0 x v = v := by
  cases M with
  | pair i j _ => exact push25_id i j x v
  | bank f _ => exact parPush25_id f x v

theorem push_add (z dz : ℂ) (x y : Space25) (v : ℕ → ℂ) (k : ℕ) :
    M.push z dz x v k + M.turn z y k = M.push z dz x (fun n => v n + y n) k := by
  cases M with
  | pair => simp only [turn,push,push25,turn25_apply,avg25]; ring
  | bank => simp only [turn,push,parPush25,par25_apply,avg25]; ring

inductive Edge : Mask25 → ℕ → ℕ → Prop
  | localPair {i j : ℕ} (h : i ≠ j) : Edge (.pair i j h) i j
  | parallel {f : ℕ → ℕ} {h : Function.Involutive f} {i j : ℕ}
      (hne : i ≠ j) (he : f i = j) : Edge (.bank f h) i j

variable {M} {i j : ℕ}

theorem Edge.ne (e : M.Edge i j) : i ≠ j := by cases e <;> assumption

theorem Edge.push_at (e : M.Edge i j) (z dz : ℂ) (x v : ℕ → ℂ) :
    M.push z dz x v j = v j + ((z-1)*avg25 i j v + dz*avg25 i j x)*1 := by
  cases e with
  | localPair h => rw [push,push25,beam25_right h]
  | @parallel f h _ _ _ he =>
    have hh : f j = i := by rw [← he,h i]
    simp only [push,parPush25,avg25,hh,mul_one,add_comm (x j),add_comm (v j) (v i)]

theorem Edge.atom (e : M.Edge i j) (z : ℂ) :
    M.turn z (atom25 i) = turn25 i j z (atom25 i) := by
  cases e with
  | localPair => rfl
  | @parallel f h _ _ hn he =>
    have hh : f j = i := by rw [← he,h i]
    apply lp.ext
    funext k
    rw [turn,par25_apply,turn25_apply]
    by_cases hi : k = i
    · rw [hi,he,beam25_left hn,mul_one]
    by_cases hj : k = j
    · rw [hj,hh,beam25_right hn,mul_one,avg25,avg25,add_comm (atom25 i j) (atom25 i i)]
    have hk : f k ≠ i := fun hk => hj (h.injective (hk.trans hh.symm))
    rw [beam25_off hi hj,mul_zero,avg25,atom25,lp.single_apply_ne _ _ _ hi,
      lp.single_apply_ne _ _ _ hk,add_zero,zero_div,mul_zero,add_zero]

end Mask25
end KAMDrift.MatrixNF


end
end

/- KAMWave.Geometry -/
section

/-! Each link acts in the same way on both physical components. Its two
sites need not belong to the same spectral level. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
open Filter Topology
open scoped InnerProductSpace

abbrev Pair25 := Fin 2 → Space25
abbrev Ang25 (d : ℕ) := Fin d → Circle
abbrev State25 (d : ℕ) := Ang25 d × Pair25
abbrev Time25 (d : ℕ) := ℝ → State25 d ≃ₜ State25 d
abbrev Lin25 (d : ℕ) := Frequency d → Fin 2 → Space25 → ℕ → ℂ

variable {d : ℕ}

def base25 (b : Frequency d) : Ang25 d := fun k => Circle.exp (b k)
def rot25 (ω : Frequency d) (p : Ang25 d) (t : ℝ) : Ang25 d :=
  fun k => Circle.exp (ω k*t) * p k

theorem rot25_base (ω b : Frequency d) (t : ℝ) :
    rot25 ω (base25 b) t = base25 (b+t • ω) := by
  funext j
  change Circle.exp (ω j*t) * Circle.exp (b j) = Circle.exp (b j+t*ω j)
  rw [mul_comm (ω j),mul_comm,Circle.exp_add]

theorem cont25_base (ω b : Frequency d) : Continuous (fun t : ℝ => base25 (b+t • ω)) := by
  apply continuous_pi
  intro k
  exact Circle.exp.continuous.comp ((continuous_apply k).comp
    (continuous_const.add (continuous_id.smul continuous_const)))

structure Link25 (d : ℕ) where
  mask : Mask25
  phase : Phase25 d

namespace Link25
variable (L : Link25 d)

def act (p : Ang25 d) (x : Space25) := L.mask.turn (L.phase.val p) x
def undo (p : Ang25 d) (x : Space25) := L.mask.turn ((L.phase.val p)⁻¹ : Circle) x

theorem undo_act (p : Ang25 d) (x : Space25) : L.undo p (L.act p x) = x := by
  rw [undo,act,L.mask.mul,← Circle.coe_mul,inv_mul_cancel,Circle.coe_one,L.mask.one]

theorem act_undo (p : Ang25 d) (x : Space25) : L.act p (L.undo p x) = x := by
  rw [act,undo,L.mask.mul,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,L.mask.one]

def send (p : Ang25 d) (x : Pair25) : Pair25 := fun m => L.act p (x m)
def pull (p : Ang25 d) (x : Pair25) : Pair25 := fun m => L.undo p (x m)

theorem send_pull (p : Ang25 d) (x : Pair25) : L.send p (L.pull p x) = x :=
  funext fun _ => L.act_undo _ _

theorem pull_send (p : Ang25 d) (x : Pair25) : L.pull p (L.send p x) = x :=
  funext fun _ => L.undo_act _ _

theorem send_cont : Continuous (fun u : State25 d => L.send u.1 u.2) := by
  refine continuous_pi fun m => (L.mask.joint).comp (f:=fun u : State25 d => ((L.phase.val u.1 : ℂ),u.2 m)) ?_
  exact ((continuous_subtype_val.comp L.phase.cont).comp continuous_fst).prodMk
    ((continuous_apply m).comp continuous_snd)

theorem pull_cont : Continuous (fun u : State25 d => L.pull u.1 u.2) := by
  refine continuous_pi fun m => (L.mask.joint).comp (f:=fun u : State25 d => ((((L.phase.val u.1)⁻¹ : Circle) : ℂ), u.2 m)) ?_
  exact ((continuous_subtype_val.comp L.phase.cont.inv).comp continuous_fst).prodMk
    ((continuous_apply m).comp continuous_snd)

def homeo : State25 d ≃ₜ State25 d where
  toFun u := (u.1,L.send u.1 u.2)
  invFun u := (u.1,L.pull u.1 u.2)
  left_inv u := Prod.ext rfl (L.pull_send u.1 u.2)
  right_inv u := Prod.ext rfl (L.send_pull u.1 u.2)
  continuous_toFun := continuous_fst.prodMk L.send_cont
  continuous_invFun := continuous_fst.prodMk L.pull_cont

def clm (p : Ang25 d) : Pair25 →L[ℂ] Pair25 :=
  ContinuousLinearMap.pi fun m => (L.mask.clm (L.phase.val p)).comp
    (ContinuousLinearMap.proj m)

theorem clm_apply (p : Ang25 d) (x : Pair25) : L.clm p x = L.send p x :=
  funext fun _ => L.mask.clm_apply _ _

theorem send_dist (p : Ang25 d) (x y : Pair25) :
    ‖L.send p x - L.send p y‖ = ‖x-y‖ := by
  have e : L.send p x - L.send p y = L.send p (x-y) := by
    rw [← L.clm_apply,← L.clm_apply,← L.clm_apply, map_sub]
  rw [e]
  have h (u : Pair25) : ‖L.send p u‖ = ‖u‖ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun m => ?_
      exact (L.mask.isometry (L.phase.val p) (u m)).trans_le (norm_le_pi_norm u m)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun m => ?_
    exact (L.mask.isometry (L.phase.val p) (u m)).symm.trans_le (norm_le_pi_norm (L.send p u) m)
  exact h _

theorem send_close (p : Ang25 d) (x : Pair25) :
    ‖L.send p x - x‖ ≤ ‖(L.phase.val p : ℂ)-1‖ * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  exact (L.mask.close (L.phase.val p) (x m)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm x m) (norm_nonneg _))

end Link25
end KAMDrift.MatrixNF

end
end

/- KAMWave.Transport -/
section

/-! Coordinate velocity, including the derivative of the change of variables.
The codomain of the unbounded linear part is deliberately a sequence space
without any summability requirement. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
variable {d : ℕ}

def Motion25 (ω b : Frequency d) (G : Lin25 d) (N : Pair25 → Pair25)
    (x : ℝ → Pair25) : Prop :=
  Continuous x ∧ ∀ t m k, HasDerivAt (fun s => x s m k)
    (G (b+t • ω) m (x t m) k + N (x t) m k) t

namespace Link25
variable (L : Link25 d)

def equivariant (N : Pair25 → Pair25) :=
  ∀ p x, N (L.send p x) = L.send p (N x)

def coeff (ω : Frequency d) (p : Ang25 d) := symbol (L.phase.rate ω p)

def change (ω : Frequency d) (G : Lin25 d) : Lin25 d := fun b m y =>
  let p := base25 b
  let z : ℂ := L.phase.val p
  let x := L.undo p y
  L.mask.push z (L.coeff ω p * z) x (G b m x)

def along (ω b : Frequency d) (x : ℝ → Pair25) (s : ℝ) :=
  L.send (base25 (b+s • ω)) (x s)

def against (ω b : Frequency d) (y : ℝ → Pair25) (s : ℝ) :=
  L.pull (base25 (b+s • ω)) (y s)

theorem against_along (ω b : Frequency d) (x : ℝ → Pair25) :
    L.against ω b (L.along ω b x) = x := funext fun _ => L.pull_send _ _

theorem along_against (ω b : Frequency d) (y : ℝ → Pair25) :
    L.along ω b (L.against ω b y) = y := funext fun _ => L.send_pull _ _

theorem rhs (ω b : Frequency d) (G : Lin25 d) {N : Pair25 → Pair25}
    (he : L.equivariant N) (x : Pair25) (m : Fin 2) :
    let p := base25 b
    let z : ℂ := L.phase.val p
    (fun k => L.change ω G b m (L.send p x m) k + N (L.send p x) m k) =
      L.mask.push z (L.coeff ω p * z) (x m) (fun k => G b m (x m) k + N x m k) := by
  intro p z
  funext k
  rw [he p x]
  simp only [change,send,L.undo_act,p,z]
  exact L.mask.push_add z (L.coeff ω p * z) (x m) (N x m) (G b m (x m)) k

theorem undo_rhs (ω b : Frequency d) (G : Lin25 d) {N : Pair25 → Pair25}
    (he : L.equivariant N) (y : Pair25) (m : Fin 2) :
    let p := base25 b
    let w : ℂ := ((L.phase.val p)⁻¹ : Circle)
    L.mask.push w (-L.coeff ω p * w) (y m)
      (fun k => L.change ω G b m (y m) k + N y m k) =
      fun k => G b m (L.pull p y m) k + N (L.pull p y) m k := by
  intro p w
  obtain ⟨x,rfl⟩ : ∃ x, y = L.send p x := ⟨_,(L.send_pull p y).symm⟩
  rw [L.pull_send,L.rhs ω b G he]
  change L.mask.push _ _ (L.mask.turn (L.phase.val p) (x m)) _ = _
  rw [L.mask.push_mul]
  have hz : w * (L.phase.val p : ℂ) = 1 := by
    unfold w
    rw [← Circle.coe_mul,inv_mul_cancel,Circle.coe_one]
  have hd : -L.coeff ω p * w * (L.phase.val p : ℂ) +
      w * (L.coeff ω p * (L.phase.val p : ℂ)) = 0 := by ring
  rw [hz,hd,L.mask.push_id]

variable {ω b : Frequency d} {G : Lin25 d} {N : Pair25 → Pair25}

theorem forward (he : L.equivariant N) {x : ℝ → Pair25} (hx : Motion25 ω b G N x) :
    Motion25 ω b (L.change ω G) N (L.along ω b x) := by
  refine ⟨L.send_cont.comp ((cont25_base ω b).prodMk hx.1),fun t m k => ?_⟩
  have h := L.mask.deriv (x:=fun s => x s m)
    (v:=fun k => G (b+t • ω) m (x t m) k + N (x t) m k)
    (L.phase.deriv ω b t) (hx.2 t m) k
  exact (congrArg (fun v : ℕ → ℂ => v k) (L.rhs ω (b+t • ω) G he (x t) m)).symm ▸ h

theorem backward (he : L.equivariant N) {y : ℝ → Pair25} (hy : Motion25 ω b (L.change ω G) N y) :
    Motion25 ω b G N (L.against ω b y) := by
  refine ⟨L.pull_cont.comp ((cont25_base ω b).prodMk hy.1),fun t m k => ?_⟩
  have h := L.mask.deriv (x:=fun s => y s m)
    (v:=fun k => L.change ω G (b+t • ω) m (y t m) k + N (y t) m k)
    (phase25_inv_deriv L.phase ω b t) (hy.2 t m) k
  exact (congrArg (fun v : ℕ → ℂ => v k) (L.undo_rhs ω (b+t • ω) G he (y t) m)) ▸ h

end Link25
end KAMDrift.MatrixNF

end
end

/- KAMWave.Linear -/
section

/-! Linearity in the physical coordinates is separate from time dependence.
The diagonal need not give a bounded operator on the whole space. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ}

def Linear25 (G : Lin25 d) : Prop :=
  ∀ b m (x y : Space25) (a : ℂ) k,
    G b m (a • x + y) k = a * G b m x k + G b m y k

theorem Mask25.push_linear (M : Mask25) (z dz a : ℂ) (x y : Space25) (v w : ℕ → ℂ) (k : ℕ) :
    M.push z dz (a • x+y : Space25) (fun n => a*v n+w n) k =
      a * M.push z dz x v k + M.push z dz y w k := by
  cases M with
  | pair =>
    simp only [push,push25,avg25,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  | bank =>
    simp only [push,parPush25,avg25,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem Linear25.change {G : Lin25 d} (hg : Linear25 G) (L : Link25 d) (ω : Frequency d) :
    Linear25 (L.change ω G) := by
  intro b m x y a k
  let p := base25 b
  have he : L.undo p (a • x + y) = a • L.undo p x + L.undo p y := by
    simp only [Link25.undo,← L.mask.clm_apply,map_add,map_smul]
  have hf : G b m (a • L.undo p x + L.undo p y) =
      fun n => a*G b m (L.undo p x) n + G b m (L.undo p y) n := funext (hg b m _ _ a)
  unfold Link25.change
  dsimp only
  rw [he,hf]
  exact L.mask.push_linear _ _ _ _ _ _ _ _

def source25 (a : ℕ → ℝ) (P : Point d → HS) (B : Fin 2 → Space25 →L[ℂ] Space25) :
    Lin25 d := fun b m x k =>
  mv (P (lift b)) x k - symbol (a k)*x k + (Complex.I • B m x : Space25) k

theorem source25_linear (a : ℕ → ℝ) (P : Point d → HS) (B : Fin 2 → Space25 →L[ℂ] Space25) :
    Linear25 (source25 a P B) := by
  intro b m x y c k
  simp only [source25,map_add,map_smul,lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  ring

end KAMDrift.MatrixNF

end
end

/- KAMWave.Flow -/
section

/-! A genuine equation on all initial data, with its new linear coefficients
specified before transport of any invariant graph. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
variable {d : ℕ}

structure Flow25 (ω : Frequency d) (G : Lin25 d) (N : Pair25 → Pair25)
    (Φ : Time25 d) : Prop where
  joint : Continuous (fun p : ℝ × State25 d => Φ p.1 p.2)
  zero : ∀ p, Φ 0 p = p
  add : ∀ s t p, Φ t (Φ s p) = Φ (s+t) p
  inverse : ∀ t, (Φ t).symm = Φ (-t)
  base : ∀ t p, (Φ t p).1 = rot25 ω p.1 t
  solves : ∀ b x, Motion25 ω b G N (fun t => (Φ t (base25 b,x)).2)
  unique : ∀ b x u, Motion25 ω b G N u → u 0 = x →
    u = fun t => (Φ t (base25 b,x)).2

namespace Link25
variable (L : Link25 d) {ω : Frequency d} {G : Lin25 d} {N : Pair25 → Pair25}
  {Φ : Time25 d}

def transport (U : Time25 d) : Time25 d :=
  fun t => L.homeo.symm.trans ((U t).trans L.homeo)

theorem transport_apply (U : Time25 d) (t : ℝ) (p : State25 d) :
    L.transport U t p = L.homeo (U t (L.homeo.symm p)) := rfl

theorem solution (H : Flow25 ω G N Φ) (b : Frequency d) (x : Pair25) :
    (fun t => (L.transport Φ t (base25 b,x)).2) =
      L.along ω b (fun t => (Φ t (base25 b,L.pull (base25 b) x)).2) := by
  funext t
  let y := (base25 b,L.pull (base25 b) x)
  change L.send (Φ t y).1 (Φ t y).2 = L.send (base25 (b+t • ω)) (Φ t y).2
  rw [H.base]
  exact congrArg (fun p => L.send p (Φ t y).2) (rot25_base ω b t)

theorem flow (he : L.equivariant N) (H : Flow25 ω G N Φ) :
    Flow25 ω (L.change ω G) N (L.transport Φ) := by
  constructor
  · exact L.homeo.continuous.comp (H.joint.comp
      (continuous_fst.prodMk (L.homeo.symm.continuous.comp continuous_snd)))
  · intro p
    rw [transport_apply,H.zero,L.homeo.apply_symm_apply]
  · intro s t p
    rw [transport_apply,transport_apply,transport_apply,L.homeo.symm_apply_apply,H.add]
  · intro t
    apply Homeomorph.ext
    intro p
    change L.homeo ((Φ t).symm (L.homeo.symm p)) = L.homeo (Φ (-t) (L.homeo.symm p))
    rw [H.inverse]
  · intro t p
    exact H.base t (L.homeo.symm p)
  · intro b x
    rw [L.solution H]
    exact L.forward he (H.solves b _)
  intro b x y hy hy0
  have hb := L.backward he hy
  have hz : L.against ω b y 0 = L.pull (base25 b) x := by
    rw [against,zero_smul,add_zero,hy0]
  rw [L.solution H,← H.unique b _ _ hb hz,L.along_against]

end Link25
end KAMDrift.MatrixNF

end
end

/- KAMWave.Graphs -/
section

/-! Closed embeddings and complex analyticity survive a link. An arbitrary
number of links is allowed, with overlapping pairs and different phases. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
open Filter Topology
variable {d : ℕ}

abbrev Graph25 (d : ℕ) := Ang25 d → Ang25 2 → Pair25

def Hol25 (Z : Graph25 d) (ρ : ℝ) :=
  ∃ H : Point d × Point 2 → Pair25, DifferentiableOn ℂ H (strip d ρ ×ˢ Set.univ) ∧
    ∀ b q, H (lift b,lift q) = Z (base25 b) (base25 q)

structure Rotation25 (U : Time25 d) (ω : Frequency d) (ν : Frequency 2)
    (ρ : ℝ) (Z : Graph25 d) : Prop where
  embedding : IsClosedEmbedding (fun p : Ang25 d × Ang25 2 => (p.1,Z p.1 p.2))
  analytic : Hol25 Z ρ
  rotate : ∀ t p q, U t (p,Z p q) = (rot25 ω p t,Z (rot25 ω p t) (rot25 ν q t))

def Phase25.Extends (U : Phase25 d) (ρ : ℝ) : Prop :=
  ∃ E : Point d → ℂ, DifferentiableOn ℂ E (strip d ρ) ∧
    ∀ b : Frequency d, E (lift b) = (U.val (base25 b) : ℂ)

theorem Phase25.Entire.extendsOn {U : Phase25 d} (h : U.Entire) (ρ : ℝ) :
    U.Extends ρ := by
  obtain ⟨E,hE,hs⟩ := h
  exact ⟨E,hE.differentiableOn,hs⟩

def Extends25 (ls : List (Link25 d)) (ρ : ℝ) := ∀ L ∈ ls, L.phase.Extends ρ

namespace Link25
variable (L : Link25 d) {Z : Graph25 d} {ρ : ℝ}

def liftGraph (X : Graph25 d) : Graph25 d := fun p q => L.send p (X p q)

theorem lift_hol (ha : Hol25 Z ρ) (hs : L.phase.Extends ρ) : Hol25 (L.liftGraph Z) ρ := by
  obtain ⟨U,hU,hu⟩ := ha
  obtain ⟨f,hf,he⟩ := hs
  refine ⟨fun z m => L.mask.turn (f z.1) (U z m),?_,?_⟩
  · apply differentiableOn_pi.mpr
    intro m
    exact (L.mask.hol).comp_differentiableOn
      ((hf.comp differentiable_fst.differentiableOn (show Set.MapsTo Prod.fst (strip d ρ ×ˢ (Set.univ : Set (Point 2))) (strip d ρ) from fun _ hz => hz.1)).prodMk
        ((differentiableOn_pi.mp hU) m))
  intro b q
  funext m
  change L.mask.turn (f (lift b)) (U (lift b,lift q) m) = _
  rw [hu]
  exact congrArg (fun z => L.mask.turn z (Z (base25 b) (base25 q) m)) (he b)

theorem lift_rotation {U : Time25 d} {ω : Frequency d} {ν : Frequency 2}
    (H : Rotation25 U ω ν ρ Z) (hs : L.phase.Extends ρ) :
    Rotation25 (L.transport U) ω ν ρ (L.liftGraph Z) := by
  refine ⟨L.homeo.isClosedEmbedding.comp H.embedding,L.lift_hol H.analytic hs,?_⟩
  intro t p q
  change L.homeo (U t (L.homeo.symm (L.homeo (p,Z p q)))) = _
  rw [L.homeo.symm_apply_apply,H.rotate]
  rfl

end Link25
end KAMDrift.MatrixNF

end
end

/- KAMWave.Chain -/
section

/-! A finite ordered chain. The last list element acts first.
Repeated sites and noncommuting links require no new small divisors. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
variable {d : ℕ}

def net25 : List (Link25 d) → State25 d ≃ₜ State25 d
  | [] => Homeomorph.refl _
  | L :: ls => (net25 ls).trans L.homeo

def system25 (ω : Frequency d) (G : Lin25 d) : List (Link25 d) → Lin25 d
  | [] => G
  | L :: ls => L.change ω (system25 ω G ls)

def orbit25 (ls : List (Link25 d)) (U : Time25 d) : Time25 d :=
  fun t => (net25 ls).symm.trans ((U t).trans (net25 ls))

def chart25 (ls : List (Link25 d)) (Z : Graph25 d) : Graph25 d :=
  fun p q => (net25 ls (p,Z p q)).2

theorem net25_fst (ls : List (Link25 d)) (x : State25 d) :
    (net25 ls x).1 = x.1 := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem net25_cons (L : Link25 d) (ls : List (Link25 d)) (x : State25 d) :
    (net25 (L::ls) x).2 = L.send x.1 (net25 ls x).2 := by
  change L.send (net25 ls x).1 _ = _
  rw [net25_fst]
  rfl

def fibre25 (p : Ang25 d) : List (Link25 d) → Pair25 →L[ℂ] Pair25
  | [] => ContinuousLinearMap.id ℂ _
  | L :: ls => (L.clm p).comp (fibre25 p ls)

theorem fibre25_apply (ls : List (Link25 d)) (p : Ang25 d) (x : Pair25) :
    fibre25 p ls x = (net25 ls (p,x)).2 := by
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    rw [net25_cons,fibre25,ContinuousLinearMap.comp_apply,ih,L.clm_apply]

theorem net25_norm (ls : List (Link25 d)) (p : Ang25 d) (x : Pair25) (m : Fin 2) :
    ‖(net25 ls (p,x)).2 m‖ = ‖x m‖ := by
  induction ls with
  | nil => rfl
  | cons L ls ih =>
    rw [net25_cons]
    exact (L.mask.isometry (L.phase.val p) _).trans ih

theorem net25_dist (ls : List (Link25 d)) (p : Ang25 d) (x y : Pair25) :
    ‖(net25 ls (p,x)).2 - (net25 ls (p,y)).2‖ = ‖x-y‖ := by
  induction ls with
  | nil => rfl
  | cons L ls ih => rw [net25_cons,net25_cons,L.send_dist p,ih]

theorem net25_close (ls : List (Link25 d)) (p : Ang25 d) (x : Pair25) :
    ‖(net25 ls (p,x)).2 - x‖ ≤
    (ls.map fun L => ‖(L.phase.val p : ℂ)-1‖).sum * ‖x‖ := by
  induction ls with
  | nil => simp [net25]
  | cons L ls ih =>
    rw [net25_cons,List.map_cons,List.sum_cons,add_mul,add_comm (_ * ‖x‖)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (L.send p x) _).trans (add_le_add ?_ (L.send_close p x))
    rw [L.send_dist p]
    exact ih

theorem Flow25.chain {ω : Frequency d} {G : Lin25 d} {N : Pair25 → Pair25}
    {U : Time25 d} (H : Flow25 ω G N U) (he : ∀ L : Link25 d, L.equivariant N)
    (ls : List (Link25 d)) : Flow25 ω (system25 ω G ls) N (orbit25 ls U) := by
  induction ls with
  | nil => exact H
  | cons L ls ih => exact L.flow (he L) ih

theorem Rotation25.chain {ω : Frequency d} {ν : Frequency 2} {ρ : ℝ} {Z : Graph25 d}
    {U : Time25 d} (H : Rotation25 U ω ν ρ Z) (ls : List (Link25 d)) (hs : Extends25 ls ρ) :
    Rotation25 (orbit25 ls U) ω ν ρ (chart25 ls Z) := by
  induction ls with
  | nil => exact H
  | cons L ls ih =>
    have hc : chart25 (L::ls) Z = L.liftGraph (chart25 ls Z) :=
      funext fun p => funext fun q => net25_cons L ls (p,Z p q)
    rw [hc]
    exact L.lift_rotation (ih fun l hl => hs l (List.mem_cons_of_mem _ hl)) (hs L (List.mem_cons_self ..))

end KAMDrift.MatrixNF

end
end

/- KAMWave.Phase -/
section

/-! Two explicit analytic phases. In the ripple, the phase angle and its
angular velocity both vary. Its amplitude can be made arbitrarily small. -/
noncomputable section
namespace KAMDrift.MatrixNF

variable {d : ℕ}

theorem circle_deriv25 {g : ℝ → ℝ} {a t : ℝ} (hg : HasDerivAt g a t) :
    HasDerivAt (fun s : ℝ => (Circle.exp (g s) : ℂ))
      (Complex.I * (a : ℂ) * (Circle.exp (g t) : ℂ)) t := by
  simp only [Circle.coe_exp]
  convert! (hg.ofReal_comp.mul_const Complex.I).cexp using 1
  ring

theorem phase_arg_deriv25 (c : Fin d) (ω b : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (b+s • ω) c) (ω c) t := by
  simpa using ((hasDerivAt_id' t).mul_const (ω c)).const_add (b c)

def harmonic25 (c : Fin d) : Phase25 d where
  val p := p c
  rate ω _ := ω c
  cont := continuous_apply c
  deriv ω b t := circle_deriv25 (phase_arg_deriv25 c ω b t)

def ripple25 (c : Fin d) (α : ℝ) : Phase25 d where
  val p := Circle.exp (α * (p c : ℂ).im)
  rate ω p := α * ω c * (p c : ℂ).re
  cont := Circle.exp.continuous.comp
    (continuous_const.mul (Complex.continuous_im.comp (by fun_prop)))
  deriv := by
    intro ω b t
    dsimp only
    simp only [Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re]
    have h : HasDerivAt (fun s : ℝ => α * Real.sin ((b+s • ω) c))
        (α * ω c * Real.cos ((b+t • ω) c)) t := by
      convert! (phase_arg_deriv25 c ω b t).sin.const_mul α using 1
      ring
    exact circle_deriv25 h

theorem ripple25_small (c : Fin d) (α : ℝ) (p : Fin d → Circle) :
    ‖((ripple25 c α).val p : ℂ) - 1‖ ≤ |α| := by
  change ‖(Circle.exp (α * (p c : ℂ).im) : ℂ) - 1‖ ≤ _
  rw [Circle.coe_exp,mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_im_le_norm _).trans
    (Circle.norm_coe (p c)).le)

theorem ripple25_zero (c : Fin d) (p : Fin d → Circle) :
    (ripple25 c 0).val p = 1 := by simp [ripple25]

theorem ripple25_one (c : Fin d) (α : ℝ) :
    (ripple25 c α).val (fun _ => 1) = 1 := by simp [ripple25]

theorem ripple25_quarter (c : Fin d) (α : ℝ) :
    (ripple25 c α).val (fun _ => Circle.exp (Real.pi/2)) = Circle.exp α := by
  simp only [ripple25,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_two,mul_one]

theorem ripple25_im_pos (c : Fin d) {α : ℝ} (hp : 0 < α) (hu : α < Real.pi) :
    0 < ((ripple25 c α).val (fun _ => Circle.exp (Real.pi/2)) : ℂ).im := by
  rw [ripple25_quarter,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  exact Real.sin_pos_of_pos_of_lt_pi hp hu

theorem ripple25_analytic (c : Fin d) (p : Fin d → Circle) (a : ℝ) :
    AnalyticAt ℝ (fun α => ((ripple25 c α).val p : ℂ)) a := by
  apply ContDiffAt.analyticAt
  simp only [ripple25,Circle.coe_exp,Complex.ofReal_mul]
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const).mul contDiffAt_const).cexp

theorem harmonic25_entire (c : Fin d) : (harmonic25 c).Entire :=
  ⟨fun z => Complex.exp (z c * Complex.I),by fun_prop,fun _ => rfl⟩

theorem ripple25_entire (c : Fin d) (α : ℝ) : (ripple25 c α).Entire := by
  refine ⟨fun z => Complex.exp ((α : ℂ) * Complex.sin (z c) * Complex.I),by fun_prop,?_⟩
  intro b
  simp only [ripple25,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Complex.ofReal_mul,
    Complex.ofReal_sin]

end KAMDrift.MatrixNF

end
end

/- KAMWave.PhaseProduct -/
section

/-! Finite products add their angular velocities exactly. This offers
independent ripple amplitudes on different driving angles. -/
noncomputable section
namespace KAMDrift.MatrixNF

variable {d : ℕ}

def Phase25.join (U V : Phase25 d) : Phase25 d where
  val p := U.val p * V.val p
  rate ω p := U.rate ω p + V.rate ω p
  cont := U.cont.mul V.cont
  deriv := by
    intro ω b t
    dsimp only
    simp only [Circle.coe_mul,Complex.ofReal_add]
    convert! (U.deriv ω b t).mul (V.deriv ω b t) using 1
    ring

theorem Phase25.join_small (U V : Phase25 d) (p : Fin d → Circle) :
    ‖((U.join V).val p : ℂ) - 1‖ ≤ ‖(U.val p : ℂ) - 1‖ + ‖(V.val p : ℂ) - 1‖ := by
  simp only [Phase25.join,Circle.coe_mul]
  have h := norm_sub_le_norm_sub_add_norm_sub ((U.val p : ℂ) * V.val p)
    (V.val p : ℂ) 1
  rw [show (U.val p : ℂ) * V.val p - V.val p = ((U.val p : ℂ) - 1) * V.val p by ring,
      norm_mul,Circle.norm_coe,mul_one] at h
  exact h

def still25 (d : ℕ) : Phase25 d where
  val _ := 1
  rate _ _ := 0
  cont := continuous_const
  deriv := by
    intro ω b t
    dsimp only
    rw [Complex.ofReal_zero,mul_zero,zero_mul]
    exact hasDerivAt_const _ _

def ripples25 (α : Fin d → ℝ) : List (Fin d) → Phase25 d
  | [] => still25 d
  | c :: cs => (ripple25 c (α c)).join (ripples25 α cs)

theorem ripples25_small (α : Fin d → ℝ) (cs : List (Fin d)) (p : Fin d → Circle) :
    ‖((ripples25 α cs).val p : ℂ) - 1‖ ≤ (cs.map fun c => |α c|).sum := by
  induction cs with
  | nil => simp [ripples25,still25]
  | cons c cs ih =>
    simp only [ripples25,List.map_cons,List.sum_cons]
    exact (Phase25.join_small _ _ p).trans (add_le_add (ripple25_small c (α c) p) ih)

theorem ripples25_rate (α ω : Fin d → ℝ) (cs : List (Fin d)) (p : Fin d → Circle) :
    (ripples25 α cs).rate ω p = (cs.map fun c => α c * ω c * (p c : ℂ).re).sum := by
  induction cs with
  | nil => simp [ripples25,still25]
  | cons c cs ih =>
    simp only [ripples25,Phase25.join,ripple25,List.map_cons,List.sum_cons,ih]


theorem ripple25_lip (c : Fin d) (α β : ℝ) (p : Fin d → Circle) :
    ‖((ripple25 c α).val p : ℂ) - (ripple25 c β).val p‖ ≤ |α - β| := by
  have ha : (ripple25 c α).val p =
      (ripple25 c (α-β)).val p * (ripple25 c β).val p := by
    simp only [ripple25,← Circle.exp_add,sub_mul,sub_add_cancel]
  rw [ha,Circle.coe_mul,← sub_one_mul,norm_mul,Circle.norm_coe,mul_one]
  exact ripple25_small _ _ _

theorem ripple25_rate_lip (c : Fin d) (α β : ℝ) (ω : Fin d → ℝ) (p : Fin d → Circle) :
    |(ripple25 c α).rate ω p - (ripple25 c β).rate ω p| ≤ |α-β| * |ω c| := by
  simp only [ripple25,← sub_mul,abs_mul]
  exact mul_le_of_le_one_right (by positivity) ((Complex.abs_re_le_norm _).trans
    (Circle.norm_coe (p c)).le)

theorem ripple25_quarter_lower (c : Fin d) {α : ℝ} (hp : 0 ≤ α) (hu : α ≤ Real.pi / 2) :
    2 / Real.pi * α ≤ ((ripple25 c α).val (fun _ => Circle.exp (Real.pi/2)) : ℂ).im := by
  rw [ripple25_quarter,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  exact Real.mul_le_sin hp hu

theorem Phase25.Entire.join {U V : Phase25 d} (h : U.Entire) (h' : V.Entire) :
    (U.join V).Entire := by
  obtain ⟨E,hE,hEr⟩ := h
  obtain ⟨F,hF,hFr⟩ := h'
  exact ⟨fun z => E z * F z,hE.mul hF,fun b => congrArg₂ (fun x y : ℂ => x*y) (hEr b) (hFr b)⟩

theorem still25_entire (d : ℕ) : (still25 d).Entire :=
  ⟨fun _ => 1,differentiable_const _,fun _ => rfl⟩

theorem ripples25_entire (α : Fin d → ℝ) (cs : List (Fin d)) :
    (ripples25 α cs).Entire := by
  induction cs with
  | nil => exact still25_entire d
  | cons c _ ih => exact (ripple25_entire c _).join ih

end KAMDrift.MatrixNF

end
end

/- KAMWave.Bound -/
section

/-! A bounded correction to an unbounded diagonal, assuming a bound
only on differences of paired levels. Everything below is on the full
Hilbert space. In particular no truncation constant occurs. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ}

theorem Linear25.chain {G : Lin25 d} (h : Linear25 G) (ls : List (Link25 d))
    (ω : Frequency d) : Linear25 (system25 ω G ls) := by
  induction ls with
  | nil => exact h
  | cons L ls ih => exact ih.change L ω

def rippleBank25 (f : ℕ → ℕ) (hf : Function.Involutive f) (c : Fin d) (α : ℝ) :
    Link25 d := ⟨.bank f hf,ripple25 c α⟩

def boundedPart25 (P : Point d → HS) (B : Fin 2 → Space25 →L[ℂ] Space25)
    (b : Frequency d) (m : Fin 2) := mv (P (lift b)) + Complex.I • B m

variable (f : ℕ → ℕ) (hf : Function.Involutive f)

def correction25 (z : Circle) (r : ℝ) (S D : Space25 →L[ℂ] Space25) :
    Space25 →L[ℂ] Space25 :=
  let U := par25_clm f hf (z:ℂ)
  let W := par25_clm f hf (↑(z⁻¹) : ℂ)
  let R := (parPerm25 f hf).toContinuousLinearMap
  (U.comp S + (((z:ℂ)-1)/2*Complex.I) • (D.comp R) +
    (symbol r * z) • parProj25 f hf).comp W - S

theorem correction25_apply (z : Circle) (r : ℝ) (S D : Space25 →L[ℂ] Space25)
    (y : Space25) :
    let x := par25 f hf (↑(z⁻¹) : ℂ) y
    correction25 f hf z r S D y =
      par25 f hf z (S x) + (((z:ℂ)-1)/2*Complex.I) • D (parPerm25 f hf x) +
      (symbol r * z) • parProj25 f hf x - S y := by
  rfl

theorem correction25_bound (z : Circle) (r : ℝ) (S D : Space25 →L[ℂ] Space25) :
    ‖correction25 f hf z r S D‖ ≤ (2*‖S‖ + ‖D‖/2)*‖(z:ℂ)-1‖ + |r| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  let x := par25 f hf (↑(z⁻¹) : ℂ) y
  have hn : ‖x‖ = ‖y‖ := par25_norm f hf z⁻¹ y
  have hy : par25 f hf z x = y := by
    unfold x
    rw [par25_mul,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,par25_one]
  let a := ‖(z:ℂ)-1‖
  have h1 : ‖par25 f hf z (S x) - S x‖ ≤ a*(‖S‖*‖y‖) :=
    (par25_close f hf _ _).trans (mul_le_mul_of_nonneg_left
      ((S.le_opNorm x).trans_eq (by rw [hn])) (norm_nonneg _))
  have h2 : ‖S x - S y‖ ≤ ‖S‖ * (a * ‖y‖) := by
    rw [norm_sub_rev,← map_sub]
    apply (S.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := par25_close f hf z x
    rw [hy,hn] at h
    exact h
  have h3 : ‖(((z:ℂ)-1)/2*Complex.I) • D (parPerm25 f hf x)‖ ≤
      a/2 * (‖D‖*‖y‖) := by
    rw [norm_smul,norm_mul,norm_div,Complex.norm_I,mul_one,Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left ((D.le_opNorm _).trans_eq (by rw [LinearIsometry.norm_map,hn]))
      (by positivity)
  have hp : ‖parProj25 f hf x‖ ≤ ‖y‖ := by
    rw [← hn]
    nlinarith only [parProj25_pythagoras f hf x,sq_nonneg (‖x-parProj25 f hf x‖),norm_nonneg x]
  have h4 : ‖(symbol r * (z:ℂ)) • parProj25 f hf x‖ ≤ |r| *‖y‖ := by
    rw [norm_smul,symbol,norm_mul,norm_mul,Complex.norm_I,one_mul,Circle.norm_coe,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  rw [correction25_apply]
  rw [show par25 f hf z (S x) + (((z:ℂ)-1)/2*Complex.I) • D (parPerm25 f hf x) +
       (symbol r * z) • parProj25 f hf x - S y =
       ((par25 f hf z (S x)-S x)+(S x-S y)) + (((z:ℂ)-1)/2*Complex.I) • D (parPerm25 f hf x) +
       (symbol r * z) • parProj25 f hf x by abel]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) h4).trans ?_)
  unfold a
  exact le_of_eq (by ring)

theorem correction25_identity (ω b : Frequency d) (m : Fin 2)
    (a : ℕ → ℝ) (P : Point d → HS) (B : Fin 2 → Space25 →L[ℂ] Space25)
    (D : Space25 →L[ℂ] Space25) (hd : ∀ x k, D x k = ((a k-a (f k) : ℝ):ℂ)*x k)
    (phase : Phase25 d) (y : Space25) (k : ℕ) :
    let L : Link25 d := ⟨.bank f hf,phase⟩
    let p := base25 b
    L.change ω (source25 a P B) b m y k - source25 a P B b m y k =
      correction25 f hf (phase.val p) (phase.rate ω p) (boundedPart25 P B b m) D y k := by
  intro L p
  let z := phase.val p
  let x := par25 f hf (↑(z⁻¹) : ℂ) y
  let S := boundedPart25 P B b m
  have hx : par25 f hf z x = y := by
    unfold x
    rw [par25_mul,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,par25_one]
  have hy : y k = x k + ((z:ℂ)-1)*avg25 k (f k) x := by
    exact (congrArg (fun u : Space25 => u k) hx.symm).trans (par25_apply f hf _ _ _)
  have hs (u : Space25) (j : ℕ) : source25 a P B b m u j = S u j - symbol (a j)*u j := by
    change _ - _ + _ = mv (P (lift b)) u j + (Complex.I • B m u : Space25) j - _
    ring
  rw [correction25_apply]
  change parPush25 f (z:ℂ) (symbol (phase.rate ω p) * z) x (source25 a P B b m x) k -
    source25 a P B b m y k = (par25 f hf z (S x) +
      (((z:ℂ)-1)/2*Complex.I) • D (parPerm25 f hf x) +
      (symbol (phase.rate ω p) * z) • parProj25 f hf x - S y : Space25) k
  simp only [parPush25,lp.coeFn_sub,lp.coeFn_add,lp.coeFn_smul,Pi.sub_apply,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,par25_apply,parProj25_apply,hd,parPerm25_apply,hs,hy,avg25,
    symbol,Complex.ofReal_sub]
  ring

theorem rippleBank25_bound (ω b : Frequency d) (m : Fin 2)
    (a : ℕ → ℝ) (P : Point d → HS) (B : Fin 2 → Space25 →L[ℂ] Space25)
    (D : Space25 →L[ℂ] Space25) (hd : ∀ x k, D x k = ((a k-a (f k) : ℝ):ℂ)*x k)
    {C : ℝ} (hc : ‖D‖ ≤ C) (c : Fin d) (α : ℝ) :
    ∃ E : Space25 →L[ℂ] Space25,
      (∀ y k, (rippleBank25 f hf c α).change ω (source25 a P B) b m y k -
        source25 a P B b m y k = E y k) ∧
      ‖E‖ ≤ (2 * ‖boundedPart25 P B b m‖ + C/2 + |ω c|) * |α| := by
  let p := base25 b
  let S := boundedPart25 P B b m
  let F := ripple25 c α
  refine ⟨correction25 f hf (F.val p) (F.rate ω p) S D,
    correction25_identity f hf ω b m a P B D hd F,?_⟩
  apply (correction25_bound f hf _ _ _ _).trans
  have hc0 : 0 ≤ C := (norm_nonneg D).trans hc
  have hh : 2*‖S‖+‖D‖/2 ≤ 2*‖S‖+C/2 := by gcongr
  rw [add_mul _ |ω c|]
  refine add_le_add (mul_le_mul hh (ripple25_small c α p) (norm_nonneg _) (by positivity)) ?_
  change |α * ω c * (p c : ℂ).re| ≤ _
  rw [abs_mul,abs_mul,mul_comm |ω c|]
  exact mul_le_of_le_one_right (by positivity) ((Complex.abs_re_le_norm _).trans
    (Circle.norm_coe (p c)).le)

end KAMDrift.MatrixNF

end
end

/- KAMWave.Bridge -/
section

/-! The nonlinear term stays exactly the original cubic on the full
space. The new equation and the conserved quantity are specified before
choosing any invariant torus. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ} {P : Point d → HS}
  {U : Time25 d} {Ψ : Flows24 d} {h l : ℝ}

def blocks25 (h l : ℝ) (m : Fin 2) := block24 (if m = 0 then h else -h) l

def generator25 (ls : List (Link25 d)) (ω : Frequency d) (a : ℕ → ℝ)
    (P : Point d → HS) (h l : ℝ) : Lin25 d :=
  system25 ω (source25 a P (blocks25 h l)) ls

theorem generator25_linear (ls : List (Link25 d)) (ω : Frequency d) (a : ℕ → ℝ)
    (P : Point d → HS) (h l : ℝ) : Linear25 (generator25 ls ω a P h l) :=
  (source25_linear _ _ _).chain _ _

theorem Link25.merge (L : Link25 d) (p : Ang25 d) (x : Pair25) :
    merge21 (L.send p x) = L.send p (merge21 x) := by
  funext j
  fin_cases j
  · exact (congrArg₂ (· + ·) (L.mask.clm_apply (L.phase.val p) (x 0)).symm
      (L.mask.clm_apply (L.phase.val p) (x 1)).symm).trans
        ((map_add _ _ _).symm.trans (L.mask.clm_apply _ _))
  exact (congrArg₂ (· - ·) (L.mask.clm_apply (L.phase.val p) (x 0)).symm
    (L.mask.clm_apply (L.phase.val p) (x 1)).symm).trans
      ((map_sub _ _ _).symm.trans (L.mask.clm_apply _ _))

theorem Link25.mass (L : Link25 d) (p : Ang25 d) (x : Pair25) :
    mass21 (L.send p x) = mass21 x :=
  funext fun j => congrArg (fun r : ℝ => r^2) (L.mask.isometry (L.phase.val p) (x j))

theorem Link25.nonlinear (L : Link25 d) (f : Frequency 2 → Frequency 2) :
    L.equivariant (coupled21 f) := by
  intro p x
  apply Function.LeftInverse.injective (show Function.LeftInverse split21 merge21 from
    split21_merge21)
  rw [merge21_coupled21,L.merge,L.merge,merge21_coupled21]
  funext j
  change symbol (f (mass21 (L.send p (merge21 x))) j) • L.act p (merge21 x j) =
    L.act p (symbol (f (mass21 (merge21 x)) j) • merge21 x j)
  rw [L.mass]
  simp only [act,← L.mask.clm_apply,map_smul]

theorem equation25 {b : Frequency d} {u : ℝ → Pair25} :
    Physical21 ω a P b (field24 h l) u ↔
      Motion25 ω b (source25 a P (blocks25 h l)) (coupled21 root21) u := by
  have he (x : Pair25) (m : Fin 2) :
      field24 h l x m = Complex.I • blocks25 h l m (x m) + coupled21 root21 x m :=
    sub_eq_iff_eq_add.mp (field24_block h l x m)
  simp only [Physical21,Motion25,path_eq20,source25,he,lp.coeFn_add,Pi.add_apply,add_assoc]

theorem Flow21.toWave (H : Flow21 ω a P (field24 h l) U) :
    Flow25 ω (source25 a P (blocks25 h l)) (coupled21 root21) U :=
  ⟨H.joint,H.zero,H.add,H.inverse,H.base,fun b x => equation25.mp (H.solves b x),
    fun b x u hu => H.unique b x u (equation25.mpr hu)⟩

def family25 (ls : List (Link25 d)) (V₀ : Flows24 d) : Flows24 d :=
  fun a => orbit25 ls (V₀ a)

def integral25 (ls : List (Link25 d)) (a : ℝ × ℝ) (x : State25 d) :=
  energy24 a.1 a.2 ((net25 ls).symm x).2

structure Dynamics25 (ls : List (Link25 d)) (ω : Frequency d) (a : ℕ → ℝ)
    (P : Point d → HS) (Ψ : Flows24 d) : Prop where
  linear : ∀ p : ℝ × ℝ, Linear25 (generator25 ls ω a P p.1 p.2)
  flow : ∀ p, Flow25 ω (generator25 ls ω a P p.1 p.2) (coupled21 root21) (Ψ p)
  joint : Continuous (fun p : (ℝ × ℝ) × ℝ × State25 d => Ψ p.1 p.2.1 p.2.2)
  conserved : ∀ p t x, (∑ j, mass21 (Ψ p t x).2 j = ∑ j, mass21 x.2 j) ∧
    integral25 ls p (Ψ p t x) = integral25 ls p x

theorem mass_net25 (ls : List (Link25 d)) (x : State25 d) :
    mass21 (net25 ls x).2 = mass21 x.2 :=
  funext fun m => congrArg (fun r : ℝ => r^2) (net25_norm ls x.1 x.2 m)

theorem Dynamics24.wave (H : Dynamics24 ω a P Ψ) (ls : List (Link25 d)) :
    Dynamics25 ls ω a P (family25 ls Ψ) := by
  refine ⟨fun _ => generator25_linear _ _ _ _ _ _,fun p =>
    (H.flow p).toWave.chain (fun L => L.nonlinear _) ls,?_,?_⟩
  · have he : Continuous (fun u : (ℝ × ℝ) × ℝ × State25 d =>
        (u.1,u.2.1,(net25 ls).symm u.2.2)) := by fun_prop
    exact (net25 ls).continuous.comp (H.joint.comp he)
  intro p t x
  obtain ⟨y,rfl⟩ := (net25 ls).surjective x
  change (∑ j, mass21 (net25 ls (Ψ p t ((net25 ls).symm (net25 ls y)))).2 j =
    ∑ j, mass21 (net25 ls y).2 j) ∧ integral25 ls p
    (net25 ls (Ψ p t ((net25 ls).symm (net25 ls y)))) = _
  simp only [integral25,Homeomorph.symm_apply_apply,mass_net25]
  exact H.conserved p t y

end KAMDrift.MatrixNF

end
end

/- KAMWave.Family -/
section

/-! Identity of the whole outer-angle coordinate makes same-base
distances exact. Only equal outer angles are used in the two-sided test. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Topology
variable {d : ℕ} {ω : Frequency d} {ν : Frequency 2} {ρ : ℝ}
  {U : Time25 d} {Ψ : Flows24 d} {Z : Chart24 d} {X : Graph25 d}

def atlas25 (ls : List (Link25 d)) (Z : Chart24 d) : Chart24 d :=
  fun z => chart25 ls (Z z)

theorem net25_graph (ls : List (Link25 d)) (p : Ang25 d) (q : Ang25 2) (X : Graph25 d) :
    net25 ls (p,X p q) = (p,chart25 ls X p q) := Prod.ext (net25_fst _ _) rfl

theorem Torus21.wave (H : Torus21 U ω ν ρ X) (ls : List (Link25 d)) (hs : Extends25 ls ρ) :
    Torus21 (orbit25 ls U) ω ν ρ (chart25 ls X) := by
  have h : Rotation25 U ω ν ρ X := ⟨H.embedding,H.analytic,H.rotate⟩
  have e := h.chain ls hs
  exact ⟨e.embedding,e.analytic,e.rotate⟩

theorem mass_merge25 (ls : List (Link25 d)) (p : Ang25 d) (x : Pair25) :
    mass21 (merge21 (net25 ls (p,x)).2) = mass21 (merge21 x) := by
  induction ls with
  | nil => rfl
  | cons L ls ih => rw [net25_cons,L.merge,L.mass,ih]

theorem Continuation24.wave (H : Continuation24 Ψ ω ν ρ Z) (ls : List (Link25 d)) (hs : Extends25 ls ρ) :
    Continuation24 (family25 ls Ψ) ω ν ρ (atlas25 ls Z) := by
  refine ⟨fun z hz => (H.tori z hz).wave ls hs,?_,?_,?_,?_⟩
  · intro p q z hz
    have he : (fun u => atlas25 ls Z u p q) =
        (fibre25 p ls).restrictScalars ℝ ∘ (fun u => Z u p q) :=
      funext fun _ => (fibre25_apply ls p _).symm
    rw [he]
    exact ((fibre25 p ls).restrictScalars ℝ).analyticAt _ |>.comp (H.realAnalytic p q z hz)
  · intro z hz p q
    rw [atlas25,chart25,mass_merge25,H.mass z hz]
  · intro z hz p q j
    rw [atlas25,chart25,mass_merge25]
    exact H.bias z hz p q j
  intro z hz p q
  simp only [atlas25,chart25,net25_dist]
  exact H.close z hz p q

theorem graph25_embedding (ls : List (Link25 d)) (H : IsClosedEmbedding (graph24 Z)) :
    IsClosedEmbedding (graph24 (atlas25 ls Z)) := by
  let e := (Homeomorph.refl (ℝ × ℝ)).prodCongr (net25 ls)
  have he : graph24 (atlas25 ls Z) = e ∘ graph24 Z := by
    funext u
    exact Prod.ext rfl (net25_graph ls u.2.1 u.2.2 (Z u.1.val)).symm
  rw [he]
  exact e.isClosedEmbedding.comp H

theorem band25_embedding (ls : List (Link25 d)) {η : ℝ}
    (H : IsClosedEmbedding (fun p : ↥(band24 d η) => physicalGraph24 Z p.val)) :
    IsClosedEmbedding (fun p : ↥(band24 d η) => physicalGraph24 (atlas25 ls Z) p.val) := by
  have he : (fun p : ↥(band24 d η) => physicalGraph24 (atlas25 ls Z) p.val) =
      net25 ls ∘ (fun p : ↥(band24 d η) => physicalGraph24 Z p.val) := by
    funext u
    exact (net25_graph ls u.val.2.1 u.val.2.2 (Z u.val.1.val)).symm
  rw [he]
  exact (net25 ls).isClosedEmbedding.comp H

theorem orbit25_graph (ls : List (Link25 d)) (U : Time25 d) (X : Graph25 d)
    (t : ℝ) (p : Ang25 d) (q : Ang25 2) :
    orbit25 ls U t (p,chart25 ls X p q) = net25 ls (U t (p,X p q)) := by
  rw [← net25_graph]
  change net25 ls (U t ((net25 ls).symm (net25 ls _))) = _
  rw [Homeomorph.symm_apply_apply]

theorem track25 {a : ℕ → ℝ} {P : Point d → HS} (H : Dynamics24 ω a P Ψ)
    (ls : List (Link25 d)) (h k : ℝ × ℝ) (X Y : Graph25 d) (t : ℝ)
    (p : Ang25 d) (q r : Ang25 2) :
    ‖(family25 ls Ψ h t (p,chart25 ls X p q)).2 -
      (family25 ls Ψ k t (p,chart25 ls Y p r)).2‖ =
      ‖(Ψ h t (p,X p q)).2 - (Ψ k t (p,Y p r)).2‖ := by
  rw [family25,family25,orbit25_graph,orbit25_graph]
  have he : (Ψ h t (p,X p q)).1 = (Ψ k t (p,Y p r)).1 :=
    ((H.flow h).base t _).trans ((H.flow k).base t (p,Y p r)).symm
  generalize Ψ h t (p,X p q) = x at *
  generalize Ψ k t (p,Y p r) = y at *
  rcases x with ⟨p₁,x⟩
  rcases y with ⟨p₂,y⟩
  change p₁ = p₂ at he
  subst p₂
  exact net25_dist _ _ _ _

theorem active25 {h l : ℝ} (ls : List (Link25 d)) (x : State25 d)
    (H : Active24 h l x.2) : Active24 h l (net25 ls x).2 := by
  intro j
  let y := (net25 ls x).2
  have hb : 1/2 ≤ ‖y j‖ := (H j).1.trans_eq (net25_norm ls x.1 x.2 j).symm
  refine ⟨hb,?_,?_⟩
  · change _ ≤ ‖modal23 (det24 h) y j + symbol l • flip24 (y j) - modal23 (det24 h) y j‖
    rw [add_sub_cancel_left,norm_smul,symbol,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,flip24_norm]
    linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg l)]
  rw [block24_commutator]
  change _ ≤ 4 * _ * ‖y j‖
  linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg (h*l))]

end KAMDrift.MatrixNF

end
end

/- KAMWave.Bundle -/
section

/-! The good sets, tori labels, arithmetic constants and frame are all
chosen before the list of layers. This includes a continuum of amplitudes. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory Topology
variable {d : ℕ} {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
variable {F : Frequency d → MatrixData d} {G : Frequency d → Point d → V →L[ℂ] V}
variable {ρ γ τ M s t ε : ℝ}
variable {J : Set (Frequency d × Frequency 2)} {K : Set (Frequency d × ℝ)}

def Tori25 (Ψ : Flows24 d) (ω : Frequency d) (ν : Frequency 2) (ρ : ℝ) (Z : Chart24 d) :=
  Continuation24 Ψ ω ν ρ Z ∧ IsClosedEmbedding (graph24 Z) ∧
    (∀ η : ℝ, 0 < η → IsClosedEmbedding (fun p : ↥(band24 d η) => physicalGraph24 Z p.val)) ∧
    (∀ z ∈ plate24, ∀ t p q, Active24 z.2.1 z.2.2 (Ψ z.2 t (p,Z z p q)).2) ∧
    ∀ z ∈ plate24, ∀ t p q,
      let e := ‖(Ψ z.2 t (p,Z z p q)).2 - (Ψ 0 t (p,Z (z.1,0) p q)).2‖
      ‖z.2‖/40 ≤ e ∧ e ≤ 14*|z.2.1| + |z.2.2|

theorem Tori25.move {Ψ : Flows24 d} {ω : Frequency d} {ν : Frequency 2} {Z : Chart24 d}
    {a : ℕ → ℝ} {P : Point d → HS} (H : Tori25 Ψ ω ν ρ Z)
    (HΨ : Dynamics24 ω a P Ψ) (ls : List (Link25 d)) (hs : Extends25 ls ρ) :
    Tori25 (family25 ls Ψ) ω ν ρ (atlas25 ls Z) := by
  obtain ⟨hc,hg,hb,ha,ht⟩ := H
  refine ⟨hc.wave ls hs,graph25_embedding ls hg,fun η hη => band25_embedding ls (hb η hη),?_,?_⟩
  · intro z hz t p q
    rw [family25,atlas25,orbit25_graph]
    exact active25 _ _ (ha z hz t p q)
  intro z hz t p q
  dsimp only [atlas25]
  rw [track25 HΨ]
  exact ht z hz t p q

def Wave25 (ω : Frequency d) (a : ℕ → ℝ) (f : MatrixData d) (φ : ℕ → ℕ)
    (T : Point d → V →L[ℂ] V) (ρ M γ t : ℝ) (J : Set (Frequency d × Frequency 2)) :=
  ∃ (Ψ : Flows24 d) (ξ : Site22 → Frequency 2),
    (∀ ls, Dynamics25 ls ω (a ∘ key23) (synth (twin23 ∘ f)) (family25 ls Ψ)) ∧
    Simul22 ω ξ γ t ∧ ∀ i : Site22, Function.Injective (φ ∘ i) →
      ∃ (v : Fin 2 → V) (δ : ℝ), Selected20 ω a (synth f) T i ρ M v (ξ i) ∧
        0 < δ ∧ δ ≤ γ ∧ (∀ I, (ω,I) ∈ J →
          Free18 (Fin.append (ξ i + root21 I) ω) δ (t+1)) ∧
        ∀ ls, Extends25 ls ρ → Tori25 (family25 ls Ψ) ω (ξ i) ρ (atlas25 ls (shell24 T v))

theorem Cross24.wave {ω : Frequency d} {a : ℕ → ℝ} {f : MatrixData d}
    {T : Point d → V →L[ℂ] V} (H : Cross24 ω a f φ T ρ M γ t J) :
    Wave25 ω a f φ T ρ M γ t J := by
  obtain ⟨Ψ,ξ,hΨ,hs,h⟩ := H
  refine ⟨Ψ,ξ,hΨ.wave,hs,fun i hi => ?_⟩
  obtain ⟨v,δ,hv,hc,hg,hb,ha,ht,hd,hγ,hf⟩ := h i hi
  have Ht : Tori25 Ψ ω (ξ i) ρ (shell24 T v) := ⟨hc,hg,hb,ha,ht⟩
  exact ⟨v,δ,hv,hd,hγ,hf,Ht.move hΨ⟩

def slab25 (r : ℝ) := Set.Icc (-r) r

theorem loss25 {X : Type} [MeasureSpace X] [SigmaFinite (volume (α:=X))]
    {U W : Set X} {C : ENNReal} (h : volume (U \ W) ≤ C) (r : ℝ) :
    volume ((U ×ˢ slab25 r) \ (W ×ˢ slab25 r)) ≤ C * ENNReal.ofReal (2*r) := by
  have he : ((U ×ˢ slab25 r) \ (W ×ˢ slab25 r)) = (U \ W) ×ˢ slab25 r := by
    ext p
    exact ⟨fun ⟨⟨hu,hr⟩,hn⟩ => ⟨⟨hu,fun hw => hn ⟨hw,hr⟩⟩,hr⟩,
      fun ⟨⟨hu,hn⟩,hr⟩ => ⟨⟨hu,hr⟩,fun hw => hn hw.1⟩⟩
  rw [he,Measure.volume_eq_prod,Measure.prod_prod,slab25,Real.volume_Icc,show r - -r = 2*r by ring]
  exact mul_le_mul_of_nonneg_right h (by positivity)

structure Loss25 (Ω S : Set (Frequency d)) (C ε : ℝ)
    (J : Set (Frequency d × Frequency 2)) (K : Set (Frequency d × ℝ)) : Prop extends
    Loss24 Ω S C ε J K where
  squareAmplitude : ∀ r, volume ((((Ω ×ˢ cube20 2) ×ˢ windowSet24) ×ˢ slab25 r) \
    ((J ×ˢ windowSet24) ×ˢ slab25 r)) ≤
      (ENNReal.ofReal C + volume S * ENNReal.ofReal ε) * ENNReal.ofReal (1/1024) *
        ENNReal.ofReal (2*r)
  lineAmplitude : ∀ r, volume ((((Ω ×ˢ Set.Icc (1:ℝ) 2) ×ˢ windowSet24) ×ˢ slab25 r) \
    ((K ×ˢ windowSet24) ×ˢ slab25 r)) ≤
      (ENNReal.ofReal C + volume S * ENNReal.ofReal ε) * ENNReal.ofReal (1/1024) *
        ENNReal.ofReal (2*r)

theorem Loss24.wave {Ω : Set (Frequency d)} {C : ℝ} (H : Loss24 Ω S C ε J K) :
    Loss25 Ω S C ε J K := ⟨H,loss25 H.square,loss25 H.line⟩

def Bundle25 (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ) (φ : ℕ → ℕ)
    (F : Frequency d → MatrixData d) (G : Frequency d → Point d → V →L[ℂ] V)
    (ρ M γ t ε : ℝ) :=
  ∃ J K, Region21 S ε J K ∧ (∀ Ω C, Large Ω S C → Loss25 Ω S C ε J K) ∧
    ∀ ω ∈ S, Wave25 ω (A ω ∘ φ) (F ω) φ (G ω) (ρ/2) M γ t J

theorem Bundle24.wave (h : Bundle24 S A φ F G ρ M γ t ε) : Bundle25 S A φ F G ρ M γ t ε := by
  obtain ⟨J,K,hJ,hL,hC⟩ := h
  exact ⟨J,K,hJ,fun Ω C hS => (hL Ω C hS).wave,fun ω hw => (hC ω hw).wave⟩

variable {R₀ : ℝ} {Ω : Set (Frequency (d+1))} {A₀ : Frequency (d+1) → ℕ → ℝ}
  {F₀ : Frequency (d+1) → MatrixData (d+1)}

theorem wave_kam25 (hD : 0 ≤ R₀) (ht : (d:ℝ)+2 < s) (hτ : 13*s ≤ τ)
    (hg : 0 < γ) (hγ : γ ≤ 1/5)
    (hc : IsCompact Ω) (hb : ∀ x ∈ Ω, ∀ j, |x j| ≤ R₀)
    (hv : ENNReal.ofReal (80*pairCost d R₀ s * γ) < volume Ω)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ τ * γ^2)
    (h : Seed19 Ω A₀ F₀ ρ M (γ^2/1024)) (φ : ℕ → ℕ) :
    ∃ S, Large Ω S (80*pairCost d R₀ s * γ) ∧
      ∃ G, ∀ ε : ℝ, 0 < ε → ε < 1 → Bundle25 S A₀ φ F₀ G ρ M γ (s+1) ε := by
  obtain ⟨S,hS,T,hT⟩ := cross_kam24 hD ht hτ hg hγ hc hb hv hr hm hs h φ
  exact ⟨S,hS,T,fun ε he he' => (hT ε he he').wave⟩

end KAMDrift.MatrixNF

end
end

/- KAMWave.Entry -/
section

/-! A measured column in the *whole* conjugated generator. Only the
two tested rows of the two input columns need to be diagonal. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
variable {d : ℕ}

private theorem column25_alg (z w u v c : ℂ) (hz : z*w = 1) :
    v*((w-1)/2) +
      ((z-1)*((u*((1+w)/2)+v*((w-1)/2))/2) + c*z*(((1+w)/2+(w-1)/2)/2))*1 =
      (z-w)*(u-v)/4+c/2 := by
  linear_combination ((u+v)/4+c/2)*hz

theorem Link25.column (L : Link25 d) {i j : ℕ} (e : L.mask.Edge i j)
    (ω b : Frequency d) (G : Lin25 d) (m : Fin 2)
    (u v : ℂ)
    (hi : ∀ r s : ℂ, G b m (r • atom25 i + s • atom25 j) i = u*r)
    (hj : ∀ r s : ℂ, G b m (r • atom25 i + s • atom25 j) j = v*s) :
    L.change ω G b m (atom25 i) j =
      symbol ((L.phase.val (base25 b) : ℂ).im) * (u-v)/2 + L.coeff ω (base25 b)/2 := by
  let p := base25 b
  let z := L.phase.val p
  let w : ℂ := (z⁻¹ : Circle)
  let r : ℂ := (1+w)/2
  let s : ℂ := (w-1)/2
  have hx : L.undo p (atom25 i) = r • atom25 i + s • atom25 j := by
    have hav : avg25 i j (atom25 i) = 1/2 := by
      rw [avg25,atom25,lp.single_apply_self,lp.single_apply_ne _ _ _ e.ne.symm,add_zero]
    change L.mask.turn w _ = _
    rw [e.atom,turn25,hav,beam25,smul_add,← add_assoc]
    rw [show r = 1+s by unfold r s; ring,add_smul,one_smul,show (w-1)*(1/2) = s by unfold s; ring]
  have hxi : L.undo p (atom25 i) i = r := by
    rw [hx,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,
      Pi.smul_apply,atom25,atom25,lp.single_apply_self,lp.single_apply_ne _ _ _ e.ne]
    simp
  have hxj : L.undo p (atom25 i) j = s := by
    rw [hx,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,
      Pi.smul_apply,atom25,atom25,lp.single_apply_ne _ _ _ e.ne.symm,lp.single_apply_self]
    simp
  have hz : (z:ℂ)*w = 1 := by unfold w; rw [← Circle.coe_mul,mul_inv_cancel,Circle.coe_one]
  have hm : (z:ℂ)-w = 2*symbol (z:ℂ).im := by
    rw [show w = star (z:ℂ) from Circle.coe_inv_eq_conj z]
    apply Complex.ext <;> simp [symbol]
    ring
  change L.mask.push z (L.coeff ω p * z) (L.undo p (atom25 i))
    (G b m (L.undo p (atom25 i))) j = _
  rw [e.push_at,avg25,avg25,hxi,hxj,hx,hi,hj]
  exact (column25_alg _ _ u v (L.coeff ω p) hz).trans (by
    rw [hm]; change _ = symbol (z:ℂ).im * (u-v)/2 + L.coeff ω p/2; ring)

def link25 (i j : ℕ) (h : i ≠ j) (c : Fin d) (α : ℝ) : Link25 d :=
  ⟨.pair i j h,ripple25 c α⟩

theorem Link25.real_column (L : Link25 d) {i j : ℕ} (e : L.mask.Edge i j)
    (ω b : Frequency d) (G : Lin25 d) (m : Fin 2)
    (u v : ℝ)
    (hi : ∀ r s : ℂ, G b m (r • atom25 i + s • atom25 j) i = symbol u*r)
    (hj : ∀ r s : ℂ, G b m (r • atom25 i + s • atom25 j) j = symbol v*s) :
    L.change ω G b m (atom25 i) j =
      (((v-u)*(L.phase.val (base25 b) : ℂ).im/2 : ℝ) : ℂ) + L.coeff ω (base25 b)/2 := by
  rw [L.column e ω b G m _ _ hi hj]
  congr 1
  apply Complex.ext <;> simp [symbol]
  ring

end KAMDrift.MatrixNF

end
end
