import Basis39
import Twist39
import GramJet39

/-! Exact real rotations on three Gram observables, without a choice of argument. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ComplexConjugate

def turnD39 (r m d i : ℝ) := Real.cos (4*r*m)*d - Real.sin (4*r*m)*i
def turnI39 (r m d i : ℝ) := Real.cos (4*r*m)*i + Real.sin (4*r*m)*d

theorem beat39_im (x : Pair25) : (beat38 x).im = -2 * (⟪x 0,x 1⟫_ℂ).im := by
  have he : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
  exact (congrArg (fun y => (beat38 y).im) he).symm.trans (beat38_im _ _)

theorem axis39_basis (x : Pair25) : axis39 (basis39 x) = -axis39 x := by
  have h : ⟪x 1,x 0⟫_ℂ = conj ⟪x 0,x 1⟫_ℂ := (inner_conj_symm _ _).symm
  have hp : ((Real.sqrt 2 : ℂ)⁻¹)^2 = 1/2 := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have he : ⟪basis39 x 0,basis39 x 1⟫_ℂ =
      1/2 * (-Complex.I * ⟪x 0,x 0⟫_ℂ - ⟪x 0,x 1⟫_ℂ -
        conj ⟪x 0,x 1⟫_ℂ + Complex.I * ⟪x 1,x 1⟫_ℂ) := by
    simp only [basis39,Matrix.cons_val_zero,Matrix.cons_val_one,inner_smul_left,
      inner_smul_right,inner_add_left,inner_sub_right,h,map_inv₀,Complex.conj_ofReal,Complex.conj_I]
    ring_nf
    rw [hp,Complex.I_sq]
    ring
  rw [axis39,he,axis39]
  simp [inner_self_eq_norm_sq_to_K,Complex.mul_re,← Complex.ofReal_pow]
  rw [h,Complex.conj_re]
  ring

theorem beat39_basis (x : Pair25) : (beat38 (basis39 x)).re = (beat38 x).im ∧
    (beat38 (basis39 x)).im = (beat38 x).re := by
  constructor
  · rw [beat38_real_torus,basis39_mass]
  rw [← basis39_mass,basis39_inv,beat38_real_torus]

theorem twist39_inner (r : ℝ) (x : Pair25) :
    ⟪twist39 r x 0,twist39 r x 1⟫_ℂ =
    Complex.exp ((↑(-(4*r*total37 x)) : ℂ) * Complex.I) * ⟪x 0,x 1⟫_ℂ := by
  simp only [twist39,Matrix.cons_val_zero,Matrix.cons_val_one,inner_smul_left,inner_smul_right,
    ← Complex.exp_conj,← mul_assoc,← Complex.exp_add]
  congr 2
  unfold symbol total37
  simp only [Fin.sum_univ_two,map_mul,Complex.conj_I,Complex.conj_ofReal]
  push_cast
  ring

theorem axis39_twist (r : ℝ) (x : Pair25) :
    axis39 (twist39 r x) = turnD39 r (total37 x) (axis39 x) (beat38 x).im := by
  rw [axis39,twist39_inner,Complex.mul_re,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg,turnD39,axis39,beat39_im]
  ring

theorem im39_twist (r : ℝ) (x : Pair25) :
    (beat38 (twist39 r x)).im = turnI39 r (total37 x) (axis39 x) (beat38 x).im := by
  rw [beat39_im,twist39_inner,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg,turnI39,axis39,beat39_im]
  ring

theorem re39_twist (r : ℝ) (x : Pair25) : (beat38 (twist39 r x)).re = (beat38 x).re := by
  rw [beat38_real_torus,twist39_mass,beat38_real_torus]

theorem axis39_step (r s : ℝ) (x : Pair25) :
    axis39 (step39 r s x) =
      -turnD39 s (total37 x) (-(turnD39 r (total37 x) (axis39 x) (beat38 x).im)) (beat38 x).re := by
  rw [step39,mix39,axis39_basis,axis39_twist,basis39_total,twist39_total,
    axis39_basis,axis39_twist,(beat39_basis _).2,re39_twist]

theorem re39_step (r s : ℝ) (x : Pair25) :
    (beat38 (step39 r s x)).re =
      turnI39 s (total37 x) (-(turnD39 r (total37 x) (axis39 x) (beat38 x).im)) (beat38 x).re := by
  rw [step39,mix39,(beat39_basis _).1,im39_twist,basis39_total,twist39_total,
    axis39_basis,axis39_twist,(beat39_basis _).2,re39_twist]

def pot39 (m d : ℝ) := (2*(m+d)^2 + 2*(m+d)*(m-d) + (2+Real.sqrt 2)*(m-d)^2)/8
def speed39 (m d : ℝ) := Real.sqrt 2 * m - (2+Real.sqrt 2)*d

theorem axis39_eq (x : Pair25) : axis39 x = 2 * ⟪x 0,x 1⟫_ℝ := by
  rw [axis39,realInner_eq_re20]

theorem gap39_eq (x : Pair25) : gap38 x = speed39 (total37 x) (axis39 x) := by
  have he : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
  rw [← congrArg gap38 he,gap38_value,speed39,total37,Fin.sum_univ_two,axis39_eq,mass21,mass21]
  ring

theorem pot39_eq (x : Pair25) : rootEnergy21 x = pot39 (total37 x) (axis39 x) := by
  rw [axis39_eq]
  norm_num [pot39,rootEnergy21,coupledEnergy21,total37,energy21,Fin.sum_univ_two,
    mass21,matrix21,norm_add_sq_real,norm_sub_sq_real]
  ring

end KAMDrift.MatrixNF
