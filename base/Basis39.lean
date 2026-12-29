import Seed39

/-! A fixed Hermitian involution taking the imaginary beat to a mass
contrast. The proof uses the sum pairing of the two Hilbert components,
not the supremum norm on their Banach product. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ComplexConjugate

def basis39L : Pair25 →L[ℂ] Pair25 where
  toFun := basis39
  map_add' := by
    intro x y
    funext j
    fin_cases j <;> simp [basis39,smul_add] <;> module
  map_smul' := by
    intro c x
    funext j
    fin_cases j <;> simp [basis39] <;> module
  cont := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp [basis39] <;> fun_prop

theorem basis39L_apply (x : Pair25) : basis39L x = basis39 x := rfl

theorem basis39_smul (z : ℂ) (x : Pair25) : basis39 (z • x) = z • basis39 x :=
  basis39L.map_smul z x

private theorem invSq39 : ((Real.sqrt 2 : ℂ)⁻¹)^2 = 1/2 := by
  rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem basis39_inv (x : Pair25) : basis39 (basis39 x) = x := by
  funext j
  apply lp.ext
  funext k
  obtain rfl | rfl : j = 0 ∨ j = 1 := (by omega) <;>
    simp only [basis39,Matrix.cons_val_zero,Matrix.cons_val_one,lp.coeFn_smul,
      lp.coeFn_add,lp.coeFn_sub,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] <;>
    ring_nf <;> rw [invSq39, Complex.I_sq] <;> ring

theorem basis39_inner (x y : Pair25) :
    ⟪basis39 x 0,basis39 y 0⟫_ℂ + ⟪basis39 x 1,basis39 y 1⟫_ℂ =
    ⟪x 0,y 0⟫_ℂ + ⟪x 1,y 1⟫_ℂ := by
  simp only [basis39,Matrix.cons_val_zero,Matrix.cons_val_one,inner_smul_left,
    inner_smul_right,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    map_inv₀,Complex.conj_ofReal,map_neg,Complex.conj_I]
  ring_nf
  rw [invSq39,Complex.I_sq]
  ring

theorem basis39_pairing (x y : Pair25) :
    pairing21 (basis39 x) (basis39 y) = pairing21 x y := by
  simp only [pairing21_apply,Fin.sum_univ_two,realInner_eq_re20,← Complex.add_re]
  rw [basis39_inner]

theorem basis39_total (x : Pair25) : total37 (basis39 x) = total37 x := by
  simpa only [total37,mass21,pairing21_apply,real_inner_self_eq_norm_sq] using basis39_pairing x x

theorem basis39_mass (x : Pair25) : mass21 (basis39 x) 0 - mass21 (basis39 x) 1 =
    (beat38 x).im := by
  have hz : ![x 0,x 1] = x := by funext j; fin_cases j <;> rfl
  rw [← show (beat38 ![x 0,x 1]).im = (beat38 x).im by rw [hz],beat38_im]
  simp only [mass21,basis39,Matrix.cons_val_zero,Matrix.cons_val_one,norm_smul,mul_pow,
    norm_add_sq_real,norm_sub_sq_real,Complex.norm_I,norm_neg,one_mul,norm_inv,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
    realInner_eq_re20,inner_smul_right,inner_smul_left,map_neg,Complex.conj_I,neg_neg,
    Complex.mul_re,Complex.I_re,Complex.I_im]
  ring

theorem basis39_contrast (x : Pair25) :
    contrastEnergy38 (basis39 x) = total37 x * (beat38 x).im := by
  rw [contrastEnergy38,basis39_total,beat38_real_torus,basis39_mass]

end KAMDrift.MatrixNF
