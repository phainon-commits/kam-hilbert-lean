import Seed40

/-! Conjugacy by a unitary involution produces the exact MD flow.
Its action on W is multiplication by exp(-4 i r M). -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ComplexConjugate

def had40 (x : Pair25) : Pair25 :=
  let a : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  ![a • (x 0 + x 1),a • (x 0 - x 1)]

def had40L : Pair25 →L[ℂ] Pair25 where
  toFun := had40
  map_add' := by
    intro x y
    funext j
    fin_cases j <;> simp [had40,smul_add] <;> module
  map_smul' := by
    intro c x
    funext j
    fin_cases j <;> simp [had40] <;> module
  cont := by
    apply continuous_pi
    intro j
    fin_cases j <;> simp [had40] <;> fun_prop

theorem had40_smul (z : ℂ) (x : Pair25) : had40 (z • x) = z • had40 x :=
  had40L.map_smul z x

private theorem invSq40 : ((Real.sqrt 2 : ℂ)⁻¹)^2 = 1/2 := by
  rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem had40_inv (x : Pair25) : had40 (had40 x) = x := by
  funext j
  apply lp.ext
  funext k
  obtain rfl | rfl : j = 0 ∨ j = 1 := (by omega) <;>
    simp only [had40,Matrix.cons_val_zero,Matrix.cons_val_one,lp.coeFn_smul,
      lp.coeFn_add,lp.coeFn_sub,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul] <;>
    ring_nf <;> rw [invSq40] <;> ring

theorem had40_inner (x y : Pair25) :
    ⟪had40 x 0,had40 y 0⟫_ℂ + ⟪had40 x 1,had40 y 1⟫_ℂ =
    ⟪x 0,y 0⟫_ℂ + ⟪x 1,y 1⟫_ℂ := by
  simp only [had40,Matrix.cons_val_zero,Matrix.cons_val_one,inner_smul_left,
    inner_smul_right,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    map_inv₀,Complex.conj_ofReal]
  ring_nf
  rw [invSq40]
  ring

theorem had40_pairing (x y : Pair25) :
    pairing21 (had40 x) (had40 y) = pairing21 x y := by
  simp only [pairing21_apply,Fin.sum_univ_two,realInner_eq_re20,← Complex.add_re]
  rw [had40_inner]

theorem had40_total (x : Pair25) : total37 (had40 x) = total37 x := by
  simpa only [total37,mass21,pairing21_apply,real_inner_self_eq_norm_sq] using had40_pairing x x

theorem had40_re (x : Pair25) : (beat38 (had40 x)).re = axis39 x := by
  rw [axis39_eq,beat38_real_torus]
  simp only [mass21,had40,Matrix.cons_val_zero,Matrix.cons_val_one,norm_smul,mul_pow,
    norm_add_sq_real,norm_sub_sq_real,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem had40_axis (x : Pair25) : axis39 (had40 x) = (beat38 x).re := by
  rw [← had40_re,had40_inv]

theorem had40_im (x : Pair25) : (beat38 (had40 x)).im = -(beat38 x).im := by
  have he : ⟪had40 x 0,had40 x 1⟫_ℂ = (1/2:ℂ) * beat38 x := by
    simp only [had40,Matrix.cons_val_zero,Matrix.cons_val_one,inner_smul_left,inner_smul_right,
      map_inv₀,Complex.conj_ofReal,← mul_assoc,← pow_two,invSq40]
    rfl
  rw [beat39_im,he]
  simp [Complex.mul_im]

def axisFlow40 (r : ℝ) (x : Pair25) := had40 (twist39 r (had40 x))

theorem axisFlow40_total (r : ℝ) (x : Pair25) : total37 (axisFlow40 r x) = total37 x := by
  rw [axisFlow40,had40_total,twist39_total,had40_total]

theorem axisFlow40_axis (r : ℝ) (x : Pair25) : axis39 (axisFlow40 r x) = axis39 x := by
  rw [axisFlow40,had40_axis,re39_twist,had40_re]

theorem axisFlow40_root (r : ℝ) (x : Pair25) :
    rootEnergy21 (axisFlow40 r x) = rootEnergy21 x := by
  rw [pot39_eq,pot39_eq,axisFlow40_total,axisFlow40_axis]

theorem axisFlow40_re (r : ℝ) (x : Pair25) :
    (beat38 (axisFlow40 r x)).re = Real.cos (4*r*total37 x) * (beat38 x).re +
      Real.sin (4*r*total37 x) * (beat38 x).im := by
  rw [axisFlow40,had40_re,axis39_twist,had40_total,had40_axis,had40_im,turnD39,mul_neg,sub_neg_eq_add]

theorem axisFlow40_im (r : ℝ) (x : Pair25) :
    (beat38 (axisFlow40 r x)).im = Real.cos (4*r*total37 x) * (beat38 x).im -
      Real.sin (4*r*total37 x) * (beat38 x).re := by
  rw [axisFlow40,had40_im,im39_twist,had40_total,had40_axis,had40_im,turnI39]
  ring

theorem axisFlow40_pair (r s : ℝ) (x : Pair25) :
    axisFlow40 r (axisFlow40 s x) = axisFlow40 (r+s) x := by
  simp only [axisFlow40,had40_inv,twist39_pair]

theorem axisFlow40_zero (x : Pair25) : axisFlow40 0 x = x := by
  rw [axisFlow40,twist39_zero,had40_inv]

end KAMDrift.MatrixNF
