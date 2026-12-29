import Pauli41

/-! State gradients of the three Gram observables and of the true
Hamiltonian restricted only at the base point of differentiation. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ComplexConjugate ContDiff

variable {d : ℕ} {μ δ E p q t : ℝ} {x : Pair25} {b : Frequency d}

private theorem projection41 (x : Pair25) (j : Fin 2) :
    HasFDerivAt (fun y : Pair25 => y j) (ContinuousLinearMap.proj j : Pair25 →L[ℝ] V) x :=
  (ContinuousLinearMap.proj j : Pair25 →L[ℝ] V).hasFDerivAt

theorem pairing41_smul (r : ℝ) (x : Pair25) : pairing21 (r • x) = r • pairing21 x := by
  ext v
  simp only [pairing21_apply,Pi.smul_apply,real_inner_smul_left,smul_apply,smul_eq_mul,
    Finset.mul_sum]

theorem pairing41_sub (x y : Pair25) : pairing21 (x-y) = pairing21 x - pairing21 y := by
  ext v
  simp only [pairing21_apply,Pi.sub_apply,inner_sub_left,Finset.sum_sub_distrib,sub_apply]

theorem axis41_diff (x : Pair25) : HasFDerivAt axis39 ((2:ℝ) • pairing21 (swap41 x)) x := by
  rw [show axis39 = fun y => 2 * ⟪y 0,y 1⟫_ℝ from funext axis39_eq]
  convert! ((projection41 x 0).inner ℝ (projection41 x 1)).const_mul 2 using 1
  ext v
  simp only [smul_apply,smul_eq_mul,pairing21_apply,Fin.sum_univ_two,swap41_eval,
    Matrix.cons_val_zero,Matrix.cons_val_one,ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply,ContinuousLinearMap.prod_apply,ContinuousLinearMap.proj_apply]
  rw [real_inner_comm (v 0) (x 1),add_comm]

theorem real41_diff (x : Pair25) :
    HasFDerivAt (fun y => (beat38 y).re) ((2:ℝ) • pairing21 (diag41 x)) x := by
  simp only [beat38_real_torus,mass21]
  convert! (projection41 x 0).norm_sq.sub (projection41 x 1).norm_sq using 1
  ext v
  simp only [smul_apply,smul_eq_mul,add_apply,pairing21_apply,Fin.sum_univ_two,diag41_eval,
    Matrix.cons_val_zero,Matrix.cons_val_one,ContinuousLinearMap.comp_apply,
    sub_apply,ContinuousLinearMap.proj_apply,innerSL_apply_apply,inner_neg_left,two_smul]
  ring

theorem imag41_diff (x : Pair25) :
    HasFDerivAt (fun y => (beat38 y).im) ((2:ℝ) • pairing21 (cross41 x)) x := by
  have he : (fun y => (beat38 y).im) = fun y : Pair25 => 2*⟪y 0,Complex.I • y 1⟫_ℝ := by
    funext y
    rw [beat39_im,realInner_eq_re20,inner_smul_right,Complex.mul_re]
    simp
  rw [he]
  convert! ((projection41 x 0).inner ℝ
    ((projection41 x 1).const_smul Complex.I)).const_mul 2 using 1
  ext v
  simp only [smul_apply,smul_eq_mul,pairing21_apply,Fin.sum_univ_two,cross41_eval,
    Matrix.cons_val_zero,Matrix.cons_val_one,ContinuousLinearMap.comp_apply,
    fderivInnerCLM_apply,ContinuousLinearMap.prod_apply,ContinuousLinearMap.proj_apply,
    Pi.smul_apply]
  rw [real_inner_comm (v 0) (Complex.I • x 1)]
  have hi : ⟪(-Complex.I) • x 0,v 1⟫_ℝ = ⟪x 0,Complex.I • v 1⟫_ℝ := by
    simp [realInner_eq_re20,inner_smul_left,inner_smul_right]
  rw [hi,add_comm]


theorem rowValue41_diff (δ p q t : ℝ) (x : Pair25) :
    HasFDerivAt (fun y => val40 δ p q t (axis39 y) (beat38 y).re (beat38 y).im / 4)
      (pairing21 ((-Complex.I) • rowField41 δ p q t x)) x := by
  have hd := ((((axis41_diff x).const_mul (p-δ)).add
    ((real41_diff x).const_mul q)).add ((imag41_diff x).const_mul t)).const_mul (1/4:ℝ)
  convert! hd using 1
  · funext y
    simp only [val40,Pi.add_apply]
    ring
  ext v
  rw [rowField41,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  simp only [pairing21_apply,Fin.sum_univ_two,Pi.smul_apply,Pi.add_apply,real_inner_smul_left,
    inner_add_left,smul_apply,smul_eq_mul,add_apply]
  ring

theorem Model40.ham41 {H : Point40 d → ℝ} {P : Row40 d}
    (hH : Model40 μ δ P H) (hz : Shell40 μ (b,x)) :
    HasFDerivAt (fun y => H (b,y)/4)
      (pairing21 ((-Complex.I) • rowField41 δ (P.p b) (P.q b) (P.t b) x)) x := by
  have hd := (hH (b,x) hz).2.comp x
    ((hasFDerivAt_const (𝕜:=ℝ) b x).prodMk (hasFDerivAt_id _))
  have hs : HasFDerivAt (fun y => H (b,y) - rowValue40 δ P (b,y))
      (0 : Pair25 →L[ℝ] ℝ) x := by simpa using! hd
  have he := (hs.const_mul (1/4:ℝ)).add (rowValue41_diff δ (P.p b) (P.q b) (P.t b) x)
  rw [smul_zero,zero_add] at he
  convert! he using 1
  funext y
  simp only [Pi.add_apply,rowValue40]
  ring

end KAMDrift.MatrixNF
