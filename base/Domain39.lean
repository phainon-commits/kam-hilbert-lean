import Basis39

/-! Common unbounded spatial generators. The two twists can be applied
to the state without ever evaluating a quadratic form outside its domain.
The representative is transformed by a frozen unitary at each substep. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ComplexConjugate

variable {d : ℕ} {G : Lin25 d} {b : Frequency d} {x u : Pair25}

def Common39 (G : Lin25 d) : Prop := Linear25 G ∧ ∀ b v k, G b 0 v k = G b 1 v k

theorem Train26.common39 {T : Train26 d} (ht : T.Local) (ω : Frequency d) (a : ℕ → ℝ)
    (P : Point d → HS) (l : ℝ) : Common39 (T.generator ω a P 0 l) := by
  refine ⟨ht.linear (source25_linear _ _ _) ω,?_⟩
  intro b v k
  have he (y : Space25) : source25 a P (blocks25 0 l) b 0 y =
      source25 a P (blocks25 0 l) b 1 y := by
    funext n
    simp [source25,blocks25]
  simp only [generator,change,he]

theorem Common39.basis (hg : Common39 G) (hu : Rep37 G b x u) :
    Rep37 G b (basis39 x) (basis39 u) := by
  have hu' (j : Fin 2) (k : ℕ) : u j k = G b 0 (x j) k := by
    rw [hu]
    fin_cases j
    · rfl
    · exact (hg.2 _ _ _).symm
  have hs (v w : Space25) (c : ℂ) (k : ℕ) : G b 0 (v + c • w) k =
      G b 0 v k + c * G b 0 w k := by rw [add_comm v,hg.1,add_comm]
  have hm (v w : Space25) (c : ℂ) (k : ℕ) : G b 0 (c • v - w) k =
      c * G b 0 v k - G b 0 w k := by
    rw [sub_eq_add_neg,hg.1,← neg_one_smul ℂ w,hg.1.scale37,neg_one_mul,sub_eq_add_neg]
  intro j k
  obtain rfl | rfl : j = 0 ∨ j = 1 := (by omega)
  · simp only [basis39,Matrix.cons_val_zero,lp.coeFn_smul,lp.coeFn_add,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul,hu',hg.1.scale37,hs]
  rw [← hg.2]
  simp only [basis39,Matrix.cons_val_zero,Matrix.cons_val_one,lp.coeFn_smul,lp.coeFn_sub,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul,hu',hg.1.scale37,hm]

theorem basis39_quadratic (x u : Pair25) :
    pairing21 ((-Complex.I) • basis39 u) (basis39 x) = pairing21 ((-Complex.I) • u) x := by
  rw [← basis39_smul,basis39_pairing]

def frozen39 (r : ℝ) (x u : Pair25) : Pair25 :=
  ![Complex.exp (symbol (r*(4*mass21 x 0))) • u 0,
    Complex.exp (symbol (r*(-4*mass21 x 1))) • u 1]

theorem Linear25.frozen39_rep (hg : Linear25 G) (hu : Rep37 G b x u) (r : ℝ) :
    Rep37 G b (twist39 r x) (frozen39 r x u) := by
  intro j k
  obtain rfl | rfl : j = 0 ∨ j = 1 := (by omega) <;>
    simp only [twist39,frozen39,Matrix.cons_val_zero,Matrix.cons_val_one,lp.coeFn_smul,
      Pi.smul_apply,smul_eq_mul,hu 0,hu 1,hg.scale37]

theorem frozen39_quadratic (r : ℝ) (x u : Pair25) :
    pairing21 ((-Complex.I) • frozen39 r x u) (twist39 r x) =
      pairing21 ((-Complex.I) • u) x := by
  have h (v w : V) (a : ℝ) :
      ⟪(-Complex.I) • Complex.exp (symbol a) • v,Complex.exp (symbol a) • w⟫_ℝ =
      ⟪(-Complex.I) • v,w⟫_ℝ := by
    rw [smul_comm (-Complex.I) (Complex.exp _),realInner_eq_re20,inner_smul_left,
      inner_smul_right,← mul_assoc,Complex.conj_mul',realInner_eq_re20]
    simp [Complex.norm_exp,symbol]
  simp only [pairing21_apply,Fin.sum_univ_two,Pi.smul_apply,frozen39,twist39,
    Matrix.cons_val_zero,Matrix.cons_val_one,h]

def moving39 (s : ℝ) (x u : Pair25) :=
  basis39 (frozen39 s (basis39 x) (basis39 u))

theorem Common39.moving (hg : Common39 G) (hu : Rep37 G b x u) (s : ℝ) :
    Rep37 G b (mix39 s x) (moving39 s x u) :=
  hg.basis (hg.1.frozen39_rep (hg.basis hu) s)

theorem moving39_quadratic (s : ℝ) (x u : Pair25) :
    pairing21 ((-Complex.I) • moving39 s x u) (mix39 s x) =
      pairing21 ((-Complex.I) • u) x := by
  rw [moving39,mix39,basis39_quadratic,frozen39_quadratic,basis39_quadratic]

theorem Common39.step (hg : Common39 G) (hu : Rep37 G b x u) (r s : ℝ) :
    ∃ v, Rep37 G b (step39 r s x) v ∧ pairing21 ((-Complex.I) • v) (step39 r s x) =
      pairing21 ((-Complex.I) • u) x := by
  refine ⟨_,hg.moving (hg.1.frozen39_rep hu r) s,?_⟩
  rw [step39,moving39_quadratic,frozen39_quadratic]

theorem Common39.undo (hg : Common39 G) (hu : Rep37 G b x u) (r s : ℝ) :
    ∃ v, Rep37 G b (undo39 r s x) v ∧ pairing21 ((-Complex.I) • v) (undo39 r s x) =
      pairing21 ((-Complex.I) • u) x := by
  refine ⟨_,hg.1.frozen39_rep (hg.moving hu (-s)) (-r),?_⟩
  rw [undo39,frozen39_quadratic,moving39_quadratic]

end KAMDrift.MatrixNF
