import Axis40

/-! Transport of the domain of an unbounded common spatial generator
under the axial map and its inverse, with the exact quadratic form. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ComplexConjugate

variable {d : ℕ} {G : Lin25 d} {b : Frequency d} {x u : Pair25}

theorem Common39.had (hg : Common39 G) (hu : Rep37 G b x u) :
    Rep37 G b (had40 x) (had40 u) := by
  have hu' (j : Fin 2) (k : ℕ) : u j k = G b 0 (x j) k := by
    rw [hu]
    fin_cases j
    · rfl
    · exact (hg.2 _ _ _).symm
  have hs (v w : Space25) (k : ℕ) : G b 0 (v + w) k =
      G b 0 v k + G b 0 w k := by simpa using hg.1 b 0 v w 1 k
  have hm (v w : Space25) (k : ℕ) : G b 0 (v - w) k =
      G b 0 v k - G b 0 w k := by
    rw [sub_eq_add_neg,hs,← neg_one_smul ℂ w,hg.1.scale37,neg_one_mul,sub_eq_add_neg]
  intro j k
  obtain rfl | rfl : j = 0 ∨ j = 1 := (by omega)
  · simp only [had40,Matrix.cons_val_zero,lp.coeFn_smul,lp.coeFn_add,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul,hu',hg.1.scale37,hs]
  rw [← hg.2]
  simp only [had40,Matrix.cons_val_zero,Matrix.cons_val_one,lp.coeFn_smul,lp.coeFn_sub,Pi.smul_apply,
    Pi.sub_apply,smul_eq_mul,hu',hg.1.scale37,hm]

def axisMoving40 (r : ℝ) (x u : Pair25) := had40 (frozen39 r (had40 x) (had40 u))

theorem Common39.axisMoving (hg : Common39 G) (hu : Rep37 G b x u) (r : ℝ) :
    Rep37 G b (axisFlow40 r x) (axisMoving40 r x u) :=
  hg.had (hg.1.frozen39_rep (hg.had hu) r)

theorem axisMoving40_quadratic (r : ℝ) (x u : Pair25) :
    pairing21 ((-Complex.I) • axisMoving40 r x u) (axisFlow40 r x) =
      pairing21 ((-Complex.I) • u) x := by
  rw [axisMoving40,axisFlow40,← had40_smul,had40_pairing,frozen39_quadratic,
    ← had40_smul,had40_pairing]

theorem Common39.axisFlow (hg : Common39 G) (hu : Rep37 G b x u) (r : ℝ) :
    ∃ v, Rep37 G b (axisFlow40 r x) v ∧ pairing21 ((-Complex.I) • v) (axisFlow40 r x) =
      pairing21 ((-Complex.I) • u) x :=
  ⟨_,hg.axisMoving hu r,axisMoving40_quadratic _ _ _⟩

end KAMDrift.MatrixNF
