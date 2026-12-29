import AxisLift40

/-! Ordered lift. The axial map acts first and both angular corrections
of the previous two factors are evaluated at the resulting state. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ComplexConjugate ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {b : E} {X : E → Pair25}

variable {G H : E → ℝ}

def tripleFlow40 (r s t : ℝ) (x : Pair25) := step39 r s (axisFlow40 t x)

def tripleMap40 (F G H : E → ℝ) (p : E × Pair25) :=
  tripleFlow40 (F p.1) (G p.1) (H p.1) p.2

def tripleAction40 (F G H : E → ℝ) (b : E) (x : Pair25) (A : E →L[ℝ] ℝ) :=
  action39 F G b (axisMap40 H (b,x)) (axisAction40 H b x A)

def tripleLift40 (F G H : E → ℝ) := (axisLift40 H).trans (lifted39 F G)

def triplePrimitive40 (F G H : E → ℝ) (p : E × Pair25) :=
  axisPrimitive40 H p + primitive39 F G (p.1, axisMap40 H p)

theorem tripleLift40_apply (F G H : E → ℝ) (b : E) (x : Pair25) (A : E →L[ℝ] ℝ) :
    tripleLift40 F G H (b,x,A) = (b,tripleMap40 F G H (b,x),tripleAction40 F G H b x A) := rfl

theorem tripleFlow40_total (r s t : ℝ) (x : Pair25) :
    total37 (tripleFlow40 r s t x) = total37 x := by
  rw [tripleFlow40,step39_total,axisFlow40_total]

theorem Common39.triple {d : ℕ} {L : Lin25 d} {p : Frequency d} {x u : Pair25}
    (hL : Common39 L) (hu : Rep37 L p x u) (r s t : ℝ) :
    ∃ v, Rep37 L p (tripleFlow40 r s t x) v ∧
      pairing21 ((-Complex.I) • v) (tripleFlow40 r s t x) = pairing21 ((-Complex.I) • u) x := by
  obtain ⟨z,hz,ha⟩ := hL.axisFlow hu t
  obtain ⟨v,hv,hs⟩ := hL.step hz r s
  exact ⟨v,hv,hs.trans ha⟩

private theorem transSmooth40 (U V : E ≃ E)
    (hu : ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ U.symm)
    (hv : ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ V.symm) :
    ContDiff ℝ ∞ (U.trans V) ∧ ContDiff ℝ ∞ (U.trans V).symm :=
  ⟨hv.1.comp hu.1,hu.2.comp hv.2⟩

theorem tripleLift40_smooth (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (hh : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (tripleLift40 F G H) ∧ ContDiff ℝ ∞ (tripleLift40 F G H).symm := by
  exact transSmooth40 (axisLift40 H) (lifted39 F G) (axisLift40_smooth hh) (lifted39_smooth hf hg)

theorem triplePrimitive40_smooth (hf : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ G)
    (hh : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (triplePrimitive40 F G H) := by
  have hx : ContDiff ℝ ∞ (axisMap40 H) := axisFlow40_family (hh.comp contDiff_fst) contDiff_snd
  exact (axisPrimitive40_smooth hh).add ((primitive39_smooth hf hg).comp (contDiff_fst.prodMk hx))

theorem tripleFlow40_symplectic (r s t : ℝ) (x u v : Pair25) :
    pairing21 ((-Complex.I) • fderiv ℝ (tripleFlow40 r s t) x u)
      (fderiv ℝ (tripleFlow40 r s t) x v) = pairing21 ((-Complex.I) • u) v := by
  have h₁ : DifferentiableAt ℝ (axisFlow40 t) x :=
    had40_comp (twist39_comp (differentiableAt_const t) (had40_comp differentiableAt_id))
  have h₂ : DifferentiableAt ℝ (step39 r s) (axisFlow40 t x) :=
    basis39_comp (twist39_comp (differentiableAt_const s) (basis39_comp
      (twist39_comp (differentiableAt_const r) differentiableAt_id)))
  change pairing21 ((-Complex.I) • fderiv ℝ (step39 r s ∘ axisFlow40 t) x u)
    (fderiv ℝ (step39 r s ∘ axisFlow40 t) x v) = _
  rw [(h₂.hasFDerivAt.comp x h₁.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,symplectic39,
    axisFlow40_symplectic]

theorem tripleFlow40_near (r s t : ℝ) (x : Pair25) :
    ‖tripleFlow40 r s t x - x‖ ≤ (12 * |r| + 48 * |s| + 16 * |t|) * ‖x‖ ^ 3 := by
  have ht : ‖axisFlow40 t x‖ ≤ Real.sqrt 2 * ‖x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    exact (norm37_sq _).trans ((axisFlow40_total t x).trans_le (total37_le _))
  have hh : (Real.sqrt 2)^3 ≤ 3 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [← pow_mul,mul_comm 3 2,pow_mul,Real.sq_sqrt (by norm_num)]
    norm_num
  refine (norm_sub_le_norm_sub_add_norm_sub _ (axisFlow40 t x) _).trans ?_
  refine (add_le_add (step39_near r s _) (axisFlow40_near t x)).trans ?_
  calc
    _ ≤ (4*|r| + 16*|s|) * (Real.sqrt 2 * ‖x‖)^3 + 16*|t| *‖x‖^3 := by gcongr
    _ ≤ (4*|r| + 16*|s|) * (3 * ‖x‖^3) + 16*|t| *‖x‖^3 := by
      rw [mul_pow]
      gcongr
    _ = _ := by ring

end KAMDrift.MatrixNF
