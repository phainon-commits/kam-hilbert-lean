import AxisForm40
import AxisBound40
import AxisDomain40

/-! A global smooth lift, quantitative action estimate and exact removal
of any zero-mean axial coefficient with a supplied primitive along Ω. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ComplexConjugate ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {b : E} {X : E → Pair25}

def axisLift40 (F : E → ℝ) : Bundle39 E ≃ Bundle39 E where
  toFun p := (p.1, axisFlow40 (F p.1) p.2.1, axisAction40 F p.1 p.2.1 p.2.2)
  invFun p := (p.1, axisFlow40 (-F p.1) p.2.1, p.2.2 - axisEnergy40 p.2.1 • fderiv ℝ F p.1)
  left_inv := by
    rintro ⟨b,x,A⟩
    change (b,axisFlow40 (-F b) (axisFlow40 (F b) x),
      axisAction40 F b x A - axisEnergy40 (axisFlow40 (F b) x) • fderiv ℝ F b) = _
    rw [axisFlow40_pair,neg_add_cancel,axisFlow40_zero,axisFlow40_energy,axisAction40,add_sub_cancel_right]
  right_inv := by
    rintro ⟨b,x,A⟩
    change (b,axisFlow40 (F b) (axisFlow40 (-F b) x),
      axisAction40 F b (axisFlow40 (-F b) x) (A - axisEnergy40 x • fderiv ℝ F b)) = _
    rw [axisFlow40_pair,add_neg_cancel,axisFlow40_zero,axisAction40,axisFlow40_energy,sub_add_cancel]

theorem axisEnergy40_family (hx : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fun p => axisEnergy40 (X p)) := by
  simp only [← had40_contrast]
  exact contrast39_family ((had40L.restrictScalars ℝ).contDiff.comp hx)

theorem axisFlow40_family (hf : ContDiff ℝ ∞ F) (hx : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fun p => axisFlow40 (F p) (X p)) := by
  have ht := (axisFlow40_smooth.of_le (by simp : (∞ : WithTop ℕ∞) ≤ ω)).comp (hf.prodMk hx)
  simp only [Function.comp_def] at ht
  exact ht

theorem axisPrimitive40_smooth (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (axisPrimitive40 F) :=
  (hf.comp contDiff_fst).mul (axisEnergy40_family contDiff_snd)

theorem axisLift40_smooth (hf : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (axisLift40 F) ∧ ContDiff ℝ ∞ (axisLift40 F).symm := by
  have ha : ContDiff ℝ ∞ (fun p : Bundle39 E => F p.1) := hf.comp contDiff_fst
  have hu : ContDiff ℝ ∞ (fun p : Bundle39 E => fderiv ℝ F p.1) :=
    (hf.fderiv_right (by simp : ∞ + 1 ≤ ∞)).comp contDiff_fst
  have hx : ContDiff ℝ ∞ (fun p : Bundle39 E => p.2.1) := contDiff_fst.comp contDiff_snd
  have hp : ContDiff ℝ ∞ (fun p : Bundle39 E => p.2.2) := contDiff_snd.comp contDiff_snd
  have hq := (axisEnergy40_family hx).smul hu
  exact ⟨contDiff_fst.prodMk ((axisFlow40_family ha hx).prodMk (hp.add hq)),
    contDiff_fst.prodMk ((axisFlow40_family ha.neg hx).prodMk (hp.sub hq))⟩

theorem axisEnergy40_le (x : Pair25) : |axisEnergy40 x| ≤ total37 x ^ 2 := by
  have h := (abs_nonneg _).trans (abs_axis40 x)
  rw [axisEnergy40,abs_mul,abs_of_nonneg h,pow_two]
  exact mul_le_mul_of_nonneg_left (abs_axis40 x) h

theorem axisAction40_near (F : E → ℝ) (b : E) (x : Pair25) (A : E →L[ℝ] ℝ) :
    ‖axisAction40 F b x A - A‖ ≤ total37 x ^ 2 * ‖fderiv ℝ F b‖ := by
  rw [axisAction40,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (axisEnergy40_le _) (norm_nonneg _)

end KAMDrift.MatrixNF
