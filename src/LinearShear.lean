import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Exact advancement of the variable shear and its constant shear coordinates. -/

noncomputable section

namespace KAMLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The advanced second component, when the first component is fixed at p₀. -/
def linearShearAdvance (C : ℝ → E →L[ℝ] E) (Kbar : E →L[ℝ] E)
    (p₀ q₀ : E) (t : ℝ) : E :=
  q₀ + t • Kbar p₀ + (C t - C 0) p₀

@[simp] theorem linearShearAdvance_zero (C : ℝ → E →L[ℝ] E)
    (Kbar : E →L[ℝ] E) (p₀ q₀ : E) :
    linearShearAdvance C Kbar p₀ q₀ 0 = q₀ := by
  simp [linearShearAdvance]

/-- Subtracting the moving shear replaces K by its constant part in the equation. -/
theorem linear_shear_change {C K : ℝ → E →L[ℝ] E} {Kbar : E →L[ℝ] E}
    {p q : ℝ → E} {t : ℝ} (hC : HasDerivAt C (K t - Kbar) t)
    (hp : HasDerivAt p 0 t) :
    HasDerivAt q (K t (p t)) t ↔
      HasDerivAt (fun s => q s - C s (p s)) (Kbar (p t)) t := by
  have hterm : HasDerivAt (fun s => C s (p s)) (K t (p t) - Kbar (p t)) t := by
    have h := hC.clm_apply hp
    change HasDerivAt (fun s => C s (p s)) ((K t (p t) - Kbar (p t)) + C t 0) t at h
    simpa only [map_zero, add_zero] using h
  constructor
  · intro hq
    have hval : K t (p t) - (K t (p t) - Kbar (p t)) = Kbar (p t) := by abel
    have h := hq.sub hterm
    rw [hval] at h
    exact h
  · intro hq
    have hval : Kbar (p t) + (K t (p t) - Kbar (p t)) = K t (p t) := by abel
    change HasDerivAt (q - fun s => C s (p s)) (Kbar (p t)) t at hq
    simpa only [sub_add_cancel, hval] using hq.add hterm

/-- The explicit advancement has the variable shear derivative. -/
theorem linear_shear_advance_deriv {C K : ℝ → E →L[ℝ] E} {Kbar : E →L[ℝ] E}
    {t : ℝ} (hC : HasDerivAt C (K t - Kbar) t) (p₀ q₀ : E) :
    HasDerivAt (linearShearAdvance C Kbar p₀ q₀) (K t p₀) t := by
  have hline : HasDerivAt (fun s : ℝ => q₀ + s • Kbar p₀) (Kbar p₀) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (Kbar p₀)).const_add q₀)
  have hCp : HasDerivAt (fun s => C s p₀) (K t p₀ - Kbar p₀) t := by
    have h := hC.clm_apply (hasDerivAt_const t p₀)
    change HasDerivAt (fun s => C s p₀) ((K t p₀ - Kbar p₀) + C t 0) t at h
    simpa only [map_zero, add_zero] using h
  have hval : Kbar p₀ + (K t p₀ - Kbar p₀) = K t p₀ := by abel
  change HasDerivAt (fun s => q₀ + s • Kbar p₀ + (C s p₀ - C 0 p₀)) (K t p₀) t
  have h := hline.add (hCp.sub (hasDerivAt_const t (C 0 p₀)))
  rw [sub_zero, hval] at h
  exact h

/-- A solution with the prescribed initial values. -/
theorem linear_shear_exists {C K : ℝ → E →L[ℝ] E} {Kbar : E →L[ℝ] E}
    (hC : ∀ t, HasDerivAt C (K t - Kbar) t) (p₀ q₀ : E) :
    ∃ p q : ℝ → E, p 0 = p₀ ∧ q 0 = q₀ ∧
      (∀ t, HasDerivAt p 0 t) ∧ (∀ t, HasDerivAt q (K t (p t)) t) := by
  exact ⟨fun _ => p₀, linearShearAdvance C Kbar p₀ q₀, rfl,
    linearShearAdvance_zero C Kbar p₀ q₀, fun t => hasDerivAt_const t p₀,
    fun t => linear_shear_advance_deriv (hC t) p₀ q₀⟩

/-- Every differentiable solution agrees with the advancement at its initial values. -/
theorem linear_shear_unique {C K : ℝ → E →L[ℝ] E} {Kbar : E →L[ℝ] E}
    {p q : ℝ → E} (hC : ∀ t, HasDerivAt C (K t - Kbar) t)
    (hp : ∀ t, HasDerivAt p 0 t) (hq : ∀ t, HasDerivAt q (K t (p t)) t) :
    p = (fun _ => p 0) ∧ q = linearShearAdvance C Kbar (p 0) (q 0) := by
  have hp_eq (t : ℝ) : p t = p 0 :=
    is_const_of_deriv_eq_zero (f := p) (fun s => (hp s).differentiableAt)
      (fun s => (hp s).deriv) t 0
  have hzero (t : ℝ) : HasDerivAt
      (fun s => q s - linearShearAdvance C Kbar (p 0) (q 0) s) 0 t := by
    have hq' : HasDerivAt q (K t (p 0)) t := by
      rw [← hp_eq t]
      exact hq t
    have h := hq'.sub (linear_shear_advance_deriv (hC t) (p 0) (q 0))
    rw [sub_self] at h
    exact h
  refine ⟨funext hp_eq, ?_⟩
  funext t
  have he := is_const_of_deriv_eq_zero
    (f := fun s => q s - linearShearAdvance C Kbar (p 0) (q 0) s)
    (fun s => (hzero s).differentiableAt) (fun s => (hzero s).deriv) t 0
  rw [linearShearAdvance_zero, sub_self] at he
  exact sub_eq_zero.mp he

/-- A uniform bound on the moving coordinate correction leaves a two-sided-in-time
linear lower bound for the norm of the advanced component. -/
theorem linear_shear_advance_norm_lower {C : ℝ → E →L[ℝ] E} {Kbar : E →L[ℝ] E}
    {B : ℝ} (hB : ∀ t, ‖C t‖ ≤ B) (p₀ q₀ : E) (t : ℝ) :
    |t| * ‖Kbar p₀‖ - (‖q₀‖ + 2 * B * ‖p₀‖) ≤
      ‖linearShearAdvance C Kbar p₀ q₀ t‖ := by
  have hc : ‖(C t - C 0) p₀‖ ≤ 2 * B * ‖p₀‖ := by
    calc
      _ ≤ ‖C t - C 0‖ * ‖p₀‖ := (C t - C 0).le_opNorm p₀
      _ ≤ (B + B) * ‖p₀‖ := mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (add_le_add (hB t) (hB 0))) (norm_nonneg _)
      _ = _ := by rw [two_mul]
  have hrem : ‖q₀ + (C t - C 0) p₀‖ ≤ ‖q₀‖ + 2 * B * ‖p₀‖ :=
    (norm_add_le _ _).trans (add_le_add le_rfl hc)
  have hdiff : t • Kbar p₀ =
      linearShearAdvance C Kbar p₀ q₀ t - (q₀ + (C t - C 0) p₀) := by
    unfold linearShearAdvance
    abel
  have htriangle : ‖t • Kbar p₀‖ ≤
      ‖linearShearAdvance C Kbar p₀ q₀ t‖ + ‖q₀ + (C t - C 0) p₀‖ := by
    rw [hdiff]
    exact norm_sub_le _ _
  rw [norm_smul, Real.norm_eq_abs] at htriangle
  linarith only [htriangle, hrem]

/-- For a solution in a direction with nonzero constant shear, the second component
grows at least linearly in either time direction beyond the explicit threshold. -/
theorem linear_shear_solution_growth {C K : ℝ → E →L[ℝ] E} {Kbar : E →L[ℝ] E}
    {p q : ℝ → E} {B t : ℝ}
    (hC : ∀ t, HasDerivAt C (K t - Kbar) t)
    (hp : ∀ t, HasDerivAt p 0 t) (hq : ∀ t, HasDerivAt q (K t (p t)) t)
    (hB : ∀ t, ‖C t‖ ≤ B) (hne : Kbar (p 0) ≠ 0)
    (ht : 2 * (‖q 0‖ + 2 * B * ‖p 0‖) / ‖Kbar (p 0)‖ ≤ |t|) :
    |t| / 2 * ‖Kbar (p 0)‖ ≤ ‖q t‖ := by
  have ht' := (div_le_iff₀ (norm_pos_iff.mpr hne)).mp ht
  have hbound := linear_shear_advance_norm_lower (Kbar := Kbar) hB (p 0) (q 0) t
  have he := congrFun (linear_shear_unique hC hp hq).2 t
  rw [← he] at hbound
  rw [div_mul_eq_mul_div]
  linarith only [ht', hbound]

end KAMLinear
