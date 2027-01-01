import CountableBudget

/-! Decay and summability for the truncated Newton iteration. -/

noncomputable section
namespace KAMBruno

def newtonSchedule (U : ℝ) (n : ℕ) : ℝ := U * (3/2 : ℝ)^n

def NewtonRecurrence (γ U : ℝ) (p : ℕ → ℝ) : Prop :=
  ∀ n, p (n+1) ≤ Real.exp (-newtonSchedule U n) * p n +
    γ⁻¹ * Real.exp (newtonSchedule U n / 4) * (p n)^2

private theorem schedule_succ (U : ℝ) (n : ℕ) :
    newtonSchedule U (n+1) = (3/2) * newtonSchedule U n := by
  simp only [newtonSchedule, pow_succ]
  ring

private theorem schedule_lower {U : ℝ} (hU : 0 ≤ U) (n : ℕ) :
    U + U/2 * (n : ℝ) ≤ newtonSchedule U n := by
  have h := one_add_mul_le_pow (a := (1/2 : ℝ)) (by norm_num) n
  calc
    _ = U * (1 + (n : ℝ) * (1/2)) := by ring
    _ ≤ U * (1 + (1/2 : ℝ))^n := mul_le_mul_of_nonneg_left h hU
    _ = _ := by norm_num [newtonSchedule]

private theorem exp_neg_le_half {x : ℝ} (hx : 1 ≤ x) : Real.exp (-x) ≤ (1/2 : ℝ) := by
  have he : (2 : ℝ) ≤ Real.exp x := by linarith only [hx, Real.add_one_le_exp x]
  rw [Real.exp_neg]
  simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) he

private theorem exp_step_budget {u : ℝ} (hu : 4 ≤ u) :
    Real.exp (-(2*u)) + Real.exp (-((7/4)*u)) ≤ Real.exp (-((3/2)*u)) := by
  have ha : Real.exp (-(u/2)) ≤ (1/2 : ℝ) := exp_neg_le_half (by linarith only [hu])
  have hb : Real.exp (-(u/4)) ≤ (1/2 : ℝ) := exp_neg_le_half (by linarith only [hu])
  calc
    _ = Real.exp (-((3/2)*u)) * (Real.exp (-(u/2)) + Real.exp (-(u/4))) := by
      rw [show -(2*u) = -((3/2)*u) + -(u/2) by ring,
        show -((7/4)*u) = -((3/2)*u) + -(u/4) by ring, Real.exp_add, Real.exp_add, mul_add]
    _ ≤ Real.exp (-((3/2)*u)) * 1 := mul_le_mul_of_nonneg_left
      (by linarith only [ha, hb]) (Real.exp_pos _).le
    _ = _ := mul_one _

private theorem majorant_step {γ u p : ℝ} (hγ : 0 < γ) (hu : 4 ≤ u)
    (hp : 0 ≤ p) (hb : p ≤ γ * Real.exp (-u)) :
    Real.exp (-u)*p + γ⁻¹ * Real.exp (u/4) * p^2 ≤
      γ * Real.exp (-((3/2)*u)) := by
  have hlin : Real.exp (-u)*p ≤ γ * Real.exp (-(2*u)) := by
    calc
      _ ≤ Real.exp (-u) * (γ * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = _ := by rw [show -(2*u) = -u + -u by ring, Real.exp_add]; ring
  have hquad : γ⁻¹ * Real.exp (u/4) * p^2 ≤ γ * Real.exp (-((7/4)*u)) := by
    have hγ₂ : γ⁻¹ * γ^2 = γ := by field_simp [hγ.ne']
    have hsq : Real.exp (-u)^2 = Real.exp (-u + -u) := by rw [pow_two, Real.exp_add]
    calc
      _ ≤ γ⁻¹ * Real.exp (u/4) * (γ * Real.exp (-u))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hb 2) (by positivity)
      _ = (γ⁻¹ * γ^2) * (Real.exp (u/4) * Real.exp (-u + -u)) := by
        rw [mul_pow, hsq]
        ring
      _ = _ := by
        rw [hγ₂, ← Real.exp_add, show u/4 + (-u + -u) = -((7/4)*u) by ring]
  calc
    _ ≤ γ * Real.exp (-(2*u)) + γ * Real.exp (-((7/4)*u)) := add_le_add hlin hquad
    _ = γ * (Real.exp (-(2*u)) + Real.exp (-((7/4)*u))) := by rw [mul_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_step_budget hu) hγ.le

theorem truncated_newton_le {γ U : ℝ} {p : ℕ → ℝ} (hγ : 0 < γ) (hU : 4 ≤ U)
    (hp : ∀ n, 0 ≤ p n) (hinit : p 0 ≤ γ * Real.exp (-U)) (hstep : NewtonRecurrence γ U p) :
    ∀ n, p n ≤ γ * Real.exp (-newtonSchedule U n) := by
  intro n
  induction n with
  | zero => simpa [newtonSchedule] using hinit
  | succ n ih =>
    have hU₀ : 0 ≤ U := by linarith only [hU]
    have hu : 4 ≤ newtonSchedule U n :=
      hU.trans ((le_add_of_nonneg_right (by positivity)).trans (schedule_lower hU₀ n))
    rw [schedule_succ]
    exact (hstep n).trans (majorant_step hγ hu (hp n) ih)

private theorem geometric_majorant {U c : ℝ} (hU : 4 ≤ U) (hc : (3/4 : ℝ) ≤ c) (n : ℕ) :
    Real.exp (-c * newtonSchedule U n) ≤ Real.exp (-c*U) * (1/2 : ℝ)^n := by
  have hU₀ : 0 ≤ U := by linarith only [hU]
  have hc₀ : 0 ≤ c := by linarith only [hc]
  have h1 := mul_le_mul_of_nonneg_right hc hU₀
  have h2 := mul_le_mul_of_nonneg_left hU (by norm_num : (0 : ℝ) ≤ 3/4)
  have hq : 1 ≤ c*U/2 := by linarith only [h1, h2]
  have harg : -c * newtonSchedule U n ≤ -c*U + (n : ℝ) * (-(c*U/2)) := by
    calc
      _ ≤ -c * (U + U/2 * (n : ℝ)) :=
        mul_le_mul_of_nonpos_left (schedule_lower hU₀ n) (neg_nonpos.mpr hc₀)
      _ = _ := by ring
  calc
    _ ≤ Real.exp (-c*U + (n : ℝ) * (-(c*U/2))) := Real.exp_le_exp.mpr harg
    _ = Real.exp (-c*U) * Real.exp (-(c*U/2))^n := by rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_le_half hq) n) (Real.exp_pos _).le

private theorem summable_geometric_majorant {f : ℕ → ℝ} {C : ℝ} (hf : ∀ n, 0 ≤ f n)
    (hdom : ∀ n, f n ≤ C * (1/2 : ℝ)^n) : Summable f ∧ (∑' n, f n) ≤ 2*C := by
  have hg := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_left C
  have hs := Summable.of_nonneg_of_le hf hdom hg.summable
  refine ⟨hs, (hs.tsum_le_tsum hdom hg.summable).trans_eq ?_⟩
  calc
    _ = C * (1 - 1/2)⁻¹ := hg.tsum_eq
    _ = 2*C := by
      norm_num
      ring

theorem truncated_newton_summable {γ U : ℝ} {p : ℕ → ℝ} (hγ : 0 < γ) (hU : 4 ≤ U)
    (hp : ∀ n, 0 ≤ p n) (hinit : p 0 ≤ γ * Real.exp (-U)) (hstep : NewtonRecurrence γ U p) :
    Summable p ∧ (∑' n, p n) ≤ 2*γ*Real.exp (-U) := by
  have hdom (n : ℕ) : p n ≤ (γ * Real.exp (-U)) * (1/2 : ℝ)^n := by
    calc
      _ ≤ γ * Real.exp (-newtonSchedule U n) := truncated_newton_le hγ hU hp hinit hstep n
      _ ≤ γ * (Real.exp (-U) * (1/2 : ℝ)^n) := mul_le_mul_of_nonneg_left
        (by
          have he := geometric_majorant hU (show (3/4 : ℝ) ≤ 1 by norm_num) n
          simpa only [neg_mul, one_mul] using he) hγ.le
      _ = _ := by ring
  simpa only [mul_assoc] using summable_geometric_majorant hp hdom

theorem truncated_newton_correction_summable {γ U : ℝ} {p : ℕ → ℝ}
    (hγ : 0 < γ) (hU : 4 ≤ U) (hp : ∀ n, 0 ≤ p n)
    (hinit : p 0 ≤ γ * Real.exp (-U)) (hstep : NewtonRecurrence γ U p) :
    Summable (fun n => γ⁻¹ * Real.exp (newtonSchedule U n / 4) * p n) ∧
      (∑' n, γ⁻¹ * Real.exp (newtonSchedule U n / 4) * p n) ≤ 2 * Real.exp (-(3*U/4)) := by
  let f (n : ℕ) := γ⁻¹ * Real.exp (newtonSchedule U n / 4) * p n
  have hf (n : ℕ) : 0 ≤ f n := by
    unfold f
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hγ.le) (Real.exp_pos _).le) (hp n)
  have hdom (n : ℕ) : f n ≤ Real.exp (-(3/4 : ℝ)*U) * (1/2 : ℝ)^n := by
    let u := newtonSchedule U n
    change γ⁻¹ * Real.exp (u/4) * p n ≤ _
    calc
      _ ≤ γ⁻¹ * Real.exp (u/4) * (γ * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_left (truncated_newton_le hγ hU hp hinit hstep n) (by positivity)
      _ = (γ⁻¹ * γ) * (Real.exp (u/4) * Real.exp (-u)) := by ring
      _ = Real.exp (-(3/4 : ℝ)*u) := by
        rw [inv_mul_cancel₀ hγ.ne', one_mul, ← Real.exp_add, show u/4 + -u = -(3/4)*u by ring]
      _ ≤ _ := geometric_majorant hU le_rfl n
  have hs := summable_geometric_majorant hf hdom
  change Summable f ∧ (∑' n, f n) ≤ _
  simpa only [show -(3/4 : ℝ)*U = -(3*U/4) by ring] using hs

end KAMBruno
