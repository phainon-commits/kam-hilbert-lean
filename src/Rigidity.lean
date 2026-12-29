import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Fixed-target separation for unit orbits of two skew evolutions on a real inner
product space. The main term is common, and the second term is multiplied by the
respective scalar correction. Only the derivatives of the two actual orbits are used. -/

open Set
open scoped RealInnerProductSpace

namespace KAMRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two unit solutions of the same parameter-dependent skew evolution, compared with
a third unit curve. Skewness is stated as an inner product identity, allowing
application to realifications without a separate adjoint construction. -/
structure OrbitData (D : Set ℝ) (κ κ' : ℝ)
    (z y v : ℝ → E) (A B : ℝ → E →L[ℝ] E) : Prop where
  skewA : ∀ t ∈ D, ∀ x u : E, ⟪A t x, u⟫ + ⟪x, A t u⟫ = 0
  skewB : ∀ t ∈ D, ∀ x u : E, ⟪B t x, u⟫ + ⟪x, B t u⟫ = 0
  derivZ : ∀ t ∈ D, HasDerivAt z (A t (z t) + κ • B t (z t)) t
  derivY : ∀ t ∈ D, HasDerivAt y (A t (y t) + κ' • B t (y t)) t
  unitZ : ∀ t ∈ D, ‖z t‖ = 1
  unitY : ∀ t ∈ D, ‖y t‖ = 1
  unitV : ∀ t ∈ D, ‖v t‖ = 1

variable {D D' : Set ℝ} {κ κ' : ℝ}
variable {z y v : ℝ → E} {A B : ℝ → E →L[ℝ] E}

theorem OrbitData.mono (h : OrbitData D κ κ' z y v A B) (hD : D' ⊆ D) :
    OrbitData D' κ κ' z y v A B where
  skewA t ht := h.skewA t (hD ht)
  skewB t ht := h.skewB t (hD ht)
  derivZ t ht := h.derivZ t (hD ht)
  derivY t ht := h.derivY t (hD ht)
  unitZ t ht := h.unitZ t (hD ht)
  unitY t ht := h.unitY t (hD ht)
  unitV t ht := h.unitV t (hD ht)

/-- The product rule isolates the correction difference. For skew \(B\), the vector
in the right-hand inner product is \(2B^*z=-2Bz\). -/
theorem OrbitData.hasDerivAt_inner (h : OrbitData D κ κ' z y v A B)
    {t : ℝ} (ht : t ∈ D) :
    HasDerivAt (fun s => ⟪z s, y s⟫)
      (((κ' - κ) / 2) * ⟪(-2 : ℝ) • B t (z t), y t⟫) t := by
  have hA : ⟪z t, A t (y t)⟫ = -⟪A t (z t), y t⟫ := by
    linarith only [h.skewA t ht (z t) (y t)]
  have hB : ⟪z t, B t (y t)⟫ = -⟪B t (z t), y t⟫ := by
    linarith only [h.skewB t ht (z t) (y t)]
  have heq :
      ⟪z t, A t (y t) + κ' • B t (y t)⟫
          + ⟪A t (z t) + κ • B t (z t), y t⟫ =
        ((κ' - κ) / 2) * ⟪(-2 : ℝ) • B t (z t), y t⟫ := by
    simp only [inner_add_right, inner_add_left, real_inner_smul_right,
      real_inner_smul_left, hA, hB]
    ring
  simpa only [heq] using (h.derivZ t ht).inner ℝ (h.derivY t ht)

/-- Unit vectors within distance \(\beta\) have real inner product at least
\(1-\beta^2/2\). Comparing \(w\) with \(v\) loses at most \(\eta\). -/
theorem inner_lower_of_tracking {w v y : E} {η β : ℝ}
    (hv : ‖v‖ = 1) (hy : ‖y‖ = 1)
    (hw : ‖w - v‖ ≤ η) (hvy : ‖v - y‖ ≤ β) :
    1 - η - β ^ 2 / 2 ≤ ⟪w, y⟫ := by
  have hsquare : ‖v - y‖ ^ 2 ≤ β ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hvy 2
  have hdist := norm_sub_sq_real v y
  rw [hv, hy] at hdist
  have herror := abs_real_inner_le_norm (w - v) y
  rw [hy, mul_one, inner_sub_left] at herror
  have hlower := (abs_le.mp (herror.trans hw)).1
  linarith only [hsquare, hdist, hlower]

private theorem grows_on_Icc {T C : ℝ} {f f' : ℝ → ℝ}
    (hT : 0 ≤ T) (hf : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t)
    (hlower : ∀ t ∈ Icc 0 T, C ≤ f' t) :
    C * T ≤ f T - f 0 := by
  have hcont : ContinuousOn f (Icc 0 T) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc 0 T)) :=
    fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hderiv : ∀ t ∈ interior (Icc 0 T), C ≤ deriv f t := by
    intro t ht
    rw [(hf t (interior_subset ht)).deriv]
    exact hlower t (interior_subset ht)
  have hg := (convex_Icc (0 : ℝ) T).mul_sub_le_image_sub_of_le_deriv
    hcont hdiff hderiv 0 ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩ hT
  simpa only [sub_zero] using hg

/-- Finite-time form. Uniform tracking on \([0,T]\) constrains the product of
the observation time and the modulus of the difference of the two corrections. -/
theorem parameter_gap_mul_time_le {T η β : ℝ} (hT : 0 ≤ T)
    (h : OrbitData (Icc 0 T) κ κ' z y v A B)
    (hw : ∀ t ∈ Icc 0 T, ‖(-2 : ℝ) • B t (z t) - v t‖ ≤ η)
    (htrack : ∀ t ∈ Icc 0 T, ‖v t - y t‖ ≤ β) :
    |κ' - κ| * (1 - η - β ^ 2 / 2) * T ≤ 4 := by
  by_cases hsame : κ = κ'
  · norm_num [hsame]
  let d : ℝ := (κ' - κ) / 2
  have hdiff : κ' - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hsame)
  have hd : d ≠ 0 := div_ne_zero hdiff (by norm_num)
  have hdpos : 0 < |d| := abs_pos.mpr hd
  let f : ℝ → ℝ := fun t => ⟪z t, y t⟫ / d
  let f' : ℝ → ℝ := fun t => ⟪(-2 : ℝ) • B t (z t), y t⟫
  have hf : ∀ t ∈ Icc 0 T, HasDerivAt f (f' t) t := by
    intro t ht
    have hquot := (h.hasDerivAt_inner ht).div_const d
    have hcancel : (d * f' t) / d = f' t := by
      rw [mul_comm d, mul_div_cancel_right₀ _ hd]
    change HasDerivAt f ((d * f' t) / d) t at hquot
    simpa only [hcancel] using hquot
  have hlower : ∀ t ∈ Icc 0 T, 1 - η - β ^ 2 / 2 ≤ f' t := by
    intro t ht
    exact inner_lower_of_tracking (h.unitV t ht) (h.unitY t ht) (hw t ht) (htrack t ht)
  have hbounded (t : ℝ) (ht : t ∈ Icc 0 T) : |f t| ≤ 1 / |d| := by
    change |⟪z t, y t⟫ / d| ≤ 1 / |d|
    rw [abs_div]
    apply (div_le_div_iff_of_pos_right hdpos).2
    simpa only [h.unitZ t ht, h.unitY t ht, one_mul] using
      abs_real_inner_le_norm (z t) (y t)
  have hgrow : (1 - η - β ^ 2 / 2) * T ≤ 2 / |d| := by
    calc
      (1 - η - β ^ 2 / 2) * T ≤ f T - f 0 := grows_on_Icc hT hf hlower
      _ ≤ 1 / |d| - -(1 / |d|) :=
        sub_le_sub (abs_le.mp (hbounded T ⟨hT, le_rfl⟩)).2
          (abs_le.mp (hbounded 0 ⟨le_rfl, hT⟩)).1
      _ = 2 / |d| := by simp only [div_eq_mul_inv]; ring
  have hmul := (le_div_iff₀ hdpos).mp hgrow
  have habsd : |d| = |κ' - κ| / 2 := by
    dsimp [d]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [habsd] at hmul
  nlinarith only [hmul]

/-- Half-line rigidity, obtained by choosing a finite observation time at which
the scalar growth estimate contradicts its uniform upper bound. -/
theorem equal_parameters_of_tracking {η β : ℝ}
    (h : OrbitData (Ici 0) κ κ' z y v A B)
    (hw : ∀ t ∈ Ici 0, ‖(-2 : ℝ) • B t (z t) - v t‖ ≤ η)
    (htrack : ∀ t ∈ Ici 0, ‖v t - y t‖ ≤ β)
    (hmargin : 0 < 1 - η - β ^ 2 / 2) :
    κ = κ' := by
  by_contra hsame
  let c : ℝ := |κ' - κ| * (1 - η - β ^ 2 / 2)
  have hc : 0 < c := mul_pos (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hsame))) hmargin
  let T : ℝ := 5 / c
  have hT : 0 ≤ T := le_of_lt (div_pos (by norm_num) hc)
  have hincl : Icc 0 T ⊆ Ici 0 := fun _ ht => ht.1
  have hbound := parameter_gap_mul_time_le hT (h.mono hincl)
    (fun t ht => hw t (hincl ht)) (fun t ht => htrack t (hincl ht))
  change c * T ≤ 4 at hbound
  have hcalc : c * T = 5 := by
    change c * (5 / c) = 5
    rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hc)]
  linarith only [hbound, hcalc]

/-- The fixed-target rigidity threshold used in the double-frequency example. -/
theorem equal_parameters_of_tracking_four_fifths
    (h : OrbitData (Ici 0) κ κ' z y v A B)
    (hw : ∀ t ∈ Ici 0, ‖(-2 : ℝ) • B t (z t) - v t‖ ≤ (67 : ℝ) / 100)
    (htrack : ∀ t ∈ Ici 0, ‖v t - y t‖ ≤ (4 : ℝ) / 5) :
    κ = κ' :=
  equal_parameters_of_tracking h hw htrack (by norm_num)

/-- A finite observation interval with these two error bounds has
\(|\kappa'-\kappa|T\le400\). -/
theorem parameter_gap_mul_time_le_four_hundred {T : ℝ} (hT : 0 ≤ T)
    (h : OrbitData (Icc 0 T) κ κ' z y v A B)
    (hw : ∀ t ∈ Icc 0 T, ‖(-2 : ℝ) • B t (z t) - v t‖ ≤ (67 : ℝ) / 100)
    (htrack : ∀ t ∈ Icc 0 T, ‖v t - y t‖ ≤ (4 : ℝ) / 5) :
    |κ' - κ| * T ≤ 400 := by
  have hbound := parameter_gap_mul_time_le hT h hw htrack
  have hmargin : (1 : ℝ) - 67 / 100 - (4 / 5) ^ 2 / 2 = 1 / 100 := by norm_num
  rw [hmargin] at hbound
  nlinarith only [hbound]

/-- Rational consequences of the posterior ratio error \(0.0072=9/1250\). -/
theorem correction_bounds {ε κ : ℝ} (hε : ε ≠ 0)
    (hκ : |κ / ε ^ 2 - 11 / 14| < 9 / 1250) :
    (389 : ℝ) / 500 * ε ^ 2 < κ ∧ κ < (793 : ℝ) / 1000 * ε ^ 2 := by
  have hs : 0 < ε ^ 2 := by
    simpa only [sq_abs] using (pow_pos (abs_pos.mpr hε) 2)
  obtain ⟨hl, hu⟩ := abs_lt.mp hκ
  refine ⟨(lt_div_iff₀ hs).mp ?_, (div_lt_iff₀ hs).mp ?_⟩
  · linarith only [hl]
  · linarith only [hu]

theorem correction_pos {ε κ : ℝ} (hε : ε ≠ 0)
    (hκ : |κ / ε ^ 2 - 11 / 14| < 9 / 1250) : 0 < κ :=
  (mul_nonneg (by norm_num) (sq_nonneg ε)).trans_lt (correction_bounds hε hκ).1

/-- Recovered mass at reference gap \(1/2\). -/
noncomputable def physicalMass (κ : ℝ) : ℝ :=
  (1 / 2 - κ) / Real.sqrt 2

theorem physicalMass_injective : Function.Injective physicalMass := by
  intro a b h
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hm := congrArg (fun x : ℝ => x * Real.sqrt 2) h
  change (1 / 2 - a) / Real.sqrt 2 * Real.sqrt 2 =
    (1 / 2 - b) / Real.sqrt 2 * Real.sqrt 2 at hm
  simp only [div_mul_cancel₀ _ hn] at hm
  linarith only [hm]

theorem selected_mass_pos_and_below_reference {ε κ : ℝ}
    (hε : ε ≠ 0) (hsmall : |ε| ≤ 1 / 10)
    (hκ : |κ / ε ^ 2 - 11 / 14| < 9 / 1250) :
    0 < physicalMass κ ∧ physicalMass κ < physicalMass 0 := by
  have ht := pow_le_pow_left₀ (abs_nonneg ε) hsmall 2
  rw [sq_abs] at ht
  have hhalf : κ < 1 / 2 := by linarith only [(correction_bounds hε hκ).2, ht]
  have hpos := correction_pos hε hκ
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨div_pos (sub_pos.mpr hhalf) hs, ?_⟩
  unfold physicalMass
  exact (div_lt_div_iff_of_pos_right hs).2 (by linarith only [hpos])

/-- At the reference mass, the observation time that can satisfy the two error
bounds is at most a fixed constant times \(\varepsilon^{-2}\). -/
theorem reference_mass_observation_bound {ε κ T : ℝ}
    (hε : ε ≠ 0) (hκ : |κ / ε ^ 2 - 11 / 14| < 9 / 1250) (hT : 0 ≤ T)
    (h : OrbitData (Icc 0 T) κ 0 z y v A B)
    (hw : ∀ t ∈ Icc 0 T, ‖(-2 : ℝ) • B t (z t) - v t‖ ≤ (67 : ℝ) / 100)
    (htrack : ∀ t ∈ Icc 0 T, ‖v t - y t‖ ≤ (4 : ℝ) / 5) :
    ε ^ 2 * T ≤ (200000 : ℝ) / 389 := by
  have hpos := correction_pos hε hκ
  have hbound := parameter_gap_mul_time_le_four_hundred hT h hw htrack
  rw [zero_sub, abs_neg, abs_of_pos hpos] at hbound
  have hmul := mul_le_mul_of_nonneg_right (le_of_lt (correction_bounds hε hκ).1) hT
  nlinarith only [hbound, hmul]

/-- The reference mass, represented by zero correction, cannot track one such
free orbit for the entire positive half-line with error at most \(4/5\). -/
theorem reference_mass_cannot_track {ε κ : ℝ}
    (hε : ε ≠ 0) (hκ : |κ / ε ^ 2 - 11 / 14| < 9 / 1250)
    (h : OrbitData (Ici 0) κ 0 z y v A B)
    (hw : ∀ t ∈ Ici 0, ‖(-2 : ℝ) • B t (z t) - v t‖ ≤ (67 : ℝ) / 100) :
    ¬ (∀ t ∈ Ici 0, ‖v t - y t‖ ≤ (4 : ℝ) / 5) := by
  intro htrack
  exact (ne_of_gt (correction_pos hε hκ)) (equal_parameters_of_tracking_four_fifths h hw htrack)

end KAMRigidity

