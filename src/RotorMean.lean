import RotorCore

/-! Zero Fourier modes and differentiation of a periodic average. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor UnitAddTorus MeasureTheory Filter
open scoped Topology

namespace KAMRotor

variable {d : ℕ}

private theorem trace_zero_mem {r : ℝ} (hr : 0 < r) (x : Tor d) :
    lift (Function.surjInv (wrap_surjective d) x) + (0 : Point d) ∈ strip d r :=
  lift_add_mem (zero_mem d hr) (Function.surjInv (wrap_surjective d) x)

theorem mode_zero_congr {r : ℝ} {f g : Fn d} (hr : 0 < r)
    (h : Set.EqOn f g (strip d r)) : modes f 0 = modes g 0 := by
  have htrace : sectionAt f 0 = sectionAt g 0 :=
    funext fun x => h (trace_zero_mem hr x)
  unfold modes
  rw [htrace]

theorem mode_zero_bound {r M : ℝ} {f : Fn d} (hr : 0 < r)
    (h : Bnd r f M) : ‖modes f 0‖ ≤ M :=
  coeff_le (f := sectionAt f 0) (fun x => h _ (trace_zero_mem hr x)) 0

theorem mode_zero_one : modes (1 : Fn d) 0 = 1 := by
  rw [zero_mode_eq_average]
  change (∫ _x : Tor d, (1 : ℂ) ∂torusMeasure d) = 1
  rw [integral_const, probReal_univ, one_smul]

private theorem trace_integrable {r : ℝ} {f : Fn d} (hr : 0 < r) (hf : Regular r f) :
    Integrable (sectionAt f 0) (torusMeasure d) :=
  integrableOn_univ.mp
    ((hf.continuous_trace (zero_mem d hr)).continuousOn.integrableOn_compact'
      isCompact_univ MeasurableSet.univ)

theorem mode_zero_add {r : ℝ} {f g : Fn d} (hr : 0 < r)
    (hf : Regular r f) (hg : Regular r g) :
    modes (f + g) 0 = modes f 0 + modes g 0 := by
  have htrace : sectionAt (f + g) 0 = fun x => sectionAt f 0 x + sectionAt g 0 x := rfl
  simp only [zero_mode_eq_average, htrace, integral_add (trace_integrable hr hf)
    (trace_integrable hr hg)]

theorem mode_zero_const_mul (c : ℂ) (f : Fn d) :
    modes (fun z => c * f z) 0 = c * modes f 0 := by
  have htrace : sectionAt (fun z => c * f z) 0 = fun x => c * sectionAt f 0 x := rfl
  simp only [zero_mode_eq_average, htrace, integral_const_mul]

set_option maxHeartbeats 1200000 in
/-- Translating a periodic analytic function leaves its average constant.
Differentiating the average gives zero for the directional zero mode. -/
theorem dir_mean_zero {r M : ℝ} {f : Fn d} (hf : Regular r f) (hb : Bnd r f M)
    (hr : 0 < r) (ν : Frequency d) : modes (dir (lift ν) f) 0 = 0 := by
  let L : ℂ → Point d := fun t => t • lift ν
  let s : Set ℂ := L ⁻¹' strip d r
  let F : ℂ → Tor d → ℂ := fun t => sectionAt f (L t)
  let avg : ℂ → ℂ := fun t => ∫ x, F t x ∂torusMeasure d
  have hL : Differentiable ℂ L := by
    unfold L
    fun_prop
  have hs : IsOpen s := (strip_open d r).preimage hL.continuous
  have h0 : (0 : ℂ) ∈ s := by
    change (0 : ℂ) • lift ν ∈ strip d r
    rw [zero_smul]
    exact zero_mem d hr
  have hm (t : ℂ) (ht : t ∈ s) : Measurable (F t) :=
    (hf.continuous_trace (z := L t) ht).measurable
  have hd (x : Tor d) : DifferentiableOn ℂ (fun t => F t x) s := by
    let a := lift (Function.surjInv (wrap_surjective d) x)
    have ha : Differentiable ℂ (fun t => a + L t) := (differentiable_const a).add hL
    exact hf.hol.comp ha.differentiableOn
      (fun t ht => lift_add_mem (z := L t) ht (Function.surjInv (wrap_surjective d) x))
  have hB (t : ℂ) (ht : t ∈ s) (x : Tor d) : ‖F t x‖ ≤ M :=
    hb _ (lift_add_mem (z := L t) ht (Function.surjInv (wrap_surjective d) x))
  have havg : HasDerivAt avg (∫ x, deriv (fun t => F t x) 0 ∂torusMeasure d) 0 :=
    KAMGeneral.MeanAnalytic.average_hasDerivAt (torusMeasure d) hs F hm hd hB h0
  have he : avg =ᶠ[𝓝 (0 : ℂ)] fun _ => modes f 0 := by
    filter_upwards [hs.mem_nhds h0] with t ht
    have hplane : plane (0 : Mode d) (L t) = 1 := by simp [plane, phase_apply]
    have hshift := hf.shift hr hb ν (0 : Mode d) (t := t) ht
    rw [hplane, one_mul, as_integral] at hshift
    simpa only [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_mul, avg, F] using hshift
  have hc : HasDerivAt avg 0 0 :=
    (hasDerivAt_const (x := (0 : ℂ)) (c := modes f 0)).congr_of_eventuallyEq he
  have htrace :
      (fun x => deriv (fun t => F t x) 0) = sectionAt (dir (lift ν) f) 0 := by
    funext x
    let a := lift (Function.surjInv (wrap_surjective d) x)
    have ha : a ∈ strip d r := by
      simpa only [add_zero, a] using trace_zero_mem hr x
    have hf' := (hf.hol.differentiableAt ((strip_open d r).mem_nhds ha)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℂ => a + t • lift ν) (lift ν) 0 := by
      simpa only [id_eq, one_smul] using!
        (((hasDerivAt_id (0 : ℂ)).smul_const (lift ν)).const_add a)
    have hcomp := hf'.comp_hasDerivAt_of_eq 0 hline (by simp)
    change deriv (fun t => F t x) 0 = fderiv ℂ f (a + 0) (lift ν)
    rw [add_zero]
    exact hcomp.deriv
  rw [zero_mode_eq_average, ← htrace]
  exact havg.unique hc

end KAMRotor
