import EffectiveDrift
import EffectiveRadius
import FeedbackTime

/-! Transfer a corrected-action estimate to the physical radii on a time interval. -/

open Set
open scoped BigOperators
noncomputable section

namespace KAMEffective

/-- The squared distance to the product of circles with radii r. -/
def radiusSq {ι : Type*} (y r : ι → ℝ) : ℝ :=
  ∑' j, (y j - r j)^2

/-- One endpoint of a controlled interval. The first error is the change in
the weighted correction and the second error is the accumulated drift. -/
def ControlledEndpoint {ι : Type*} (y : ℝ → ι → ℝ) (r : ι → ℝ)
    (t V D : ℝ) : Prop :=
  ∃ v e : ι → ℝ,
    (∀ j, (y t j)^2 - (y 0 j)^2 = 2 * (v j + e j)) ∧
    Summable (fun j => |v j| / r j) ∧
    Summable (fun j => |e j|) ∧
    (∑' j, |v j| / r j) ≤ V ∧
    (∑' j, |e j|) ≤ t * D

/-- The analytic estimates need only hold until the first exit. The conclusion
is for the original amplitudes at every time up to the exponential bound. -/
theorem effective_radius_window {ι : Type*} {y : ℝ → ι → ℝ} {r : ι → ℝ}
    {R : ℕ} {T U C A σ a v K : ℝ}
    (hR : 16 ≤ R) (hU : 1 ≤ U) (hT : T ≤ Real.exp ((R : ℝ) * U / 8))
    (hCA : C * A ≤ U / 32)
    (hσ : 0 ≤ σ) (hσU : σ ≤ Real.exp (-15 * U / 32))
    (hy : ∀ t ∈ Icc 0 T, ∀ j, 0 ≤ y t j) (hr : ∀ j, 0 < r j)
    (hinit : Summable (fun j => (y 0 j - r j)^2))
    (h0 : radiusSq (y 0) r ≤ (a * Real.exp (-U))^2)
    (hcont : ContinuousOn (fun t => radiusSq (y t) r) (Icc 0 T))
    (hcap : 12 * a^2 + 48 * v^2 + 6 < K)
    (hstep : ∀ t ∈ Icc 0 T,
      (∀ s ∈ Icc 0 t, radiusSq (y s) r ≤ K * (Real.exp (-U))^2) →
      ControlledEndpoint y r t (v * Real.exp (-U))
        (2 * Real.exp (C * (R : ℝ) * A) * σ ^ (R + 1))) :
    ∀ t ∈ Icc 0 T,
      radiusSq (y t) r ≤ (12 * a^2 + 48 * v^2 + 6) * (Real.exp (-U))^2 := by
  have he : 0 < (Real.exp (-U))^2 := pow_pos (Real.exp_pos _) 2
  have hbound := mul_lt_mul_of_pos_right hcap he
  have hfirst : radiusSq (y 0) r < K * (Real.exp (-U))^2 := by
    apply lt_of_le_of_lt h0
    rw [mul_pow]
    exact mul_lt_mul_of_pos_right
      (show a^2 < K by nlinarith only [hcap, sq_nonneg a, sq_nonneg v]) he
  refine KAMFeedback.le_of_prefix_lt
    (bound := fun _ => (12 * a^2 + 48 * v^2 + 6) * (Real.exp (-U))^2)
    hcont hfirst (fun _ _ => hbound) ?_
  intro t ht hpre
  obtain ⟨v₁, e₁, hbal, hvs, hes, hv, hd⟩ := hstep t ht hpre
  have herr := hd.trans (drift_budget hR hU (ht.2.trans hT) hCA hσ hσU)
  have hbase : ∀ j, 0 ≤ y 0 j := hy 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have hs := radius_tsum_le (hy t ht) hbase hr hbal hinit hvs hes h0 hv herr
  apply hs.2.trans
  exact le_of_eq (by ring)

end KAMEffective

