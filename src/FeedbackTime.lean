import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Continuous-time first attainment and the quadratic feedback bound. -/

open MeasureTheory Set

namespace KAMFeedback

private theorem exists_first_hit {M : ℝ → ℝ} {t b : ℝ}
    (hM : ContinuousOn M (Icc 0 t)) (ht : 0 ≤ t) (h0 : M 0 < b)
    (hbt : b ≤ M t) :
    ∃ s ∈ Icc 0 t, M s = b ∧ ∀ r ∈ Ico 0 s, M r < b := by
  let S := Icc (0 : ℝ) t ∩ M ⁻¹' {b}
  have hclosed : IsClosed S :=
    hM.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact S :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) t)).of_isClosed_subset hclosed (fun _ hx => hx.1)
  obtain ⟨p, hp, hpb⟩ := intermediate_value_Icc ht hM
    (show b ∈ Icc (M 0) (M t) from ⟨h0.le, hbt⟩)
  have hnonempty : S.Nonempty := ⟨p, hp, mem_singleton_iff.mpr hpb⟩
  obtain ⟨s, hs⟩ := hcompact.exists_isLeast hnonempty
  have hst : s ∈ Icc 0 t := hs.1.1
  refine ⟨s, hst, mem_singleton_iff.mp hs.1.2, ?_⟩
  intro r hr
  apply lt_of_not_ge
  intro hbr
  have hrt : r ≤ t := hr.2.le.trans hst.2
  obtain ⟨q, hq, hqb⟩ := intermediate_value_Icc hr.1
    (hM.mono (Icc_subset_Icc_right hrt))
    (show b ∈ Icc (M 0) (M r) from ⟨h0.le, hbr⟩)
  have hqS : q ∈ S := ⟨⟨hq.1, hq.2.trans hrt⟩, mem_singleton_iff.mpr hqb⟩
  exact (not_lt_of_ge (hs.2 hqS)) (hq.2.trans_lt hr.2)

/-- A strict bound below the barrier on each bounded prefix holds on the whole interval. -/
theorem le_of_prefix_lt {M bound : ℝ → ℝ} {T b : ℝ}
    (hM : ContinuousOn M (Icc 0 T)) (h0 : M 0 < b)
    (hbound : ∀ t ∈ Icc 0 T, bound t < b)
    (hstep : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, M s ≤ b) → M t ≤ bound t) :
    ∀ t ∈ Icc 0 T, M t ≤ bound t := by
  have hlt : ∀ t ∈ Icc 0 T, M t < b := by
    intro t ht
    apply lt_of_not_ge
    intro hbt
    obtain ⟨s, hs, hsb, hbefore⟩ :=
      exists_first_hit (hM.mono (Icc_subset_Icc_right ht.2)) ht.1 h0 hbt
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hprefix : ∀ r ∈ Icc 0 s, M r ≤ b := by
      intro r hr
      rcases lt_or_eq_of_le hr.2 with hr_lt | hr_eq
      · exact (hbefore r ⟨hr.1, hr_lt⟩).le
      · exact (show M r = b by rw [hr_eq, hsb]).le
    have hb := hstep s hsT hprefix
    rw [hsb] at hb
    exact (not_lt_of_ge hb) (hbound s hsT)
  intro t ht
  exact hstep t ht fun s hs => (hlt s ⟨hs.1, hs.2.trans ht.2⟩).le

/-- At the endpoint of the feedback window the envelope is at most `3 a η / 2`. -/
theorem feedback_time_of_prefix {M : ℝ → ℝ} {T a d η : ℝ}
    (hM : ContinuousOn M (Icc 0 T)) (h0 : M 0 ≤ η)
    (ha : 1 ≤ a) (hd : 1 ≤ d) (hη : 0 < η) (hT : 8 * a * d * η * T ≤ 1)
    (hstep : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, M s ≤ 2 * a * η) →
      M t ≤ a * η + d * t * (2 * a * η)^2) :
    ∀ t ∈ Icc 0 T, M t ≤ a * η + d * t * (2 * a * η)^2 ∧ M t ≤ (3/2) * a * η := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hA : 0 < a * η := mul_pos ha0 hη
  have hηA : η ≤ a * η := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hη.le
  have h0b : M 0 < 2 * a * η := (h0.trans hηA).trans_lt (by nlinarith only [hA])
  have henvelope (t : ℝ) (ht : t ∈ Icc 0 T) :
      a * η + d * t * (2 * a * η)^2 ≤ (3/2) * a * η := by
    have hcoef : 0 ≤ 8 * a * d * η := by positivity
    have htbudget : 8 * a * d * η * t ≤ 1 :=
      (mul_le_mul_of_nonneg_left ht.2 hcoef).trans hT
    calc
      a * η + d * t * (2 * a * η)^2 = a * η + (a * η / 2) * (8 * a * d * η * t) := by ring
      _ ≤ a * η + (a * η / 2) * 1 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left htbudget (show 0 ≤ a * η / 2 by positivity))
      _ = (3/2) * a * η := by ring
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) :
      a * η + d * t * (2 * a * η)^2 < 2 * a * η :=
    (henvelope t ht).trans_lt (by nlinarith only [hA])
  intro t ht
  have h := le_of_prefix_lt (bound := fun s => a * η + d * s * (2 * a * η)^2)
    hM h0b hbound hstep t ht
  exact ⟨h, h.trans (henvelope t ht)⟩

/-- The integral feedback inequality supplies the prefix estimate on the same window. -/
theorem feedback_time_of_integral {M : ℝ → ℝ} {T a d η : ℝ}
    (hM : ContinuousOn M (Icc 0 T)) (hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ M t)
    (h0 : M 0 ≤ η) (ha : 1 ≤ a) (hd : 1 ≤ d) (hη : 0 < η)
    (hT : 8 * a * d * η * T ≤ 1)
    (henergy : ∀ t ∈ Icc 0 T, M t ≤ a * η + d * (∫ s in (0 : ℝ)..t, (M s)^2)) :
    ∀ t ∈ Icc 0 T, M t ≤ a * η + d * t * (2 * a * η)^2 ∧ M t ≤ (3/2) * a * η := by
  refine feedback_time_of_prefix hM h0 ha hd hη hT ?_
  intro t ht hprefix
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hcap : 0 ≤ 2 * a * η := by positivity
  have hcont : ContinuousOn M (Icc 0 t) := hM.mono (Icc_subset_Icc_right ht.2)
  have hint : IntervalIntegrable (fun s => (M s)^2) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht.1 (hcont.pow 2)
  have hconst : IntervalIntegrable (fun _ => (2 * a * η)^2) volume 0 t :=
    intervalIntegrable_const
  have hint_le : (∫ s in (0 : ℝ)..t, (M s)^2) ≤ t * (2 * a * η)^2 := by
    have h := intervalIntegral.integral_mono_on ht.1 hint hconst fun s hs =>
      (sq_le_sq₀ (hnonneg s ⟨hs.1, hs.2.trans ht.2⟩) hcap).2 (hprefix s hs)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h
  calc
    M t ≤ a * η + d * (∫ s in (0 : ℝ)..t, (M s)^2) := henergy t ht
    _ ≤ a * η + d * (t * (2 * a * η)^2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_le (zero_le_one.trans hd))
    _ = a * η + d * t * (2 * a * η)^2 := by rw [mul_assoc d t]

/-- The explicit feedback window can be intersected with any given interval of continuity. -/
theorem feedback_time_window {M : ℝ → ℝ} {T a d η : ℝ}
    (hM : ContinuousOn M (Icc 0 T)) (hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ M t)
    (h0 : M 0 ≤ η) (ha : 1 ≤ a) (hd : 1 ≤ d) (hη : 0 < η)
    (henergy : ∀ t ∈ Icc 0 T, M t ≤ a * η + d * (∫ s in (0 : ℝ)..t, (M s)^2)) :
    ∀ t ∈ Icc 0 T, t ≤ (8 * a * d * η)⁻¹ →
      M t ≤ a * η + d * t * (2 * a * η)^2 ∧ M t ≤ (3/2) * a * η := by
  intro t ht hwindow
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hd0 : 0 < d := zero_lt_one.trans_le hd
  have hcoef : 0 < 8 * a * d * η := by positivity
  have hbudget : 8 * a * d * η * t ≤ 1 := by
    calc
      8 * a * d * η * t ≤ (8 * a * d * η) * (8 * a * d * η)⁻¹ :=
        mul_le_mul_of_nonneg_left hwindow hcoef.le
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hcoef)
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  exact feedback_time_of_integral (hM.mono hsub) (fun s hs => hnonneg s (hsub hs))
    h0 ha hd hη hbudget (fun s hs => henergy s (hsub hs)) t ⟨ht.1, le_rfl⟩

end KAMFeedback
