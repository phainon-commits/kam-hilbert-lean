import Rigidity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel

/-! Quantitative recovery of the perturbation from a drift close to a linear map. -/
noncomputable section
open scoped NNReal
open Set

namespace KAMScalarCertificate

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def driftRemainder (f : E → E) (a : ℝ) (x : E) : E := f x - a • x

theorem drift_distance_bounds {f : E → E} {s : Set E} {a q : ℝ}
    (ha : 0 ≤ a)
    (hR : ∀ x ∈ s, ∀ y ∈ s, ‖driftRemainder f a x-driftRemainder f a y‖ ≤ q*‖x-y‖)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    (a-q)*‖x-y‖ ≤ ‖f x-f y‖ ∧ ‖f x-f y‖ ≤ (a+q)*‖x-y‖ := by
  have h := hR x hx y hy
  have hlin : a • (x-y) = (f x-f y)-(driftRemainder f a x-driftRemainder f a y) := by
    unfold driftRemainder
    rw [smul_sub]
    abel
  have hsplit : f x-f y = a • (x-y)+(driftRemainder f a x-driftRemainder f a y) := by
    rw [hlin]
    abel
  have hlo : a*‖x-y‖ ≤ ‖f x-f y‖+q*‖x-y‖ := by
    calc
      _ = ‖a • (x-y)‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
      _ ≤ _ := by
        rw [hlin]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl h)
  have hhi : ‖f x-f y‖ ≤ a*‖x-y‖+q*‖x-y‖ := by
    calc
      _ = ‖a • (x-y)+(driftRemainder f a x-driftRemainder f a y)‖ := congrArg norm hsplit
      _ ≤ ‖a • (x-y)‖+‖driftRemainder f a x-driftRemainder f a y‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]; exact add_le_add le_rfl h
  constructor
  · linarith only [hlo]
  · linarith only [hhi]

theorem drift_injOn {f : E → E} {s : Set E} {a q : ℝ} (ha : 0 ≤ a) (hq : q < a)
    (hR : ∀ x ∈ s, ∀ y ∈ s, ‖driftRemainder f a x-driftRemainder f a y‖ ≤ q*‖x-y‖) :
    InjOn f s := by
  intro x hx y hy he
  have hlo := (drift_distance_bounds ha hR hx hy).1
  rw [he,sub_self,norm_zero] at hlo
  have hz : ‖x-y‖ ≤ 0 := by
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr hq)).mp
    simpa only [mul_zero] using hlo
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

/-- An explicit target ball lies in the image of the closed input ball. It has a unique inverse. -/
theorem drift_existsUnique_in_closedBall [CompleteSpace E] {f : E → E} {a q S M : ℝ}
    (ha : 0 < a) (hq : 0 ≤ q) (hqa : q < a) (hS : 0 ≤ S)
    (hR : ∀ x ∈ Metric.closedBall (0:E) S, ∀ y ∈ Metric.closedBall (0:E) S,
      ‖driftRemainder f a x-driftRemainder f a y‖ ≤ q*‖x-y‖)
    (hM : ∀ x ∈ Metric.closedBall (0:E) S, ‖driftRemainder f a x‖ ≤ M)
    {z : E} (hz : ‖z‖+M ≤ a*S) :
    ∃! x, x ∈ Metric.closedBall (0:E) S ∧ f x = z := by
  let D := Metric.closedBall (0:E) S
  let F (x : E) := a⁻¹ • (z-driftRemainder f a x)
  have hc : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hmap : MapsTo F D D := by
    intro x hx
    change dist (a⁻¹ • (z-driftRemainder f a x)) 0 ≤ S
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
    calc
      _ ≤ a⁻¹ * (‖z‖+M) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl (hM x hx))) hc
      _ ≤ a⁻¹ * (a*S) := mul_le_mul_of_nonneg_left hz hc
      _ = S := by rw [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
  let K : ℝ≥0 := ⟨q/a,div_nonneg hq ha.le⟩
  have hC : ContractingWith K (hmap.restrict F D D) := by
    refine ⟨?_,LipschitzWith.of_dist_le_mul ?_⟩
    · change q/a < 1
      exact (div_lt_one ha).mpr hqa
    · intro x y
      change dist (F x) (F y) ≤ (q/a)*dist (x:E) (y:E)
      simp only [dist_eq_norm]
      have he : F x-F y = -(a⁻¹ • (driftRemainder f a x-driftRemainder f a y)) := by
        dsimp only [F]
        rw [← smul_sub,← smul_neg]
        congr 1
        abel
      rw [he,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
      calc
        _ ≤ a⁻¹*(q*‖(x:E)-(y:E)‖) :=
          mul_le_mul_of_nonneg_left (hR x x.property y y.property) hc
        _ = _ := by ring
  have hzero : (0:E) ∈ D := by change dist (0:E) 0 ≤ S; rwa [dist_self]
  have hcomp : IsComplete D := Metric.isClosed_closedBall.isComplete
  obtain ⟨x,hx,hfix,_,_⟩ :=
    ContractingWith.exists_fixedPoint' hcomp hmap hC hzero (edist_ne_top (0:E) (F 0))
  have hxz : f x = z := by
    have hv : z-driftRemainder f a x = a • F x := by
      dsimp only [F]
      rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    calc
      f x = driftRemainder f a x+a • x := by unfold driftRemainder; abel
      _ = driftRemainder f a x+(z-driftRemainder f a x) := by rw [hv,hfix.eq]
      _ = z := by abel
  refine ⟨x,⟨hx,hxz⟩,?_⟩
  intro y hy
  exact drift_injOn ha.le hqa hR hy.1 hx (hy.2.trans hxz.symm)

end Normed

theorem complex_drift_remainder_lipschitz {f f' : ℂ → ℂ} {s : Set ℂ} {a q : ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hder : ∀ x ∈ s, ‖f' x-(a:ℂ)‖ ≤ q) :
    ∀ x ∈ s, ∀ y ∈ s, ‖driftRemainder f a x-driftRemainder f a y‖ ≤ q*‖x-y‖ := by
  have hd (x : ℂ) (hx : x ∈ s) :
      HasDerivAt (driftRemainder f a) (f' x-(a:ℂ)) x := by
    have he : driftRemainder f a = f - (fun y : ℂ => (a:ℂ)*y) := by
      funext y
      exact congrArg (fun z : ℂ => f y-z) (@Complex.real_smul a y)
    rw [he]
    simpa only [id_eq,mul_one] using!
      (hf x hx).sub ((hasDerivAt_id x).const_mul (a:ℂ))
  intro x hx y hy
  exact hs.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz => (hd z hz).hasDerivWithinAt)
    hder hy hx

theorem high_order_drift_inverse {f f' : ℂ → ℂ} {M : ℝ}
    (hf : ∀ x ∈ Metric.closedBall (0:ℂ) (1/25), HasDerivAt f (f' x) x)
    (hder : ∀ x ∈ Metric.closedBall (0:ℂ) (1/25), ‖f' x-((11/14:ℝ):ℂ)‖ ≤ 1/5)
    (hM : ∀ x ∈ Metric.closedBall (0:ℂ) (1/25), ‖driftRemainder f (11/14) x‖ ≤ M)
    (hbudget : (298:ℝ)/10000+M ≤ (11/14)*(1/25))
    {z : ℂ} (hz : ‖z‖ ≤ 298/10000) :
    ∃! x, x ∈ Metric.closedBall (0:ℂ) (1/25) ∧ f x = z := by
  exact drift_existsUnique_in_closedBall (a := 11/14) (q := 1/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (complex_drift_remainder_lipschitz (convex_closedBall _ _) hf hder)
    hM ((add_le_add hz le_rfl).trans hbudget)

theorem drift_strictMonoOn {f : ℝ → ℝ} {s : Set ℝ} {a q : ℝ} (hqa : q < a)
    (hR : ∀ x ∈ s, ∀ y ∈ s, ‖driftRemainder f a x-driftRemainder f a y‖ ≤ q*‖x-y‖) :
    StrictMonoOn f s := by
  intro x hx y hy hxy
  have hp := sub_pos.mpr hxy
  have hh := hR y hy x hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp] at hh
  have hlo := (abs_le.mp hh).1
  simp only [driftRemainder,smul_eq_mul] at hlo
  nlinarith only [hlo,mul_pos (sub_pos.mpr hqa) hp]

theorem mass_strictAntiOn_squared_perturbation {f : ℝ → ℝ} {a q S : ℝ} (hqa : q < a)
    (hR : ∀ x ∈ Icc 0 S, ∀ y ∈ Icc 0 S,
      ‖driftRemainder f a x-driftRemainder f a y‖ ≤ q*‖x-y‖) :
    StrictAntiOn (fun b => KAMRigidity.physicalMass (f b)) (Icc 0 S) := by
  intro x hx y hy hxy
  have hlt := drift_strictMonoOn hqa hR hx hy hxy
  unfold KAMRigidity.physicalMass
  exact (div_lt_div_iff_of_pos_right (Real.sqrt_pos.2 (by norm_num))).mpr
    (sub_lt_sub_left hlt _)

theorem real_drift_remainder_lipschitz {f f' : ℝ → ℝ} {s : Set ℝ} {a q : ℝ}
    (hs : Convex ℝ s) (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hder : ∀ x ∈ s, |f' x-a| ≤ q) :
    ∀ x ∈ s, ∀ y ∈ s, ‖driftRemainder f a x-driftRemainder f a y‖ ≤ q*‖x-y‖ := by
  have hd (x : ℝ) (hx : x ∈ s) :
      HasDerivAt (driftRemainder f a) (f' x-a) x := by
    have he : driftRemainder f a = f - (fun y : ℝ => a*y) := by
      funext y
      simp only [Pi.sub_apply,driftRemainder,smul_eq_mul]
    rw [he]
    simpa only [id_eq,mul_one] using!
      (hf x hx).sub ((hasDerivAt_id x).const_mul a)
  intro x hx y hy
  exact hs.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz => (hd z hz).hasDerivWithinAt)
    (fun z hz => (Real.norm_eq_abs _).trans_le (hder z hz)) hy hx

theorem mass_determines_absolute_perturbation {f f' : ℝ → ℝ} {a q X u v : ℝ}
    (hqa : q < a)
    (hf : ∀ x ∈ Icc (0:ℝ) (X^2), HasDerivAt f (f' x) x)
    (hder : ∀ x ∈ Icc (0:ℝ) (X^2), |f' x-a| ≤ q)
    (hu : |u| ≤ X) (hv : |v| ≤ X)
    (he : KAMRigidity.physicalMass (f (u^2)) = KAMRigidity.physicalMass (f (v^2))) :
    |u| = |v| := by
  have hR := real_drift_remainder_lipschitz (convex_Icc (0:ℝ) (X^2)) hf hder
  have hsquare (x : ℝ) (hx : |x| ≤ X) : x^2 ∈ Icc (0:ℝ) (X^2) := by
    refine ⟨sq_nonneg _,?_⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hsq := (mass_strictAntiOn_squared_perturbation hqa hR).injOn (hsquare u hu) (hsquare v hv) he
  have habs : |u|^2 = |v|^2 := by simpa only [sq_abs] using hsq
  exact le_antisymm (le_of_pow_le_pow_left₀ (by decide) (abs_nonneg v) habs.le)
    (le_of_pow_le_pow_left₀ (by decide) (abs_nonneg u) habs.ge)

end KAMScalarCertificate
