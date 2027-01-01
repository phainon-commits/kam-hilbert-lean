import WindingNear
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Countability of frequencies represented by continuous observables along one orbit. -/

noncomputable section

namespace KAMDrift.MatrixNF

/-- Distinct frequencies have opposite point values at some time, so their chosen
continuous observables have disjoint open unit balls in the uniform metric. -/
theorem compact_label_countable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [T2Space X] (z : ℝ → X) :
    Set.Countable {δ : ℝ | ∃ F : C(X, ℂ), ∀ t : ℝ,
      F (z t) = (Circle.exp (-δ / 2 * t) : ℂ)} := by
  classical
  let labels : Set ℝ := {δ : ℝ | ∃ F : C(X, ℂ), ∀ t : ℝ,
    F (z t) = (Circle.exp (-δ / 2 * t) : ℂ)}
  have hExists (δ : labels) : ∃ F : C(X, ℂ), ∀ t : ℝ,
      F (z t) = (Circle.exp (-(δ : ℝ) / 2 * t) : ℂ) := δ.property
  let F (δ : labels) : C(X, ℂ) := Classical.choose (hExists δ)
  have hF (δ : labels) (t : ℝ) : F δ (z t) = (Circle.exp (-(δ : ℝ) / 2 * t) : ℂ) :=
    Classical.choose_spec (hExists δ) t
  let U (δ : labels) : Set C(X, ℂ) := Metric.ball (F δ) 1
  have hDisjoint : Pairwise (fun δ τ : labels => Disjoint (U δ) (U τ)) := by
    intro δ τ h
    have hne : (δ : ℝ) ≠ (τ : ℝ) := fun he => h (Subtype.ext he)
    obtain ⟨t, ht⟩ := opposite_time hne
    have hTwo : dist (F δ (z t)) (F τ (z t)) = 2 := by
      rw [hF δ t, hF τ t, ht, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ,
        norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Circle.norm_coe, mul_one]
    have hDist : 2 ≤ dist (F δ) (F τ) := by
      rw [← hTwo]
      exact ContinuousMap.dist_apply_le_dist (z t)
    change Disjoint (Metric.ball (F δ) 1) (Metric.ball (F τ) 1)
    apply Metric.ball_disjoint_ball
    calc
      (1 : ℝ) + 1 = 2 := by norm_num
      _ ≤ dist (F δ) (F τ) := hDist
  have hCountable : Countable labels :=
    Pairwise.countable_of_isOpen_disjoint (s := U) hDisjoint
      (fun _ => Metric.isOpen_ball) (fun δ => ⟨F δ, Metric.mem_ball_self zero_lt_one⟩)
  exact Set.countable_coe_iff.mp hCountable

end KAMDrift.MatrixNF
