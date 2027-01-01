import FullSecant
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel

/-! Two steps of an action-parameter inverse and their finite mode windows. -/

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace KAMSite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Control the weak norm along a line after an implicit correction and a second map. -/
theorem two_stage_norm_bound
    {x η F : ℝ → E} {G : E → E} {base axis : E} {u v p q r K : ℝ}
    (hxu : x u = base + u • axis + F u) (hxv : x v = base + v • axis + F v)
    (hηu : η u = x u + G (x u)) (hηv : η v = x v + G (x v))
    (hF : ‖F u - F v‖ ≤ p * |u - v| + q * ‖η u - η v‖)
    (hG : ‖G (x u) - G (x v)‖ ≤ r * ‖x u - x v‖)
    (hr : 0 ≤ r) (hsmall : (1 + r) * q < 1)
    (hK : (1 + r) * (‖axis‖ + p) ≤ (1 - (1 + r) * q) * K) :
    ‖η u - η v‖ ≤ K * |u - v| := by
  have hx : x u - x v = (u - v) • axis + (F u - F v) := by
    rw [hxu, hxv, sub_smul]
    abel
  have hxBound : ‖x u - x v‖ ≤ (‖axis‖ + p) * |u - v| + q * ‖η u - η v‖ := by
    rw [hx]
    calc
      _ ≤ ‖(u - v) • axis‖ + ‖F u - F v‖ := norm_add_le _ _
      _ ≤ ‖(u - v) • axis‖ + (p * |u - v| + q * ‖η u - η v‖) :=
        add_le_add le_rfl hF
      _ = _ := by rw [norm_smul, Real.norm_eq_abs]; ring
  have hη : η u - η v = (x u - x v) + (G (x u) - G (x v)) := by
    rw [hηu, hηv]
    abel
  have hηBound : ‖η u - η v‖ ≤ (1 + r) * ‖x u - x v‖ := by
    calc
      _ = ‖(x u - x v) + (G (x u) - G (x v))‖ := congrArg norm hη
      _ ≤ ‖x u - x v‖ + ‖G (x u) - G (x v)‖ := norm_add_le _ _
      _ ≤ ‖x u - x v‖ + r * ‖x u - x v‖ := add_le_add le_rfl hG
      _ = _ := by ring
  have hr₁ : 0 ≤ 1 + r := by linarith only [hr]
  have hcombined := hηBound.trans (mul_le_mul_of_nonneg_left hxBound hr₁)
  have hbudget := mul_le_mul_of_nonneg_right hK (abs_nonneg (u - v))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hsmall)
  calc
    (1 - (1 + r) * q) * ‖η u - η v‖ =
        ‖η u - η v‖ - (1 + r) * (q * ‖η u - η v‖) := by ring
    _ ≤ (1 + r) * (‖axis‖ + p) * |u - v| :=
      (sub_le_iff_le_add).2 (hcombined.trans_eq (by ring))
    _ ≤ ((1 - (1 + r) * q) * K) * |u - v| := hbudget
    _ = _ := by ring

/-- A finite sum of absolute values of linear coordinates. -/
def finiteCoordinateMass {ι : Type*} (s : Finset ι) (coord : E →ₗ[ℝ] (ι → ℝ))
    (z : E) : ℝ :=
  ∑ j ∈ s, |coord z j|

private theorem finiteCoordinateMass_add_le {ι : Type*} (s : Finset ι)
    (coord : E →ₗ[ℝ] (ι → ℝ)) (x y : E) :
    finiteCoordinateMass s coord (x + y) ≤
      finiteCoordinateMass s coord x + finiteCoordinateMass s coord y := by
  unfold finiteCoordinateMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [map_add, Pi.add_apply]
  exact abs_add_le _ _

private theorem finiteCoordinateMass_mono {ι : Type*} {s S : Finset ι}
    (hsub : s ⊆ S) (coord : E →ₗ[ℝ] (ι → ℝ)) (z : E) :
    finiteCoordinateMass s coord z ≤ finiteCoordinateMass S coord z := by
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => abs_nonneg (coord z j))

/-- Transfer a finite coordinate budget through two steps. The larger finite set can
contain the partners of the mode coordinates in a block map. -/
theorem two_stage_reference_error {ι : Type*} [DecidableEq ι]
    {B : Set ℝ} {s S : Finset ι} {i : ι} {coord : E →ₗ[ℝ] (ι → ℝ)}
    {x η F : ℝ → E} {G : E → E} {base axis : E} {K P Q R : ℝ}
    (hi : i ∈ s) (hsub : s ⊆ S)
    (haxis : ∀ j, coord axis j = if j = i then 1 else 0)
    (hx : ∀ t ∈ B, x t = base + t • axis + F t)
    (hη : ∀ t ∈ B, η t = x t + G (x t))
    (hweak : ∀ u ∈ B, ∀ v ∈ B, ‖η u - η v‖ ≤ K * |u - v|)
    (hF : ∀ u ∈ B, ∀ v ∈ B, finiteCoordinateMass S coord (F u - F v) ≤
      P * |u - v| + Q * ‖η u - η v‖)
    (hG : ∀ u ∈ B, ∀ v ∈ B, finiteCoordinateMass s coord (G (x u) - G (x v)) ≤
      R * finiteCoordinateMass S coord (x u - x v))
    (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hfit : (P + Q * K) + R * (1 + (P + Q * K)) ≤ 1 / 2) :
    KAMFull.ReferenceError B s (fun t => coord (η t)) i := by
  intro u v hu hv
  have haxis' (j : ι) : coord ((u - v) • axis) j =
      if j = i then u - v else 0 := by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, haxis j]
    by_cases h : j = i <;> simp [h]
  have haxisMass : finiteCoordinateMass S coord ((u - v) • axis) = |u - v| := by
    unfold finiteCoordinateMass
    simp only [haxis']
    rw [Finset.sum_eq_single_of_mem i (hsub hi) (fun j _ hj => by simp [hj]), if_pos rfl]
  have hFs : finiteCoordinateMass S coord (F u - F v) ≤ (P + Q * K) * |u - v| := by
    calc
      _ ≤ P * |u - v| + Q * ‖η u - η v‖ := hF u hu v hv
      _ ≤ P * |u - v| + Q * (K * |u - v|) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hweak u hu v hv) hQ)
      _ = _ := by ring
  have hsplit : x u - x v = (u - v) • axis + (F u - F v) := by
    rw [hx u hu, hx v hv, sub_smul]
    abel
  have hxs : finiteCoordinateMass S coord (x u - x v) ≤
      (1 + (P + Q * K)) * |u - v| := by
    rw [hsplit]
    calc
      _ ≤ finiteCoordinateMass S coord ((u - v) • axis) +
          finiteCoordinateMass S coord (F u - F v) := finiteCoordinateMass_add_le _ _ _ _
      _ ≤ |u - v| + (P + Q * K) * |u - v| := add_le_add (le_of_eq haxisMass) hFs
      _ = _ := by ring
  have hGs := (hG u hu v hv).trans (mul_le_mul_of_nonneg_left hxs hR)
  have herr : η u - η v - (u - v) • axis = (F u - F v) + (G (x u) - G (x v)) := by
    calc
      _ = (x u - x v) + (G (x u) - G (x v)) - (u - v) • axis := by
        rw [hη u hu, hη v hv]
        abel
      _ = _ := by rw [hsplit]; abel
  calc
    (∑ j ∈ s, |coord (η u) j - coord (η v) j - (if j = i then u - v else 0)|) =
        finiteCoordinateMass s coord ((F u - F v) + (G (x u) - G (x v))) := by
      rw [← herr]
      simp only [finiteCoordinateMass, map_sub, Pi.sub_apply, haxis']
    _ ≤ finiteCoordinateMass s coord (F u - F v) +
        finiteCoordinateMass s coord (G (x u) - G (x v)) := finiteCoordinateMass_add_le _ _ _ _
    _ ≤ (P + Q * K) * |u - v| + R * ((1 + (P + Q * K)) * |u - v|) :=
      add_le_add ((finiteCoordinateMass_mono hsub coord _).trans hFs) hGs
    _ = ((P + Q * K) + R * (1 + (P + Q * K))) * |u - v| := by ring
    _ ≤ (1 / 2 : ℝ) * |u - v| := mul_le_mul_of_nonneg_right hfit (abs_nonneg (u - v))
    _ = |u - v| / 2 := by ring

/-- The resulting outer measure bound on the original sampling line. -/
theorem two_stage_window_volume {ι : Type*} [DecidableEq ι]
    {B : Set ℝ} {s S : Finset ι} {i : ι} {coord : E →ₗ[ℝ] (ι → ℝ)}
    {x η F : ℝ → E} {G : E → E} {base axis : E} {K P Q R : ℝ}
    {d : ι → ℝ} {a h : ℝ}
    (hi : i ∈ s) (hsub : s ⊆ S) (hmax : ∀ j ∈ s, |d j| ≤ |d i|) (hpos : 0 < |d i|)
    (haxis : ∀ j, coord axis j = if j = i then 1 else 0)
    (hx : ∀ t ∈ B, x t = base + t • axis + F t)
    (hη : ∀ t ∈ B, η t = x t + G (x t))
    (hweak : ∀ u ∈ B, ∀ v ∈ B, ‖η u - η v‖ ≤ K * |u - v|)
    (hF : ∀ u ∈ B, ∀ v ∈ B, finiteCoordinateMass S coord (F u - F v) ≤
      P * |u - v| + Q * ‖η u - η v‖)
    (hG : ∀ u ∈ B, ∀ v ∈ B, finiteCoordinateMass s coord (G (x u) - G (x v)) ≤
      R * finiteCoordinateMass S coord (x u - x v))
    (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hfit : (P + Q * K) + R * (1 + (P + Q * K)) ≤ 1 / 2) :
    volume (KAMFull.referenceWindow B s d (fun t => coord (η t)) a h) ≤
      ENNReal.ofReal (4 * h / |d i|) :=
  KAMFull.reference_window_volume hi hmax hpos
    (two_stage_reference_error hi hsub haxis hx hη hweak hF hG hQ hR hfit)

omit [NormedSpace ℝ E] in
/-- Existence and uniqueness on a complete invariant set for a fixed sample. -/
theorem existsUnique_two_stage
    {D : Set E} {base : E} {F G : E → E} {q r : ℝ}
    (hcomplete : IsComplete D) (hne : D.Nonempty)
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hsmall : (1 + r) * q < 1)
    (hF : ∀ x ∈ D, ∀ y ∈ D, ‖F x - F y‖ ≤ q * ‖x - y‖)
    (hG : ∀ x ∈ D, ∀ y ∈ D, ‖G (base + F x) - G (base + F y)‖ ≤
      r * ‖(base + F x) - (base + F y)‖)
    (hmap : MapsTo (fun x => (base + F x) + G (base + F x)) D D) :
    ∃! x, x ∈ D ∧ (base + F x) + G (base + F x) = x := by
  let T (x : E) := (base + F x) + G (base + F x)
  have hr₁ : 0 ≤ 1 + r := by linarith only [hr]
  have hLip (x : E) (hx : x ∈ D) (y : E) (hy : y ∈ D) :
      ‖T x - T y‖ ≤ ((1 + r) * q) * ‖x - y‖ := by
    have he : T x - T y = (F x - F y) + (G (base + F x) - G (base + F y)) := by
      dsimp [T]
      abel
    have hbase : (base + F x) - (base + F y) = F x - F y := by abel
    calc
      _ ≤ ‖F x - F y‖ + ‖G (base + F x) - G (base + F y)‖ := by
        rw [he]
        exact norm_add_le _ _
      _ ≤ ‖F x - F y‖ + r * ‖F x - F y‖ := by
        rw [← hbase]
        exact add_le_add le_rfl (hG x hx y hy)
      _ = (1 + r) * ‖F x - F y‖ := by ring
      _ ≤ (1 + r) * (q * ‖x - y‖) := mul_le_mul_of_nonneg_left (hF x hx y hy) hr₁
      _ = _ := by ring
  let K : ℝ≥0 := ⟨(1 + r) * q, mul_nonneg hr₁ hq⟩
  have hC : ContractingWith K (hmap.restrict T D D) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · change (1 + r) * q < 1
      exact hsmall
    · intro x y
      change dist (T x) (T y) ≤ ((1 + r) * q) * dist (x : E) (y : E)
      simpa only [dist_eq_norm] using hLip x x.property y y.property
  obtain ⟨z, hz⟩ := hne
  obtain ⟨x, hx, hfix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' hcomplete hmap hC hz (edist_ne_top z (T z))
  have hfixx : T x = x := hfix.eq
  refine ⟨x, ⟨hx, hfixx⟩, ?_⟩
  intro y hy
  have hnorm := hLip y hy.1 x hx
  rw [show T y = y from hy.2, hfixx] at hnorm
  have hprod : (1 - (1 + r) * q) * ‖y - x‖ ≤ (1 - (1 + r) * q) * 0 := by
    calc
      _ = ‖y - x‖ - ((1 + r) * q) * ‖y - x‖ := by ring
      _ ≤ 0 := sub_nonpos.mpr hnorm
      _ = _ := (mul_zero _).symm
  have hzero := le_of_mul_le_mul_left hprod (sub_pos.mpr hsmall)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))

end KAMSite
