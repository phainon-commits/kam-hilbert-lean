import Spatial41
import Torus41

/-! The product of independent site circles acts strongly continuously on every
fixed Hilbert vector. A common spatial unitary commutes with the fibre charts. -/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

abbrev SiteAngles41 := ℕ → Circle

def sitePhaseSpace41 (p : SiteAngles41) (x : Space25) : Space25 :=
  ⟨fun k => (p k : ℂ) * x k,
    mem_bound (x := x) (C := 1) zero_le_one (fun k => by
      simpa only [norm_mul, Circle.norm_coe, one_mul] using (le_refl (‖x k‖)))⟩

theorem sitePhaseSpace41_apply (p : SiteAngles41) (x : Space25) (k : ℕ) :
    sitePhaseSpace41 p x k = (p k : ℂ) * x k := rfl

theorem sitePhaseSpace41_norm_apply (p : SiteAngles41) (x : Space25) (k : ℕ) :
    ‖sitePhaseSpace41 p x k‖ = ‖x k‖ := by
  rw [sitePhaseSpace41_apply, norm_mul, Circle.norm_coe, one_mul]

theorem sitePhaseSpace41_norm (p : SiteAngles41) (x : Space25) :
    ‖sitePhaseSpace41 p x‖ = ‖x‖ := by
  apply le_antisymm
  · exact lp.norm_mono (by norm_num) (fun k => (sitePhaseSpace41_norm_apply p x k).le)
  · exact lp.norm_mono (by norm_num) (fun k => (sitePhaseSpace41_norm_apply p x k).ge)

def sitePhaseIso41 (p : SiteAngles41) : Space25 →ₗᵢ[ℂ] Space25 where
  toLinearMap := {
    toFun := sitePhaseSpace41 p
    map_add' := by
      intro x y
      apply lp.ext
      funext k
      simp only [sitePhaseSpace41_apply, lp.coeFn_add, Pi.add_apply, mul_add]
    map_smul' := by
      intro r x
      apply lp.ext
      funext k
      simp only [sitePhaseSpace41_apply, RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring }
  norm_map' := sitePhaseSpace41_norm p

def sitePhasePair41 (p : SiteAngles41) (x : Pair25) : Pair25 :=
  commonPair41 (sitePhaseIso41 p).toLinearMap x

theorem sitePhasePair41_apply (p : SiteAngles41) (x : Pair25) (j : Fin 2) (k : ℕ) :
    sitePhasePair41 p x j k = (p k : ℂ) * x j k := rfl

theorem sitePhasePair41_one (x : Pair25) : sitePhasePair41 1 x = x := by
  funext j
  apply lp.ext
  funext k
  simp only [sitePhasePair41_apply, Pi.one_apply, Circle.coe_one, one_mul]

theorem sitePhasePair41_mul (p q : SiteAngles41) (x : Pair25) :
    sitePhasePair41 (p*q) x = sitePhasePair41 p (sitePhasePair41 q x) := by
  funext j
  apply lp.ext
  funext k
  simp only [sitePhasePair41_apply, Pi.mul_apply, Circle.coe_mul, mul_assoc]

theorem sitePhasePair41_shell {d : ℕ} (p : SiteAngles41) (m : ℝ)
    (b : Frequency d) (x : Pair25) :
    Shell40 m (b,sitePhasePair41 p x) ↔ Shell40 m (b,x) :=
  commonPair41_shell (sitePhaseIso41 p) b x

set_option maxHeartbeats 2000000 in
/-- Strong continuity in the product topology, although the phases need not be
uniform in the site index. The squared site differences are bounded by those of \(2x\). -/
theorem sitePhaseSpace41_orbit_continuous (x : Space25) :
    Continuous (fun p : SiteAngles41 => sitePhaseSpace41 p x) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  apply continuous_iff_continuousAt.mpr
  intro p
  let g : ℕ → SiteAngles41 → ℝ :=
    fun k q => ‖sitePhaseSpace41 q x k - sitePhaseSpace41 p x k‖ ^ (2 : ENNReal).toReal
  have hcoord (k : ℕ) : Continuous (fun q : SiteAngles41 => sitePhaseSpace41 q x k) := by
    simp only [sitePhaseSpace41_apply]
    have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    have he : Continuous (fun q : SiteAngles41 => q k) := continuous_apply k
    exact (hc.comp he).mul (continuous_const (y := x k))
  have hg (k : ℕ) : Continuous (g k) :=
    ((hcoord k).sub continuous_const).norm.rpow_const (fun _ => Or.inr hp.le)
  have hb := (lp.memℓp ((2 : ℝ) • x)).summable hp
  have hs : Continuous (fun q => ∑' k, g k q) := by
    apply continuous_tsum hg hb
    intro k q
    dsimp only [g]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
    change _ ≤ ‖(2 : ℝ) • x k‖
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), two_mul]
    simpa only [sitePhaseSpace41_norm_apply] using
      norm_sub_le (sitePhaseSpace41 q x k) (sitePhaseSpace41 p x k)
  have ht : Continuous (fun q => ‖sitePhaseSpace41 q x - sitePhaseSpace41 p x‖) := by
    simp_rw [lp.norm_eq_tsum_rpow hp]
    exact hs.rpow_const (fun _ => Or.inr (by positivity))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa [ContinuousAt] using ht.continuousAt (x := p)

theorem sitePhasePair41_orbit_continuous (x : Pair25) :
    Continuous (fun p : SiteAngles41 => sitePhasePair41 p x) := by
  apply continuous_pi
  intro j
  exact sitePhaseSpace41_orbit_continuous (x j)

def siteTimePhase41 (a : ℕ → ℝ) (w t : ℝ) : SiteAngles41 :=
  fun k => Circle.exp ((w-a k)*t)

theorem siteTimePhase41_zero (a : ℕ → ℝ) (w : ℝ) : siteTimePhase41 a w 0 = 1 := by
  funext k
  simp only [siteTimePhase41, mul_zero, Circle.exp_zero, Pi.one_apply]

theorem siteTimePhase41_add (a : ℕ → ℝ) (w s t : ℝ) :
    siteTimePhase41 a w (s+t) = siteTimePhase41 a w s * siteTimePhase41 a w t := by
  funext k
  simp only [siteTimePhase41, Pi.mul_apply, mul_add, Circle.exp_add]

theorem siteTimePhase41_rotate (a : ℕ → ℝ) (w t : ℝ) (x : Pair25) :
    sitePhasePair41 (siteTimePhase41 a w t) x = spatialRotate41 a w t x := by
  funext j
  apply lp.ext
  funext k
  rw [sitePhasePair41_apply, spatialRotate41_coord]
  have hphase (r : ℝ) : (Circle.exp r : ℂ) = Complex.exp (symbol r) := by
    rw [symbol, Circle.coe_exp, mul_comm]
  rw [siteTimePhase41, hphase, show symbol ((w-a k)*t) = symbol (w-a k) * t by
    simp only [symbol, Complex.ofReal_mul]
    ring]

private theorem commonPair41_had (L : Space25 →ₗ[ℂ] Space25) (x : Pair25) :
    had40 (commonPair41 L x) = commonPair41 L (had40 x) := by
  funext j
  fin_cases j <;> simp [had40]

private theorem commonPair41_basis (L : Space25 →ₗ[ℂ] Space25) (x : Pair25) :
    basis39 (commonPair41 L x) = commonPair41 L (basis39 x) := by
  funext j
  fin_cases j <;> simp [basis39]

private theorem commonPair41_twist (L : Space25 →ₗᵢ[ℂ] Space25) (r : ℝ) (x : Pair25) :
    twist39 r (commonPair41 L.toLinearMap x) = commonPair41 L.toLinearMap (twist39 r x) := by
  have hmass (j : Fin 2) : mass21 (commonPair41 L.toLinearMap x) j = mass21 x j := by
    change ‖L (x j)‖ ^ 2 = ‖x j‖ ^ 2
    rw [L.norm_map]
  funext j
  simp only [twist39_apply, hmass, commonPair41_apply, map_smul]

private theorem commonPair41_triple (L : Space25 →ₗᵢ[ℂ] Space25)
    (r s t : ℝ) (x : Pair25) :
    tripleFlow40 r s t (commonPair41 L.toLinearMap x) =
      commonPair41 L.toLinearMap (tripleFlow40 r s t x) := by
  simp only [tripleFlow40, step39, mix39, axisFlow40, commonPair41_had,
    commonPair41_basis, commonPair41_twist]

theorem sitePhasePair41_hadPhase (p : SiteAngles41) (q : Ang25 2) (x : Pair25) :
    hadPhase41 (sitePhasePair41 p x) q = sitePhasePair41 p (hadPhase41 x q) := by
  have hp (L : Space25 →ₗ[ℂ] Space25) (y : Pair25) :
      phaseState41 (commonPair41 L y) q = commonPair41 L (phaseState41 y q) := by
    funext j
    simp only [phaseState41, commonPair41_apply, map_smul]
  simp only [hadPhase41, sitePhasePair41, commonPair41_had, hp]

theorem sitePhasePair41_hadPhase_coord (p : SiteAngles41) (q : Ang25 2)
    (x : Pair25) (j : Fin 2) (k : ℕ) :
    had40 (hadPhase41 (sitePhasePair41 p x) q) j k =
      (q j : ℂ) * (p k : ℂ) * had40 x j k := by
  rw [hadPhase41, had40_inv]
  have hh : had40 (sitePhasePair41 p x) = sitePhasePair41 p (had40 x) :=
    commonPair41_had _ _
  rw [hh]
  simp only [phaseState41, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, sitePhasePair41_apply]
  ring

namespace Chain40

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ}

private theorem physical_commonSpatial41 (c : Chain40 Ω δ γ γ₀ h e)
    (L : Space25 →ₗᵢ[ℂ] Space25) (m : ℝ) (b : Frequency d) (n : ℕ) (x : Pair25) :
    c.physical m b n (commonPair41 L.toLinearMap x) =
      commonPair41 L.toLinearMap (c.physical m b n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [physical, Function.comp_apply, commonPair41_triple, ih]

theorem limit41_commonSpatial41 (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h)
    (L : Space25 →ₗᵢ[ℂ] Space25) (m : ℝ) (b : Frequency d) (x : Pair25) :
    c.limit41 m b (commonPair41 L.toLinearMap x) =
      commonPair41 L.toLinearMap (c.limit41 m b x) := by
  have hL : Continuous (commonPair41 L.toLinearMap) :=
    continuous_pi fun j => L.continuous.comp (continuous_apply j)
  have ht := (hL.tendsto _).comp (c.physical_tendsto41 hh m b x)
  have hu := c.physical_tendsto41 hh m b (commonPair41 L.toLinearMap x)
  exact tendsto_nhds_unique hu (ht.congr fun n => (c.physical_commonSpatial41 L m b n x).symm)

theorem torus41_sitePhase41 (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h) (m : ℝ)
    (q : Ang25 d) (p : SiteAngles41) (x : Pair25) :
    c.torus41 m q (sitePhasePair41 p x) = sitePhasePair41 p (c.torus41 m q x) := by
  obtain ⟨b,hb⟩ := baseCircle19_surj d q
  change base25 b = q at hb
  rw [← hb]
  simp only [c.torus41_base, sitePhasePair41, c.limit41_commonSpatial41 hh]

end Chain40
end KAMDrift.MatrixNF

