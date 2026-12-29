import SitePhase41

/-! The actual spatial evolution on the angular quotient has a compact invariant
image in the strong Hilbert topology through every selected shell state. -/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

abbrev FullTorusAngles41 (d : ℕ) := TorusAngles41 d × SiteAngles41

variable {d : ℕ}

def rotateFullTorus41 (Ω : Frequency d) (δ : ℝ) (a : ℕ → ℝ) (w t : ℝ)
    (p : FullTorusAngles41 d) : FullTorusAngles41 d :=
  (rotateTorus41 Ω δ t p.1,siteTimePhase41 a w t * p.2)

theorem rotateFullTorus41_zero (Ω : Frequency d) (δ : ℝ) (a : ℕ → ℝ) (w : ℝ)
    (p : FullTorusAngles41 d) : rotateFullTorus41 Ω δ a w 0 p = p := by
  refine Prod.ext ?_ ?_
  · exact rotateTorus41_zero Ω δ p.1
  · change siteTimePhase41 a w 0 * p.2 = p.2
    rw [siteTimePhase41_zero, one_mul]

theorem rotateFullTorus41_add (Ω : Frequency d) (δ : ℝ) (a : ℕ → ℝ) (w s t : ℝ)
    (p : FullTorusAngles41 d) :
    rotateFullTorus41 Ω δ a w (s+t) p =
      rotateFullTorus41 Ω δ a w s (rotateFullTorus41 Ω δ a w t p) := by
  refine Prod.ext ?_ ?_
  · exact rotateTorus41_add Ω δ s t p.1
  · change siteTimePhase41 a w (s+t) * p.2 =
      siteTimePhase41 a w s * (siteTimePhase41 a w t * p.2)
    rw [siteTimePhase41_add, mul_assoc]

private theorem hadPhase41_joint_continuous :
    Continuous (fun z : Pair25 × Ang25 2 => hadPhase41 z.1 z.2) := by
  change Continuous (had40L ∘ fun z : Pair25 × Ang25 2 => phaseState41 (had40 z.1) z.2)
  apply had40L.continuous.comp
  apply continuous_pi
  intro j
  have hcoe : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have hj : Continuous (fun p : Ang25 2 => p j) := continuous_apply j
  have hsnd : Continuous (fun z : Pair25 × Ang25 2 => z.2) := continuous_snd
  have hp := (hcoe.comp hj).comp hsnd
  have hfst : Continuous (fun z : Pair25 × Ang25 2 => z.1) := continuous_fst
  have heval : Continuous (fun y : Pair25 => y j) := continuous_apply j
  have hx := heval.comp (had40L.continuous.comp hfst)
  have hrow := hp.smul hx
  simpa only [Function.comp_def, phaseState41] using! hrow

variable {Ω : Frequency d} {δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}

namespace Chain40

variable (c : Chain40 Ω δ γ γ₀ h e)

/-- The restored spatial evolution descends to the same angular quotient as the
reduced flow. The second factor uses the strong Hilbert topology. -/
def fullTorusFlow41 (hh : 0 < h) (m : ℝ) (a : ℕ → ℝ) (w t : ℝ)
    (p : State25 d) : State25 d :=
  let y := c.torusFlow41 hh m t p
  (y.1,spatialRotate41 a w t y.2)

theorem fullTorusFlow41_projection (hh : 0 < h) (m : ℝ) (a : ℕ → ℝ) (w t : ℝ)
    (z : Point40 d) :
    c.fullTorusFlow41 hh m a w t (projectPoint41 z) =
      projectPoint41 (c.spatialOrbit41 hh a w m z t) := by
  unfold fullTorusFlow41
  rw [c.torusFlow41_projection]
  rfl

def fullTorusEmbed41 (m : ℝ) (x : Pair25) (p : FullTorusAngles41 d) : State25 d :=
  c.torusEmbed41 m (sitePhasePair41 p.2 x) p.1

theorem fullTorusEmbed41_continuous (hh : 0 < h) (m : ℝ) (x : Pair25) :
    Continuous (c.fullTorusEmbed41 m x) := by
  have hangle : Continuous (fun p : FullTorusAngles41 d => p.1.1) :=
    continuous_fst.comp continuous_fst
  have hchannel : Continuous (fun p : FullTorusAngles41 d => p.1.2) :=
    continuous_snd.comp continuous_fst
  have hsite : Continuous (fun p : FullTorusAngles41 d => sitePhasePair41 p.2 x) :=
    (sitePhasePair41_orbit_continuous x).comp continuous_snd
  have hparam := hsite.prodMk hchannel
  have hphase := hadPhase41_joint_continuous.comp hparam
  have hinput := hangle.prodMk hphase
  have hchart := (c.torus41_continuous hh m).comp hinput
  have hout := hangle.prodMk hchart
  simpa only [Function.comp_def, fullTorusEmbed41, torusEmbed41] using! hout

theorem fullTorusEmbed41_shell (hh : 0 < h) {b : Frequency d} {x : Pair25}
    (hz : Shell40 m (b,x)) (q : Frequency d) (p : FullTorusAngles41 d) :
    Shell40 m (q,(c.fullTorusEmbed41 m x p).2) :=
  c.torusEmbed41_shell hh ((sitePhasePair41_shell p.2 m b x).2 hz) q p.1

private theorem fullTorusEmbed41_siteShift (hh : 0 < h) (m : ℝ) (x : Pair25)
    (p : FullTorusAngles41 d) (q : SiteAngles41) :
    c.fullTorusEmbed41 m x (p.1,q*p.2) =
      ((c.fullTorusEmbed41 m x p).1, sitePhasePair41 q (c.fullTorusEmbed41 m x p).2) := by
  refine Prod.ext ?_ ?_
  · rfl
  · change c.torus41 m p.1.1 (hadPhase41 (sitePhasePair41 (q*p.2) x) p.1.2) =
      sitePhasePair41 q (c.torus41 m p.1.1 (hadPhase41 (sitePhasePair41 p.2 x) p.1.2))
    rw [sitePhasePair41_mul, sitePhasePair41_hadPhase, c.torus41_sitePhase41 hh]

set_option maxHeartbeats 2000000 in
/-- The complete spatial dynamics on the compact image is the factor of
translation by the external, channel and arbitrarily unbounded site frequencies. -/
theorem fullTorusEmbed41_equivariant (hh : 0 < h) (hm : 0 < m)
    {b : Frequency d} {x : Pair25} (hz : Shell40 m (b,x)) (a : ℕ → ℝ)
    (w t : ℝ) (p : FullTorusAngles41 d) :
    c.fullTorusFlow41 hh m a w t (c.fullTorusEmbed41 m x p) =
      c.fullTorusEmbed41 m x (rotateFullTorus41 Ω δ a w t p) := by
  have hx := (sitePhasePair41_shell p.2 m b x).2 hz
  have he := c.torusEmbed41_conjugacy hh hm hx t p.1
  unfold fullTorusFlow41
  change ((c.torusFlow41 hh m t (c.torusEmbed41 m (sitePhasePair41 p.2 x) p.1)).1,
      spatialRotate41 a w t (c.torusFlow41 hh m t (c.torusEmbed41 m (sitePhasePair41 p.2 x) p.1)).2) =
    c.fullTorusEmbed41 m x (rotateFullTorus41 Ω δ a w t p)
  rw [he, ← siteTimePhase41_rotate]
  exact (c.fullTorusEmbed41_siteShift hh m x (rotateTorus41 Ω δ t p.1,p.2)
    (siteTimePhase41 a w t)).symm

set_option maxHeartbeats 2000000 in
/-- The exact equivalence relation on parameters. A site and a row phase appear
in the state only through their product in each nonzero Hadamard coordinate. -/
theorem fullTorusEmbed41_eq_iff (hh : 0 < h) (m : ℝ) (x : Pair25)
    (p q : FullTorusAngles41 d) :
    c.fullTorusEmbed41 m x p = c.fullTorusEmbed41 m x q ↔
      p.1.1 = q.1.1 ∧ ∀ j k, had40 x j k ≠ 0 →
        p.1.2 j * p.2 k = q.1.2 j * q.2 k := by
  constructor
  · intro he
    have ha := congrArg Prod.fst he
    change p.1.1 = q.1.1 at ha
    have hb : c.torus41 m p.1.1 (hadPhase41 (sitePhasePair41 p.2 x) p.1.2) =
        c.torus41 m q.1.1 (hadPhase41 (sitePhasePair41 q.2 x) q.1.2) :=
      congrArg Prod.snd he
    rw [← ha] at hb
    have hc := c.torus41_injective hh m p.1.1 hb
    refine ⟨ha,?_⟩
    intro j k hk
    have hcoord := congrArg (fun y : Pair25 => had40 y j k) hc
    simp only [sitePhasePair41_hadPhase_coord] at hcoord
    apply Circle.ext
    simp only [Circle.coe_mul]
    exact mul_right_cancel₀ hk hcoord
  · rintro ⟨ha,hb⟩
    have hc : hadPhase41 (sitePhasePair41 p.2 x) p.1.2 =
        hadPhase41 (sitePhasePair41 q.2 x) q.1.2 := by
      apply (Function.LeftInverse.injective had40_inv)
      funext j
      apply lp.ext
      funext k
      rw [sitePhasePair41_hadPhase_coord, sitePhasePair41_hadPhase_coord]
      by_cases hk : had40 x j k = 0
      · simp only [hk, mul_zero]
      · have hd := congrArg (fun z : Circle => (z : ℂ)) (hb j k hk)
        simp only [Circle.coe_mul] at hd
        rw [hd]
    refine Prod.ext ?_ ?_
    · exact ha
    · change c.torus41 m p.1.1 (hadPhase41 (sitePhasePair41 p.2 x) p.1.2) =
        c.torus41 m q.1.1 (hadPhase41 (sitePhasePair41 q.2 x) q.1.2)
      rw [ha,hc]

theorem fullTorusEmbed41_invariant (hh : 0 < h) (hm : 0 < m)
    {b : Frequency d} {x : Pair25} (hz : Shell40 m (b,x))
    (a : ℕ → ℝ) (w t : ℝ) :
    c.fullTorusFlow41 hh m a w t '' Set.range (c.fullTorusEmbed41 m x) =
      Set.range (c.fullTorusEmbed41 m x) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨rotateFullTorus41 Ω δ a w t p,
      (c.fullTorusEmbed41_equivariant hh hm hz a w t p).symm⟩
  · rintro _ ⟨p,rfl⟩
    refine ⟨c.fullTorusEmbed41 m x (rotateFullTorus41 Ω δ a w (-t) p),⟨_,rfl⟩,?_⟩
    rw [c.fullTorusEmbed41_equivariant hh hm hz, ← rotateFullTorus41_add,
      add_neg_cancel, rotateFullTorus41_zero]

theorem fullTorusFlow41_zero (hh : 0 < h) (m : ℝ) (a : ℕ → ℝ) (w : ℝ)
    (q : State25 d) : c.fullTorusFlow41 hh m a w 0 q = q := by
  change ((c.torusFlow41 hh m 0 q).1, spatialRotate41 a w 0 (c.torusFlow41 hh m 0 q).2) = q
  rw [c.torusFlow41_zero, spatialRotate41_zero]

theorem fullTorusFlow41_add_on_image (hh : 0 < h) (hm : 0 < m)
    {b : Frequency d} {x : Pair25} (hz : Shell40 m (b,x)) (a : ℕ → ℝ)
    (w s t : ℝ) {q : State25 d} (hq : q ∈ Set.range (c.fullTorusEmbed41 m x)) :
    c.fullTorusFlow41 hh m a w (s+t) q =
      c.fullTorusFlow41 hh m a w s (c.fullTorusFlow41 hh m a w t q) := by
  obtain ⟨p,rfl⟩ := hq
  rw [c.fullTorusEmbed41_equivariant hh hm hz a w (s+t),
    c.fullTorusEmbed41_equivariant hh hm hz a w t,
    c.fullTorusEmbed41_equivariant hh hm hz a w s, rotateFullTorus41_add]

theorem fullTorusFlow41_inverse_on_image (hh : 0 < h) (hm : 0 < m)
    {b : Frequency d} {x : Pair25} (hz : Shell40 m (b,x)) (a : ℕ → ℝ)
    (w t : ℝ) {q : State25 d} (hq : q ∈ Set.range (c.fullTorusEmbed41 m x)) :
    c.fullTorusFlow41 hh m a w (-t) (c.fullTorusFlow41 hh m a w t q) = q := by
  rw [← c.fullTorusFlow41_add_on_image hh hm hz a w (-t) t hq, neg_add_cancel,
    c.fullTorusFlow41_zero]

/-- Compact strong-topology image through every chosen shell point, with all
real times and both the site and channel phases present. -/
theorem fullInvariantTorus41_through (hh : 0 < h) (hm : 0 < m)
    (a : ℕ → ℝ) (w : ℝ) {z : Point40 d} (hz : Shell40 m z) :
    ∃ (x : Pair25) (E : FullTorusAngles41 d → State25 d),
      Shell40 m (z.1,x) ∧ E = c.fullTorusEmbed41 m x ∧
      Continuous E ∧ IsCompact (Set.range E) ∧ E ((base25 z.1,1),1) = projectPoint41 z ∧
      (∀ p, Shell40 m (z.1,(E p).2)) ∧
      (∀ t p, c.fullTorusFlow41 hh m a w t (E p) = E (rotateFullTorus41 Ω δ a w t p)) ∧
      ∀ t, c.fullTorusFlow41 hh m a w t '' Set.range E = Set.range E := by
  let x := c.undo41 hh m z.1 z.2
  have hx : Shell40 m (z.1,x) := (c.limit41_shell_iff hh).mp (by
    simpa only [x,c.limit41_undo] using hz)
  refine ⟨x,c.fullTorusEmbed41 m x,hx,rfl,c.fullTorusEmbed41_continuous hh m x,
    isCompact_range (c.fullTorusEmbed41_continuous hh m x),?_ ,
    c.fullTorusEmbed41_shell hh hx z.1,c.fullTorusEmbed41_equivariant hh hm hx a w,
    c.fullTorusEmbed41_invariant hh hm hx a w⟩
  simp only [fullTorusEmbed41,torusEmbed41,sitePhasePair41_one,hadPhase_one41,
    c.torus41_base,x,c.limit41_undo,projectPoint41]

end Chain40

variable {c : Chain40 Ω δ γ γ₀ h e}

/-- Each translated full parameter curve lifts to a Hilbert-continuous trajectory
with the actual spatial coordinate equations at every real time. -/
theorem ReducedFlow41.fullTorus41_orbit {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (hm : 0 < m) (a : ℕ → ℝ) (w : ℝ)
    {b : Frequency d} {x : Pair25} (hz : Shell40 m (b,x)) (p : FullTorusAngles41 d) :
    ∃ Z : ℝ → Point40 d, Continuous Z ∧
      (∀ t, projectPoint41 (Z t) = c.fullTorusEmbed41 m x (rotateFullTorus41 Ω δ a w t p)) ∧
      (∀ t, HasDerivAt (fun s => (Z s).1) Ω t) ∧
      ∀ t j k, HasDerivAt (fun s => (Z s).2 j k)
        (spatialVelocity41 a w m ε f (Z t).1 (Z t).2 j k) t := by
  let q := c.fullTorusEmbed41 m x p
  let u := Function.surjInv (baseCircle19_surj d) q.1
  let z : Point40 d := (u,q.2)
  have hp : projectPoint41 z = q := Prod.ext
    (Function.surjInv_eq (baseCircle19_surj d) q.1) rfl
  have hs : Shell40 m z := c.fullTorusEmbed41_shell hh hz u p
  refine ⟨c.spatialOrbit41 hh a w m z,r.spatialOrbit41_continuous a w hs,?_ ,
    c.spatialOrbit41_angle_deriv hh a w m z,r.spatialOrbit41_coord a w hs⟩
  intro t
  exact (c.fullTorusFlow41_projection hh m a w t z).symm.trans
    ((congrArg (c.fullTorusFlow41 hh m a w t) hp).trans
      (c.fullTorusEmbed41_equivariant hh hm hz a w t p))

end KAMDrift.MatrixNF

