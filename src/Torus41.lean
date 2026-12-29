import PhaseTorus41
import Mathlib.Topology.Separation.Hausdorff

/-! Every balanced initial state lies on a compact embedded torus for the
actual reduced flow. Its two additional coordinates are the independent
channel phases in the Hadamard basis. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

abbrev TorusAngles41 (d : ℕ) := Ang25 d × Ang25 2

def projectPoint41 {d : ℕ} (z : Point40 d) : State25 d := (base25 z.1,z.2)

theorem projectPoint41_surjective (d : ℕ) : Function.Surjective (@projectPoint41 d) := by
  rintro ⟨q,x⟩
  obtain ⟨u,hu⟩ := baseCircle19_surj d q
  exact ⟨(u,x),Prod.ext hu rfl⟩

def rotateTorus41 {d : ℕ} (Ω : Frequency d) (δ t : ℝ) (p : TorusAngles41 d) :
    TorusAngles41 d := (rot25 Ω p.1 t,rot25 (phaseRate41 δ) p.2 t)

private theorem rot25_zero_torus41 {d : ℕ} (ω : Frequency d) (p : Ang25 d) :
    rot25 ω p 0 = p := by
  funext i
  simp only [rot25,mul_zero,Circle.exp_zero,one_mul]

private theorem rot25_add_torus41 {d : ℕ} (ω : Frequency d) (p : Ang25 d) (s t : ℝ) :
    rot25 ω p (s+t) = rot25 ω (rot25 ω p t) s := by
  funext i
  simp only [rot25,mul_add,Circle.exp_add,mul_assoc]

theorem rotateTorus41_zero {d : ℕ} (Ω : Frequency d) (δ : ℝ) (p : TorusAngles41 d) :
    rotateTorus41 Ω δ 0 p = p :=
  Prod.ext (rot25_zero_torus41 Ω p.1) (rot25_zero_torus41 (phaseRate41 δ) p.2)

theorem rotateTorus41_add {d : ℕ} (Ω : Frequency d) (δ s t : ℝ) (p : TorusAngles41 d) :
    rotateTorus41 Ω δ (s+t) p = rotateTorus41 Ω δ s (rotateTorus41 Ω δ t p) :=
  Prod.ext (rot25_add_torus41 Ω p.1 s t) (rot25_add_torus41 (phaseRate41 δ) p.2 s t)

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}

namespace Chain40
variable (c : Chain40 Ω δ γ γ₀ h e)

theorem undo41_periodic (hh : 0 < h) (m : ℝ) {a b : Frequency d} (hb : base25 a = base25 b) :
    c.undo41 hh m a = c.undo41 hh m b := by
  have hf := c.limit41_periodic m hb
  funext x
  calc
    _ = c.undo41 hh m a (c.limit41 m b (c.undo41 hh m b x)) := by rw [c.limit41_undo]
    _ = _ := by rw [← hf,c.undo41_limit]

theorem perturbed41_project_eq (hh : 0 < h) (m t : ℝ) {a b : Frequency d}
    (hb : base25 a = base25 b) (x : Pair25) :
    projectPoint41 (c.perturbed41 hh m t (a,x)) =
      projectPoint41 (c.perturbed41 hh m t (b,x)) := by
  have ha : base25 (angle41 Ω a t) = base25 (angle41 Ω b t) := by
    calc
      _ = rot25 Ω (base25 a) t := (rot25_base Ω a t).symm
      _ = rot25 Ω (base25 b) t := by rw [hb]
      _ = _ := rot25_base Ω b t
  change (base25 (angle41 Ω a t),
    c.limit41 m (angle41 Ω a t) (free41 m δ (c.undo41 hh m a x) t)) =
      (base25 (angle41 Ω b t),
        c.limit41 m (angle41 Ω b t) (free41 m δ (c.undo41 hh m b x) t))
  rw [ha,c.undo41_periodic hh m hb,c.limit41_periodic m ha]

/-- The real lifted reduced flow descends independently of the chosen lift. -/
def torusFlow41 (hh : 0 < h) (m t : ℝ) (p : State25 d) : State25 d :=
  projectPoint41 (c.perturbed41 hh m t (Function.surjInv (baseCircle19_surj d) p.1,p.2))

theorem torusFlow41_projection (hh : 0 < h) (m t : ℝ) (z : Point40 d) :
    c.torusFlow41 hh m t (projectPoint41 z) = projectPoint41 (c.perturbed41 hh m t z) :=
  c.perturbed41_project_eq hh m t
    (Function.surjInv_eq (baseCircle19_surj d) (base25 z.1)) z.2

theorem torusFlow41_zero (hh : 0 < h) (m : ℝ) (p : State25 d) :
    c.torusFlow41 hh m 0 p = p := by
  obtain ⟨z,rfl⟩ := projectPoint41_surjective d p
  rw [c.torusFlow41_projection,c.perturbed41_zero]

theorem torusFlow41_add (hh : 0 < h) (m s t : ℝ) (p : State25 d) :
    c.torusFlow41 hh m (s+t) p = c.torusFlow41 hh m s (c.torusFlow41 hh m t p) := by
  obtain ⟨z,rfl⟩ := projectPoint41_surjective d p
  rw [c.torusFlow41_projection hh m (s+t) z,c.torusFlow41_projection hh m t z,
    c.torusFlow41_projection hh m s (c.perturbed41 hh m t z),c.perturbed41_add]

theorem torus41_injective (hh : 0 < h) (m : ℝ) (p : Ang25 d) :
    Function.Injective (c.torus41 m p) := by
  obtain ⟨b,hb⟩ := baseCircle19_surj d p
  change base25 b = p at hb
  rw [← hb,c.torus41_base]
  exact Function.LeftInverse.injective (c.undo41_limit hh m b)

def torusEmbed41 (m : ℝ) (x : Pair25) (p : TorusAngles41 d) : State25 d :=
  (p.1,c.torus41 m p.1 (hadPhase41 x p.2))

theorem torusEmbed41_continuous (hh : 0 < h) (m : ℝ) (x : Pair25) :
    Continuous (c.torusEmbed41 m x) :=
  continuous_fst.prodMk ((c.torus41_continuous hh m).comp
    (continuous_fst.prodMk ((hadPhase_continuous41 x).comp continuous_snd)))

theorem torusEmbed41_injective (hh : 0 < h) (hm : 0 < m) {b : Frequency d} {x : Pair25}
    (hz : Shell40 m (b,x)) : Function.Injective (c.torusEmbed41 m x) := by
  intro p q hpq
  have ha := congrArg Prod.fst hpq
  change p.1 = q.1 at ha
  have hs : c.torus41 m p.1 (hadPhase41 x p.2) = c.torus41 m q.1 (hadPhase41 x q.2) :=
    congrArg Prod.snd hpq
  rw [← ha] at hs
  exact Prod.ext ha (hz.hadPhase_injective41 hm (c.torus41_injective hh m p.1 hs))

theorem torusEmbed41_closed (hh : 0 < h) (hm : 0 < m) {b : Frequency d} {x : Pair25}
    (hz : Shell40 m (b,x)) : IsClosedEmbedding (c.torusEmbed41 m x) :=
  (c.torusEmbed41_continuous hh m x).isClosedEmbedding (c.torusEmbed41_injective hh hm hz)

theorem torusEmbed41_shell (hh : 0 < h) {b : Frequency d} {x : Pair25}
    (hz : Shell40 m (b,x)) (a : Frequency d) (p : TorusAngles41 d) :
    Shell40 m (a,(c.torusEmbed41 m x p).2) := by
  obtain ⟨u,hu⟩ := baseCircle19_surj d p.1
  change base25 u = p.1 at hu
  change Shell40 m (a,c.torus41 m p.1 (hadPhase41 x p.2))
  rw [← hu,c.torus41_base]
  have he := (c.limit41_shell_iff hh).mpr (hz.hadPhase_mem41 p.2 u)
  exact he

theorem torusEmbed41_conjugacy (hh : 0 < h) (hm : 0 < m) {b : Frequency d} {x : Pair25}
    (hz : Shell40 m (b,x)) (t : ℝ) (p : TorusAngles41 d) :
    c.torusFlow41 hh m t (c.torusEmbed41 m x p) =
      c.torusEmbed41 m x (rotateTorus41 Ω δ t p) := by
  rcases p with ⟨q,r⟩
  obtain ⟨u,hu⟩ := baseCircle19_surj d q
  change base25 u = q at hu
  subst q
  have hP : c.torusEmbed41 m x (base25 u,r) =
      projectPoint41 (c.chart41 m (u,hadPhase41 x r)) := by
    simp only [torusEmbed41,projectPoint41,chart41,c.torus41_base]
  rw [hP,c.torusFlow41_projection,c.perturbed41_conjugacy]
  apply Prod.ext
  · exact (rot25_base Ω u t).symm
  · change c.limit41 m (u+t • Ω) (free41 m δ (hadPhase41 x r) t) =
      c.torus41 m (rot25 Ω (base25 u) t) (hadPhase41 x (rot25 (phaseRate41 δ) r t))
    rw [hz.free_hadPhase41 hm,rot25_base,c.torus41_base]

theorem torusEmbed41_invariant (hh : 0 < h) (hm : 0 < m) {b : Frequency d} {x : Pair25}
    (hz : Shell40 m (b,x)) (t : ℝ) :
    c.torusFlow41 hh m t '' Set.range (c.torusEmbed41 m x) = Set.range (c.torusEmbed41 m x) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨rotateTorus41 Ω δ t p,(c.torusEmbed41_conjugacy hh hm hz t p).symm⟩
  · rintro _ ⟨p,rfl⟩
    refine ⟨c.torusEmbed41 m x (rotateTorus41 Ω δ (-t) p),⟨_,rfl⟩,?_⟩
    rw [c.torusEmbed41_conjugacy hh hm hz,← rotateTorus41_add,add_neg_cancel,rotateTorus41_zero]

/-- The compact embedded torus through a given physical shell initial state.
Translation of its parameters uses external frequency Ω and channel
frequencies −δ/2 and δ/2. -/
theorem invariantTorus41_through (hh : 0 < h) (hm : 0 < m) {z : Point40 d}
    (hz : Shell40 m z) :
    ∃ E : TorusAngles41 d → State25 d,
      IsClosedEmbedding E ∧ IsCompact (Set.range E) ∧ E (base25 z.1,1) = projectPoint41 z ∧
      (∀ p, Shell40 m (z.1,(E p).2)) ∧
      (∀ t p, c.torusFlow41 hh m t (E p) = E (rotateTorus41 Ω δ t p)) ∧
      ∀ t, c.torusFlow41 hh m t '' Set.range E = Set.range E := by
  let x := c.undo41 hh m z.1 z.2
  have hx : Shell40 m (z.1,x) := (c.limit41_shell_iff hh).mp
    (by simpa only [x,c.limit41_undo] using hz)
  refine ⟨c.torusEmbed41 m x,c.torusEmbed41_closed hh hm hx,
    isCompact_range (c.torusEmbed41_continuous hh m x), ?_,
    c.torusEmbed41_shell hh hx z.1,c.torusEmbed41_conjugacy hh hm hx,
    c.torusEmbed41_invariant hh hm hx⟩
  simp only [torusEmbed41,hadPhase_one41,c.torus41_base,x,c.limit41_undo,projectPoint41]

end Chain40

variable {c : Chain40 Ω δ γ γ₀ h e}

/-- Each translated parameter trajectory is the projection of a solution
of the original reduced Hamiltonian vector field. -/
theorem Original40.torus_orbit41 (o : Original40 c μ m ε f) (hh : 0 < h)
    (hf : Differentiable ℝ f) {B : ℝ} (hB : ∀ b, |f b| ≤ B) {b : Frequency d} {x : Pair25}
    (hz : Shell40 m (b,x)) (p : TorusAngles41 d) :
    ∃ Z : ℝ → Point40 d,
      (∀ t, projectPoint41 (Z t) = c.torusEmbed41 m x (rotateTorus41 Ω δ t p)) ∧
      ∀ t, HasDerivAt Z (Ω,target41 m ε f (Z t).1 (Z t).2) t := by
  let q := c.torusEmbed41 m x p
  let u := Function.surjInv (baseCircle19_surj d) q.1
  let z : Point40 d := (u,q.2)
  have hproj : projectPoint41 z = q := Prod.ext
    (Function.surjInv_eq (baseCircle19_surj d) q.1) rfl
  have hs : Shell40 m z := c.torusEmbed41_shell hh hz u p
  have he : 0 ≤ e := by simpa only [budget40_zero] using (o.sizes 0).p.nn
  refine ⟨fun t => c.perturbed41 hh m t z,fun t => ?_,fun t => o.perturbed41_deriv hh he hf hB hs t⟩
  exact (c.torusFlow41_projection hh m t z).symm.trans
    ((congrArg (c.torusFlow41 hh m t) hproj).trans (c.torusEmbed41_conjugacy hh o.pos hz t p))

end KAMDrift.MatrixNF
