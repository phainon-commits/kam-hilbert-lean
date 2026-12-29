import FullTorus41

/-! Effective phase circles indexed by the occupied Hadamard sites. The two
possible support configurations give either no extra circle or one relative circle. -/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

abbrev OccupiedSites41 (x : Pair25) := {k : ℕ // ∃ j : Fin 2, had40 x j k ≠ 0}
abbrev EffectiveSites41 (x : Pair25) := OccupiedSites41 x → Circle

def extendSites41 (x : Pair25) (p : EffectiveSites41 x) : SiteAngles41 := by
  classical
  exact fun k => if h : ∃ j : Fin 2, had40 x j k ≠ 0 then p ⟨k,h⟩ else 1

theorem extendSites41_occupied (x : Pair25) (p : EffectiveSites41 x) (k : OccupiedSites41 x) :
    extendSites41 x p k.1 = p k := by
  classical
  simpa only [extendSites41, dif_pos k.2]

theorem extendSites41_continuous (x : Pair25) : Continuous (extendSites41 x) := by
  classical
  apply continuous_pi
  intro k
  by_cases h : ∃ j : Fin 2, had40 x j k ≠ 0
  · simpa only [extendSites41, dif_pos h] using
      (continuous_apply (⟨k,h⟩ : OccupiedSites41 x))
  · simpa only [extendSites41, dif_neg h] using
      (continuous_const : Continuous (fun _ : EffectiveSites41 x => (1 : Circle)))

def HadDisjoint41 (x : Pair25) : Prop :=
  ∀ k : ℕ, had40 x 0 k = 0 ∨ had40 x 1 k = 0

def HadOverlap41 (x : Pair25) : Prop :=
  ∃ k : ℕ, had40 x 0 k ≠ 0 ∧ had40 x 1 k ≠ 0

theorem hadSupport_cases41 (x : Pair25) : HadDisjoint41 x ∨ HadOverlap41 x := by
  classical
  by_cases h : HadDisjoint41 x
  · exact Or.inl h
  · right
    unfold HadDisjoint41 at h
    push Not at h
    exact h

def siteRow41 (x : Pair25) (k : ℕ) : Fin 2 := by
  classical
  exact if had40 x 0 k ≠ 0 then 0 else 1

theorem siteRow41_eq {x : Pair25} (h : HadDisjoint41 x) {j : Fin 2} {k : ℕ}
    (hk : had40 x j k ≠ 0) : siteRow41 x k = j := by
  classical
  fin_cases j
  · simp [siteRow41, hk]
  · have h0 := (h k).resolve_right hk
    simp [siteRow41, h0]

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ}

abbrev DisjointAngles41 (d : ℕ) (x : Pair25) := Ang25 d × EffectiveSites41 x
abbrev OverlapAngles41 (d : ℕ) (x : Pair25) := Ang25 d × (Circle × EffectiveSites41 x)

def relativePhase41 (r : Circle) : Ang25 2 := ![1,r]

def rotateDisjoint41 (x : Pair25) (Ω : Frequency d) (δ : ℝ) (a : ℕ → ℝ) (w t : ℝ)
    (p : DisjointAngles41 d x) : DisjointAngles41 d x :=
  (rot25 Ω p.1 t, fun k => Circle.exp ((w-a k.1+phaseRate41 δ (siteRow41 x k.1))*t) * p.2 k)

def rotateOverlap41 (x : Pair25) (Ω : Frequency d) (δ : ℝ) (a : ℕ → ℝ) (w t : ℝ)
    (p : OverlapAngles41 d x) : OverlapAngles41 d x :=
  (rot25 Ω p.1 t, Circle.exp ((phaseRate41 δ 1-phaseRate41 δ 0)*t) * p.2.1,
    fun k => Circle.exp ((w-a k.1+phaseRate41 δ 0)*t) * p.2.2 k)

namespace Chain40
variable (c : Chain40 Ω δ γ γ₀ h e)

def disjointTorus41 (m : ℝ) (x : Pair25) (p : DisjointAngles41 d x) : State25 d :=
  c.fullTorusEmbed41 m x ((p.1,1),extendSites41 x p.2)

def overlapTorus41 (m : ℝ) (x : Pair25) (p : OverlapAngles41 d x) : State25 d :=
  c.fullTorusEmbed41 m x ((p.1,relativePhase41 p.2.1),extendSites41 x p.2.2)

theorem disjointTorus41_continuous (hh : 0 < h) (m : ℝ) (x : Pair25) :
    Continuous (c.disjointTorus41 m x) :=
  (c.fullTorusEmbed41_continuous hh m x).comp <|
    (continuous_fst.prodMk continuous_const).prodMk
      ((extendSites41_continuous x).comp continuous_snd)

theorem overlapTorus41_continuous (hh : 0 < h) (m : ℝ) (x : Pair25) :
    Continuous (c.overlapTorus41 m x) := by
  have hc : Continuous relativePhase41 := by
    apply continuous_pi
    intro j
    fin_cases j
    · exact continuous_const
    · exact continuous_id
  exact (c.fullTorusEmbed41_continuous hh m x).comp
    ((continuous_fst.prodMk (hc.comp (continuous_fst.comp continuous_snd))).prodMk
      ((extendSites41_continuous x).comp (continuous_snd.comp continuous_snd)))

theorem disjointTorus41_embedding (hh : 0 < h) (m : ℝ) (x : Pair25) :
    IsClosedEmbedding (c.disjointTorus41 m x) := by
  apply (c.disjointTorus41_continuous hh m x).isClosedEmbedding
  intro p q hpq
  have he := (c.fullTorusEmbed41_eq_iff hh m x
    ((p.1,1),extendSites41 x p.2) ((q.1,1),extendSites41 x q.2)).mp hpq
  refine Prod.ext he.1 ?_
  funext k
  obtain ⟨j,hj⟩ := k.2
  simpa only [Pi.one_apply, one_mul, extendSites41_occupied] using he.2 j k.1 hj

theorem overlapTorus41_embedding (hh : 0 < h) (m : ℝ) {x : Pair25}
    (hoverlap : HadOverlap41 x) :
    IsClosedEmbedding (c.overlapTorus41 m x) := by
  apply (c.overlapTorus41_continuous hh m x).isClosedEmbedding
  intro p q hpq
  have he := (c.fullTorusEmbed41_eq_iff hh m x
    ((p.1,relativePhase41 p.2.1),extendSites41 x p.2.2)
    ((q.1,relativePhase41 q.2.1),extendSites41 x q.2.2)).mp hpq
  obtain ⟨k,h0,h1⟩ := hoverlap
  have hsite : extendSites41 x p.2.2 k = extendSites41 x q.2.2 k := by
    simpa only [relativePhase41, Matrix.cons_val_zero, one_mul] using he.2 0 k h0
  have hrelative : p.2.1 = q.2.1 := by
    have hm := he.2 1 k h1
    simp only [relativePhase41, Matrix.cons_val_one, Matrix.cons_val_zero, hsite] at hm
    exact mul_right_cancel hm
  refine Prod.ext he.1 (Prod.ext hrelative ?_)
  funext l
  obtain ⟨j,hj⟩ := l.2
  have hhj := he.2 j l.1 hj
  rw [hrelative] at hhj
  have hspace := mul_left_cancel hhj
  simpa only [extendSites41_occupied] using hspace

theorem disjointTorus41_range (hh : 0 < h) (m : ℝ) {x : Pair25} (hdisj : HadDisjoint41 x) :
    Set.range (c.disjointTorus41 m x) = Set.range (c.fullTorusEmbed41 m x) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    exact ⟨((p.1,1),extendSites41 x p.2),rfl⟩
  · rintro _ ⟨p,rfl⟩
    let z : EffectiveSites41 x := fun k => p.1.2 (siteRow41 x k.1) * p.2 k.1
    refine ⟨(p.1.1,z),?_⟩
    apply (c.fullTorusEmbed41_eq_iff hh m x ((p.1.1,1),extendSites41 x z) p).mpr
    refine ⟨rfl,?_⟩
    intro j k hk
    let i : OccupiedSites41 x := ⟨k,⟨j,hk⟩⟩
    change (1 : Circle) * extendSites41 x z i.1 = p.1.2 j * p.2 i.1
    rw [one_mul, extendSites41_occupied]
    exact congrArg (fun l => p.1.2 l * p.2 k) (siteRow41_eq hdisj hk)

theorem overlapTorus41_range (hh : 0 < h) (m : ℝ) (x : Pair25) :
    Set.range (c.overlapTorus41 m x) = Set.range (c.fullTorusEmbed41 m x) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    exact ⟨((p.1,relativePhase41 p.2.1),extendSites41 x p.2.2),rfl⟩
  · rintro _ ⟨p,rfl⟩
    let r : Circle := p.1.2 1 * (p.1.2 0)⁻¹
    let z : EffectiveSites41 x := fun k => p.1.2 0 * p.2 k.1
    refine ⟨(p.1.1,r,z),?_⟩
    apply (c.fullTorusEmbed41_eq_iff hh m x ((p.1.1,relativePhase41 r),extendSites41 x z) p).mpr
    refine ⟨rfl,?_⟩
    intro j k hk
    let i : OccupiedSites41 x := ⟨k,⟨j,hk⟩⟩
    change relativePhase41 r j * extendSites41 x z i.1 = p.1.2 j * p.2 i.1
    rw [extendSites41_occupied]
    fin_cases j
    · simp only [relativePhase41, Matrix.cons_val_zero, one_mul, z]
    · simp [relativePhase41, r, z, mul_assoc]

set_option maxHeartbeats 2000000 in
theorem disjointTorus41_equivariant (hh : 0 < h) (hm : 0 < m)
    {b : Frequency d} {x : Pair25} (hz : Shell40 m (b,x)) (hdisj : HadDisjoint41 x)
    (a : ℕ → ℝ) (w t : ℝ) (p : DisjointAngles41 d x) :
    c.fullTorusFlow41 hh m a w t (c.disjointTorus41 m x p) =
      c.disjointTorus41 m x (rotateDisjoint41 x Ω δ a w t p) := by
  unfold disjointTorus41
  rw [c.fullTorusEmbed41_equivariant hh hm hz]
  apply (c.fullTorusEmbed41_eq_iff hh m x _ _).mpr
  refine ⟨rfl,?_⟩
  intro j k hk
  let i : OccupiedSites41 x := ⟨k,⟨j,hk⟩⟩
  have hsite := extendSites41_occupied x p.2 i
  have hsite' := extendSites41_occupied x (rotateDisjoint41 x Ω δ a w t p).2 i
  change (Circle.exp (phaseRate41 δ j*t) * (1 : Circle)) *
      (Circle.exp ((w-a k)*t) * extendSites41 x p.2 i.1) =
    1 * extendSites41 x (rotateDisjoint41 x Ω δ a w t p).2 i.1
  rw [hsite,hsite',one_mul,mul_one]
  change Circle.exp (phaseRate41 δ j*t) * (Circle.exp ((w-a k)*t) * p.2 i) =
    Circle.exp ((w-a k+phaseRate41 δ (siteRow41 x k))*t) * p.2 i
  rw [siteRow41_eq hdisj hk, ← mul_assoc, ← Circle.exp_add]
  congr 2
  ring

set_option maxHeartbeats 2000000 in
theorem overlapTorus41_equivariant (hh : 0 < h) (hm : 0 < m)
    {b : Frequency d} {x : Pair25} (hz : Shell40 m (b,x))
    (a : ℕ → ℝ) (w t : ℝ) (p : OverlapAngles41 d x) :
    c.fullTorusFlow41 hh m a w t (c.overlapTorus41 m x p) =
      c.overlapTorus41 m x (rotateOverlap41 x Ω δ a w t p) := by
  unfold overlapTorus41
  rw [c.fullTorusEmbed41_equivariant hh hm hz]
  apply (c.fullTorusEmbed41_eq_iff hh m x _ _).mpr
  refine ⟨rfl,?_⟩
  intro j k hk
  let i : OccupiedSites41 x := ⟨k,⟨j,hk⟩⟩
  have hsite := extendSites41_occupied x p.2.2 i
  have hsite' := extendSites41_occupied x (rotateOverlap41 x Ω δ a w t p).2.2 i
  change (Circle.exp (phaseRate41 δ j*t) * relativePhase41 p.2.1 j) *
      (Circle.exp ((w-a k)*t) * extendSites41 x p.2.2 i.1) =
    relativePhase41 (rotateOverlap41 x Ω δ a w t p).2.1 j *
      extendSites41 x (rotateOverlap41 x Ω δ a w t p).2.2 i.1
  rw [hsite,hsite']
  fin_cases j
  · simp only [relativePhase41, Matrix.cons_val_zero, mul_one, one_mul, rotateOverlap41]
    change Circle.exp (phaseRate41 δ 0*t) * (Circle.exp ((w-a k)*t) * p.2.2 i) =
      Circle.exp ((w-a k+phaseRate41 δ 0)*t) * p.2.2 i
    rw [← mul_assoc, ← Circle.exp_add]
    congr 2
    ring
  · simp only [relativePhase41, Matrix.cons_val_one, Matrix.cons_val_zero, rotateOverlap41]
    have he : Circle.exp (phaseRate41 δ 1*t) * Circle.exp ((w-a k)*t) =
        Circle.exp ((phaseRate41 δ 1-phaseRate41 δ 0)*t) *
          Circle.exp ((w-a k+phaseRate41 δ 0)*t) := by
      rw [← Circle.exp_add, ← Circle.exp_add]
      congr 1
      ring
    calc
      _ = (Circle.exp (phaseRate41 δ 1*t) * Circle.exp ((w-a k)*t)) *
          (p.2.1 * p.2.2 i) := by ac_rfl
      _ = _ := by rw [he]; ac_rfl

end Chain40
end KAMDrift.MatrixNF

