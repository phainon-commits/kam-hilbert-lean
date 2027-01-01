import LabelSpectrum
import LabelSelection

/-! For any given base orbit and any prescribed gap, the other gaps
obtainable at the same shell lie in one countable set. No smallness
is required of the changes of variables in this comparison. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Topology Set

variable {d : ℕ} {Ω : Frequency d} {δ τ m ε : ℝ} {f : Frequency d → ℝ}

def GapChart41 (U : Point40 d ≃ₜ Point40 d) : Prop :=
  (∀ z, (U z).1 = z.1) ∧
  ∀ a b : Frequency d, base25 a = base25 b → ∀ x, (U (a,x)).2 = (U (b,x)).2

theorem GapChart41.form {U : Point40 d ≃ₜ Point40 d} (H : GapChart41 U)
    (a : Frequency d) (x : Pair25) : U (a,x) = (a,(U (a,x)).2) :=
  Prod.ext (H.1 _) rfl

theorem GapChart41.symm {U : Point40 d ≃ₜ Point40 d} (H : GapChart41 U) :
    GapChart41 U.symm := by
  have hfst (z : Point40 d) : (U.symm z).1 = z.1 :=
    (H.1 (U.symm z)).symm.trans (congrArg Prod.fst (U.apply_symm_apply z))
  have he (a : Frequency d) (x : Pair25) :
      U (a,(U.symm (a,x)).2) = (a,x) := by
    have h : (a,(U.symm (a,x)).2) = U.symm (a,x) := Prod.ext (hfst (a,x)).symm rfl
    rw [h,U.apply_symm_apply]
  refine ⟨hfst,?_⟩
  intro a b hab x
  have hb := congrArg Prod.snd (he b x)
  have h : U (a,(U.symm (b,x)).2) = (a,x) :=
    Prod.ext (H.1 _) ((H.2 a b hab _).trans hb)
  have ha := congrArg Prod.snd (U.injective ((he a x).trans h.symm))
  exact ha

theorem GapChart41.trans {U V : Point40 d ≃ₜ Point40 d}
    (H : GapChart41 U) (G : GapChart41 V) : GapChart41 (U.trans V) := by
  refine ⟨fun z => (G.1 (U z)).trans (H.1 z),?_⟩
  intro a b hab x
  change (V (U (a,x))).2 = (V (U (b,x))).2
  rw [H.form a x,H.form b x,H.2 a b hab]
  exact G.2 a b hab _

def gapLift41 (q : Ang25 d) : Frequency d := Function.surjInv (baseCircle19_surj d) q

theorem GapChart41.descend {U : Point40 d ≃ₜ Point40 d} (H : GapChart41 U)
    (b : Frequency d) (x : Pair25) :
    (U (gapLift41 (base25 b),x)).2 = (U (b,x)).2 :=
  H.2 _ _ (Function.surjInv_eq (baseCircle19_surj d) (base25 b)) x

theorem GapChart41.continuous {U : Point40 d ≃ₜ Point40 d} (H : GapChart41 U) :
    Continuous (fun z : Ang25 d × Pair25 => (U (gapLift41 z.1,z.2)).2) := by
  have hq : IsOpenQuotientMap (Prod.map (@base25 d) (id : Pair25 → Pair25)) :=
    (baseCircle19_quotient d).prodMap IsOpenQuotientMap.id
  apply hq.continuous_comp_iff.mp
  change Continuous (fun z : Point40 d => (U (gapLift41 (base25 z.1),z.2)).2)
  simp_rw [H.descend]
  exact continuous_snd.comp U.continuous

theorem FixedGap41.transition (A : FixedGap41 Ω δ m ε f) (B : FixedGap41 Ω τ m ε f) :
    ∃ T : Point40 d ≃ₜ Point40 d, GapChart41 T ∧
      ∀ z, Shell40 m z → Shell40 m (T z) ∧
        ∀ t : ℝ, T (normalFlow41 Ω m δ t z) = normalFlow41 Ω m τ t (T z) := by
  obtain ⟨_,U,hu,pu,su,_,au⟩ := A
  obtain ⟨_,V,hv,pv,sv,_,av⟩ := B
  have hU : GapChart41 U := ⟨hu,pu⟩
  have hV : GapChart41 V := ⟨hv,pv⟩
  refine ⟨U.trans V.symm,hU.trans hV.symm,?_⟩
  intro z hz
  have hw := (su z).mpr hz
  refine ⟨(sv (V.symm (U z))).mp (by rwa [V.apply_symm_apply]),?_⟩
  intro t
  have a := au (U z) hw
  have b := av (U z) hw
  have he := congrFun (a.2.2.2 _ b.1 b.2.2.1) t
  change V (normalFlow41 Ω m τ t (V.symm (U z))) =
    U (normalFlow41 Ω m δ t (U.symm (U z))) at he
  rw [U.symm_apply_apply] at he
  exact (congrArg V.symm he.symm).trans (V.symm_apply_apply _)

def gapSample41 (Ω : Frequency d) (δ t : ℝ) : Ang25 d × Ang25 2 :=
  (base25 (angle41 Ω 0 t),rot25 (phaseRate41 δ) 1 t)

def gapSpectrum41 (Ω : Frequency d) (δ : ℝ) := {τ : ℝ |
  ∃ F : C(Ang25 d × Ang25 2,ℂ), ∀ t : ℝ,
    F (gapSample41 Ω δ t) = (Circle.exp (-τ/2*t) : ℂ)}

theorem gapSpectrum41_countable (Ω : Frequency d) (δ : ℝ) :
    (gapSpectrum41 Ω δ).Countable :=
  compact_label_countable (gapSample41 Ω δ)

theorem FixedGap41.spectrum (A : FixedGap41 Ω δ m ε f) (B : FixedGap41 Ω τ m ε f) :
    τ ∈ gapSpectrum41 Ω δ := by
  obtain ⟨T,hT,ht⟩ := A.transition B
  obtain ⟨x,hx⟩ := shell40_nonempty A.1 (0 : Frequency d)
  obtain ⟨hy,he⟩ := ht (0,x) hx
  let y := (T (0,x)).2
  let F (z : Ang25 d × Ang25 2) :=
    labelCoord m y 0 (T (gapLift41 z.1,hadPhase41 x z.2)).2
  have hc : Continuous F :=
    (labelCoord m y 0).continuous.comp (hT.continuous.comp
      (continuous_fst.prodMk ((hadPhase_continuous41 x).comp continuous_snd)))
  refine ⟨⟨F,hc⟩,?_⟩
  intro t
  change labelCoord m y 0
    (T (gapLift41 (base25 (angle41 Ω 0 t)),hadPhase41 x (rot25 (phaseRate41 δ) 1 t))).2 = _
  have h₁ := hx.free_hadPhase41 A.1 δ t 1
  rw [hadPhase_one41] at h₁
  rw [hT.descend,← h₁]
  change labelCoord m y 0 (T (normalFlow41 Ω m δ t (0,x))).2 = _
  rw [he]
  change labelCoord m y 0 (free41 m τ y t) = _
  have hy' : Shell40 m ((T (0,x)).1,y) := hy
  have h₂ := hy'.free_hadPhase41 A.1 τ t 1
  rw [hadPhase_one41] at h₂
  rw [h₂,labelCoord_hadPhase,hy'.labelCoord_zero A.1,mul_one,rot25,Pi.one_apply,mul_one]
  rfl

/-- Among all tracked shells, at most countably many realize a second,
prescribed gap through an arbitrary periodic homeomorphism. -/
theorem tracked_fixed_countable (Ω : Frequency d) (δ ε : ℝ) (f : Frequency d → ℝ) :
    Set.Countable {m : ℝ | (∃ x, TrackedMass41 Ω x m ε f) ∧ FixedGap41 Ω δ m ε f} := by
  classical
  let M (x : ℝ) := Classical.epsilon (fun n : ℝ => TrackedMass41 Ω x n ε f)
  refine ((gapSpectrum41_countable Ω δ).image M).mono ?_
  rintro m ⟨⟨x,H⟩,G⟩
  have hm : TrackedMass41 Ω x (M x) ε f :=
    Classical.epsilon_spec (show ∃ n : ℝ, TrackedMass41 Ω x n ε f from ⟨m,H⟩)
  exact ⟨x,G.spectrum H.fixed,hm.unique_mass H⟩

end KAMDrift.MatrixNF
