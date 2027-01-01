import ChartHomeo
import WindingFamily

/-! A fixed target formulated without an auxiliary frequency, a chain,
or a frequency-selection parameter. The map is periodic in the lifted
angle. Its restriction to the shell solves the original dynamics. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite KAMWinding Topology

variable {d : ℕ} {Ω : Frequency d} {δ τ γ γ₀ h e μ m ε : ℝ}
    {f : Frequency d → ℝ}

theorem hadPhase41_mul (x : Pair25) (p q : Ang25 2) :
    hadPhase41 (hadPhase41 x p) q = hadPhase41 x (p*q) := by
  unfold hadPhase41
  rw [had40_inv]
  apply congrArg had40
  funext j
  simp only [phaseState41,Pi.mul_apply,Circle.coe_mul,smul_smul]
  rw [mul_comm]

theorem hadPhase41_joint :
    Continuous (fun z : Pair25 × Ang25 2 => hadPhase41 z.1 z.2) := by
  change Continuous (had40L ∘ fun z : Pair25 × Ang25 2 => phaseState41 (had40 z.1) z.2)
  apply had40L.continuous.comp
  apply continuous_pi
  intro j
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have hj : Continuous (fun z : Pair25 × Ang25 2 => z.2 j) :=
    (continuous_apply j).comp continuous_snd
  exact (hc.comp hj).smul ((continuous_apply j).comp (had40L.continuous.comp continuous_fst))

def windingPhase41 (k : Mode d) (b : Frequency d) : Ang25 2 :=
  windingFactor k 1 (base25 b)

theorem windingPhase41_continuous (k : Mode d) : Continuous (windingPhase41 k) :=
  continuous_pi fun j => (windingFactor_cont k 1 j).comp base25_continuous41

set_option maxHeartbeats 1200000 in
theorem windingMap_continuous {P : Frequency d → Ang25 2} (hP : Continuous P) :
    Continuous (fun z : Point40 d => (z.1,hadPhase41 z.2 (P z.1))) := by
  apply Continuous.prodMk continuous_fst
  have hi : Continuous (fun z : Point40 d => (z.2,P z.1)) :=
    continuous_snd.prodMk (hP.comp continuous_fst)
  change Continuous ((fun z : Pair25 × Ang25 2 => hadPhase41 z.1 z.2) ∘
    fun z : Point40 d => (z.2,P z.1))
  exact hadPhase41_joint.comp hi

/-- Opposite integral characters act on the entire state, not just on
a chosen embedded torus. -/
def windingLift41 (k : Mode d) : Point40 d ≃ₜ Point40 d where
  toFun z := (z.1,hadPhase41 z.2 (windingPhase41 k z.1))
  invFun z := (z.1,hadPhase41 z.2 (windingPhase41 k z.1)⁻¹)
  left_inv := by
    rintro ⟨b,x⟩
    change (b,hadPhase41 (hadPhase41 x _) _) = (b,x)
    rw [hadPhase41_mul,mul_inv_cancel,hadPhase_one41]
  right_inv := by
    rintro ⟨b,x⟩
    change (b,hadPhase41 (hadPhase41 x _) _) = (b,x)
    rw [hadPhase41_mul,inv_mul_cancel,hadPhase_one41]
  continuous_toFun := windingMap_continuous (windingPhase41_continuous k)
  continuous_invFun := windingMap_continuous (P := fun b => (windingPhase41 k b)⁻¹)
    (windingPhase41_continuous k).inv

theorem windingLift41_shell (k : Mode d) (z : Point40 d) :
    Shell40 m (windingLift41 k z) ↔ Shell40 m z := by
  rcases z with ⟨b,x⟩
  change Shell40 m (b,hadPhase41 x (windingPhase41 k b)) ↔ Shell40 m (b,x)
  constructor
  · intro hz
    have he := hz.hadPhase_mem41 (windingPhase41 k b)⁻¹ b
    rwa [hadPhase41_mul,mul_inv_cancel,hadPhase_one41] at he
  · intro hz
    exact hz.hadPhase_mem41 _ _

theorem windingLift41_conjugacy (k : Mode d) (hk : τ = δ + 2 * mode k Ω)
    (hm : 0 < m) {z : Point40 d} (hz : Shell40 m z) (t : ℝ) :
    windingLift41 k (normalFlow41 Ω m δ t z) =
      normalFlow41 Ω m τ t (windingLift41 k z) := by
  rcases z with ⟨b,x⟩
  refine Prod.ext rfl ?_
  change hadPhase41 (free41 m δ x t) (windingPhase41 k (angle41 Ω b t)) =
    free41 m τ (hadPhase41 x (windingPhase41 k b)) t
  have ht := hz.free_hadPhase41 hm δ t 1
  rw [hadPhase_one41] at ht
  rw [ht,hadPhase41_mul,hz.free_hadPhase41 hm]
  apply congrArg (hadPhase41 x)
  have H := congrArg Prod.snd (windingHomeomorph41_conjugacy Ω k 1 hk t (base25 b,1))
  change rot25 (phaseRate41 δ) 1 t * windingFactor k 1 (rot25 Ω (base25 b) t) =
    rot25 (phaseRate41 τ) (1 * windingPhase41 k b) t at H
  rw [one_mul,rot25_base] at H
  exact H

def GapOrbit41 (Ω : Frequency d) (m ε : ℝ) (f : Frequency d → ℝ)
    (z : Point40 d) (y : ℝ → Point40 d) : Prop :=
  y 0 = z ∧
  (∀ t, Shell40 m (y t)) ∧
  (∀ t, HasDerivAt y (Ω,target41 m ε f (y t).1 (y t).2) t) ∧
  ∀ u : ℝ → Point40 d, u 0 = z →
    (∀ t, HasDerivAt u (Ω,target41 m ε f (u t).1 (u t).2) t) → u = y

/-- An intrinsic statement about the bare reduced Hamiltonian.
The chart is defined and invertible on the product space. All assertions
about solving the evolution equation are restricted to the given shell. -/
def FixedGap41 (Ω : Frequency d) (δ m ε : ℝ) (f : Frequency d → ℝ) : Prop :=
  0 < m ∧ ∃ U : Point40 d ≃ₜ Point40 d,
    (∀ z, (U z).1 = z.1) ∧
    (∀ a b : Frequency d, base25 a = base25 b → ∀ x, (U (a,x)).2 = (U (b,x)).2) ∧
    (∀ z, Shell40 m (U z) ↔ Shell40 m z) ∧
    (∀ {b x}, Shell40 m (b,x) → HasFDerivAt (fun y => seedEnergy40 ε f (b,y)/4)
      (pairing21 ((-Complex.I) • target41 m ε f b x)) x) ∧
    ∀ z, Shell40 m z →
      GapOrbit41 Ω m ε f z (fun s => U (normalFlow41 Ω m δ s (U.symm z)))

variable {c : Chain40 Ω τ γ γ₀ h e} {hh : 0 < h}

theorem Return41.fixed_gap_of_shift (H : Return41 c hh μ m ε f) (k : Mode d)
    (hk : τ = δ + 2 * mode k Ω) : FixedGap41 Ω δ m ε f := by
  let U := (windingLift41 k).trans (c.chartHomeo41 hh m)
  have hs (z) : Shell40 m (U z) ↔ Shell40 m z :=
    (c.chart41_shell hh).trans (windingLift41_shell k z)
  refine ⟨H.original.pos,U,fun _ => rfl,?_,hs,H.reduced.hamiltonian,?_⟩
  · intro a b hab x
    change c.limit41 m a (hadPhase41 x (windingPhase41 k a)) =
      c.limit41 m b (hadPhase41 x (windingPhase41 k b))
    rw [c.limit41_periodic m hab,windingPhase41,windingPhase41,hab]
  · intro z hz
    have hx : Shell40 m (U.symm z) := (hs _).mp (by rwa [U.apply_symm_apply])
    have he : (fun s => U (normalFlow41 Ω m δ s (U.symm z))) =
        fun s => c.perturbed41 hh m s z := by
      funext s
      change c.chart41 m (windingLift41 k (normalFlow41 Ω m δ s (U.symm z))) = _
      rw [windingLift41_conjugacy k hk H.original.pos hx,← H.reduced.conjugacy]
      change c.perturbed41 hh m s (U (U.symm z)) = _
      rw [U.apply_symm_apply]
    rw [he]
    exact ⟨H.reduced.time_zero _,H.reduced.shell hz,H.reduced.velocity hz,
      fun _ hu hv => H.unique hz hu hv⟩

theorem WindingReturn41.fixed_gap {hh : 0 < h} {B : ℝ} {g : Frequency 2 → ℝ} {n : ℕ}
    (H : WindingReturn41 hh B ε g n m) : FixedGap41 silver40 (1/2) m ε g := by
  obtain ⟨c',H',_,_⟩ := H
  obtain ⟨k,hk⟩ := pellLabel_winding n
  exact H'.fixed_gap_of_shift k hk

/-- Every shell admits a periodic homeomorphism taking the SAME prescribed
constant-gap flow to the actual reduced Hamiltonian flow for all real times. -/
theorem Wiener40.infinite_fixed_gap {B : ℝ} {g : Frequency 2 → ℝ}
    (hg : Wiener40 (2*h) g B) (hp : 0 < h) (hε : |ε| ≤ windingRadius h B) :
    ∃ m : ℕ → ℝ, Function.Injective m ∧
      ∀ n, FixedGap41 silver40 (1/2) (m n) ε g := by
  obtain ⟨m,hi,hm⟩ := hg.winding_family hp hε
  exact ⟨m,hi,fun n => (hm n).2.fixed_gap⟩

theorem double40_infinite_fixed_gap (hp : 0 < h)
    (hε : |ε| ≤ windingRadius h (Real.exp (4*h))) :
    ∃ m : ℕ → ℝ, Function.Injective m ∧
      ∀ n, FixedGap41 silver40 (1/2) (m n) ε double40_wave :=
  (double40_wiener hp).infinite_fixed_gap hp hε

end KAMDrift.MatrixNF

