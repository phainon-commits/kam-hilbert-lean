import Base32.Part15

/- KAMLip.Section -/
section

/-! The scalar parameter is the squared radius. The section estimate is for
each retained frequency and each occupied level, without any demand for
continuous eigenvector selection across different base frequencies. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {v : Fin m → V} {α β R : Fin m → ℝ}

open MeasureTheory
open scoped ENNReal
variable {γ t κ δ ξ : ℝ}

/-- A quantitative family of Diophantine rotation tori on an action interval. -/
def Section19 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (r ξ κ δ t u w : ℝ) :=
  ∃ J : Set ℝ, J ⊆ Set.Icc u w ∧ IsCompact J ∧ 0 < volume J ∧
    volume (Set.Icc u w \ J) ≤ ENNReal.ofReal (actionCost19 d t κ δ) ∧
    ∀ I ∈ J, Free18 (Fin.cons (ξ+κ*I) ω) δ t ∧
      ∃ Z : Angles19 d → Angles19 1 → V, Analytic19 Z r ∧
        Torus19 ω a P (fun e => κ*e) (fun _ => Real.sqrt I) (fun _ => ξ+κ*I) Z

theorem Circles19.actions (h : Circles19 ω a P r ξ)
    (ht : (d:ℝ)+1 < t) (hw : Free18 ω γ t) (hδ : 0 < δ) (hle : δ ≤ γ)
    (hk : κ ≠ 0) {u w : ℝ} (hu : 0 < u) (hw' : actionCost19 d t κ δ < w-u) :
    Section19 ω a P r ξ κ δ t u w := by
  obtain ⟨J,hJ,hc,hf,hl,hp⟩ := action19 ht hw hδ hle ξ hk u w
  refine ⟨J,hJ,hc,hp hw',hl,fun I hI => ⟨hf I hI,?_⟩⟩
  have hi := hu.trans_le (hJ hI).1
  obtain ⟨Z,hz,hZ⟩ := h (Real.sqrt I) (Real.sqrt_pos.mpr hi)
  refine ⟨Z,hz,?_⟩
  simpa only [Real.sq_sqrt hi.le] using hZ κ

def Occupied19 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (r M γ t : ℝ) :=
  ∀ i : ℕ, ∃ ξ : ℝ, |ξ + a i| ≤ 4*M ∧ Circles19 ω a P r ξ ∧
    ∀ κ : ℝ, κ ≠ 0 →
      {R : ℝ | 0 < R ∧ ¬ JointFree19 ω (ξ+κ*R^2)}.Countable ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ γ → ∀ u w : ℝ, 0 < u → actionCost19 d t κ δ < w-u →
        Section19 ω a P r ξ κ δ t u w

variable {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
variable {F : Frequency d → MatrixData d} {D : Frequency d → HS}
variable {G Q : Frequency d → Point d → V →L[ℂ] V}
variable {ρ τ M b L : ℝ}

theorem Family19.occupied (h : Family19 S A φ F D G Q ρ γ τ M b c L)
    (hx : ω ∈ S) (ht : (d:ℝ)+1 < t) (hg : 0 < γ) (hw : Free18 ω γ t) :
    Occupied19 ω (A ω ∘ φ) (synth (F ω)) (ρ/2) M γ t := by
  intro i
  obtain ⟨x,hx',hc⟩ := h.circles hx i
  exact ⟨x,hx',hc,fun _ hk => ⟨countable_bad19 hg hw x hk,
    fun _ hd hd' _ _ hu hw' => hc.actions ht hw hd hd' hk hu hw'⟩⟩

end KAMDrift.MatrixNF

end
end

/- KAMLip.Result -/
section

/-! One choice of base set and conjugacy for all retained levels, radii
and spin laws. Joint Diophantine action sets are fibrewise. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F F' : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

variable {S : Set (Frequency d)} {t b c L : ℝ}
variable {B : Frequency d → HS} {T Q : Frequency d → Point d → V →L[ℂ] V}

structure Result19 (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ)
    (φ : ℕ → ℕ) (f : Frequency d → MatrixData d)
    (B : Frequency d → HS) (T Q : Frequency d → Point d → V →L[ℂ] V)
    (ρ γ τ M b c L t : ℝ) : Prop where
  family : Family19 S A φ f B T Q ρ γ τ M b c L
  free : ∀ x ∈ S, Free18 x γ t
  tori : ∀ x ∈ S, ∀ m : ℕ, ∀ i : Fin m → ℕ, Function.Injective (φ ∘ i) →
    Supports19 x (A x ∘ φ) (synth (f x)) (B x) (ρ/2) i
  actions : ∀ x ∈ S, Occupied19 x (A x ∘ φ) (synth (f x)) (ρ/2) M γ t

theorem Family19.result (h : Family19 S A φ f B T Q ρ γ τ M b c L)
    (ha : ∀ x ∈ S, Function.Injective (A x))
    (ht : (d:ℝ)+1 < t) (hg : 0 < γ) (hw : ∀ x ∈ S, Free18 x γ t) :
    Result19 S A φ f B T Q ρ γ τ M b c L t :=
  ⟨h,hw,fun x hx _ i hi => h.supports hx i ((ha x hx).comp hi),
    fun x hx => h.occupied hx ht hg (hw x hx)⟩

/-- An admissible Diophantine constant in every nonempty positive action
interval. Its choice works simultaneously as a bound for all levels. -/
theorem action_delta19 {κ u w : ℝ} (d : ℕ) (t : ℝ) (hg : 0 < γ)
    (h : u < w) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧ actionCost19 d t κ δ < w-u := by
  let C := actionCost19 d t κ 1
  have hc : 0 ≤ C := actionCost19_nonneg d t κ zero_le_one
  have hp : 0 < C+1 := by positivity
  let δ := min γ ((w-u)/(C+1))
  have hd : 0 < δ := lt_min hg (div_pos (sub_pos.mpr h) hp)
  have hb : δ * (C+1) ≤ w-u := (le_div_iff₀ hp).mp (min_le_right _ _)
  have he : actionCost19 d t κ δ = δ*C := by unfold C actionCost19; ring
  exact ⟨δ,hd,min_le_left _ _,by rw [he]; linarith only [hb,hd]⟩

open MeasureTheory
open scoped ENNReal
variable {D : ℝ} {W₀ : Set (Frequency (n+1))} {a₀ : Frequency (n+1) → ℕ → ℝ}
  {f₀ : Frequency (n+1) → MatrixData (n+1)}

theorem radial_kam19 (hD : 0 ≤ D) (ht : (n:ℝ)+2 < t) (hτ : 13*t ≤ τ)
    (hg : 0 < γ) (hγ : γ ≤ 1/5)
    (hc : IsCompact W₀) (hb : ∀ x ∈ W₀, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (80*pairCost n D t * γ) < volume W₀)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ τ * γ^2)
    (h : Seed19 W₀ a₀ f₀ ρ M (γ^2/1024)) (φ : ℕ → ℕ) :
    ∃ S, Large W₀ S (80*pairCost n D t * γ) ∧
      ∃ B T Q, Result19 S a₀ φ f₀ B T Q ρ γ τ M (5*γ^2/512) (γ/128) (uniform19 ρ τ) t := by
  obtain ⟨S,hS,hx,B,T,Q,H⟩ := classical19 hD ht hτ hg hγ hc hb hv hr hm hs h φ
  exact ⟨S,hS,B,T,Q,H.result (fun _ hy => (h.distinct (hS.sub hy)).no_collision)
    (by push_cast; linarith) hg hx⟩

end KAMDrift.MatrixNF

end
end

/- KAMLip.Example -/
section

/-! Two incommensurate forcing angles, nonzero infinite-rank perturbations,
arbitrarily many internal circles, and infinite multiplicity at each occupied
level of a general reference profile. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
variable {ρ ε γ t : ℝ} {a : ℕ → ℝ}

def sites19 (m : ℕ) (j : Fin m) := Nat.pair j.val 0

theorem sites19_inj (m : ℕ) : Function.Injective (repeats18 ∘ sites19 m) := by
  intro i j h
  simp only [Function.comp_apply,repeats18,sites19,Nat.unpair_pair] at h
  exact Fin.ext h

theorem repeat19 (a : ℕ → ℝ) (i : ℕ) :
    Set.Infinite {j | (a ∘ repeats18) j = a i} := by
  have hi : Function.Injective (Nat.pair i) :=
    fun _ _ h => (Nat.pair_eq_pair.mp h).2
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨j,rfl⟩
  change a (Nat.unpair (Nat.pair i j)).1 = a i
  rw [Nat.unpair_pair]

theorem model19 (ha : Growth19 a) (ht : 3 < t) (hg : 0 < γ) (hγ : γ ≤ maxGamma t)
    (hr : 0 < ρ) (he : 0 < ε) (hs : ε ≤ maxAmplitude18 ρ γ (13*t)) :
    (∀ i, Set.Infinite {j | (a ∘ repeats18) j = a i}) ∧
    (∀ θ, ¬ Module.Finite ℂ (LinearMap.range (mv (synth (forcing ε) (lift θ))).toLinearMap)) ∧
    ∃ S, Large box S (80*pairCost 1 1 t * γ) ∧
      (∀ ω ∈ S, Incommensurate ω ∧ ∀ θ : Frequency 2, ∀ T : ℝ, T ≠ 0 →
        ¬ Function.Periodic (fun s : ℝ => synth (forcing ε) (lift (θ + s • ω))) T) ∧
      ∃ B T Q, let r := (ε / maxAmplitude18 ρ γ (13*t))^2/1024
      Result19 S (fun _ => a) repeats18 (fun _ => forcing ε) B T Q
        ρ γ (13*t) (mass ρ ε) (10*r) (16*Ladder.autoCost ρ γ (13*t) (mass ρ ε))
          (lipCost19 ρ γ (13*t) (mass ρ ε) r) t ∧
      ∀ ω ∈ S, ∀ m, Supports19 ω (a ∘ repeats18) (synth (forcing ε)) (B ω) (ρ/2)
        (sites19 m) := by
  obtain ⟨h1,hv⟩ := box_reserve18 hg hγ
  have s := scaled18 hr (by linarith : 0 ≤ 13*t) hg (by linarith) he hs
  let r := (ε / maxAmplitude18 ρ γ (13*t))^2/1024
  have h : Seed19 box (fun _ => a) (fun _ => forcing ε) ρ (mass ρ ε) r := by
    refine ⟨⟨a,ha,fun _ _ _ => by simp⟩,?_,fun _ _ => small ρ he,?_⟩
    · intro _ _ _ _ _
      rw [sub_self,abs_zero]
      positivity
    intro _ _ _ _
    rw [sub_self]
    simpa [size] using (mul_nonneg (show 0 ≤ r from s.rate) (norm_nonneg _))
  have hb (x : Frequency 2) (hx : x ∈ box) (j : Fin 2) : |x j| ≤ 1 := by
    rw [box,Metric.mem_closedBall,dist_zero_right] at hx
    exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x j).trans hx)
  obtain ⟨S,hS,hf,B,T,Q,H⟩ := lipschitz_kam19 (n:=1) zero_le_one
    (by norm_num; exact ht) le_rfl h1 (isCompact_closedBall _ _) hb hv s h repeats18
  have J := H.result (fun _ hy => (h.distinct (hS.sub hy)).no_collision)
    (t:=t) (by norm_num; exact ht) hg hf
  refine ⟨repeat19 a,rank he,S,hS,fun ω hω => ?_,B,T,Q,J,
    fun ω hω m => J.tori ω hω m (sites19 m) (sites19_inj m)⟩
  have hI := free_incommensurate18 hg (hf ω hω)
  exact ⟨hI,fun θ _ hT => aperiodic18 hI he θ hT⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMTwist.Field -/
section

/-! Phase-independent modal interactions on the infinite Hilbert space. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {v : Fin m → V} {α β R : Fin m → ℝ}

def amps20 (v : Fin m → V) (u : V) : Frequency m := fun j => ‖⟪v j,u⟫_ℂ‖^2

def force20 (v : Fin m → V) (f : Frequency m → Frequency m) (u : V) : V :=
  ∑ j, (symbol (f (amps20 v u) j) * ⟪v j,u⟫_ℂ) • v j

def Driven20 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS) (z : Point d)
    (Y : ℝ → Fin m → V) (f : Frequency m → Frequency m) (u : ℝ → V) : Prop :=
  Continuous u ∧ ∀ t i, HasDerivAt (fun s => u s i)
    (mv (P (path ω z t)) (u t) i - symbol (a i) * u t i + force20 (Y t) f (u t) i) t

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Evolve -/
section

/-! Projecting a coordinate solution against a moving linear frame. Removing the
diagonal oscillation first avoids differentiating an unbounded generator in norm. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

/-- An orthonormal frame transported by the skew linear evolution. -/
structure Moving20 {d m : ℕ} (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (z : Point d) (Y : ℝ → Fin m → V) : Prop where
  on : ∀ t, Orthonormal ℂ (Y t)
  motion : ∀ j, IsTrajectory ω a P z (fun s => Y s j)
  cont : Continuous (fun s => P (path ω z s))
  skew : ∀ t i j, star (P (path ω z t) (j,i)) = -P (path ω z t) (i,j)

variable {d m : ℕ} {ω : Frequency d} {a : ℕ → ℝ} {P : Point d → HS} {z : Point d}
variable {Y : ℝ → Fin m → V} {f : Frequency m → Frequency m}
variable {u v w E : ℝ → V} {x : V}

/-- The skew terms cancel in the derivative of a mixed inner product. -/
theorem Moving20.pair_deriv (H : Moving20 ω a P z Y)
    (hw : IsTrajectory ω a P z w) (hu : Forced ω a P z u E) (t : ℝ) :
    HasDerivAt (fun s => ⟪w s,u s⟫_ℂ) ⟪w t,E t⟫_ℂ t := by
  have hc : Continuous (fun s => mv (P (path ω z s)) (w s)) :=
    (mv.continuous.comp H.cont).clm_apply hw.1
  have hd : Continuous (fun s => mv (P (path ω z s)) (u s) + E s) :=
    ((mv.continuous.comp H.cont).clm_apply hu.cont).add hu.source
  have hi (s : ℝ) (b c : V) : ⟪rotateR a (-s) b,rotateR a (-s) c⟫_ℂ = ⟪b,c⟫_ℂ :=
    (freeUnitary a (-s)).inner_map_map b c
  have he := HasDerivAt.inner ℂ (movingFrame a hc hw.2 t) (movingFrame a hd hu.deriv t)
  simp only [hi,inner_add_right,mv_skew_inner (H.skew t)] at he
  convert! he using 1
  abel

theorem Moving20.pair (H : Moving20 ω a P z Y)
    (hw : IsTrajectory ω a P z w) (hu : IsTrajectory ω a P z u) (t : ℝ) :
    ⟪w t,u t⟫_ℂ = ⟪w 0,u 0⟫_ℂ := by
  have h : Forced ω a P z u (fun _ => 0) :=
    ⟨hu.1,continuous_const,fun s i => by simpa only [add_zero] using hu.2 s i⟩
  have hd (s : ℝ) : HasDerivAt (fun r => ⟪w r,u r⟫_ℂ) 0 s := by
    simpa only [inner_zero_right] using H.pair_deriv hw h s
  exact is_const_of_deriv_eq_zero (f := fun r => ⟪w r,u r⟫_ℂ)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

theorem Driven20.forced (hu : Driven20 ω a P z Y f u)
    (H : Moving20 ω a P z Y) (hf : Continuous f) :
    Forced ω a P z u (fun s => force20 (Y s) f (u s)) := by
  have hc (j : Fin m) : Continuous (fun s => ⟪Y s j,u s⟫_ℂ) :=
    (H.motion j).1.inner hu.1
  have ha : Continuous (fun s => amps20 (Y s) (u s)) :=
    continuous_pi fun j => (hc j).norm.pow 2
  refine ⟨hu.1,?_,fun t i => ?_⟩
  · unfold force20
    apply continuous_finsetSum
    intro j _
    have hj : Continuous (fun s => f (amps20 (Y s) (u s)) j) :=
      (continuous_apply j).comp (hf.comp ha)
    exact ((continuous_const.mul (Complex.continuous_ofReal.comp hj)).mul (hc j)).smul
      (H.motion j).1
  · simp only [lp.coeFn_add,Pi.add_apply]
    convert! hu.2 t i using 1
    abel

theorem Driven20.project (hu : Driven20 ω a P z Y f u)
    (H : Moving20 ω a P z Y) (hf : Continuous f) (t : ℝ) (j : Fin m) :
    HasDerivAt (fun s => ⟪Y s j,u s⟫_ℂ)
      (symbol (f (amps20 (Y t) (u t)) j) * ⟪Y t j,u t⟫_ℂ) t := by
  have h := H.pair_deriv (H.motion j) (hu.forced H hf) t
  rw [force20,(H.on t).inner_right_fintype] at h
  exact h

private theorem pure_phase_norm20 {c : ℝ → ℂ} {b : ℝ → ℝ}
    (h : ∀ t, HasDerivAt c (symbol (b t) * c t) t) (t : ℝ) : ‖c t‖^2 = ‖c 0‖^2 := by
  have hd (s : ℝ) : HasDerivAt (fun r => ⟪c r,c r⟫_ℂ) 0 s := by
    have e := HasDerivAt.inner ℂ (h s) (h s)
    convert! e using 1
    rw [← smul_eq_mul (symbol (b s)) (c s),inner_smul_left,inner_smul_right,symbol,map_mul,
      Complex.conj_I,Complex.conj_ofReal]
    ring
  have he := is_const_of_deriv_eq_zero (f := fun r => ⟪c r,c r⟫_ℂ)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at he
  exact_mod_cast he

/-- Every modal action is constant, even for solutions given only by site derivatives. -/
theorem Driven20.conserved (hu : Driven20 ω a P z Y f u)
    (H : Moving20 ω a P z Y) (hf : Continuous f) (t : ℝ) :
    amps20 (Y t) (u t) = amps20 (Y 0) (u 0) := by
  funext j
  exact pure_phase_norm20 (c := fun s => ⟪Y s j,u s⟫_ℂ)
    (b := fun s => f (amps20 (Y s) (u s)) j) (fun s => hu.project H hf s j) t

theorem phase_deriv20 (b t : ℝ) :
    HasDerivAt (fun s => Complex.exp (symbol (b*s)))
      (Complex.exp (symbol (b*t)) * symbol b) t := by
  have h : HasDerivAt (fun s => b*s) b t := by simpa using (hasDerivAt_id' t).const_mul b
  exact (h.ofReal_comp.const_mul Complex.I).cexp

/-- Once the actions are frozen the projected equation has a constant frequency. -/
theorem Driven20.coeff (hu : Driven20 ω a P z Y f u)
    (H : Moving20 ω a P z Y) (hf : Continuous f) (t : ℝ) (j : Fin m) :
    ⟪Y t j,u t⟫_ℂ = Complex.exp (symbol (f (amps20 (Y 0) (u 0)) j * t)) * ⟪Y 0 j,u 0⟫_ℂ := by
  let b := f (amps20 (Y 0) (u 0)) j
  let g := fun s => Complex.exp (symbol (-b*s)) * ⟪Y s j,u s⟫_ℂ
  have hd (s : ℝ) : HasDerivAt g 0 s := by
    have hc := hu.project H hf s j
    rw [hu.conserved H hf s] at hc
    convert! (phase_deriv20 (-b) s).mul hc using 1
    simp only [b,symbol,Complex.ofReal_neg]
    ring
  have he := is_const_of_deriv_eq_zero (f := g)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have hn : symbol (-b*t) = -symbol (b*t) := by simp [symbol]
  have hz : symbol 0 = 0 := by simp [symbol]
  simp only [g,hn,Complex.exp_neg,mul_zero,hz,Complex.exp_zero,
    one_mul] at he
  rw [← he,mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

/-- Subtract the now identical sources. The homogeneous difference has constant norm. -/
theorem Driven20.unique (hu : Driven20 ω a P z Y f u) (hv : Driven20 ω a P z Y f v)
    (H : Moving20 ω a P z Y) (hf : Continuous f) (he : u 0 = v 0) : u = v := by
  have hF (t : ℝ) : force20 (Y t) f (u t) = force20 (Y t) f (v t) := by
    simp only [force20,hu.conserved H hf t,hv.conserved H hf t,hu.coeff H hf t,hv.coeff H hf t,he]
  have hw : IsTrajectory ω a P z (fun s => u s - v s) := by
    refine ⟨hu.1.sub hv.1,fun t i => ?_⟩
    have hd := (hu.2 t i).sub (hv.2 t i)
    rw [hF] at hd
    simp only [map_sub,lp.coeFn_sub,Pi.sub_apply]
    convert! hd using 1
    ring
  funext t
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simpa only [he,sub_self,inner_zero_right] using H.pair hw hw t

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Frame -/
section

/-! The physical frame is periodic in the external angles. Multiplying
each column by its own linear phase gives an actual solution, leaving
the modal action law unchanged. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {v : Fin m → V} {α β R : Fin m → ℝ}

variable {E : Frequency d → Fin m → V} {ξ : Frequency m}

def wave20 (T : Point d → V →L[ℂ] V) (v : Fin m → V) (b : Frequency d) (j : Fin m) :=
  T (lift b) (v j)

def rays20 (ω b : Frequency d) (E : Frequency d → Fin m → V) (ξ : Frequency m)
    (t : ℝ) (j : Fin m) :=
  Complex.exp (symbol (ξ j*t)) • E (b+t • ω) j

theorem path_eq20 (ω b : Frequency d) (t : ℝ) :
    path ω (lift b) t = lift (b+t • ω) := by
  funext i; simp [path,lift,Complex.real_smul]

theorem BlockFlow.wave_on20 (h : BlockFlow ω a P B T r c) (hv : Orthonormal ℂ v)
    (b : Frequency d) : Orthonormal ℂ (wave20 T v b) := by
  let U : V →ₗᵢ[ℂ] V := ⟨(T (lift b)).toLinearMap,h.unitary b⟩
  refine ⟨fun j => (h.unitary b _).trans (hv.1 j),fun i j hij => ?_⟩
  exact (U.inner_map_map (v i) (v j)).trans (hv.2 hij)

theorem rays_on20 (h : ∀ b, Orthonormal ℂ (E b)) (ω b : Frequency d)
    (ξ : Frequency m) (t : ℝ) : Orthonormal ℂ (rays20 ω b E ξ t) := by
  refine ⟨fun j => (spin19_norm _ _).trans ((h _).1 j),fun i j hij => ?_⟩
  change ⟪rays20 ω b E ξ t i,rays20 ω b E ξ t j⟫_ℂ = 0
  simp only [rays20,inner_smul_left,inner_smul_right,(h _).2 hij,mul_zero]

theorem amps_rays20 (ω b : Frequency d) (E : Frequency d → Fin m → V)
    (ξ : Frequency m) (s : ℝ) (x : V) :
    amps20 (rays20 ω b E ξ s) x = amps20 (E (b+s • ω)) x := by
  funext j
  simp [amps20,rays20,inner_smul_left,symbol,Complex.norm_exp]

theorem force_rays20 (ω b : Frequency d) (E : Frequency d → Fin m → V)
    (ξ : Frequency m) (f : Frequency m → Frequency m) (s : ℝ) (x : V) :
    force20 (rays20 ω b E ξ s) f x = force20 (E (b+s • ω)) f x := by
  rw [force20,force20,amps_rays20]
  refine Finset.sum_congr rfl fun j _ => ?_
  let w := Complex.exp (symbol (ξ j*s))
  have hw : ‖w‖ = 1 := by simp [w,symbol,Complex.norm_exp]
  have he : starRingEnd ℂ w * w = 1 := by
    rw [RCLike.conj_mul,hw]; simp
  simp only [rays20,inner_smul_left,smul_smul]
  congr 1
  rw [mul_assoc,mul_right_comm (starRingEnd ℂ _),he,one_mul]

theorem driven_rays20 (ω b : Frequency d) (E : Frequency d → Fin m → V)
    (ξ : Frequency m) (f : Frequency m → Frequency m) (u : ℝ → V) :
    Driven20 ω a P (lift b) (fun s => E (b+s • ω)) f u ↔
      Driven20 ω a P (lift b) (rays20 ω b E ξ) f u := by
  simp only [Driven20,force_rays20]

theorem BlockFlow.rays_motion20 (h : BlockFlow ω a P B T r c)
    (hs : ∀ j k, a k ≠ α j → v j k = 0)
    (he : ∀ j, mv B (v j) = symbol (β j) • v j)
    (b : Frequency d) (j : Fin m) :
    IsTrajectory ω a P (lift b)
      (fun s => rays20 ω b (wave20 T v) (β-α) s j) := by
  have hh (s : ℝ) : basisFlow a B (v j) s =
      Complex.exp (symbol ((β j - α j)*s)) • v j := by
    have e := basis_phases19 hs he (Pi.single j 1) s
    simpa [phaseVec19,Pi.single_apply] using e
  have eq : (fun s => rays20 ω b (wave20 T v) (β-α) s j) =
      (fun s => T (path ω (lift b) s) (basisFlow a B (v j) s)) := by
    funext s
    rw [hh,map_smul,path_eq20]
    rfl
  rw [eq]
  exact h.equation _ ((real_lift b).mem h.positive) (v j)

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Solve -/
section

/-! An explicit all-time solution for a transported modal nonlinearity. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d m : ℕ} {ω : Frequency d} {a : ℕ → ℝ} {P : Point d → HS} {z : Point d}
variable {Y : ℝ → Fin m → V} {f : Frequency m → Frequency m}
variable {u w : ℝ → V} {x : V}

/-- The nonlinear orbit is the linear orbit plus a finite superposition of
phase corrections, one for each transported mode. -/
def twist20 (Y : ℝ → Fin m → V) (f : Frequency m → Frequency m)
    (x : V) (w : ℝ → V) (t : ℝ) : V :=
  w t + ∑ j, ((Complex.exp (symbol (f (amps20 (Y 0) x) j * t)) - 1) *
    ⟪Y 0 j,x⟫_ℂ) • Y t j

theorem twist20_zero (Y : ℝ → Fin m → V) (f : Frequency m → Frequency m)
    (x : V) (w : ℝ → V) : twist20 Y f x w 0 = w 0 := by
  simp [twist20,symbol]

theorem Moving20.twist_coeff (H : Moving20 ω a P z Y) (f : Frequency m → Frequency m)
    (hw : IsTrajectory ω a P z w) (he : w 0 = x) (t : ℝ) (j : Fin m) :
    ⟪Y t j,twist20 Y f x w t⟫_ℂ =
      Complex.exp (symbol (f (amps20 (Y 0) x) j * t)) * ⟪Y 0 j,x⟫_ℂ := by
  rw [twist20,inner_add_right,(H.on t).inner_right_fintype]
  have h := H.pair (H.motion j) hw t
  rw [h,he]
  ring

theorem Moving20.twist_amps (H : Moving20 ω a P z Y) (f : Frequency m → Frequency m)
    (hw : IsTrajectory ω a P z w) (he : w 0 = x) (t : ℝ) :
    amps20 (Y t) (twist20 Y f x w t) = amps20 (Y 0) x := by
  funext j
  simp only [amps20,H.twist_coeff f hw he t j,norm_mul]
  rw [symbol,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul]

/-- The construction does not need regularity of the frequency law since
the frequencies are evaluated only at the initial actions. -/
theorem Moving20.twist (H : Moving20 ω a P z Y) (f : Frequency m → Frequency m)
    (hw : IsTrajectory ω a P z w) (he : w 0 = x) :
    Driven20 ω a P z Y f (twist20 Y f x w) := by
  let b := f (amps20 (Y 0) x)
  let c := fun (j : Fin m) (s : ℝ) => (Complex.exp (symbol (b j * s)) - 1) * ⟪Y 0 j,x⟫_ℂ
  let e := fun (j : Fin m) (s : ℝ) =>
    symbol (b j) * (Complex.exp (symbol (b j * s)) * ⟪Y 0 j,x⟫_ℂ)
  have hd (j : Fin m) (t : ℝ) : HasDerivAt (c j) (e j t) t := by
    convert! ((phase_deriv20 (b j) t).sub_const 1).mul_const ⟪Y 0 j,x⟫_ℂ using 1
    unfold e
    ring
  refine ⟨hw.1.add (continuous_finsetSum _ (f := fun j s => c j s • Y s j)
    fun j _ => (continuous_iff_continuousAt.mpr fun s => (hd j s).continuousAt).smul
      (H.motion j).1),fun t i => ?_⟩
  have hs : force20 (Y t) f (twist20 Y f x w t) = ∑ j, e j t • Y t j := by
    simp only [force20,H.twist_amps f hw he t,H.twist_coeff f hw he t]
    rfl
  rw [hs]
  change HasDerivAt (fun s => (w s + ∑ j, c j s • Y s j) i)
    (mv (P (path ω z t)) (w t + ∑ j, c j t • Y t j) i -
      symbol (a i) * (w t + ∑ j, c j t • Y t j) i + (∑ j, e j t • Y t j) i) t
  simp only [map_add,map_sum,map_smul,lp.coeFn_add,Pi.add_apply,lp.coeFn_sum,
    Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  rw [add_sub_add_comm,add_assoc,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine (hw.2 t i).add (HasDerivAt.fun_sum (A := fun j s => c j s * Y s j i) ?_)
  intro j _
  convert! (hd j t).mul ((H.motion j).2 t i) using 1
  ring

/-- Any all-time linear solution with the prescribed initial state yields
the unique all-time nonlinear solution with the same initial state. -/
theorem Moving20.solve (H : Moving20 ω a P z Y) (hf : Continuous f)
    (hlin : ∃ w, IsTrajectory ω a P z w ∧ w 0 = x) :
    ∃! u, Driven20 ω a P z Y f u ∧ u 0 = x := by
  obtain ⟨w,hw,he⟩ := hlin
  have h := H.twist f hw he
  have h0 := (twist20_zero Y f x w).trans he
  exact ⟨_,⟨h,h0⟩,fun _ hv => hv.1.unique h H hf (hv.2.trans h0.symm)⟩

private theorem force20_skew (v : Fin m → V) (f : Frequency m → Frequency m) (u : V) :
    ⟪u,force20 v f u⟫_ℂ + ⟪force20 v f u,u⟫_ℂ = 0 := by
  rw [force20,inner_sum,sum_inner,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [inner_smul_right,inner_smul_left,symbol,map_mul,map_mul,Complex.conj_I,
    Complex.conj_ofReal,inner_conj_symm]
  ring

/-- Total mass is preserved, including the component orthogonal to the moving frame. -/
theorem Driven20.norm (hu : Driven20 ω a P z Y f u)
    (H : Moving20 ω a P z Y) (hf : Continuous f) (t : ℝ) : ‖u t‖ = ‖u 0‖ := by
  have h := hu.forced H hf
  have hc : Continuous (fun s => mv (P (path ω z s)) (u s) + force20 (Y s) f (u s)) :=
    ((mv.continuous.comp H.cont).clm_apply hu.1).add h.source
  have hi (s : ℝ) (b c : V) : ⟪rotateR a (-s) b,rotateR a (-s) c⟫_ℂ = ⟪b,c⟫_ℂ :=
    (freeUnitary a (-s)).inner_map_map b c
  have hd (s : ℝ) : HasDerivAt (fun r => ⟪u r,u r⟫_ℂ) 0 s := by
    have d := movingFrame a hc h.deriv s
    have he := HasDerivAt.inner ℂ d d
    simp only [hi,inner_add_right,inner_add_left,mv_skew_inner (H.skew s)] at he
    rw [add_add_add_comm,add_neg_cancel,zero_add,force20_skew] at he
    exact he
  have he := is_const_of_deriv_eq_zero (f := fun r => ⟪u r,u r⟫_ℂ)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [norm_eq_sqrt_re_inner (𝕜:=ℂ) (u t),he,norm_eq_sqrt_re_inner (𝕜:=ℂ) (u 0)]

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Superpose -/
section

/-! Exact nonlinear superposition in the original coordinates. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {v : Fin m → V} {α β R : Fin m → ℝ}

variable {E : Frequency d → Fin m → V} {ξ : Frequency m} {b : Frequency d}

def actions20 (R : Frequency m) : Frequency m := fun j => (R j)^2

theorem amps_state20 (hv : Orthonormal ℂ v) (R : Frequency m) (q : Angles19 m) :
    amps20 v (state19 v R q) = actions20 R := by
  funext j
  simp only [amps20,state19,phaseVec19,hv.inner_right_fintype,amplitudes19,norm_mul,
    Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,actions20]

theorem state_wave20 (T : Point d → V →L[ℂ] V) (v : Fin m → V)
    (b : Frequency d) (R : Frequency m) (q : Angles19 m) :
    state19 (wave20 T v b) R q = T (lift b) (state19 v R q) := by
  simp only [state19,phaseVec19,wave20,map_sum,map_smul]

theorem rays_zero20 (ω b : Frequency d) (E : Frequency d → Fin m → V) (ξ : Frequency m) :
    rays20 ω b E ξ 0 = E b := by
  funext j
  simp [rays20,symbol]

theorem rays_sum20 (H : Moving20 ω a P (lift b) (rays20 ω b E ξ))
    (u : Fin m → ℂ) :
    IsTrajectory ω a P (lift b) (fun t => phaseVec19 (rays20 ω b E ξ t) u) := by
  refine ⟨continuous_finsetSum _ (f := fun j s => u j • rays20 ω b E ξ s j)
    fun j _ => (continuous_const (y := u j)).smul (H.motion j).1,fun t i => ?_⟩
  simp only [phaseVec19,map_sum,map_smul,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine HasDerivAt.fun_sum (A := fun j s => u j * rays20 ω b E ξ s j i) ?_
  intro j _
  convert! ((H.motion j).2 t i).const_mul (u j) using 1
  ring

theorem twist_state20 (H : Moving20 ω a P (lift b) (rays20 ω b E ξ))
    (R : Frequency m) (q : Angles19 m) (f : Frequency m → Frequency m) :
    Driven20 ω a P (lift b) (fun t => E (b+t • ω)) f
      (fun t => state19 (E (b+t • ω)) R (rotate19 (ξ+f (actions20 R)) q t)) := by
  let Y := rays20 ω b E ξ
  let w := fun t => state19 (Y t) R q
  have hw : IsTrajectory ω a P (lift b) w := rays_sum20 H (amplitudes19 R q)
  have hh := H.twist f hw rfl
  apply (driven_rays20 ω b E ξ f _).mpr
  have he : twist20 Y f (w 0) w =
      (fun t => state19 (E (b+t • ω)) R (rotate19 (ξ+f (actions20 R)) q t)) := by
    funext t
    have ho : Orthonormal ℂ (Y 0) := H.on 0
    have ha : amps20 (Y 0) (w 0) = actions20 R := amps_state20 ho R q
    rw [twist20,ha]
    simp only [w,state19,phaseVec19,ho.inner_right_fintype,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul,sub_mul,one_mul,add_sub_cancel]
    simp only [Y,rays20,amplitudes19,rotate19,Circle.coe_mul,Circle.coe_exp,
      smul_smul,Pi.add_apply]
    rw [mul_right_comm (Complex.exp _) _ (Complex.exp _),← Complex.exp_add]
    simp only [symbol,Complex.ofReal_mul,Complex.ofReal_add]
    ring_nf
  rw [← he]
  exact hh

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Cocycle -/
section

/-! The nonlinear evolution is a cocycle over real phase translations.
The algebraic law uses only the coordinate equation and uniqueness. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

/-- The inverse advances by negative time from the translated external phase. -/
structure Cocycle20 {d m : ℕ} (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (E : Frequency d → Fin m → V) (f : Frequency m → Frequency m)
    (S : Frequency d → ℝ → V ≃ V) : Prop where
  zero : ∀ θ x, S θ 0 x = x
  add : ∀ θ (s t : ℝ) x, S (θ+s • ω) t (S θ s x) = S θ (s+t) x
  inverse : ∀ θ (t : ℝ) x, (S θ t).symm x = S (θ+t • ω) (-t) x
  solves : ∀ θ x, Driven20 ω a P (lift θ) (fun t => E (θ+t • ω)) f (fun t => S θ t x)

variable {d m : ℕ} {ω θ : Frequency d} {a : ℕ → ℝ} {P : Point d → HS}
variable {E : Frequency d → Fin m → V} {f : Frequency m → Frequency m}
variable {u : ℝ → V} {S : Frequency d → ℝ → V ≃ V}

theorem Driven20.shift (hu : Driven20 ω a P (lift θ) (fun t => E (θ+t • ω)) f u)
    (s : ℝ) : Driven20 ω a P (lift (θ+s • ω))
      (fun t => E (θ+s • ω+t • ω)) f (fun t => u (s+t)) := by
  have hp : path ω (lift θ) s = lift (θ+s • ω) := by
    funext i
    simp [path,lift,Complex.real_smul]
  refine ⟨hu.1.comp (continuous_const.add continuous_id),fun t i => ?_⟩
  have hd := (hu.2 (s+t) i).scomp t ((hasDerivAt_id' t).const_add s)
  simpa only [Function.comp_def,path_add,hp,add_smul,add_assoc,one_smul] using hd

theorem cocycle20 (h : ∀ θ x, ∃! u, Driven20 ω a P (lift θ)
    (fun t => E (θ+t • ω)) f u ∧ u 0 = x) :
    ∃ S : Frequency d → ℝ → V ≃ V, Cocycle20 ω a P E f S := by
  choose U hU using fun θ x => (h θ x).exists
  have zero (θ x) := (hU θ x).2
  have add (θ : Frequency d) (s t : ℝ) (x : V) :
      U (θ+s • ω) (U θ x s) t = U θ x (s+t) := by
    have he : U (θ+s • ω) (U θ x s) = fun r => U θ x (s+r) :=
      (h _ _).unique (hU _ _) ⟨(hU θ x).1.shift s,by rw [add_zero]⟩
    exact congrFun he t
  let S : Frequency d → ℝ → V ≃ V := fun θ t =>
    { toFun := fun x => U θ x t
      invFun := fun x => U (θ+t • ω) x (-t)
      left_inv := fun x => by simpa only [add_neg_cancel,zero] using add θ t (-t) x
      right_inv := fun x => by
        have he := add (θ+t • ω) (-t) t x
        simpa only [neg_smul,add_neg_cancel_right,neg_add_cancel,zero] using he }
  exact ⟨S,zero,add,fun _ _ _ => rfl,fun θ x => (hU θ x).1⟩

variable {Y : ℝ → Fin m → V} {z : Point d}

/-- Distances between arbitrary linear orbits are conserved. -/
theorem Moving20.distance (H : Moving20 ω a P z Y) {v : ℝ → V}
    (hu : IsTrajectory ω a P z u) (hv : IsTrajectory ω a P z v) (t : ℝ) :
    dist (u t) (v t) = dist (u 0) (v 0) := by
  rw [dist_eq_norm,dist_eq_norm,norm_eq_sqrt_re_inner (𝕜:=ℂ) (u t-v t),
    norm_eq_sqrt_re_inner (𝕜:=ℂ) (u 0-v 0)]
  simp only [inner_sub_left,inner_sub_right,H.pair hu hu t,H.pair hv hv t,
    H.pair hu hv t,H.pair hv hu t]

/-- Strong continuity in time becomes joint continuity by the linear isometry
estimate. There is no operator-norm continuity assumption. -/
theorem Moving20.linear_continuous (H : Moving20 ω a P z Y) {W : V → ℝ → V}
    (hW : ∀ x, IsTrajectory ω a P z (W x) ∧ W x 0 = x) :
    Continuous (fun p : ℝ × V => W p.2 p.1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc : Continuous (fun q : ℝ × V => dist q.2 p.2 + dist (W p.2 q.1) (W p.2 p.1)) :=
    (continuous_snd.dist continuous_const).add
      ((((hW p.2).1.1).comp continuous_fst).dist continuous_const)
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun q : ℝ × V => dist q.2 p.2 + dist (W p.2 q.1) (W p.2 p.1))
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · apply (dist_triangle _ (W p.2 q.1) _).trans
    rw [H.distance (hW q.2).1 (hW p.2).1,(hW q.2).2,(hW p.2).2]
  · simpa [ContinuousAt] using hc.continuousAt (x := p)

/-- The explicit nonlinear phase correction depends jointly continuously on time
and the initial state for every continuous frequency law. -/
theorem Moving20.twist_continuous (H : Moving20 ω a P z Y) {W : V → ℝ → V}
    (hf : Continuous f) (hW : ∀ x, IsTrajectory ω a P z (W x) ∧ W x 0 = x) :
    Continuous (fun p : ℝ × V => twist20 Y f p.2 (W p.2) p.1) := by
  have hi (j : Fin m) : Continuous (fun p : ℝ × V => ⟪Y 0 j,p.2⟫_ℂ) :=
    continuous_const.inner continuous_snd
  have ha : Continuous (fun p : ℝ × V => amps20 (Y 0) p.2) :=
    continuous_pi fun j => (hi j).norm.pow 2
  unfold twist20
  apply (H.linear_continuous hW).add
  apply continuous_finsetSum
  intro j _
  have hb : Continuous (fun p : ℝ × V => f (amps20 (Y 0) p.2) j) :=
    (continuous_apply j).comp (hf.comp ha)
  have hq : Continuous (fun p : ℝ × V => symbol (f (amps20 (Y 0) p.2) j * p.1)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (hb.mul continuous_fst))
  exact (((Complex.continuous_exp.comp hq).sub continuous_const).mul (hi j)).smul
    ((H.motion j).1.comp continuous_fst)

/-- The moving frame may differ by modal phases from the physical frame. -/
theorem Cocycle20.continuous (h : Cocycle20 ω a P E f S) (hf : Continuous f)
    (H : Moving20 ω a P (lift θ) Y)
    (he : ∀ t x, force20 (Y t) f x = force20 (E (θ+t • ω)) f x)
    (hlin : ∀ x, ∃ w, IsTrajectory ω a P (lift θ) w ∧ w 0 = x) :
    Continuous (fun p : ℝ × V => S θ p.1 p.2) := by
  choose W hW using hlin
  have eq : (fun p : ℝ × V => S θ p.1 p.2) =
      (fun p : ℝ × V => twist20 Y f p.2 (W p.2) p.1) := by
    funext p
    have hu : Driven20 ω a P (lift θ) Y f (fun t => S θ t p.2) := by
      simpa only [Driven20,he] using h.solves θ p.2
    exact congrFun (hu.unique (H.twist f (hW p.2).1 (hW p.2).2) H hf
      (by rw [h.zero,twist20_zero,(hW p.2).2])) p.1
  rw [eq]
  exact H.twist_continuous hf hW

/-- Joint forward continuity at every external phase also gives continuity of
the inverse at each fixed time. -/
def Cocycle20.homeomorph (h : Cocycle20 ω a P E f S)
    (hc : ∀ θ, Continuous (fun p : ℝ × V => S θ p.1 p.2)) (θ : Frequency d) (t : ℝ) :
    V ≃ₜ V where
  toEquiv := S θ t
  continuous_toFun := (hc θ).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := by
    change Continuous (fun x => (S θ t).symm x)
    simp_rw [h.inverse]
    exact (hc _).comp (continuous_const.prodMk continuous_id)

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Modes -/
section

/-! Analytic invariant tori and all-data evolution for one fixed periodic
frame. The frame is selected before the action or the frequency law. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {v : Fin m → V} {α β R : Fin m → ℝ}

variable {E : Frequency d → Fin m → V} {ξ : Frequency m} {b : Frequency d}
variable {f : Frequency m → Frequency m} {u : ℝ → V}

structure Shell20 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (E : Frequency d → Fin m → V) (ξ R : Frequency m) (r : ℝ)
    (Z : Angles19 d → Angles19 m → V) : Prop where
  embedding : IsClosedEmbedding (fun p : Angles19 d × Angles19 m => (p.1, Z p.1 p.2))
  analytic : Analytic19 Z r
  mass : ∀ p q, ‖Z p q‖^2 = energy19 R
  chart : ∀ b q, Z (baseCircle19 b) q = state19 (E b) R q
  actions : ∀ b q, amps20 (E b) (Z (baseCircle19 b) q) = actions20 R
  motion : ∀ (f : Frequency m → Frequency m) (b : Frequency d) (q : Angles19 m),
    let x := Z (baseCircle19 b) q
    let u := fun t : ℝ => Z (baseCircle19 (b+t • ω)) (rotate19 (ξ+f (actions20 R)) q t)
    u 0 = x ∧ Driven20 ω a P (lift b) (fun t => E (b+t • ω)) f u ∧
      (Continuous f → ∀ y, Driven20 ω a P (lift b) (fun t => E (b+t • ω)) f y →
        y 0 = x → y = u)

structure Modes20 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (E : Frequency d → Fin m → V) (ξ : Frequency m) (r : ℝ) : Prop where
  on : ∀ b, Orthonormal ℂ (E b)
  periodic : ∀ (b : Frequency d) (k : Mode d), E (b + fun j => 2*Real.pi*(k j : ℝ)) = E b
  hol : ∀ j, ∃ H : Point d → V, DifferentiableOn ℂ H (strip d r) ∧ ∀ b, H (lift b) = E b j
  moving : ∀ b, Moving20 ω a P (lift b) (rays20 ω b E ξ)
  linear : ∀ b x, ∃ w, IsTrajectory ω a P (lift b) w ∧ w 0 = x
  shells : ∀ R : Frequency m, (∀ j, 0 < R j) → ∃ Z, Shell20 ω a P E ξ R r Z

theorem Modes20.solve (h : Modes20 ω a P E ξ r) (hf : Continuous f) (b : Frequency d) (x : V) :
    ∃! u, Driven20 ω a P (lift b) (fun t => E (b+t • ω)) f u ∧ u 0 = x := by
  simp only [driven_rays20 ω b E ξ f]
  exact (h.moving b).solve hf (h.linear b x)

theorem Modes20.invariants (h : Modes20 ω a P E ξ r) (hf : Continuous f)
    (hu : Driven20 ω a P (lift b) (fun t => E (b+t • ω)) f u) (t : ℝ) :
    ‖u t‖ = ‖u 0‖ ∧ amps20 (E (b+t • ω)) (u t) = amps20 (E b) (u 0) := by
  have hv := (driven_rays20 ω b E ξ f u).mp hu
  refine ⟨hv.norm (h.moving b) hf t,?_⟩
  simpa only [amps_rays20,zero_smul,add_zero] using hv.conserved (h.moving b) hf t

theorem Modes20.cocycle (h : Modes20 ω a P E ξ r) (hf : Continuous f) :
    ∃ S : Frequency d → ℝ → V ≃ V, Cocycle20 ω a P E f S ∧
      ∀ b, Continuous (fun p : ℝ × V => S b p.1 p.2) := by
  obtain ⟨S,hS⟩ := cocycle20 (h.solve hf)
  exact ⟨S,hS,fun b => hS.continuous hf (h.moving b) (force_rays20 ω b E ξ f) (h.linear b)⟩

theorem BlockFlow.modes20 (h : BlockFlow ω a P B T r c)
    (hc : ContinuousOn P (strip d r))
    (hp : ∀ θ : Frequency d, ∀ i j, star (P (lift θ) (j,i)) = -P (lift θ) (i,j))
    (hs : ∀ j k, a k ≠ α j → v j k = 0)
    (hn : ∀ j, ‖v j‖ = 1) (ha : Function.Injective α)
    (he : ∀ j, mv B (v j) = symbol (β j) • v j) :
    Modes20 ω a P (wave20 T v) (β-α) r := by
  have ho := h.wave_on20 (phaseVec19_orthonormal hs hn ha)
  have hm (b) : Moving20 ω a P (lift b) (rays20 ω b (wave20 T v) (β-α)) := by
    refine ⟨rays_on20 ho ω b _,h.rays_motion20 hs he b,hc.comp_continuous (path_cont _ _)
      (path_mem ((real_lift b).mem h.positive) _),fun t => ?_⟩
    rw [path_eq20]
    exact hp _
  refine ⟨ho,?_,?_,hm,?_,?_⟩
  · intro b k
    funext j
    have heq (x : Frequency d) : lift (b+x) = lift b + lift x := by
      funext i; simp [lift]
    rw [wave20,heq,h.periodic _ ((real_lift b).mem h.positive) k]
    rfl
  · exact fun j => ⟨fun z => T z (v j),h.hol.clm_apply (differentiableOn_const _),fun _ => rfl⟩
  · intro b x
    obtain ⟨w,_,hw,hu,_,_⟩ := h.dynamics _ ((real_lift b).mem h.positive) x
    exact ⟨_,hu,hw⟩
  intro R hr
  obtain ⟨U,hU,hθ⟩ := h.descend19
  let Z := fun b q => U b (state19 v R q)
  have hz (b q) : Z (baseCircle19 b) q = T (lift b) (state19 v R q) := by
    unfold Z
    rw [hθ]
  have hw (b q) : Z (baseCircle19 b) q = state19 (wave20 T v b) R q :=
    (hz b q).trans (state_wave20 _ _ _ _ _).symm
  refine ⟨Z,?_,h.analytic19 hz,?_,hw,?_,?_⟩
  · have hC : Continuous (fun p : Angles19 d × Angles19 m => (p.1, Z p.1 p.2)) :=
      continuous_fst.prodMk ((hU.comp continuous_fst).clm_apply
        ((continuous_state19 v R).comp continuous_snd))
    apply hC.isClosedEmbedding
    rintro ⟨b,q⟩ ⟨b',q'⟩ hq
    change (b,Z b q) = (b',Z b' q') at hq
    obtain ⟨rfl,heq⟩ := Prod.mk.inj hq
    obtain ⟨θ,rfl⟩ := baseCircle19_surj d b
    rw [hz,hz] at heq
    rw [state19_inj hs hn ha hr (h.real_inj19 θ heq)]
  · intro b q
    obtain ⟨θ,rfl⟩ := baseCircle19_surj d b
    rw [hz,h.unitary]
    exact state19_norm hs hn ha q
  · intro b q
    rw [hw]
    exact amps_state20 (ho b) _ _
  intro f b q x u
  have h0 : u 0 = x := by
    have hr0 (δ : Frequency m) : rotate19 δ q 0 = q := by funext j; simp [rotate19]
    simp [u,x,hr0]
  have hu : Driven20 ω a P (lift b) (fun t => wave20 T v (b+t • ω)) f u := by
    simp only [u,hw]
    exact twist_state20 (hm b) R q f
  refine ⟨h0,hu,fun hf y hy hy0 => ?_⟩
  rw [driven_rays20 _ _ _ (β-α)] at hy hu
  exact hy.unique hu (hm b) hf (hy0.trans h0.symm)

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Slope -/
section

/-! Quantitative transversality for an arbitrary number of internal actions.
The slicing coordinate may depend on the resonant mode. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory

def cube20 (m : ℕ) := Set.Icc (fun _ : Fin m => (1:ℝ)) (fun _ => 2)

structure Twist20 {n : ℕ} (A : Frequency (n+1) → Frequency (n+1)) (σ : ℝ) : Prop where
  continuous : Continuous A
  slope : ∀ l : Mode (n+1), l ≠ 0 → ∃ i : Fin (n+1), ∀ (y : Frequency n) (s u : ℝ),
    σ*|s-u| ≤ |mode l (A (Fin.insertNth i s y)) - mode l (A (Fin.insertNth i u y))|

def twistCost20 (n d : ℕ) (t σ δ : ℝ) :=
  6*δ/σ *∑' k : Mode ((n+1)+d), length₁ k ^ (-t)

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Slab -/
section

/-! The action loss for a full internal frequency vector at fixed external frequency.
On [1,2]^(n+1), the projection orthogonal to each slicing axis has volume one. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
open scoped ENNReal
variable {n d : ℕ} {ω : Frequency d} {γ t δ σ : ℝ}
  {A : Frequency (n+1) → Frequency (n+1)}

theorem twistCost20_nonneg (n d : ℕ) (t : ℝ) (hs : 0 ≤ σ) (hd : 0 ≤ δ) :
    0 ≤ twistCost20 n d t σ δ := by
  exact mul_nonneg (by positivity : 0 ≤ 6*δ/σ) (tsum_nonneg fun k =>
    Real.rpow_nonneg (show 0 ≤ length₁ k from Finset.sum_nonneg fun _ _ => abs_nonneg _) _)

theorem delta_twist_lt20 (n d : ℕ) (t : ℝ) (hs : 0 < σ) (hg : 0 < γ) {ε : ℝ} (heps : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧ twistCost20 n d t σ δ < ε := by
  let C := twistCost20 n d t σ 1
  have hc : 0 ≤ C := twistCost20_nonneg n d t hs.le zero_le_one
  have hp : 0 < C+1 := by positivity
  let δ := min γ (ε/(C+1))
  have hd : 0 < δ := lt_min hg (div_pos heps hp)
  have hb : δ * (C+1) ≤ ε := (le_div_iff₀ hp).mp (min_le_right _ _)
  have he : twistCost20 n d t σ δ = δ*C := by unfold C twistCost20; ring
  exact ⟨δ,hd,min_le_left _ _,by rw [he]; linarith only [hb,hd]⟩

theorem delta_twist20 (n d : ℕ) (t : ℝ) (hs : 0 < σ) (hg : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧ twistCost20 n d t σ δ < 1/2 :=
  delta_twist_lt20 n d t hs hg (by norm_num)

theorem volume_cube20 (m : ℕ) : volume (cube20 m) = 1 := by
  norm_num [cube20,Real.volume_Icc_pi]

/-- Fubini on the unit cube, with the slicing direction chosen separately per mode. -/
theorem slice_cube20 (i : Fin (n+1)) {E : Set (Frequency (n+1))} {b : ℝ}
    (hE : MeasurableSet E) (hbox : E ⊆ cube20 (n+1))
    (hsec : ∀ y : Frequency n,
      volume {u : ℝ | Fin.insertNth i u y ∈ E} ≤ ENNReal.ofReal b) :
    volume E ≤ ENNReal.ofReal b := by
  let e : ℝ × Frequency n ≃ᵐ Frequency (n+1) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
  have hm : MeasurableSet (cube20 n) := measurableSet_Icc
  rw [← he.measure_preimage_equiv E, Measure.prod_apply_symm (he.measurable hE)]
  calc
    _ ≤ ∫⁻ y, (cube20 n).indicator (fun _ => ENNReal.ofReal b) y ∂volume := by
      refine lintegral_mono fun y => ?_
      change volume {u : ℝ | Fin.insertNth i u y ∈ E} ≤ (cube20 n).indicator _ y
      by_cases hy : y ∈ cube20 n
      · rw [Set.indicator_of_mem hy]
        exact hsec y
      · have hempty : {u : ℝ | Fin.insertNth i u y ∈ E} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun u hu => hy ?_
          obtain ⟨h₁,h₂⟩ := hbox hu
          exact ⟨fun j => by simpa only [Fin.insertNth_apply_succAbove] using h₁ (i.succAbove j),
            fun j => by simpa only [Fin.insertNth_apply_succAbove] using h₂ (i.succAbove j)⟩
        rw [hempty,measure_empty]
        exact zero_le
    _ = _ := by rw [lintegral_indicator_const hm,volume_cube20,mul_one]

theorem mode_append20 {m : ℕ} (k : Mode (m+d)) (ξ : Frequency m) (ω : Frequency d) :
    mode k (Fin.append ξ ω) = mode (fun i => k (Fin.castAdd d i)) ξ +
      mode (fun j => k (Fin.natAdd m j)) ω := by
  rw [mode,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,mode]

private theorem mode_add20 {m : ℕ} (l : Mode m) (ξ x : Frequency m) :
    mode l (ξ + x) = mode l ξ + mode l x := by
  simp only [mode,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem continuous_mode20 (ha : Continuous A) (ξ : Frequency (n+1))
    (ω : Frequency d) (k : Mode ((n+1)+d)) :
    Continuous (fun I => mode k (Fin.append (ξ + A I) ω)) := by
  simp only [mode_append20,mode_add20]
  have hc : Continuous (mode (fun i : Fin (n+1) => k (Fin.castAdd d i))) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  exact (continuous_const.add (hc.comp ha)).add continuous_const

/-- Each mixed resonance has width at most 6δ/(σ |k|₁^t) in one of the
action coordinates. Purely external resonances are excluded by the base condition. -/
theorem twist_slab20 (h : Free18 ω γ t) (hle : δ ≤ γ) (ξ : Frequency (n+1))
    (hs : 0 < σ) (ha : Twist20 A σ) (k : Mode ((n+1)+d)) (hn : k ≠ 0) :
    volume {I ∈ cube20 (n+1) | |mode k (Fin.append (ξ + A I) ω)| * length₁ k ^ t < 3*δ} ≤
      ENNReal.ofReal (6*δ/σ * length₁ k ^ (-t)) := by
  let l : Mode (n+1) := fun i => k (Fin.castAdd d i)
  let v : Mode d := fun j => k (Fin.natAdd (n+1) j)
  by_cases hz : l = 0
  · have hv : v ≠ 0 := by
      intro hv
      apply hn
      funext j
      exact Fin.addCases (fun i => congrFun hz i) (fun i => congrFun hv i) j
    have hlen : length₁ k = length₁ v := by
      have e : length₁ k = length₁ l + length₁ v := Fin.sum_univ_add _
      rw [e,hz]
      simp [length₁]
    have hall (I : Frequency (n+1)) :
        3*δ ≤ |mode k (Fin.append (ξ + A I) ω)| * length₁ k ^ t := by
      rw [mode_append20,hlen]
      change 3*δ ≤ |mode l (ξ + A I) + mode v ω| * length₁ v ^ t
      rw [hz,show mode (0 : Mode (n+1)) (ξ + A I) = 0 by simp [mode],zero_add]
      exact (by linarith only [hle] : 3*δ ≤ 3*γ).trans (h v hv)
    refine (measure_mono (t:=∅) (fun I hI => (not_lt_of_ge (hall I) hI.2).elim)).trans ?_
    rw [measure_empty]
    exact zero_le
  obtain ⟨i,hi⟩ := ha.slope l hz
  have hL := zero_lt_one.trans_le (length_one hn)
  have hp := Real.rpow_pos_of_pos hL t
  have hm : MeasurableSet {I ∈ cube20 (n+1) |
      |mode k (Fin.append (ξ + A I) ω)| * length₁ k ^ t < 3*δ} :=
    measurableSet_Icc.inter (isOpen_lt
      ((continuous_mode20 ha.continuous ξ ω k).abs.mul continuous_const)
      continuous_const).measurableSet
  refine slice_cube20 i hm (fun _ hI => hI.1) fun y => ?_
  refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
  intro s h₁ u h₂
  let f := fun r => mode k (Fin.append (ξ + A (Fin.insertNth i r y)) ω)
  have bs : |f s| * length₁ k ^ t < 3*δ := h₁.2
  have bu : |f u| * length₁ k ^ t < 3*δ := h₂.2
  have hd : σ*|s-u| ≤ |f s| + |f u| := by
    refine (hi y s u).trans (le_trans (le_of_eq ?_) (abs_sub (f s) (f u)))
    congr 1
    simp only [f,l,mode_append20,mode_add20]
    ring
  rw [edist_dist,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg hL.le,← div_eq_mul_inv,le_div_iff₀ hp,le_div_iff₀ hs]
  calc
    _ = σ*|s-u| * length₁ k ^ t := by ring
    _ ≤ (|f s| + |f u|) * length₁ k ^ t := mul_le_mul_of_nonneg_right hd hp.le
    _ ≤ 6*δ := by rw [add_mul]; linarith only [bs,bu]

theorem twist_loss20 (ht : (d:ℝ)+(n+1:ℕ) < t) (h : Free18 ω γ t)
    (hδ : 0 < δ) (hle : δ ≤ γ) (ξ : Frequency (n+1)) (hs : 0 < σ) (ha : Twist20 A σ) :
    volume {I ∈ cube20 (n+1) | ¬ Free18 (Fin.append (ξ + A I) ω) δ t} ≤
      ENNReal.ofReal (twistCost20 n d t σ δ) := by
  have hsum : Summable (fun k : Mode ((n+1)+d) => length₁ k ^ (-t)) := by
    have hl := Resonance.lattice_summable (show 0 < (n+1)+d by omega) (τ:=t-1)
      (by push_cast at ht ⊢; linarith)
    simpa only [sub_add_cancel] using hl
  let E (k : Mode ((n+1)+d)) :=
    {I ∈ cube20 (n+1) | k ≠ 0 ∧ |mode k (Fin.append (ξ + A I) ω)| * length₁ k ^ t < 3*δ}
  have hsub : {I ∈ cube20 (n+1) | ¬ Free18 (Fin.append (ξ + A I) ω) δ t} ⊆ ⋃ k, E k := by
    rintro I ⟨hi,hn⟩
    unfold Free18 at hn
    push Not at hn
    obtain ⟨k,hh,hb⟩ := hn
    exact Set.mem_iUnion.mpr ⟨k,hi,hh,hb⟩
  have hc : 0 ≤ 6*δ/σ := by positivity
  rw [twistCost20,ENNReal.ofReal_mul hc,ENNReal.ofReal_tsum_of_nonneg
    (fun k => Real.rpow_nonneg (show 0 ≤ length₁ k from Finset.sum_nonneg
      fun _ _ => abs_nonneg _) _) hsum,← ENNReal.tsum_mul_left]
  refine (measure_mono hsub).trans ((measure_iUnion_le E).trans (ENNReal.tsum_le_tsum ?_))
  intro k
  by_cases hn : k = 0
  · simp [E,hn]
  rw [← ENNReal.ofReal_mul hc]
  refine (measure_mono ?_).trans (twist_slab20 h hle ξ hs ha k hn)
  exact fun _ hi => ⟨hi.1,hi.2.2⟩

theorem twist_closed20 (ω : Frequency d) (ξ : Frequency (n+1)) (δ t : ℝ)
    (ha : Continuous A) : IsClosed {I | Free18 (Fin.append (ξ + A I) ω) δ t} := by
  simp only [Free18,Set.ofPred_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const ((continuous_mode20 ha ξ ω k).abs.mul continuous_const)

/-- The external vector stays fixed while all n+1 actions vary simultaneously. -/
theorem large_twist20 (ht : (d:ℝ)+(n+1:ℕ) < t) (h : Free18 ω γ t)
    (hδ : 0 < δ) (hle : δ ≤ γ) (ξ : Frequency (n+1)) (hs : 0 < σ) (ha : Twist20 A σ) :
    ∃ S : Set (Frequency (n+1)), S ⊆ cube20 (n+1) ∧ IsCompact S ∧
      (∀ I ∈ S, Free18 (Fin.append (ξ + A I) ω) δ t) ∧
      volume (cube20 (n+1) \ S) ≤ ENNReal.ofReal (twistCost20 n d t σ δ) ∧
      (twistCost20 n d t σ δ < 1 → 0 < volume S) := by
  let S := {I ∈ cube20 (n+1) | Free18 (Fin.append (ξ + A I) ω) δ t}
  have hb : volume (cube20 (n+1) \ S) ≤ ENNReal.ofReal (twistCost20 n d t σ δ) := by
    refine (measure_mono ?_).trans (twist_loss20 ht h hδ hle ξ hs ha)
    exact fun _ hy => ⟨hy.1,fun hgood => hy.2 ⟨hy.1,hgood⟩⟩
  refine ⟨S,fun _ hy => hy.1,isCompact_Icc.inter_right (twist_closed20 ω ξ δ t ha.continuous),
    fun _ hy => hy.2,hb,?_⟩
  intro hcost
  have hlt : volume (cube20 (n+1) \ S) < volume (cube20 (n+1)) := by
    rw [volume_cube20,← ENNReal.ofReal_one]
    exact hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hcost)
  have hsum : volume (cube20 (n+1)) ≤ volume S + volume (cube20 (n+1) \ S) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro I hi
    by_cases hy : I ∈ S
    · exact Or.inl hy
    exact Or.inr ⟨hi,hy⟩
  by_contra! hn
  rw [nonpos_iff_eq_zero.mp hn,zero_add] at hsum
  exact hlt.not_ge hsum

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Full -/
section

/-! Almost every action in the cube admits a strictly positive Diophantine
constant. The constant can depend on the action. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
variable {n d : ℕ} {ω : Frequency d} {s γ t σ : ℝ}
  {A : Frequency (n+1) → Frequency (n+1)}

theorem free_raise20 (_hg : 0 < γ) (h : Free18 ω γ s) (hst : s ≤ t) :
    Free18 ω γ t := by
  intro k hk
  exact (h k hk).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (length_one hk) hst) (abs_nonneg _))

theorem ae_twist20 (ht : (d:ℝ)+(n+1:ℕ) < t) (h : Free18 ω γ t)
    (hg : 0 < γ) (ξ : Frequency (n+1)) (hs : 0 < σ) (ha : Twist20 A σ) :
    ∀ᵐ I ∂volume.restrict (cube20 (n+1)), ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧
      Free18 (Fin.append (ξ + A I) ω) δ t := by
  rw [ae_restrict_iff' (show MeasurableSet (cube20 (n+1)) from measurableSet_Icc),ae_iff]
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add ?_)
  intro ε hε _
  obtain ⟨δ,hδ,hle,hc⟩ := delta_twist_lt20 n d t hs hg (show 0 < (ε:ℝ) by exact_mod_cast hε)
  rw [zero_add,← ENNReal.ofReal_coe_nnreal]
  refine (measure_mono ?_).trans ((twist_loss20 ht h hδ hle ξ hs ha).trans
    (ENNReal.ofReal_le_ofReal hc.le))
  intro I hn
  obtain ⟨hI,hbad⟩ := Classical.not_imp.mp hn
  exact ⟨hI,fun hgood => hbad ⟨δ,hδ,hle,hgood⟩⟩

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Section -/
section

/-! A single periodic frame works for the entire positive action cone.
At fixed external frequency, the surviving compact action sets can
depend on the particular levels and the nonlinear law. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {v : Fin m → V} {α β R : Fin m → ℝ}

open MeasureTheory
open scoped ENNReal
variable {n : ℕ} {s γ t δ σ : ℝ}
variable {E : Frequency d → Fin (n+1) → V} {ξ : Frequency (n+1)}
variable {f : Frequency (n+1) → Frequency (n+1)}

def radii20 (I : Frequency m) : Frequency m := fun j => Real.sqrt (I j)

theorem actions_radii20 {I : Frequency m} (h : I ∈ cube20 m) :
    actions20 (radii20 I) = I := by
  funext j
  exact Real.sq_sqrt (zero_le_one.trans (h.1 j))

def Good20 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (E : Frequency d → Fin m → V) (ξ : Frequency m) (f : Frequency m → Frequency m)
    (r t δ : ℝ) (I : Frequency m) : Prop :=
  Free18 (Fin.append (ξ + f I) ω) δ t ∧ actions20 (radii20 I) = I ∧
    ∃ Z, Shell20 ω a P E ξ (radii20 I) r Z

def Slice20 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (E : Frequency d → Fin (n+1) → V) (ξ : Frequency (n+1))
    (f : Frequency (n+1) → Frequency (n+1)) (r t σ δ : ℝ) : Prop :=
  ∃ J : Set (Frequency (n+1)), J ⊆ cube20 (n+1) ∧ IsCompact J ∧ 0 < volume J ∧
    volume (cube20 (n+1) \ J) ≤ ENNReal.ofReal (twistCost20 n d t σ δ) ∧
    ∀ I ∈ J, Good20 ω a P E ξ f r t δ I

theorem Modes20.good (h : Modes20 ω a P E ξ r)
    {I : Frequency (n+1)} (hi : I ∈ cube20 (n+1))
    (hf : Free18 (Fin.append (ξ + f I) ω) δ t) :
    Good20 ω a P E ξ f r t δ I :=
  ⟨hf,actions_radii20 hi,h.shells _ (fun j => Real.sqrt_pos.mpr (zero_lt_one.trans_le (hi.1 j)))⟩

theorem Modes20.slice (h : Modes20 ω a P E ξ r) (ht : (d:ℝ)+(n+1:ℕ) < t)
    (hw : Free18 ω γ t) (hδ : 0 < δ) (hle : δ ≤ γ) (hs : 0 < σ) (hf : Twist20 f σ)
    (hc : twistCost20 n d t σ δ < 1) :
    Slice20 ω a P E ξ f r t σ δ := by
  obtain ⟨J,hJ,hcJ,hF,hl,hp⟩ := large_twist20 ht hw hδ hle ξ hs hf
  exact ⟨J,hJ,hcJ,hp hc,hl,fun I hi => h.good (hJ hi) (hF I hi)⟩

theorem Modes20.ae (h : Modes20 ω a P E ξ r) (ht : (d:ℝ)+(n+1:ℕ) < t)
    (hw : Free18 ω γ t) (hg : 0 < γ) (hs : 0 < σ) (hf : Twist20 f σ) :
    ∀ᵐ I ∂volume.restrict (cube20 (n+1)), ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧
      Good20 ω a P E ξ f r t δ I := by
  filter_upwards [ae_restrict_mem (show MeasurableSet (cube20 (n+1)) from measurableSet_Icc),
    ae_twist20 ht hw hg ξ hs hf] with I hi hF
  obtain ⟨δ,hd,hle,hf'⟩ := hF
  exact ⟨δ,hd,hle,h.good hi hf'⟩

variable {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
variable {F : Frequency d → MatrixData d} {D : Frequency d → HS}
variable {G Q : Frequency d → Point d → V →L[ℂ] V}
variable {ρ τ M b L : ℝ}

def Selected20 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (T : Point d → V →L[ℂ] V) (i : Fin m → ℕ) (r M : ℝ)
    (v : Fin m → V) (ξ : Frequency m) :=
  (∀ j, ‖v j‖ = 1 ∧ v j (i j) ≠ 0 ∧ (∀ k, a k ≠ a (i j) → v j k = 0) ∧
    |ξ j + a (i j)| ≤ 4*M) ∧ Modes20 ω a P (wave20 T v) ξ r

def bare20 (A : Frequency d → ℕ → ℝ) (φ : ℕ → ℕ) (D : Frequency d → HS)
    (i l : Fin m → ℕ) (x : Frequency d) : Frequency m :=
  (fun j => -edgeList18 (-(D x)) (l j)) - ((A x ∘ φ) ∘ i)

theorem Family19.indexed20 (h : Family19 S A φ F D G Q ρ γ τ M b c L)
    (hx : ω ∈ S) (hw : Wiener ρ (F ω)) (ha : Anti (F ω))
    (i : Fin m → ℕ) (hi : Function.Injective ((A ω ∘ φ) ∘ i)) :
    ∃ v l, Selected20 ω (A ω ∘ φ) (synth (F ω)) (G ω) i (ρ/2) M v (bare20 A φ D i l ω) := by
  classical
  obtain ⟨hb,hb'⟩ := h.block ω hx
  have H := h.flow ω hx
  have hr : 0 < ρ := by linarith only [H.positive]
  choose v l hn hnz hs he using fun j => hb.modeAt19 (i j)
  refine ⟨v,l,fun j => ⟨hn j,hnz j,hs j,?_⟩,?_⟩
  · simp only [bare20,Pi.sub_apply,Function.comp_apply,sub_add_cancel,abs_neg]
    exact (edgeList18_bound _ _).trans ((norm_neg _).trans_le hb')
  exact H.modes20 (wiener_cont hw (half_lt_self hr))
    (fun θ => synth_anti_real hw ha θ ((real_lift θ).mem hr)) hs hn hi he

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Product -/
section

/-! A compact joint set of external frequencies and internal actions.
The centre need be continuous only on the prescribed compact frequency set. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
open scoped ENNReal
variable {n d : ℕ} {Ω : Set (Frequency d)} {γ t δ σ : ℝ}
  {ξ : Frequency d → Frequency (n+1)} {A : Frequency (n+1) → Frequency (n+1)}

theorem joint_continuous20 (hc : ContinuousOn ξ Ω) (ha : Continuous A) :
    ContinuousOn (fun p : Frequency d × Frequency (n+1) =>
      Fin.append (ξ p.1 + A p.2) p.1) (Ω ×ˢ cube20 (n+1)) := by
  have hx : ContinuousOn (fun p : Frequency d × Frequency (n+1) => ξ p.1 + A p.2)
      (Ω ×ˢ cube20 (n+1)) :=
    (hc.comp continuousOn_fst (fun _ h => h.1)).add (ha.comp_continuousOn continuousOn_snd)
  refine continuousOn_pi.mpr fun i => Fin.addCases (m := n+1) (n := d) ?_ ?_ i
  · intro j
    simp only [Fin.append_left]
    exact (continuousOn_pi.mp hx) j
  · intro j
    simp only [Fin.append_right]
    exact (continuous_apply j).comp_continuousOn continuousOn_fst

theorem free_closed20 (m : ℕ) (δ t : ℝ) :
    IsClosed {x : Frequency m | Free18 x δ t} := by
  simp only [Free18, Set.ofPred_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => ?_
  have hk : Continuous (mode k) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  exact isClosed_le continuous_const (hk.abs.mul continuous_const)

/-- The same Diophantine constant works throughout a compact joint set.
The relative loss bound is uniform in the external frequency. -/
theorem product_twist20 (hΩ : IsCompact Ω) (ht : (d:ℝ)+(n+1:ℕ) < t)
    (hw : ∀ ω ∈ Ω, Free18 ω γ t) (hδ : 0 < δ) (hle : δ ≤ γ)
    (hc : ContinuousOn ξ Ω) (hs : 0 < σ) (ha : Twist20 A σ) :
    ∃ S : Set (Frequency d × Frequency (n+1)), S ⊆ Ω ×ˢ cube20 (n+1) ∧ IsCompact S ∧
      (∀ p ∈ S, Free18 (Fin.append (ξ p.1 + A p.2) p.1) δ t) ∧
      (∀ x ∈ Ω, volume (cube20 (n+1) \ Prod.mk x ⁻¹' S) ≤
        ENNReal.ofReal (twistCost20 n d t σ δ)) ∧
      volume ((Ω ×ˢ cube20 (n+1)) \ S) ≤ volume Ω * ENNReal.ofReal (twistCost20 n d t σ δ) := by
  let D := Ω ×ˢ cube20 (n+1)
  let S := {p ∈ D | Free18 (Fin.append (ξ p.1 + A p.2) p.1) δ t}
  have hD : IsCompact D := hΩ.prod isCompact_Icc
  have hS : IsClosed S := (joint_continuous20 hc ha.continuous).preimage_isClosed_of_isClosed
    hD.isClosed (free_closed20 _ δ t)
  refine ⟨S, fun _ h => h.1, hD.of_isClosed_subset hS (fun _ h => h.1), fun _ h => h.2, ?_, ?_⟩
  · intro x hx
    refine (measure_mono ?_).trans (twist_loss20 ht (hw x hx) hδ hle (ξ x) hs ha)
    exact fun _ h => ⟨h.1, fun hg => h.2 ⟨⟨hx,h.1⟩,hg⟩⟩
  have hm : MeasurableSet (D \ S) := hD.measurableSet.diff hS.measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  calc
    _ ≤ ∫⁻ ω, Ω.indicator (fun _ => ENNReal.ofReal (twistCost20 n d t σ δ)) ω ∂volume := by
      refine lintegral_mono fun ω => ?_
      by_cases hω : ω ∈ Ω
      · rw [Set.indicator_of_mem hω]
        refine (measure_mono ?_).trans (twist_loss20 ht (hw ω hω) hδ hle (ξ ω) hs ha)
        exact fun _ h => ⟨h.1.2, fun hgood => h.2 ⟨h.1, hgood⟩⟩
      · rw [Set.indicator_of_notMem hω]
        have he : Prod.mk ω ⁻¹' (D \ S) = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h => hω h.1.1
        rw [he, measure_empty]
    _ = _ := by rw [lintegral_indicator_const hΩ.measurableSet, mul_comm]

/-- A single compact set works simultaneously for every member of a countable
family. Each member gets its own positive constant, uniform on that set. -/
theorem countable_product20 {ι : Type*} [Countable ι]
    {ξ : ι → Frequency d → Frequency (n+1)} (hΩ : IsCompact Ω)
    (ht : (d:ℝ)+(n+1:ℕ) < t) (hw : ∀ ω ∈ Ω, Free18 ω γ t) (hg : 0 < γ)
    (hc : ∀ j, ContinuousOn (ξ j) Ω) (hs : 0 < σ) (ha : Twist20 A σ) :
    ∀ ε : ℝ, 0 < ε →
      ∃ (δ : ι → ℝ) (J : Set (Frequency d × Frequency (n+1))),
        (∀ j, 0 < δ j ∧ δ j ≤ γ) ∧ J ⊆ Ω ×ˢ cube20 (n+1) ∧ IsCompact J ∧
        volume ((Ω ×ˢ cube20 (n+1)) \ J) ≤ volume Ω * ENNReal.ofReal ε ∧
        (∀ x ∈ Ω, volume (cube20 (n+1) \ Prod.mk x ⁻¹' J) ≤ ENNReal.ofReal ε) ∧
        ∀ p ∈ J, ∀ j, Free18 (Fin.append (ξ j p.1 + A p.2) p.1) (δ j) t := by
  intro ε hε
  obtain ⟨b, hb, hsum⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.ofReal_pos.mpr hε).ne' ι
  choose δ hd hle hcost using fun j => delta_twist_lt20 n d t hs hg
    (show 0 < (b j : ℝ) by exact_mod_cast hb j)
  choose S _ hK hF hfibre hloss using fun j =>
    product_twist20 hΩ ht hw (hd j) (hle j) (hc j) hs ha
  let D := Ω ×ˢ cube20 (n+1)
  let J := D ∩ ⋂ j, S j
  have hD : IsCompact D := hΩ.prod isCompact_Icc
  refine ⟨δ, J, fun j => ⟨hd j, hle j⟩, Set.inter_subset_left,
    hD.inter_right (isClosed_iInter fun j => (hK j).isClosed), ?_, ?_,
    fun p hp j => hF j p (Set.mem_iInter.mp hp.2 j)⟩
  case refine_2 =>
    intro x hx
    have hsub : cube20 (n+1) \ Prod.mk x ⁻¹' J ⊆ ⋃ j, cube20 (n+1) \ Prod.mk x ⁻¹' (S j) := by
      intro I hI
      by_contra hn
      exact hI.2 ⟨⟨hx,hI.1⟩,Set.mem_iInter.mpr fun j => by
        by_contra h
        exact hn (Set.mem_iUnion.mpr ⟨j,hI.1,h⟩)⟩
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    refine le_trans (ENNReal.tsum_le_tsum fun j => (hfibre j x hx).trans ?_) hsum.le
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hcost j).le
  have hsub : D \ J ⊆ ⋃ j, D \ S j := by
    intro p hp
    by_contra hn
    exact hp.2 ⟨hp.1, Set.mem_iInter.mpr fun j => by
      by_contra h
      exact hn (Set.mem_iUnion.mpr ⟨j, hp.1, h⟩)⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum.le (show 0 ≤ volume Ω from zero_le))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j => (hloss j).trans ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hcost j).le) zero_le

/-- A relative loss strictly less than one leaves positive product volume. -/
theorem product_pos20 {J : Set (Frequency d × Frequency (n+1))} {ε : ℝ}
    (hΩ : IsCompact Ω) (hp : 0 < volume Ω) (he : ε < 1)
    (hloss : volume ((Ω ×ˢ cube20 (n+1)) \ J) ≤ volume Ω * ENNReal.ofReal ε) :
    0 < volume J := by
  let D := Ω ×ˢ cube20 (n+1)
  have hvol : volume D = volume Ω := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_cube20, mul_one]
  have hlt : volume (D \ J) < volume D := by
    rw [hvol]
    refine hloss.trans_lt ?_
    have he' := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr he
    rw [ENNReal.ofReal_one] at he'
    simpa only [mul_one] using ENNReal.mul_lt_mul_right hp.ne'
      (hΩ.measure_lt_top (μ := volume)).ne he'
  have hsum : volume D ≤ volume J + volume (D \ J) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro p hp'
    by_cases hj : p ∈ J
    · exact Or.inl hj
    exact Or.inr ⟨hp', hj⟩
  by_contra! hn
  rw [nonpos_iff_eq_zero.mp hn, zero_add] at hsum
  exact hlt.not_ge hsum

end KAMDrift.MatrixNF


end
end

/- KAMTwist.Atlas -/
section

/-! The list of all labels is countable, even with arbitrary degeneracy.
Control the product parameters for the full list before choosing any
eigenvectors. No regularity of a choice of eigenvectors is assumed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {v : Fin m → V} {α β R : Fin m → ℝ}

open MeasureTheory
open scoped ENNReal
variable {n : ℕ} {s γ t δ σ : ℝ}
variable {f : Frequency (n+1) → Frequency (n+1)}
variable {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
variable {F : Frequency d → MatrixData d} {D : Frequency d → HS}
variable {G Q : Frequency d → Point d → V →L[ℂ] V}
variable {ρ τ M b L : ℝ}

theorem Family19.continuous_bare20 (h : Family19 S A φ F D G Q ρ γ τ M b c L)
    (hu : ∀ x ∈ S, ∀ y ∈ S, ∀ j, |A x j-A y j| ≤ 1/8*‖x-y‖)
    (i l : Fin m → ℕ) : ContinuousOn (bare20 A φ D i l) S := by
  refine continuousOn_pi.mpr fun j => ?_
  have hh : LipschitzOnWith (Real.toNNReal b) (fun x => edgeList18 (-D x) (l j)) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,dist_eq_norm]
    refine (edgeList18_lip _ _ _).trans ?_
    rw [neg_sub_neg,norm_sub_rev]
    exact (h.drift x hx y hy).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  have ha : LipschitzOnWith (1/8) (fun x => A x (φ (i j))) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,dist_eq_norm]
    simpa using hu x hx y hy (φ (i j))
  exact hh.continuousOn.neg.sub ha.continuousOn

abbrev Labels20 (m : ℕ) := (Fin m → ℕ) × (Fin m → ℕ)

def Joint20 (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ)
    (φ : ℕ → ℕ) (F : Frequency d → MatrixData d)
    (D : Frequency d → HS) (G : Frequency d → Point d → V →L[ℂ] V)
    (ρ M γ t : ℝ) (f : Frequency (n+1) → Frequency (n+1)) (ε : ℝ) : Prop :=
  ∃ (δ : Labels20 (n+1) → ℝ) (J : Set (Frequency d × Frequency (n+1))),
    (∀ j, 0 < δ j ∧ δ j ≤ γ) ∧ J ⊆ S ×ˢ cube20 (n+1) ∧ IsCompact J ∧ 0 < volume J ∧
    volume ((S ×ˢ cube20 (n+1)) \ J) ≤ volume S * ENNReal.ofReal ε ∧
    (∀ ω ∈ S, volume (cube20 (n+1) \ Prod.mk ω ⁻¹' J) ≤ ENNReal.ofReal ε) ∧
    ∀ ω ∈ S, ∀ i : Fin (n+1) → ℕ, Function.Injective (φ ∘ i) →
      ∃ v l, let ξ := bare20 A φ D i l ω
      Selected20 ω (A ω ∘ φ) (synth (F ω)) (G ω) i (ρ/2) M v ξ ∧
      ∀ I, (ω,I) ∈ J → Good20 ω (A ω ∘ φ) (synth (F ω)) (wave20 (G ω) v)
        ξ f (ρ/2) t (δ (i,l)) I

structure Atlas20 (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ)
    (φ : ℕ → ℕ) (F : Frequency d → MatrixData d)
    (D : Frequency d → HS) (G Q : Frequency d → Point d → V →L[ℂ] V)
    (ρ γ τ M b c L s : ℝ) : Prop where
  base : Result19 S A φ F D G Q ρ γ τ M b c L s
  compact : IsCompact S
  positive : 0 < volume S
  gamma : 0 < γ
  slow : ∀ x ∈ S, ∀ y ∈ S, ∀ j, |A x j-A y j| ≤ 1/8*‖x-y‖
  select : ∀ ω ∈ S, ∀ m, ∀ i : Fin m → ℕ, Function.Injective (φ ∘ i) →
    ∃ v l, Selected20 ω (A ω ∘ φ) (synth (F ω)) (G ω) i (ρ/2) M v (bare20 A φ D i l ω)

theorem Result19.atlas (h : Result19 S A φ F D G Q ρ γ τ M b c L s)
    (hc : IsCompact S) (hp : 0 < volume S) (hg : 0 < γ)
    (hu : ∀ x ∈ S, ∀ y ∈ S, ∀ j, |A x j-A y j| ≤ 1/8*‖x-y‖)
    (ha : ∀ x ∈ S, Function.Injective (A x))
    (hf : ∀ x ∈ S, Wiener ρ (F x) ∧ Anti (F x)) :
    Atlas20 S A φ F D G Q ρ γ τ M b c L s :=
  ⟨h,hc,hp,hg,hu,fun x hx _ i hi =>
    h.family.indexed20 hx (hf x hx).1 (hf x hx).2 i ((ha x hx).comp hi)⟩

theorem Atlas20.joint (h : Atlas20 S A φ F D G Q ρ γ τ M b c L s)
    (ht : (d:ℝ)+(n+1:ℕ) < t) (hst : s ≤ t)
    (hs : 0 < σ) (hf : Twist20 f σ) {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    Joint20 S A φ F D G ρ M γ t f ε := by
  have hw (x) (hx : x ∈ S) := free_raise20 h.gamma (h.base.free x hx) hst
  have hc (j : Labels20 (n+1)) := h.base.family.continuous_bare20 h.slow j.1 j.2
  obtain ⟨δ,J,hd,hJ,hcJ,hl,hfibre,hF⟩ :=
    countable_product20 h.compact ht hw h.gamma hc hs hf ε he
  refine ⟨δ,J,hd,hJ,hcJ,product_pos20 h.compact h.positive he' hl,hl,hfibre,?_⟩
  intro x hx i hi
  obtain ⟨v,l,hv⟩ := h.select x hx _ i hi
  exact ⟨v,l,hv,fun I hI => hv.2.good (hJ hI).2 (hF (x,I) hI (i,l))⟩

theorem Atlas20.uniform (h : Atlas20 S A φ F D G Q ρ γ τ M b c L s)
    (ht : (d:ℝ)+(n+1:ℕ) < t) (hst : s ≤ t) (hs : 0 < σ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧ twistCost20 n d t σ δ < 1/2 ∧
      ∀ ω ∈ S, ∀ i : Fin (n+1) → ℕ, Function.Injective (φ ∘ i) →
        ∃ v ξ, Selected20 ω (A ω ∘ φ) (synth (F ω)) (G ω) i (ρ/2) M v ξ ∧
          ∀ f, Twist20 f σ →
            Slice20 ω (A ω ∘ φ) (synth (F ω)) (wave20 (G ω) v) ξ f (ρ/2) t σ δ := by
  obtain ⟨δ,hd,hle,hc⟩ := delta_twist20 n d t hs h.gamma
  refine ⟨δ,hd,hle,hc,?_⟩
  intro x hx i hi
  obtain ⟨v,l,hv⟩ := h.select x hx _ i hi
  exact ⟨v,_,hv,fun _ hf => hv.2.slice ht (free_raise20 h.gamma (h.base.free x hx) hst)
    hd hle hs hf (by linarith)⟩

end KAMDrift.MatrixNF

end
end

/- KAMTwist.Joint -/
section

/-! Joint continuity in the initial external phase, elapsed time and initial
Hilbert state. The unbounded free group is used only in the strong topology. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d m : ℕ} {ω : Frequency d} {a : ℕ → ℝ} {P : Point d → HS}
variable {B : HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {E : Frequency d → Fin m → V} {f : Frequency m → Frequency m}
variable {S : Frequency d → ℝ → V ≃ V} {ξ : Frequency m}

private theorem gauge_cont20 (J : BlockFlow ω a P B T r c) :
    Continuous (fun θ => T (lift θ)) := by
  have hl : Continuous (@lift d) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  exact J.hol.continuousOn.comp_continuous hl fun θ => (real_lift θ).mem J.positive

theorem BlockFlow.continuous_wave20 (J : BlockFlow ω a P B T r c) (v : Fin m → V) :
    Continuous (wave20 T v) :=
  continuous_pi fun _ => (gauge_cont20 J).clm_apply continuous_const

/-- Inverting a moving unitary gauge is jointly continuous on vectors.
Testing against the inverse at one fixed base point suffices. -/
private theorem inverse_cont20 (J : BlockFlow ω a P B T r c)
    {Q : Frequency d → V → V} (hq : ∀ θ x, T (lift θ) (Q θ x) = x) :
    Continuous (fun p : Frequency d × V => Q p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc : Continuous (fun q : Frequency d × V => dist q.2 (T (lift q.1) (Q p.1 p.2))) :=
    continuous_snd.dist (((gauge_cont20 J).comp continuous_fst).clm_apply continuous_const)
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have he : (fun q : Frequency d × V => dist (Q q.1 q.2) (Q p.1 p.2)) =
      (fun q => dist q.2 (T (lift q.1) (Q p.1 p.2))) := by
    funext q
    rw [dist_eq_norm,← J.unitary q.1,map_sub,hq,dist_eq_norm]
  rw [he]
  simpa only [ContinuousAt,hq,dist_self] using hc.continuousAt (x := p)

private theorem basis_cont20 (a : ℕ → ℝ) (B : HS) :
    Continuous (fun p : ℝ × V => basisFlow a B p.2 p.1) := by
  have hc : Continuous (fun t : ℝ => NormedSpace.exp (t • (mv B).restrictScalars ℝ)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (hasDerivAt_exp_smul_const' ((mv B).restrictScalars ℝ) t).continuousAt
  exact (rotateR_continuous a).comp
    (continuous_fst.prodMk ((hc.comp continuous_fst).clm_apply continuous_snd))

theorem BlockFlow.joint_linear20 (J : BlockFlow ω a P B T r c) :
    ∃ W : Frequency d → V → ℝ → V,
      (∀ θ x, IsTrajectory ω a P (lift θ) (W θ x) ∧ W θ x 0 = x) ∧
      Continuous (fun p : Frequency d × ℝ × V => W p.1 p.2.2 p.2.1) := by
  choose Q hQ using fun θ => J.inverse (lift θ) ((real_lift θ).mem J.positive)
  have hq (θ x) := ((hQ θ).2 x).1
  let W := fun θ x t => T (path ω (lift θ) t) (basisFlow a B (Q θ x) t)
  refine ⟨W,fun θ x => ⟨J.equation _ ((real_lift θ).mem J.positive) _,?_⟩,?_⟩
  · simp only [W,path_zero,basisFlow,orbit_zero,rotateR_zero,hq]
  · have hi := inverse_cont20 J (Q := fun θ x => Q θ x) hq
    have hp : Continuous (fun p : Frequency d × ℝ × V => p.1 + p.2.1 • ω) :=
      continuous_fst.add (continuous_snd.fst.smul continuous_const)
    simp only [W,path_eq20]
    exact ((gauge_cont20 J).comp hp).clm_apply ((basis_cont20 a B).comp
      (continuous_snd.fst.prodMk (hi.comp (continuous_fst.prodMk continuous_snd.snd))))

private theorem rays_cont20 (hE : Continuous E) (ω : Frequency d)
    (ξ : Frequency m) (j : Fin m) :
    Continuous (fun p : Frequency d × ℝ => rays20 ω p.1 E ξ p.2 j) := by
  have hc : Continuous (fun p : Frequency d × ℝ => symbol (ξ j * p.2)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd))
  have hp : Continuous (fun p : Frequency d × ℝ => p.1 + p.2 • ω) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  exact (Complex.continuous_exp.comp hc).smul ((continuous_apply j).comp (hE.comp hp))

private theorem twist_joint20 {W : Frequency d → V → ℝ → V}
    (hc : Continuous (fun p : Frequency d × ℝ × V => W p.1 p.2.2 p.2.1))
    (hf : Continuous f) (hE : Continuous E) (ω : Frequency d) (ξ : Frequency m) :
    Continuous (fun p : Frequency d × ℝ × V =>
      twist20 (rays20 ω p.1 E ξ) f p.2.2 (W p.1 p.2.2) p.2.1) := by
  have hi (j : Fin m) : Continuous (fun p : Frequency d × ℝ × V =>
      ⟪rays20 ω p.1 E ξ 0 j,p.2.2⟫_ℂ) :=
    ((rays_cont20 hE ω ξ j).comp (continuous_fst.prodMk continuous_const)).inner
      continuous_snd.snd
  have ha : Continuous (fun p : Frequency d × ℝ × V =>
      amps20 (rays20 ω p.1 E ξ 0) p.2.2) :=
    continuous_pi fun j => (hi j).norm.pow 2
  unfold twist20
  apply hc.add
  apply continuous_finsetSum
  intro j _
  have hb : Continuous (fun p : Frequency d × ℝ × V =>
      f (amps20 (rays20 ω p.1 E ξ 0) p.2.2) j) :=
    (continuous_apply j).comp (hf.comp ha)
  have hq : Continuous (fun p : Frequency d × ℝ × V =>
      symbol (f (amps20 (rays20 ω p.1 E ξ 0) p.2.2) j * p.2.1)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (hb.mul continuous_snd.fst))
  exact (((Complex.continuous_exp.comp hq).sub continuous_const).mul (hi j)).smul
    ((rays_cont20 hE ω ξ j).comp (continuous_fst.prodMk continuous_snd.fst))

/-- The physical cocycle acts jointly continuously in all three variables. -/
theorem Cocycle20.joint (h : Cocycle20 ω a P E f S) (hf : Continuous f)
    (J : BlockFlow ω a P B T r c) (hE : Continuous E)
    (H : ∀ θ, Moving20 ω a P (lift θ) (rays20 ω θ E ξ)) :
    Continuous (fun p : Frequency d × ℝ × V => S p.1 p.2.1 p.2.2) := by
  obtain ⟨W,hW,hc⟩ := J.joint_linear20
  have eq : (fun p : Frequency d × ℝ × V => S p.1 p.2.1 p.2.2) =
      (fun p => twist20 (rays20 ω p.1 E ξ) f p.2.2 (W p.1 p.2.2) p.2.1) := by
    funext p
    have hu := (driven_rays20 ω p.1 E ξ f _).mp (h.solves p.1 p.2.2)
    obtain ⟨hw,he⟩ := hW p.1 p.2.2
    exact congrFun (hu.unique ((H p.1).twist f hw he) (H p.1) hf
      (by rw [h.zero,twist20_zero,he])) p.2.1
  rw [eq]
  exact twist_joint20 hc hf hE ω ξ

/-- The inverse cocycle is continuous in the same three variables. -/
theorem Cocycle20.joint_inverse (h : Cocycle20 ω a P E f S)
    (hc : Continuous (fun p : Frequency d × ℝ × V => S p.1 p.2.1 p.2.2)) :
    Continuous (fun p : Frequency d × ℝ × V => (S p.1 p.2.1).symm p.2.2) := by
  simp_rw [h.inverse]
  exact hc.comp ((continuous_fst.add (continuous_snd.fst.smul continuous_const)).prodMk
    (continuous_snd.fst.neg.prodMk continuous_snd.snd))

theorem Cocycle20.joint_of_hol (h : Cocycle20 ω a P E f S) (hf : Continuous f)
    (J : BlockFlow ω a P B T r c)
    (hE : ∀ j, ∃ F : Point d → V, DifferentiableOn ℂ F (strip d r) ∧ ∀ θ, F (lift θ) = E θ j)
    (H : ∀ θ, Moving20 ω a P (lift θ) (rays20 ω θ E ξ)) :
    Continuous (fun p : Frequency d × ℝ × V => S p.1 p.2.1 p.2.2) := by
  refine h.joint hf J (continuous_pi fun j => ?_) H
  obtain ⟨F,hF,hfE⟩ := hE j
  have hl : Continuous (@lift d) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hc : Continuous (fun θ => F (lift θ)) :=
    hF.continuousOn.comp_continuous hl fun θ => (real_lift θ).mem J.positive
  simpa only [hfE] using hc

/-- On the lifted phase space the skew product has inverse given by negative time. -/
def Cocycle20.skewHomeomorph (h : Cocycle20 ω a P E f S)
    (hc : Continuous (fun p : Frequency d × ℝ × V => S p.1 p.2.1 p.2.2)) (t : ℝ) :
    (Frequency d × V) ≃ₜ (Frequency d × V) where
  toFun := fun p => (p.1+t • ω,S p.1 t p.2)
  invFun := fun p => (p.1+(-t) • ω,S p.1 (-t) p.2)
  left_inv := by
    rintro ⟨θ,x⟩
    simp only [h.add,add_neg_cancel,h.zero,neg_smul,add_neg_cancel_right]
  right_inv := by
    rintro ⟨θ,x⟩
    simp only [h.add,neg_add_cancel,h.zero]
    simp only [neg_smul,neg_add_cancel_right]
  continuous_toFun := (continuous_fst.add continuous_const).prodMk
    (hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  continuous_invFun := (continuous_fst.add continuous_const).prodMk
    (hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))

theorem Cocycle20.skew_add (h : Cocycle20 ω a P E f S)
    (hc : Continuous (fun p : Frequency d × ℝ × V => S p.1 p.2.1 p.2.2))
    (s t : ℝ) (p : Frequency d × V) :
    h.skewHomeomorph hc t (h.skewHomeomorph hc s p) = h.skewHomeomorph hc (s+t) p := by
  change (p.1+s • ω+t • ω,S (p.1+s • ω) t (S p.1 s p.2)) = (p.1+(s+t) • ω,S p.1 (s+t) p.2)
  rw [h.add,add_smul,add_assoc]

end KAMDrift.MatrixNF

end
end
