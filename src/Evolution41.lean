import Spatial41

/-! Global coordinate evolutions on the balanced shell. Time composition follows by
translation of a solution and uniqueness for the site equations. -/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}
variable {c : Chain40 Ω δ γ γ₀ h e}

abbrev CoordinateField41 (d : ℕ) := Frequency d → Pair25 → Fin 2 → ℕ → ℂ

/-- Continuous trajectories with a strong angular derivative and all site derivatives. -/
structure CoordinateSolution41 (Ω : Frequency d) (V : CoordinateField41 d)
    (x : ℝ → Point40 d) : Prop where
  continuous : Continuous x
  angle : ∀ t, HasDerivAt (fun s => (x s).1) Ω t
  coord : ∀ t j k, HasDerivAt (fun s => (x s).2 j k) (V (x t).1 (x t).2 j k) t

namespace CoordinateSolution41

variable {V : CoordinateField41 d} {x : ℝ → Point40 d}

private theorem translate_deriv (t s : ℝ) : HasDerivAt (fun u : ℝ => u+t) 1 s := by
  exact (hasDerivAt_id' s).add_const t

theorem shift (r : CoordinateSolution41 Ω V x) (t : ℝ) :
    CoordinateSolution41 Ω V (fun s => x (s+t)) where
  continuous := r.continuous.comp (continuous_id.add continuous_const)
  angle s := by
    simpa only [Function.comp_def, one_smul] using
      (r.angle (s+t)).scomp s (translate_deriv t s)
  coord s j k := by
    simpa only [Function.comp_def, one_smul] using
      (r.coord (s+t) j k).scomp s (translate_deriv t s)

theorem angle_eq (r : CoordinateSolution41 Ω V x) {z : Point40 d} (h₀ : x 0 = z) :
    (fun t => (x t).1) = angle41 Ω z.1 := by
  have hangle₀ : (x 0).1 = angle41 Ω z.1 0 := by
    rw [h₀]
    simp [angle41]
  have hconst : LipschitzWith 0 (fun _ : Frequency d => Ω) :=
    lipschitzWith_iff_dist_le_mul.mpr fun _ _ => by simp
  exact ODE_solution_unique_univ (v := fun _ _ => Ω) (s := fun _ => Set.univ)
    (fun _ => hconst.lipschitzOnWith) (fun t => ⟨r.angle t, Set.mem_univ _⟩)
    (fun t => ⟨angle41_deriv Ω z.1 t, Set.mem_univ _⟩) hangle₀

end CoordinateSolution41

/-- A time action on the balanced shell with sitewise existence and uniqueness.
Competing solutions in the uniqueness field need not be assumed to stay on the shell. -/
structure ShellCoordinateFlow41 (Ω : Frequency d) (m : ℝ) (V : CoordinateField41 d)
    (F : ℝ → Point40 d → Point40 d) : Prop where
  orbit : ∀ {z}, Shell40 m z → CoordinateSolution41 Ω V (fun t => F t z)
  shell : ∀ {z}, Shell40 m z → ∀ t, Shell40 m (F t z)
  time_zero : ∀ z, F 0 z = z
  time_add : ∀ {z}, Shell40 m z → ∀ s t, F (s+t) z = F s (F t z)
  inverse : ∀ {z}, Shell40 m z → ∀ t, F (-t) (F t z) = z ∧ F t (F (-t) z) = z
  unique : ∀ {z : Point40 d} {x : ℝ → Point40 d}, Shell40 m z →
    x 0 = z → CoordinateSolution41 Ω V x → x = fun t => F t z

namespace ShellCoordinateFlow41

variable {V : CoordinateField41 d} {F : ℝ → Point40 d → Point40 d}

theorem of_unique
    (ho : ∀ {z}, Shell40 m z → CoordinateSolution41 Ω V (fun t => F t z))
    (hs : ∀ {z}, Shell40 m z → ∀ t, Shell40 m (F t z))
    (hzero : ∀ z, F 0 z = z)
    (hu : ∀ {z : Point40 d} {x : ℝ → Point40 d}, Shell40 m z →
      x 0 = z → CoordinateSolution41 Ω V x → x = fun t => F t z) :
    ShellCoordinateFlow41 Ω m V F := by
  have hadd {z : Point40 d} (hz : Shell40 m z) (s t : ℝ) :
      F (s+t) z = F s (F t z) := by
    have hinit : (fun u => F (u+t) z) 0 = F t z := by simp only [zero_add]
    have he := hu (hs hz t) hinit ((ho hz).shift t)
    exact congrFun he s
  refine ⟨ho, hs, hzero, @hadd, ?_, hu⟩
  intro z hz t
  constructor
  · rw [← hadd hz (-t) t, neg_add_cancel, hzero]
  · rw [← hadd hz t (-t), add_neg_cancel, hzero]

end ShellCoordinateFlow41

theorem ReducedFlow41.spatialOrbit41_unique {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (a : ℕ → ℝ) (w : ℝ) (hf : Continuous f)
    {B : ℝ} (hB : ∀ b, |f b| ≤ B) {z : Point40 d} (hz : Shell40 m z)
    {x : ℝ → Point40 d} (hx₀ : x 0 = z)
    (hx : CoordinateSolution41 Ω (spatialVelocity41 a w m ε f) x) :
    x = c.spatialOrbit41 hh a w m z := by
  have hangle := hx.angle_eq hx₀
  have hb : Continuous (angle41 Ω z.1) :=
    continuous_iff_continuousAt.mpr fun t => (angle41_deriv Ω z.1 t).continuousAt
  have hsite (t : ℝ) (j : Fin 2) (k : ℕ) :
      HasDerivAt (fun s => (x s).2 j k)
        (spatialVelocity41 a w m ε f (angle41 Ω z.1 t) (x t).2 j k) t := by
    rw [← congrFun hangle t]
    exact hx.coord t j k
  have hinit : (x 0).2 = (c.spatialOrbit41 hh a w m z 0).2 := by
    rw [hx₀, c.spatialOrbit41_zero]
  have hstate := spatial_solution_unique41 a w hb hf hB
    (continuous_snd.comp hx.continuous)
    (continuous_snd.comp (r.spatialOrbit41_continuous a w hz))
    hsite (r.spatialOrbit41_coord a w hz) hinit
  funext t
  exact Prod.ext (congrFun hangle t) (congrFun hstate t)

/-- The full diagonal-coordinate evolution from the actual reduced chain. -/
theorem ReducedFlow41.fullSpatialFlow41 {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (a : ℕ → ℝ) (w : ℝ) (hf : Continuous f)
    {B : ℝ} (hB : ∀ b, |f b| ≤ B) :
    ShellCoordinateFlow41 Ω m (spatialVelocity41 a w m ε f)
      (fun t z => c.spatialOrbit41 hh a w m z t) :=
  ShellCoordinateFlow41.of_unique
    (fun {z} hz => ⟨r.spatialOrbit41_continuous a w hz,
      c.spatialOrbit41_angle_deriv hh a w m z, r.spatialOrbit41_coord a w hz⟩)
    (fun {z} hz => r.spatialOrbit41_shell a w (z := z) hz)
    (c.spatialOrbit41_zero hh a w m)
    (fun {z x} hz hinit hsol =>
      r.spatialOrbit41_unique a w hf hB (z := z) hz (x := x) hinit hsol)

section Train

variable {T : Train26 d} {a : ℕ → ℝ}

def Train26.encodeSpatial41 (T : Train26 d) (z : Point40 d) : Point40 d :=
  (z.1, T.act (base25 z.1) z.2)

def Train26.decodeSpatial41 (T : Train26 d) (z : Point40 d) : Point40 d :=
  (z.1, T.undo (base25 z.1) z.2)

theorem Train26.encodeSpatial41_decodeSpatial41 (T : Train26 d) (z : Point40 d) :
    T.encodeSpatial41 (T.decodeSpatial41 z) = z :=
  Prod.ext rfl (T.act_undo (base25 z.1) z.2)

theorem Train26.decodeSpatial41_encodeSpatial41 (T : Train26 d) (z : Point40 d) :
    T.decodeSpatial41 (T.encodeSpatial41 z) = z :=
  Prod.ext rfl (T.undo_act (base25 z.1) z.2)

theorem Train26.decodeSpatial41_shell (T : Train26 d) {z : Point40 d}
    (hz : Shell40 m z) : Shell40 m (T.decodeSpatial41 z) := by
  have he : Shell40 m (T.encodeSpatial41 (T.decodeSpatial41 z)) := by
    rw [T.encodeSpatial41_decodeSpatial41]
    exact hz
  exact (T.act_shell41 z.1 (T.undo (base25 z.1) z.2)).mp he

/-- Start the train-coordinate evolution at its specified physical state. The
initial state of the diagonal evolution is obtained using the inverse train. -/
def Chain40.trainEvolution41 (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h)
    (T : Train26 d) (a : ℕ → ℝ) (w m : ℝ) (t : ℝ) (z : Point40 d) : Point40 d :=
  c.trainSpatialOrbit41 hh T a w m (T.decodeSpatial41 z) t

theorem Chain40.trainEvolution41_zero (c : Chain40 Ω δ γ γ₀ h e)
    (hh : 0 < h) (T : Train26 d) (a : ℕ → ℝ) (w m : ℝ) (z : Point40 d) :
    c.trainEvolution41 hh T a w m 0 z = z := by
  change T.encodeSpatial41 (c.spatialOrbit41 hh a w m (T.decodeSpatial41 z) 0) = z
  rw [c.spatialOrbit41_zero, T.encodeSpatial41_decodeSpatial41]


set_option maxHeartbeats 2000000 in
/-- Remove the common train from a continuous solution of its site equations.
The controlled drift cancels in the inverse coordinate formula. -/
theorem Control28.spatial_reverse41 (H : Control28 T a Ω) (w : ℝ) (b : Frequency d)
    (hf : Continuous f) {y : ℝ → Pair25} (hy : Continuous y)
    (hsite : ∀ t j k, HasDerivAt (fun s => y s j k)
      (trainSpatialVelocity41 H w m ε f (angle41 Ω b t) (y t) j k) t)
    (t : ℝ) (j : Fin 2) (k : ℕ) :
    HasDerivAt (fun s => T.undo (base25 (angle41 Ω b s)) (y s) j k)
      (spatialVelocity41 a w m ε f (angle41 Ω b t)
        (T.undo (base25 (angle41 Ω b t)) (y t)) j k) t := by
  let q : ℝ → Frequency d := angle41 Ω b
  let p : ℝ → Ang25 d := fun s => base25 (q s)
  let v : ℝ → Space25 := fun s =>
    symbol w • y s j + target41 m ε f (q s) (y s) j +
      T.top (p s) (H.total (p s) (T.bottom (p s) (y s j)))
  have hq : Continuous q :=
    continuous_iff_continuousAt.mpr fun s => (angle41_deriv Ω b s).continuousAt
  have hp : Continuous p := cont25_base Ω b
  have hyj : Continuous (fun s => y s j) := (continuous_apply j).comp hy
  have hbottom : Continuous (fun s => T.bottom (p s) (y s j)) :=
    (T.bottom_cont.comp hp).clm_apply hyj
  have htotal : Continuous (fun s => H.total (p s) (T.bottom (p s) (y s j))) :=
    (H.total_cont.comp hp).clm_apply hbottom
  have htop : Continuous (fun s => T.top (p s) (H.total (p s) (T.bottom (p s) (y s j)))) :=
    (T.top_cont.comp hp).clm_apply htotal
  have hpair : Continuous (fun s : ℝ => (q s,y s)) := hq.prodMk hy
  have hfield : Continuous (fun s : ℝ => target41 m ε f (q s) (y s)) :=
    (target41_joint_continuous (f := f) m ε hf).comp hpair
  have heval : Continuous (fun x : Pair25 => x j) := continuous_apply j
  have hphase : Continuous (fun s : ℝ => symbol w • y s j) :=
    (continuous_const (y := symbol w)).smul hyj
  have hv : Continuous v := (hphase.add (heval.comp hfield)).add htop
  have he (s : ℝ) (i : ℕ) : HasDerivAt (fun u => y u j i)
      (free27 a (y s j) i + v s i) s := by
    simpa only [v, p, q, trainSpatialVelocity41, spatialVelocity41, lp.coeFn_add,
      lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc] using hsite s j i
  have hd := H.reverse_coord b (fun s => y s j) v hyj hv he t k
  have hcomm : T.bottom (p t) (target41 m ε f (q t) (y t) j) =
      target41 m ε f (q t) (T.undo (p t) (y t)) j :=
    congrFun (commonPair41_target (T.bottom (p t)).toLinearMap m ε f (q t) (y t)) j
  have hcancel :
      T.bottom (p t) (v t) - H.total (p t) (T.bottom (p t) (y t j)) =
        symbol w • T.bottom (p t) (y t j) + target41 m ε f (q t) (T.undo (p t) (y t)) j := by
    simp only [v, map_add, map_smul, T.bottom_top, hcomm, add_sub_cancel_right]
  change HasDerivAt (fun s => T.undo (base25 (angle41 Ω b s)) (y s) j k)
    (free27 a (T.bottom (p t) (y t j)) k +
      (T.bottom (p t) (v t) - H.total (p t) (T.bottom (p t) (y t j))) k) t at hd
  rw [hcancel] at hd
  simpa only [spatialVelocity41, Train26.undo_apply, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc] using hd

set_option maxHeartbeats 2000000 in
theorem CoordinateSolution41.decodeTrain {x : ℝ → Point40 d}
    (H : Control28 T a Ω) (w : ℝ) (hf : Continuous f)
    (hx : CoordinateSolution41 Ω (trainSpatialVelocity41 H w m ε f) x)
    {z : Point40 d} (hx₀ : x 0 = z) :
    CoordinateSolution41 Ω (spatialVelocity41 a w m ε f)
      (fun t => T.decodeSpatial41 (x t)) := by
  have hangle := hx.angle_eq hx₀
  have hpEq :
      (fun t => base25 (x t).1) = fun t => base25 (angle41 Ω z.1 t) :=
    funext fun t => congrArg base25 (congrFun hangle t)
  have hp : Continuous (fun t => base25 (x t).1) := by
    rw [hpEq]
    exact cont25_base Ω z.1
  have hfst : Continuous (fun t : ℝ => (x t).1) := continuous_fst.comp hx.continuous
  have hsnd : Continuous (fun t : ℝ => (x t).2) := continuous_snd.comp hx.continuous
  have hpair : Continuous (fun t : ℝ => (base25 (x t).1,(x t).2)) := hp.prodMk hsnd
  have hbottom : Continuous (fun t : ℝ => T.undo (base25 (x t).1) (x t).2) :=
    T.undo_cont.comp hpair
  have hu : Continuous (fun t => T.decodeSpatial41 (x t)) := hfst.prodMk hbottom
  have hsite (t : ℝ) (j : Fin 2) (k : ℕ) :
      HasDerivAt (fun s => (x s).2 j k)
        (trainSpatialVelocity41 H w m ε f (angle41 Ω z.1 t) (x t).2 j k) t := by
    rw [← congrFun hangle t]
    exact hx.coord t j k
  refine ⟨hu, hx.angle, ?_⟩
  intro t j k
  have hr := H.spatial_reverse41 w z.1 hf (continuous_snd.comp hx.continuous) hsite t j k
  have hpoint (s : ℝ) : angle41 Ω z.1 s = (x s).1 := (congrFun hangle s).symm
  simpa only [hpoint, Train26.decodeSpatial41] using hr

theorem ReducedFlow41.trainEvolution41_unique {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (H : Control28 T a Ω) (w : ℝ)
    (hf : Continuous f) {B : ℝ} (hB : ∀ b, |f b| ≤ B)
    {z : Point40 d} (hz : Shell40 m z)
    {x : ℝ → Point40 d} (hx₀ : x 0 = z)
    (hx : CoordinateSolution41 Ω (trainSpatialVelocity41 H w m ε f) x) :
    x = fun t => c.trainEvolution41 hh T a w m t z := by
  have he := r.spatialOrbit41_unique a w hf hB (T.decodeSpatial41_shell hz)
    (congrArg T.decodeSpatial41 hx₀) (CoordinateSolution41.decodeTrain H w hf hx hx₀)
  funext t
  have h := congrArg T.encodeSpatial41 (congrFun he t)
  simpa only [T.encodeSpatial41_decodeSpatial41] using h

/-- The full evolution in train coordinates, starting at any specified point
of the selected shell in those coordinates. -/
theorem ReducedFlow41.fullTrainSpatialFlow41 {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (H : Control28 T a Ω) (w : ℝ)
    (hf : Continuous f) {B : ℝ} (hB : ∀ b, |f b| ≤ B) :
    ShellCoordinateFlow41 Ω m (trainSpatialVelocity41 H w m ε f)
      (fun t z => c.trainEvolution41 hh T a w m t z) := by
  apply ShellCoordinateFlow41.of_unique
  · intro z hz
    have hp := T.decodeSpatial41_shell hz
    refine ⟨r.trainSpatialOrbit41_continuous T a w hp, ?_, r.trainSpatialOrbit41_coord H w hf hp⟩
    intro t
    exact c.spatialOrbit41_angle_deriv hh a w m (T.decodeSpatial41 z) t
  · intro z hz t
    exact r.trainSpatialOrbit41_shell T a w (T.decodeSpatial41_shell hz) t
  · exact c.trainEvolution41_zero hh T a w m
  · intro z x hz hx₀ hx
    exact r.trainEvolution41_unique H w hf hB hz hx₀ hx

end Train

/-- The diagonal flow and all admissible common spatial changes, with one selected
mass and a single set of assumptions on the angular coefficient. -/
structure FullSpatialFlows41 (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h)
    (a : ℕ → ℝ) (w m ε : ℝ) (f : Frequency d → ℝ) : Prop where
  diagonal : ShellCoordinateFlow41 Ω m (spatialVelocity41 a w m ε f)
    (fun t z => c.spatialOrbit41 hh a w m z t)
  train : ∀ (T : Train26 d) (H : Control28 T a Ω),
    ShellCoordinateFlow41 Ω m (trainSpatialVelocity41 H w m ε f)
      (fun t z => c.trainEvolution41 hh T a w m t z)

theorem ReducedFlow41.fullSpatialFlows41 {hh : 0 < h}
    (r : ReducedFlow41 c hh m ε f) (a : ℕ → ℝ) (w : ℝ)
    (hf : Continuous f) {B : ℝ} (hB : ∀ b, |f b| ≤ B) :
    FullSpatialFlows41 c hh a w m ε f :=
  ⟨r.fullSpatialFlow41 a w hf hB, fun _ H => r.fullTrainSpatialFlow41 H w hf hB⟩

/-- The Wiener existence theorem with the original-coordinate evolution and all
controlled common spatial conjugates. -/
theorem Wiener40.fullSpatialFlows41 {B : ℝ} (hf : Wiener40 (2*h) f B)
    (hm : 0 < μ) (hδ : speed39 μ 0 = δ) (hh : 0 < h)
    (hs : Safe38 Ω δ γ) (hg : 0 < γ) (h0 : Free18 Ω γ₀ 6) (hg₀ : 0 < γ₀)
    (ht : 8192*64*(1+|δ|)*toll40 γ γ₀ (h/2)^2*(16*(|4*μ*ε| * B)) ≤ 1)
    (heδ : 16*(|4*μ*ε| * B) ≤ 2*δ) (a : ℕ → ℝ) (w : ℝ) :
    ∃ (c : Chain40 Ω δ γ γ₀ h (16*(|4*μ*ε| * B))) (m : ℝ),
      Original40 c μ m ε f ∧ FullSpatialFlows41 c hh a w m ε f := by
  obtain ⟨c,m,ho,r⟩ := hf.original_flow41 hm hδ hh hs hg h0 hg₀ ht heδ
  have hp : 0 < 2*h := by positivity
  exact ⟨c,m,ho,r.fullSpatialFlows41 a w (hf.smooth hp).continuous (hf.bound hp)⟩

theorem double40_fullSpatialFlows41 (hh : 0 < h) (hε : |ε| ≤ silver40_radius h)
    (a : ℕ → ℝ) (w : ℝ) :
    ∃ (c : Chain40 silver40 (1/2) (1/24) (1/6) h (silver40_scale h * |ε|)) (m : ℝ),
      Original40 c silver40_mass m ε double40_wave ∧
        FullSpatialFlows41 c hh a w m ε double40_wave := by
  obtain ⟨c,m,ho,r⟩ := double40_original_flow41 hh hε
  have hf := double40_wiener hh
  have hp : 0 < 2*h := by positivity
  exact ⟨c,m,ho,r.fullSpatialFlows41 a w (hf.smooth hp).continuous (hf.bound hp)⟩

end KAMDrift.MatrixNF

