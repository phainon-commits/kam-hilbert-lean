import RotorClass
import RotorConjugacy
import RotorGenerate

/-! Lagrangian invariant graph for the Hamiltonian with rank-one kinetic twist. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor

namespace KAMRotor

variable {d : ℕ}

def embed (e : Point d) (u : Fn d) (z : Point d) : Point d := z + u z • e

theorem embed_deriv {u : Fn d} {z : Point d} (hu : DifferentiableAt ℂ u z)
    (e v : Point d) : fderiv ℂ (embed e u) z v = v + dir v u z • e := by
  have h := (hasFDerivAt_id (𝕜 := ℂ) z).add (hu.hasFDerivAt.smul_const e)
  change fderiv ℂ (id + fun x => u x • e) z v = _
  rw [h.fderiv]
  rfl

structure Torus (w e : Point d) (V u p S : Fn d) (c : Cov d) (E : ℂ) : Prop where
  realClass : RealCov c
  realEnergy : star E = E
  realAction : ∀ v, RealPoint v → RF (1/4) (component u p S c v)
  potential : RF (1/4) S
  momentum : Set.EqOn (component u p S c e) p (strip d (1/8))
  canonical : ∀ z ∈ strip d (1/8), ∀ v,
    action u p S c z (fderiv ℂ (embed e u) z v) = dir v S z + c v
  energy : ∀ z ∈ strip d (1/8), rotorH w e V (embed e u z) (action u p S c z) = E
  angleEq : ∀ z ∈ strip d (1/8),
    fderiv ℂ (embed e u) z w = w + action u p S c z e • e
  actionEq : ∀ v, Set.EqOn (dir w (component u p S c v)) (pull e u (dir v V))
    (strip d (1/8))

variable {ω ν : Frequency d} {F u p V S : Fn d} {c : Cov d} {E : ℂ}

set_option maxHeartbeats 1200000 in
theorem Solution.lift_torus {γ τ N : ℝ} (h : Solution (lift ω) (lift ν) F u p)
    (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ)
    (he : ‖lift ν‖ ≤ 1) (hV : RF 2 V) (hb : Bnd 2 V N)
    (hF : Set.EqOn (dir (lift ν) V) F (strip d 2)) :
    ∃ (S : Fn d) (c : Cov d) (E : ℂ), Torus (lift ω) (lift ν) V u p S c E := by
  obtain ⟨S,k,M,hS⟩ := h.generate hω hγ hτ he hV hb
  obtain ⟨c,hc,hce⟩ := h.choose_class hω hγ hτ he hV hF hS
  have hsub : strip d (1/8) ⊆ strip d (1/4) := fun _ ht => mem_larger ht (by norm_num)
  have hsub' : strip d (1/8) ⊆ strip d (1/2) := fun _ ht => mem_larger ht (by norm_num)
  have hmom {z : Point d} (hz : z ∈ strip d (1/8)) :
      action u p S c z (lift ν) = p z := hce hz
  refine ⟨S,c,c (lift ω) - k, hc,?_,fun _ hv => h.component_rf hS hc hv,hS.reg,
    hce,?_,?_,?_,fun v => (h.component_deriv he hV hF hS c v).mono hsub⟩
  · rw [star_sub, hc _ (real_lift ω), hS.realK]
  · intro z hz v
    rw [embed_deriv (h.upr.diff (hsub' hz)), map_add, map_smul, hmom hz, smul_eq_mul]
    change component u p S c v z + dir v u z * p z = _
    rw [component_apply]
    ring
  · intro z hz
    change component u p S c (lift ω) z + (action u p S c z (lift ν))^2 / 2 -
      pull (lift ν) u V z = _
    rw [component_apply, hmom hz, h.first (hsub' hz), hS.equation (hsub hz)]
    unfold lagrangian
    ring
  · intro z hz
    rw [embed_deriv (h.upr.diff (hsub' hz)), h.first (hsub' hz), hmom hz]

theorem Torus.action_orbit (tori : Torus (lift ω) (lift ν) V u p S c E)
    (hu : RealOnSlice u) (x : Frequency d) (v : Point d) (hv : RealPoint v) (t : ℝ) :
    HasDerivAt (fun s => traceR (component u p S c v) (x + s • ω))
      (traceR (dir v V) (angle ν u (x + t • ω))) t := by
  have hx : lift (x + t • ω) ∈ strip d (1/8) := (real_lift _).mem (by norm_num)
  have hd := traceR_deriv (tori.realAction v hv).reg (by norm_num) x ω t
  have heq : traceR (dir (lift ω) (component u p S c v)) (x + t • ω) =
      traceR (dir v V) (angle ν u (x + t • ω)) := by
    unfold traceR
    rw [tori.actionEq v hx, lift_angle hu]
    rfl
  rw [heq] at hd
  exact hd

def Carries (ω ν : Frequency d) (V : Fn d) : Prop :=
  ∃ (u p S : Fn d) (c : Cov d) (E : ℂ)
      (H : Frequency d ≃ₜ Frequency d) (g : Frequency d → ℝ),
    Solution (lift ω) (lift ν) (dir (lift ν) V) u p ∧
    InvariantGraph ω ν (dir (lift ν) V) H g ∧
    (∀ x, H x = angle ν u x) ∧ (∀ x, g (H x) = traceR p x) ∧
    Torus (lift ω) (lift ν) V u p S c E

/-- Small directional derivative suffices, even if other force components are large. -/
theorem directional_kam (d : ℕ) {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ω ν : Frequency d) (V : Fn d) (N : ℝ),
      Diophantine γ τ ω → ‖lift ν‖ ≤ 1 → RF 2 V → Bnd 2 V N →
      Bnd 2 (dir (lift ν) V) ε → Carries ω ν V := by
  obtain ⟨ε,hε,h⟩ := invariant_graph_kam d hγ hτ
  refine ⟨ε,hε,?_⟩
  intro ω ν V N hω he hV hb hsmall
  have hF : Force (lift ν) (dir (lift ν) V) ε :=
    ⟨rf_dir hV hb (by norm_num) (real_lift ν), hsmall, V, N, hV.reg, hb, fun _ _ => rfl⟩
  obtain ⟨u,p,H,g,hs,hg,hH,hp⟩ := h ω ν _ hω he hF
  obtain ⟨S,c,E,ht⟩ := hs.lift_torus hω hγ hτ he hV hb (fun _ _ => rfl)
  exact ⟨u,p,S,c,E,H,g,hs,hg,hH,hp,ht⟩

/-- A potential on a fixed strip with a small sup norm always satisfies the
directional hypothesis, uniformly over all allowed directions and frequencies. -/
theorem hamiltonian_kam (d : ℕ) {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ω ν : Frequency d) (V : Fn d),
      Diophantine γ τ ω → ‖lift ν‖ ≤ 1 → RF 3 V → Bnd 3 V ε → Carries ω ν V := by
  obtain ⟨δ,hδ,h⟩ := directional_kam d hγ hτ
  have hg : 0 < gradCost d (1/4) :=
    mul_pos (loss_pos (by norm_num) (by norm_num)) (by positivity)
  refine ⟨δ / gradCost d (1/4), div_pos hδ hg, ?_⟩
  intro ω ν V hω he hV hb
  have hd := (dbnd_of_bnd hV.reg hb (by norm_num) (σ := 1/4)
    (by norm_num) (by norm_num)).direction he
  rw [mul_div_cancel₀ _ hg.ne'] at hd
  exact h ω ν V _ hω he (hV.shrink (by norm_num)) (hb.shrink (by norm_num))
    (hd.shrink (by norm_num))

end KAMRotor

