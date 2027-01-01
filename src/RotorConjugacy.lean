import RotorTheorem
import RotorOrbit
import RotorGraph

/-! Invariance, periodicity, and conjugacy of a graph over every physical angle. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor

namespace KAMRotor

variable {d : ℕ}

def transport (ω : Frequency d) (H : Frequency d ≃ₜ Frequency d)
    (x : Frequency d) (t : ℝ) : Frequency d := H (H.symm x + t • ω)

theorem transport_zero (ω : Frequency d) (H : Frequency d ≃ₜ Frequency d)
    (x : Frequency d) : transport ω H x 0 = x := by
  simp [transport]

theorem transport_add (ω : Frequency d) (H : Frequency d ≃ₜ Frequency d)
    (x : Frequency d) (s t : ℝ) :
    transport ω H (transport ω H x s) t = transport ω H x (s+t) := by
  simp [transport, add_smul, add_assoc]

structure InvariantGraph (ω ν : Frequency d) (F : Fn d)
    (H : Frequency d ≃ₜ Frequency d) (g : Frequency d → ℝ) : Prop where
  lattice : ∀ x m, H (x + lat m) = H x + lat m
  periodic : ∀ x m, g (x + lat m) = g x
  size : ∀ x, |g x| ≤ 1/64
  lip : ∀ x y, dist (g x) (g y) ≤ (1/32) * dist x y
  invLip : ∀ x y, dist (H.symm x) (H.symm y) ≤ 2 * dist x y
  solutions : ∀ x, Orbit ω ν F (transport ω H x) (g ∘ transport ω H x)

theorem Solution.graph {ω ν : Frequency d} {F u p : Fn d}
    (h : Solution (lift ω) (lift ν) F u p) (he : ‖lift ν‖ ≤ 1) :
    ∃ (H : Frequency d ≃ₜ Frequency d) (g : Frequency d → ℝ),
      InvariantGraph ω ν F H g ∧ (∀ x, H x = angle ν u x) ∧
      ∀ x, g (H x) = traceR p x := by
  obtain ⟨H,hH,hl⟩ := angle_homeo he h.upr h.du
  let g := traceR p ∘ H.symm
  have hcov (x : Frequency d) (m : Mode d) : H (x + lat m) = H x + lat m := by
    rw [hH, hH, angle_periodic h.upr.reg]
  have hback (x : Frequency d) (m : Mode d) :
      H.symm (x + lat m) = H.symm x + lat m := by
    apply H.injective
    rw [H.apply_symm_apply, hcov, H.apply_symm_apply]
  have hg (x : Frequency d) : g (H x) = traceR p x := by
    simp only [g, Function.comp_apply, H.symm_apply_apply]
  refine ⟨H,g,⟨hcov,?_,?_,?_,hl,?_⟩,hH,hg⟩
  · intro x m
    change traceR p (H.symm (x + lat m)) = traceR p (H.symm x)
    rw [hback, traceR_periodic h.ppr.reg]
  · intro x
    exact (Complex.abs_re_le_norm _).trans (h.pb _ ((real_lift (H.symm x)).mem (by norm_num)))
  · intro x y
    calc
      _ ≤ (1/64) * dist (H.symm x) (H.symm y) := traceR_dist h.ppr h.dp _ _
      _ ≤ (1/64) * (2 * dist x y) := mul_le_mul_of_nonneg_left (hl x y) (by norm_num)
      _ = _ := by ring
  · intro x
    have hangle : transport ω H x = fun t => angle ν u (H.symm x + t • ω) :=
      funext fun _ => hH _
    have hgtr : g ∘ transport ω H x = fun t => traceR p (H.symm x + t • ω) :=
      funext fun _ => hg _
    rw [hgtr, hangle]
    exact h.orbit (H.symm x)

/-- The same smallness threshold works for every frequency in the class. -/
theorem invariant_graph_kam (d : ℕ) {γ τ : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ω ν : Frequency d) (F : Fn d),
      Diophantine γ τ ω → ‖lift ν‖ ≤ 1 → Force (lift ν) F ε →
      ∃ (u p : Fn d) (H : Frequency d ≃ₜ Frequency d) (g : Frequency d → ℝ),
        Solution (lift ω) (lift ν) F u p ∧ InvariantGraph ω ν F H g ∧
        (∀ x, H x = angle ν u x) ∧ ∀ x, g (H x) = traceR p x := by
  obtain ⟨ε,hε,h⟩ := rotor_kam d hγ hτ
  refine ⟨ε,hε,?_⟩
  intro ω ν F hω he hF
  obtain ⟨u,p,hsol⟩ := h ω ν F hω he hF
  obtain ⟨H,g,hg,hH,hp⟩ := hsol.graph he
  exact ⟨u,p,H,g,hsol,hg,hH,hp⟩

end KAMRotor

