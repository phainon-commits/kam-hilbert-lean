import Flow41
import Mathlib.Analysis.ODE.ExistUnique

/-! Uniqueness for the global time-dependent reduced vector field. The
equation for the angle determines its path, after which the state
Lipschitz constant is uniform in real time. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped NNReal

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}
  {c : Chain40 Ω δ γ γ₀ h e}

theorem target_solution_unique41 {B : ℝ} (hB : ∀ b, |f b| ≤ B)
    (a : ℝ → Frequency d) {u v : ℝ → Pair25} {t₀ : ℝ}
    (hu : ∀ t, HasDerivAt u (target41 m ε f (a t) (u t)) t)
    (hv : ∀ t, HasDerivAt v (target41 m ε f (a t) (v t)) t)
    (h₀ : u t₀ = v t₀) : u = v := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let C : ℝ≥0 := ⟨|speed39 m 0| + |4*m*ε| * B,by positivity⟩
  have hLip (t : ℝ) : LipschitzWith C (target41 m ε f (a t)) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    exact target41_bound hB m ε (a t) x y
  exact ODE_solution_unique_univ (v := fun t => target41 m ε f (a t))
    (s := fun _ => Set.univ) (fun t => (hLip t).lipschitzOnWith)
    (fun t => ⟨hu t,Set.mem_univ _⟩) (fun t => ⟨hv t,Set.mem_univ _⟩) h₀

theorem Original40.perturbed41_unique (o : Original40 c μ m ε f) (hh : 0 < h)
    (hf : Differentiable ℝ f) {B : ℝ} (hB : ∀ b, |f b| ≤ B)
    {z : Point40 d} (hz : Shell40 m z) {y : ℝ → Point40 d} (hy₀ : y 0 = z)
    (hy : ∀ t, HasDerivAt y (Ω,target41 m ε f (y t).1 (y t).2) t) :
    y = fun t => c.perturbed41 hh m t z := by
  have hfst (t : ℝ) : HasDerivAt (fun s => (y s).1) Ω t :=
    (ContinuousLinearMap.fst ℝ (Frequency d) Pair25).hasFDerivAt.comp_hasDerivAt t (hy t)
  have hangle₀ : (y 0).1 = angle41 Ω z.1 0 := by
    rw [hy₀]
    simp [angle41]
  have hconst : LipschitzWith 0 (fun _ : Frequency d => Ω) :=
    lipschitzWith_iff_dist_le_mul.mpr fun _ _ => by simp
  have hangle : (fun t => (y t).1) = angle41 Ω z.1 :=
    ODE_solution_unique_univ (v := fun _ _ => Ω) (s := fun _ => Set.univ)
      (fun _ => hconst.lipschitzOnWith) (fun t => ⟨hfst t,Set.mem_univ _⟩)
      (fun t => ⟨angle41_deriv Ω z.1 t,Set.mem_univ _⟩) hangle₀
  have hstate (t : ℝ) :
      HasDerivAt (fun s => (y s).2) (target41 m ε f (angle41 Ω z.1 t) (y t).2) t := by
    rw [← congrFun hangle t]
    exact (ContinuousLinearMap.snd ℝ (Frequency d) Pair25).hasFDerivAt.comp_hasDerivAt t (hy t)
  have he : 0 ≤ e := by simpa only [budget40_zero] using (o.sizes 0).p.nn
  have hflow (t : ℝ) :
      HasDerivAt (fun s => (c.perturbed41 hh m s z).2)
        (target41 m ε f (angle41 Ω z.1 t) (c.perturbed41 hh m t z).2) t :=
    (ContinuousLinearMap.snd ℝ (Frequency d) Pair25).hasFDerivAt.comp_hasDerivAt t
      (o.perturbed41_deriv hh he hf hB hz t)
  have hstate₀ : (y 0).2 = (c.perturbed41 hh m 0 z).2 := by
    rw [hy₀,c.perturbed41_zero hh m]
  have hs := target_solution_unique41 hB (angle41 Ω z.1) hstate hflow hstate₀
  funext t
  exact Prod.ext (congrFun hangle t) (congrFun hs t)

end KAMDrift.MatrixNF
