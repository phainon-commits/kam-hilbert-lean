import LabelProjection
import LabelSecant

/-! Project a genuine Hilbert orbit into the overlap identity. The same
base trajectory is used at every mass and every label. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}
variable {c : Chain40 Ω δ γ γ₀ h e} {hh : 0 < h}

def labelProfile (Ω : Frequency d) (ε : ℝ) (f : Frequency d → ℝ) (t : ℝ) :=
  4 * ε * f (angle41 Ω 0 t)

theorem Shell40.label_spinor {x : Pair25} (hx : Shell40 m ((0 : Frequency d),x))
    (hm : 0 < m) (Y : ℝ → Pair25)
    (hY : ∀ t, HasDerivAt Y (target41 m ε f (angle41 Ω 0 t) (Y t)) t)
    (hclose : ∀ t, ‖Y t - free41 m δ x t‖ ≤ Real.sqrt m / 64) :
    LabelSpinor (labelProfile Ω ε f) δ m
      (fun t => labelPhase δ t * labelCoord m x 0 (Y t))
      (fun t => labelPhase δ t * labelCoord m x 1 (Y t)) := by
  have hd (t : ℝ) (j : Fin 2) :
      HasDerivAt (fun s => labelCoord m x j (Y s))
        (labelCoord m x j (target41 m ε f (angle41 Ω 0 t) (Y t))) t :=
    ((labelCoord m x j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hY t)
  have hb (t : ℝ) (j : Fin 2) :
      ‖labelPhase δ t * labelCoord m x j (Y t) -
        labelPhase δ t * labelCoord m x j (free41 m δ x t)‖ ≤ (1 : ℝ)/16 := by
    rw [← mul_sub,← map_sub,norm_mul,labelPhase_norm,one_mul]
    exact hx.labelCoord_small hm j (hclose t)
  constructor
  · intro t
    have ht := (labelPhase_deriv δ t).mul (hd t 0)
    rw [(labelCoord_target m ε f (angle41 Ω 0 t) x (Y t)).1] at ht
    convert! ht using 1
    unfold labelProfile
    push_cast
    ring
  · intro t
    have ht := (labelPhase_deriv δ t).mul (hd t 1)
    rw [(labelCoord_target m ε f (angle41 Ω 0 t) x (Y t)).2] at ht
    convert! ht using 1
    unfold labelProfile
    push_cast
    ring
  · intro t
    have ht := hb t 0
    rwa [(hx.label_free hm δ t).1] at ht
  · intro t
    have ht := hb t 1
    rwa [(hx.label_free hm δ t).2,sub_zero] at ht

theorem Return41.exists_labelSpinor (H : Return41 c hh μ m ε f)
    (hcost : toll40 γ γ₀ (h/2)*e ≤ 1/4096) :
    ∃ a b : ℝ → ℂ, LabelSpinor (labelProfile Ω ε f) δ m a b := by
  have hm := H.original.pos
  obtain ⟨x,hx⟩ := shell40_nonempty hm (0 : Frequency d)
  let z := c.chart41 m (0,x)
  let Y (s : ℝ) := (c.perturbed41 hh m s z).2
  have hz : Shell40 m z := (c.chart41_shell hh).mpr hx
  have hd (t : ℝ) : HasDerivAt Y (target41 m ε f (angle41 Ω 0 t) (Y t)) t :=
    (ContinuousLinearMap.snd ℝ (Frequency d) Pair25).hasFDerivAt.comp_hasDerivAt t
      (H.reduced.velocity hz t)
  have he (t : ℝ) : c.undo41 hh m (angle41 Ω 0 t) (Y t) = free41 m δ x t := by
    dsimp only [Y,z]
    rw [H.reduced.conjugacy]
    exact c.undo41_limit hh m (angle41 Ω 0 t) _
  have hb (t : ℝ) : ‖Y t - free41 m δ x t‖ ≤ Real.sqrt m / 64 := by
    have hy : Shell40 m (angle41 Ω 0 t,Y t) := H.reduced.shell hz t
    rw [norm_sub_rev,← he t]
    apply (c.undo_cost_bound hh hm hy).trans
    rw [show Real.sqrt m / 64 = Real.sqrt m * (1 / 64) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hcost]) (by positivity)
  exact ⟨_,_,hx.label_spinor hm Y hd hb⟩

theorem Return41.mass_secant {τ η η₀ w e' μ' m' : ℝ}
    {c' : Chain40 Ω τ η η₀ w e'} {hw : 0 < w}
    (H : Return41 c hh μ m ε f) (H' : Return41 c' hw μ' m' ε f)
    (hcost : toll40 γ γ₀ (h/2)*e ≤ 1/4096)
    (hcost' : toll40 η η₀ (w/2)*e' ≤ 1/4096)
    (hp : ∀ t, |labelProfile Ω ε f t| ≤ 1) :
    |(τ-δ) - Real.sqrt 2*(m'-m)| ≤ 1/4*|m'-m| := by
  obtain ⟨_,_,hs⟩ := H.exists_labelSpinor hcost
  obtain ⟨_,_,hs'⟩ := H'.exists_labelSpinor hcost'
  exact hs.secant hs' hp

end KAMDrift.MatrixNF
