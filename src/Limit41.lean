import Seed41

/-! A pointwise choice of the limiting fibre map, independent of the
proof of strip positivity and the choice of mass ball. -/
noncomputable section
namespace KAMDrift.MatrixNF.Chain40
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ} (c : Chain40 Ω δ γ γ₀ h e)

def limit41 (μ : ℝ) (b : Frequency d) (x : Pair25) :=
  limUnder atTop (fun n => c.physical μ b n x)

theorem limit41_spec (hh : 0 < h) (μ : ℝ) (b : Frequency d) :
    ∃ U : Pair25 → Pair25, ContDiff ℝ 1 (c.limit41 μ b) ∧ ContDiff ℝ 1 U ∧
      Function.LeftInverse (c.limit41 μ b) U ∧ Function.RightInverse (c.limit41 μ b) U ∧
      (∀ x, total37 (c.limit41 μ b x) = total37 x) ∧
      (∀ x u v, pairing21 ((-Complex.I) • fderiv ℝ (c.limit41 μ b) x u)
        (fderiv ℝ (c.limit41 μ b) x v) = pairing21 ((-Complex.I) • u) v) ∧
      ∀ R, TendstoUniformlyOn (c.physical μ b) (c.limit41 μ b) atTop {y | total37 y ≤ R} ∧
        TendstoUniformlyOn (fun n => fderiv ℝ (c.physical μ b n)) (fderiv ℝ (c.limit41 μ b))
          atTop {y | total37 y ≤ R} := by
  obtain ⟨F,U,hF,hU,hL,hR,hm,hs,ht⟩ := c.physical_limit hh μ b
  have he : c.limit41 μ b = F := by
    funext x
    exact ((ht (total37 x)).1.tendsto_at (x:=x) (le_refl (total37 x))).limUnder_eq
  rw [he]
  exact ⟨U,hF,hU,hL,hR,hm,hs,ht⟩

theorem physical_tendsto41 (hh : 0 < h) (μ : ℝ) (b : Frequency d) (x : Pair25) :
    Tendsto (fun n => c.physical μ b n x) atTop (𝓝 (c.limit41 μ b x)) := by
  obtain ⟨_,_,_,_,_,_,_,ht⟩ := c.limit41_spec hh μ b
  exact (ht (total37 x)).1.tendsto_at (x:=x) (le_refl (total37 x))

end KAMDrift.MatrixNF.Chain40
