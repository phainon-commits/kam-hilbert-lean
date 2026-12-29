import Sequence41

/-! The tail and growth bounds are independent of the base angle. This
allows substitution of an arbitrary angular path and any bounded states. -/
noncomputable section
namespace KAMDrift.MatrixNF.Chain40
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ} (c : Chain40 Ω δ γ γ₀ h e)

theorem uniform41 (hh : 0 < h) (μ R : ℝ) :
    TendstoUniformlyOn (fun n z => c.physical μ z.1 n z.2)
      (fun z => c.limit41 μ z.1 z.2) atTop {z : Point40 d | total37 z.2 ≤ R} := by
  let T := c.seq41 hh μ 0
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  have ht : Tendsto (fun n => Real.exp (48 * R * T.size) * (16 * (Real.sqrt R)^3) *
      T.tail (3*n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (T.tail_tends.comp subseq40).const_mul (Real.exp (48 * R * T.size) * (16 * (Real.sqrt R)^3))
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn z hz
  rw [c.limit_inverse41 hh μ z.1,c.physical_back41 hh μ z.1]
  exact ((c.seq41 hh μ z.1).inverse_error (x:=z.2) (R:=R) hz (3*n)).trans_lt hn

theorem deriv_bound41 (hh : 0 < h) (μ R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b n x, total37 x ≤ R → ‖fderiv ℝ (c.physical μ b n) x‖ ≤ C := by
  refine ⟨2*((c.seq41 hh μ 0).growth R + 1) + 1,?_,?_⟩
  · unfold Sequence40.growth
    positivity
  · intro b n x hx
    rw [c.physical_back41 hh μ b]
    exact (c.seq41 hh μ b).back_bound41 hx (3*n)

end KAMDrift.MatrixNF.Chain40
