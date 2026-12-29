import Uniform41
import Pauli41
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! The shortfall in the velocity identity on the shell is bounded
by one state derivative times the remaining row. The bound is global
in time; no angular derivatives are interchanged with a limit. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}
open Filter Topology
open scoped InnerProductSpace ContDiff

def target41 (m ε : ℝ) (f : Frequency d → ℝ) (b : Frequency d) (x : Pair25) :=
  rowField41 (speed39 m 0) 0 (4*m*ε*f b) 0 x

def error41 (δ : ℝ) (P : Row40 d) (b : Frequency d) (x : Pair25) :=
  rowField41 δ 0 0 0 x - rowField41 δ (P.p b) (P.q b) (P.t b) x

theorem target41_bound {B : ℝ} (hf : ∀ b, |f b| ≤ B) (m ε : ℝ)
    (b : Frequency d) (x y : Pair25) :
    ‖target41 m ε f b x - target41 m ε f b y‖ ≤
      (|speed39 m 0| + |4*m*ε| * B)*‖x-y‖ := by
  refine (rowField41_lip _ _ _ _ x y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [abs_mul,abs_zero,add_zero,add_zero]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf _) (abs_nonneg _))

theorem Size40.error41_bound {ρ B : ℝ} {P : Row40 d} (hp : Size40 ρ P B)
    (hr : 0 < ρ) (δ : ℝ) {b : Frequency d} {x : Pair25} (hz : Shell40 m (b,x)) :
    ‖error41 δ P b x‖ ≤ 2*B*Real.sqrt m := by
  have hx : ‖x‖ ≤ Real.sqrt m :=
    (Real.le_sqrt (norm_nonneg _) ((total37_nn _).trans hz.1.le)).mpr
      ((norm37_sq _).trans hz.1.le)
  rw [error41,norm_sub_rev]
  exact (rowField41_le δ (hp.p.bound hr b) (hp.q.bound hr b) (hp.t.bound hr b) x).trans
    (mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) hp.p.nn))

namespace Chain40
variable (c : Chain40 Ω δ γ γ₀ h e)

def defect41 (m : ℝ) (n : ℕ) (b : Frequency d) (x : Pair25) :=
  fderiv ℝ (c.physical m b n) x (error41 δ (c.corrected n) b x)

theorem defect41_uniform (hh : 0 < h) (he : 0 ≤ e)
    {b : ℝ → Frequency d} {x : ℝ → Pair25} (hz : ∀ s, Shell40 m (b s,x s)) :
    TendstoUniformly (fun n s => c.defect41 m n (b s) (x s)) (fun _ => 0) atTop := by
  obtain ⟨C,hC,hD⟩ := c.deriv_bound41 hh m m
  have ht : Tendsto (fun n => C*(2*budget40 e n*Real.sqrt m)) atTop (𝓝 0) := by
    simpa using ((((budget40_sum e).tendsto_atTop_zero.const_mul 2).mul_const
      (Real.sqrt m)).const_mul C)
  refine Metric.tendstoUniformly_iff.mpr fun r hr => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn s
  rw [dist_zero_left,defect41]
  refine ((ContinuousLinearMap.le_of_opNorm_le _ (hD (b s) n (x s) (hz s).1.le) _).trans
    (mul_le_mul_of_nonneg_left ?_ hC)).trans_lt hn
  exact (c.corrected_le hh he n).error41_bound (hh.trans (width40_lt hh _)) δ (hz s)

theorem target_uniform41 (hh : 0 < h) {B : ℝ} (hf : ∀ b, |f b| ≤ B)
    {b : ℝ → Frequency d} {x : ℝ → Pair25} (hz : ∀ s, Shell40 m (b s,x s)) (ε : ℝ) :
    TendstoUniformly (fun n s => target41 m ε f (b s) (c.physical m (b s) n (x s)))
      (fun s => target41 m ε f (b s) (c.limit41 m (b s) (x s))) atTop := by
  let K := |speed39 m 0| + |4*m*ε| * B
  have hB := (abs_nonneg _).trans (hf 0)
  have hk : 0 < K+1 := by unfold K; positivity
  refine Metric.tendstoUniformly_iff.mpr fun r hr => ?_
  have hu := Metric.tendstoUniformlyOn_iff.mp (c.uniform41 hh m m) (r/(K+1)) (by positivity)
  filter_upwards [hu] with n hn s
  have ha := hn (b s,x s) (hz s).1.le
  rw [dist_eq_norm] at ha ⊢
  refine (target41_bound hf m ε _ _ _).trans_lt ?_
  have hq := (lt_div_iff₀ hk).mp ha
  rw [mul_comm] at hq
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _)) hq

theorem follow41 (hh : 0 < h) (he : 0 ≤ e) {B : ℝ} (hf : ∀ b, |f b| ≤ B)
    {b : ℝ → Frequency d} {x : ℝ → Pair25} (hz : ∀ s, Shell40 m (b s,x s))
    (hd : ∀ n s, HasDerivAt (fun t => c.physical m (b t) n (x t))
      (target41 m ε f (b s) (c.physical m (b s) n (x s)) +
        c.defect41 m n (b s) (x s)) s) (s : ℝ) :
    HasDerivAt (fun t => c.limit41 m (b t) (x t))
      (target41 m ε f (b s) (c.limit41 m (b s) (x s))) s := by
  have ht := c.target_uniform41 hh hf hz ε
  have hu := c.defect41_uniform hh he hz
  have htot := ht.add hu
  simpa only [Pi.add_apply,add_zero] using!
    hasDerivAt_of_tendstoUniformly htot (Eventually.of_forall hd)
      (fun t => c.physical_tendsto41 hh m (b t) (x t)) s

end Chain40
end KAMDrift.MatrixNF
