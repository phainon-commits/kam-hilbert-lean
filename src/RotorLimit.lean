import RotorRules
import RotorSchedule
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Uniform limits of the rotor functions and their derivatives on the common strip. -/

noncomputable section

open Filter KAMGeneral.Band KAMGeneral.Divisor
open scoped Topology

namespace KAMRotor

private theorem allowance_tail_sum (n : ℕ) :
    (∑' m, allowance (n + m)) = (1/64 : ℝ) * (1/2 : ℝ)^n := by
  calc
    _ = ∑' m : ℕ, ((1/128 : ℝ) * (1/2 : ℝ)^n) * (1/2 : ℝ)^m := by
      exact tsum_congr fun m => by simp only [allowance, pow_add, mul_assoc]
    _ = ((1/128 : ℝ) * (1/2 : ℝ)^n) * 2 := (hasSum_geometric_two.mul_left _).tsum_eq
    _ = _ := by ring

private theorem tendsto_uniformly_of_allowance {X Y : Type*}
    [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
    {F : ℕ → X → Y} {s : Set X}
    (hmove : ∀ n x, x ∈ s → dist (F n x) (F (n + 1) x) ≤ allowance n) :
    TendstoUniformlyOn F (fun x => limUnder atTop (fun n => F n x)) atTop s := by
  have hl (x : X) (hx : x ∈ s) :
      Tendsto (fun n => F n x) atTop (𝓝 (limUnder atTop (fun n => F n x))) :=
    (cauchySeq_of_dist_le_of_summable allowance (fun n => hmove n x hx)
      summable_allowance).tendsto_limUnder
  have ht : Tendsto (fun n : ℕ => ∑' m, allowance (n + m)) atTop (𝓝 0) := by
    simp only [allowance_tail_sum]
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num)).const_mul (1/64 : ℝ)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.1 ht ε hε] with n hn x hx
  have ht' : (∑' m, allowance (n + m)) < ε := by
    exact (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hn)
  rw [dist_comm]
  exact (dist_le_tsum_of_dist_le_of_tendsto allowance (fun k => hmove k x hx)
    summable_allowance (hl x hx) n).trans_lt ht'

/-- A sequence with summable coordinate and derivative increments converges
to a real periodic analytic function on the limiting strip. -/
theorem rotor_limit {d : ℕ} {f : ℕ → Fn d} (hf : ∀ n, RF (width n) (f n))
    (hb : ∀ n, Bnd (width n) (f n) (1/64)) (hd : ∀ n, DBnd (width n) (f n) (1/64))
    (hmove : ∀ n, Bnd (width (n + 1)) (f (n + 1) - f n) (allowance n))
    (hdmove : ∀ n, DBnd (width (n + 1)) (f (n + 1) - f n) (allowance n)) :
    ∃ g, RF (1/2) g ∧ Bnd (1/2) g (1/64) ∧ DBnd (1/2) g (1/64) ∧
      ∀ z ∈ strip d (1/2), Tendsto (fun n => f n z) atTop (𝓝 (g z)) ∧
        Tendsto (fun n => fderiv ℂ (f n) z) atTop (𝓝 (fderiv ℂ g z)) := by
  let s := strip d (1/2)
  let g : Fn d := fun z => limUnder atTop (fun n => f n z)
  let G : Point d → Point d →L[ℂ] ℂ := fun z => limUnder atTop (fun n => fderiv ℂ (f n) z)
  have hsub (n : ℕ) : s ⊆ strip d (width n) := fun _ hz =>
    mem_larger hz (width_bounds n).1.le
  have hdiff (n : ℕ) (z : Point d) (hz : z ∈ s) : DifferentiableAt ℂ (f n) z :=
    (hf n).diff (hsub n hz)
  have hval : TendstoUniformlyOn f g atTop s := by
    refine tendsto_uniformly_of_allowance fun n z hz => ?_
    rw [dist_comm, dist_eq_norm]
    exact hmove n z (hsub (n + 1) hz)
  have hgrad : TendstoUniformlyOn (fun n => fderiv ℂ (f n)) G atTop s := by
    refine tendsto_uniformly_of_allowance fun n z hz => ?_
    rw [dist_comm, dist_eq_norm, ← fderiv_sub (hdiff (n + 1) z hz) (hdiff n z hz)]
    exact hdmove n z (hsub (n + 1) hz)
  have hderiv (z : Point d) (hz : z ∈ s) : HasFDerivAt g (G z) z :=
    hasFDerivAt_of_tendstoUniformlyOn (open_strip d (1/2)) hgrad
      (fun n w hw => (hdiff n w hw).hasFDerivAt) (fun _ hw => hval.tendsto_at hw) hz
  have hperiodic : Periodic g := by
    intro z m
    exact congrArg (fun a : ℕ → ℂ => limUnder atTop a)
      (funext fun n => (hf n).reg.periodic z m)
  have hreal : RealOnSlice g := by
    intro z hz
    have hz' : z ∈ s := hz.mem (by norm_num)
    have hg := hval.tendsto_at hz'
    have hrealLim : Tendsto (fun n => f n z) atTop (𝓝 (star (g z))) :=
      hg.star.congr' (Eventually.of_forall fun n => (hf n).real z hz)
    exact tendsto_nhds_unique hrealLim hg
  refine ⟨g, ⟨⟨hperiodic, fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt⟩,
      hreal⟩, ?_, ?_, ?_⟩
  · intro z hz
    exact le_of_tendsto (hval.tendsto_at hz).norm (Eventually.of_forall fun n => hb n z (hsub n hz))
  · intro z hz
    change ‖fderiv ℂ g z‖ ≤ (1/64 : ℝ)
    rw [(hderiv z hz).fderiv]
    exact le_of_tendsto (hgrad.tendsto_at hz).norm (Eventually.of_forall fun n => hd n z (hsub n hz))
  · intro z hz
    refine ⟨hval.tendsto_at hz, ?_⟩
    rw [(hderiv z hz).fderiv]
    exact hgrad.tendsto_at hz

end KAMRotor
