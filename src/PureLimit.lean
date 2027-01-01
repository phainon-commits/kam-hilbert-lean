import TruncatedNewton
import SiteIteration
import Mathlib.Topology.Constructions.SumProd

/-! An a posteriori iteration with local step data and a closed, possibly unbounded, equation. -/

noncomputable section

open Filter
open scoped Topology
open KAMBruno

namespace KAMPure

/-- A uniform ceiling on the scaled residual at stage n. -/
def residualCap (U : ℝ) (n : ℕ) := Real.exp (-newtonSchedule U n)

/-- Budget for a displacement, including the losses in the linearized step. -/
def stepCap (U : ℝ) (n : ℕ) := Real.exp (-(3/4 : ℝ) * newtonSchedule U n)

private theorem step_schedule (U : ℝ) (n : ℕ) :
    newtonSchedule U (n + 1) = 3/2 * newtonSchedule U n := by
  unfold newtonSchedule
  rw [pow_succ]
  ring

private theorem schedule_ge {U : ℝ} (hU : 4 ≤ U) (n : ℕ) :
    4 ≤ newtonSchedule U n := by
  induction n with
  | zero => simpa [newtonSchedule] using hU
  | succ n ih =>
    rw [step_schedule]
    linarith only [ih]

theorem relative_newton_step {U p : ℝ} (hU : 4 ≤ U) {n : ℕ}
    (hp : 0 ≤ p) (hb : p ≤ residualCap U n) :
    Real.exp (newtonSchedule U n / 4) * (p^2 + residualCap U n * p)
        ≤ residualCap U (n + 1) ∧
    Real.exp (newtonSchedule U n / 4) * p ≤ stepCap U n := by
  let u := newtonSchedule U n
  have hu : 4 ≤ u := schedule_ge hU n
  have h2 : 2 ≤ Real.exp (u/4) := by linarith only [hu, Real.add_one_le_exp (u/4)]
  have hp' : p ≤ Real.exp (-u) := hb
  have hsq := pow_le_pow_left₀ hp hp' 2
  have hlin := mul_le_mul_of_nonneg_left hp' (Real.exp_pos (-u)).le
  constructor
  · unfold residualCap
    rw [step_schedule]
    calc
      _ ≤ Real.exp (u/4) * (Real.exp (-u)^2 + Real.exp (-u)*Real.exp (-u)) :=
        mul_le_mul_of_nonneg_left (add_le_add hsq hlin) (Real.exp_pos _).le
      _ = 2 * Real.exp (-(7/4 : ℝ)*u) := by
        rw [show -(7/4 : ℝ)*u = u/4 + (-u + -u) by ring, Real.exp_add, Real.exp_add]
        ring
      _ ≤ Real.exp (u/4) * Real.exp (-(7/4 : ℝ)*u) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = _ := by
        rw [← Real.exp_add]
        change Real.exp (u / 4 + -(7/4 : ℝ) * u) = Real.exp (-(3 / 2 * u))
        congr 1
        ring
  · calc
      _ ≤ Real.exp (u/4) * Real.exp (-u) := mul_le_mul_of_nonneg_left hp' (Real.exp_pos _).le
      _ = _ := by
        change Real.exp (u/4) * Real.exp (-u) = Real.exp (-(3/4 : ℝ)*u)
        rw [← Real.exp_add, show u/4 + -u = -(3/4 : ℝ)*u by ring]

private theorem cap_half {U : ℝ} (hU : 4 ≤ U) (n : ℕ) :
    stepCap U (n+1) ≤ stepCap U n * (1/2) := by
  unfold stepCap
  rw [step_schedule]
  let u := newtonSchedule U n
  have hu : 4 ≤ u := schedule_ge hU n
  have h2 : 2 ≤ Real.exp (3/8*u) := by
    linarith only [hu, Real.add_one_le_exp (3/8*u)]
  have hr : Real.exp (-(3/8*u)) ≤ (1/2 : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2
  change Real.exp (-(3/4 : ℝ) * (3/2*u)) ≤ Real.exp (-(3/4 : ℝ)*u) * (1/2)
  rw [show -(3/4 : ℝ) * (3/2*u) = -(3/4 : ℝ)*u + -(3/8*u) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le

theorem stepCap_tail {U : ℝ} (hU : 4 ≤ U) (n : ℕ) :
    Summable (fun m => stepCap U (n+m)) ∧
      (∑' m, stepCap U (n+m)) ≤ 2 * stepCap U n := by
  have hdom (m : ℕ) : stepCap U (n+m) ≤ stepCap U n * (1/2 : ℝ)^m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ, pow_succ, ← mul_assoc]
      exact (cap_half hU _).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have hg := hasSum_geometric_two.mul_left (stepCap U n)
  have hs := Summable.of_nonneg_of_le
    (fun m => show 0 ≤ stepCap U (n+m) from (Real.exp_pos _).le) hdom hg.summable
  exact ⟨hs, (hs.tsum_le_tsum hdom hg.summable).trans_eq (hg.tsum_eq.trans (mul_comm _ _))⟩

variable {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MetricSpace Y]

/-- Local one-step estimates suffice. Each admissible approximation has a residual
in a closed relation. A whole sequence of approximate solutions is constructed here. -/
theorem relative_newton_closed_equation
    {U : ℝ} (hU : 4 ≤ U) (x₀ : X) (target : Y)
    (G : Set (X × Y)) (hG : IsClosed G)
    (P : ℕ → X → Prop) (err : ℕ → X → ℝ)
    (hP : P 0 x₀) (hstart : err 0 x₀ ≤ residualCap U 0)
    (hcert : ∀ n x, P n x → ∃ y : Y, (x,y) ∈ G ∧ dist y target ≤ err n x)
    (hstep : ∀ n x, P n x → dist x₀ x ≤ 2 * stepCap U 0 →
      err n x ≤ residualCap U n → ∃ x' : X, P (n + 1) x' ∧
        dist x x' ≤ Real.exp (newtonSchedule U n / 4) * err n x ∧
        err (n + 1) x' ≤ Real.exp (newtonSchedule U n / 4) *
          ((err n x)^2 + residualCap U n * err n x)) :
    ∃ (z : X) (x : ℕ → X), (z,target) ∈ G ∧ x 0 = x₀ ∧ Tendsto x atTop (𝓝 z) ∧
      ∀ n, P n (x n) ∧ err n (x n) ≤ residualCap U n ∧
        dist (x n) z ≤ 2 * stepCap U n := by
  let OK := fun n x => P n x ∧ err n x ≤ residualCap U n ∧
    dist x₀ x + 2 * stepCap U n ≤ 2 * stepCap U 0
  have h0 : OK 0 x₀ := ⟨hP, hstart, by simp⟩
  have advance (n : ℕ) (s : {x // OK n x}) :
      ∃ t : {x // OK (n+1) x}, dist s.val t.val ≤ stepCap U n := by
    rcases s with ⟨x, hx, hb, hball⟩
    obtain ⟨y, _, hy⟩ := hcert n x hx
    have hnn : 0 ≤ err n x := dist_nonneg.trans hy
    have hcap : 0 ≤ stepCap U n := (Real.exp_pos _).le
    obtain ⟨x', hx', hm, he⟩ := hstep n x hx (by linarith only [hcap, hball]) hb
    have hs := relative_newton_step hU hnn hb
    have hd := hm.trans hs.2
    have hnext : OK (n+1) x' := by
      refine ⟨hx', he.trans hs.1, ?_⟩
      linarith only [hball, hd, dist_triangle x₀ x x', cap_half hU n]
    exact ⟨⟨x', hnext⟩, hd⟩
  let seq : ∀ n, {x // OK n x} :=
    Nat.rec (motive := fun n => {x // OK n x}) ⟨x₀, h0⟩
      (fun n s => Classical.choose (advance n s))
  let x : ℕ → X := fun n => (seq n).val
  have good (n : ℕ) : OK n (x n) := (seq n).property
  have hm (n : ℕ) : dist (x n) (x (n+1)) ≤ stepCap U n :=
    Classical.choose_spec (advance n (seq n))
  have hs : Summable (stepCap U) := by
    simpa only [zero_add] using (stepCap_tail hU 0).1
  obtain ⟨z, hz⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable (stepCap U) hm hs)
  have cert (n : ℕ) := hcert n (x n) (good n).1
  let y := fun n => Classical.choose (cert n)
  have hy (n : ℕ) : (x n,y n) ∈ G ∧ dist (y n) target ≤ err n (x n) :=
    Classical.choose_spec (cert n)
  have hlim : Tendsto y atTop (𝓝 target) := by
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) ?_ hs.tendsto_atTop_zero)
    intro n
    have h := ((hy n).2.trans (good n).2.1)
    refine h.trans (Real.exp_le_exp.mpr ?_)
    linarith only [schedule_ge hU n]
  have hmem : (z,target) ∈ G :=
    hG.mem_of_tendsto (hz.prodMk_nhds hlim) (Eventually.of_forall fun n => (hy n).1)
  refine ⟨z, x, hmem, rfl, hz, ?_⟩
  intro n
  refine ⟨(good n).1, (good n).2.1, ?_⟩
  exact (dist_le_tsum_of_dist_le_of_tendsto (stepCap U) hm hs hz n).trans
    (stepCap_tail hU n).2

end KAMPure

