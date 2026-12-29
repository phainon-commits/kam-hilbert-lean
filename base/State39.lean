import Twist39
import Basis39

/-! Global two-sided inverse, analyticity and near-identity bound for the
composition. The state norm is the maximum of the two component norms. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff

theorem mix39_zero (x : Pair25) : mix39 0 x = x := by
  rw [mix39,twist39_zero,basis39_inv]

theorem mix39_pair (r s : ℝ) (x : Pair25) :
    mix39 r (mix39 s x) = mix39 (r+s) x := by
  rw [mix39,mix39,basis39_inv,twist39_pair]
  rfl

theorem mix39_total (s : ℝ) (x : Pair25) : total37 (mix39 s x) = total37 x := by
  rw [mix39,basis39_total,twist39_total,basis39_total]

theorem step39_total (r s : ℝ) (x : Pair25) : total37 (step39 r s x) = total37 x := by
  rw [step39,mix39_total,twist39_total]

theorem undo39_total (r s : ℝ) (x : Pair25) : total37 (undo39 r s x) = total37 x := by
  rw [undo39,twist39_total,mix39_total]

theorem step39_zero (x : Pair25) : step39 0 0 x = x := by
  rw [step39,twist39_zero,mix39_zero]

theorem undo39_step (r s : ℝ) (x : Pair25) : undo39 r s (step39 r s x) = x := by
  rw [undo39,step39,mix39_pair,neg_add_cancel,mix39_zero,twist39_pair,neg_add_cancel,twist39_zero]

theorem step39_undo (r s : ℝ) (x : Pair25) : step39 r s (undo39 r s x) = x := by
  rw [step39,undo39,twist39_pair,add_neg_cancel,twist39_zero,mix39_pair,add_neg_cancel,mix39_zero]

theorem basis39_smooth : ContDiff ℝ ω basis39 :=
  (basis39L.restrictScalars ℝ).contDiff

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : E → Pair25} {F : E → ℝ}

theorem basis39_family (hx : ContDiff ℝ ω X) :
    ContDiff ℝ ω (fun p => basis39 (X p)) := by
  have h := basis39_smooth.comp hx
  simp only [Function.comp_def] at h
  exact h

theorem twist39_family (hf : ContDiff ℝ ω F) (hx : ContDiff ℝ ω X) :
    ContDiff ℝ ω (fun p => twist39 (F p) (X p)) := by
  have h := twist39_smooth.comp (hf.prodMk hx)
  simp only [Function.comp_def] at h
  exact h

theorem mix39_family (hf : ContDiff ℝ ω F) (hx : ContDiff ℝ ω X) :
    ContDiff ℝ ω (fun p => mix39 (F p) (X p)) := by
  unfold mix39
  exact basis39_family (twist39_family hf (basis39_family hx))
end

theorem mix39_smooth : ContDiff ℝ ω (fun p : ℝ × Pair25 => mix39 p.1 p.2) := by
  exact mix39_family contDiff_fst contDiff_snd

theorem step39_smooth : ContDiff ℝ ω (fun p : ℝ × ℝ × Pair25 => step39 p.1 p.2.1 p.2.2) := by
  have hr : ContDiff ℝ ω (fun p : ℝ × ℝ × Pair25 => p.1) := contDiff_fst
  have hs : ContDiff ℝ ω (fun p : ℝ × ℝ × Pair25 => p.2.1) := contDiff_fst.comp contDiff_snd
  have hx : ContDiff ℝ ω (fun p : ℝ × ℝ × Pair25 => p.2.2) := contDiff_snd.comp contDiff_snd
  unfold step39
  exact mix39_family hs (twist39_family hr hx)

theorem undo39_smooth : ContDiff ℝ ω (fun p : ℝ × ℝ × Pair25 => undo39 p.1 p.2.1 p.2.2) := by
  have hr : ContDiff ℝ ω (fun p : ℝ × ℝ × Pair25 => p.1) := contDiff_fst
  have hs : ContDiff ℝ ω (fun p : ℝ × ℝ × Pair25 => p.2.1) := contDiff_fst.comp contDiff_snd
  have hx : ContDiff ℝ ω (fun p : ℝ × ℝ × Pair25 => p.2.2) := contDiff_snd.comp contDiff_snd
  unfold undo39
  exact twist39_family hr.neg (mix39_family hs.neg hx)

theorem basis39_norm (x : Pair25) : ‖basis39 x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num)]
  exact (norm37_sq _).trans ((basis39_total x).trans_le (total37_le x))

theorem basis39_sub (x y : Pair25) : basis39 (x-y) = basis39 x - basis39 y := basis39L.map_sub x y

theorem mix39_near (s : ℝ) (x : Pair25) :
    ‖mix39 s x - x‖ ≤ 16 * |s| * ‖x‖ ^ 3 := by
  have h : mix39 s x - x = basis39 (twist39 s (basis39 x) - basis39 x) := by
    rw [basis39_sub,basis39_inv,mix39]
  rw [h]
  calc
    _ ≤ Real.sqrt 2 * (4 * |s| * (Real.sqrt 2 * ‖x‖) ^ 3) := by
      apply (basis39_norm _).trans
      gcongr
      apply (twist39_near s _).trans
      gcongr
      exact basis39_norm x
    _ = _ := by
      rw [show Real.sqrt 2 * (4 * |s| * (Real.sqrt 2 * ‖x‖) ^ 3) =
        ((Real.sqrt 2)^2)^2 * (4 * |s| * ‖x‖^3) by ring,Real.sq_sqrt (by norm_num)]
      ring

theorem step39_near (r s : ℝ) (x : Pair25) :
    ‖step39 r s x - x‖ ≤ (4 * |r| + 16 * |s|) * ‖x‖ ^ 3 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (twist39 r x) _).trans ?_
  apply (add_le_add (mix39_near s (twist39 r x)) (twist39_near r x)).trans_eq
  rw [twist39_norm]
  ring

end KAMDrift.MatrixNF
