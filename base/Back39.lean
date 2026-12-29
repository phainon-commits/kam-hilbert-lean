import Limit39

/-! Inversion in reverse order. A common exponential Lipschitz estimate
on each mass ball lets the two identities pass to the infinite product. -/
noncomputable section
namespace KAMDrift.MatrixNF.Sequence39
open Filter Topology Metric
open scoped InnerProductSpace ContDiff

variable (T : Sequence39) {x y : Pair25} {R : ℝ}

def back : ℕ → Pair25 → Pair25
  | 0 => id
  | n+1 => back n ∘ undo39 (T.r n) (T.s n)

theorem back_mass (n : ℕ) (x : Pair25) : total37 (T.back n x) = total37 x := by
  induction n generalizing x with
  | zero => rfl
  | succ n h => rw [back,Function.comp_apply,h,undo39_total]

theorem left (n : ℕ) (x : Pair25) : T.back n (T.front n x) = x := by
  induction n with
  | zero => rfl
  | succ n h => rw [front,back,Function.comp_apply,Function.comp_apply,undo39_step,h]

theorem right (n : ℕ) (x : Pair25) : T.front n (T.back n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n h => rw [back,front,Function.comp_apply,Function.comp_apply,h,step39_undo]

private theorem state_mem (hx : total37 x ≤ R) : x ∈ closedBall (0 : Pair25) (Real.sqrt R) := by
  rw [mem_closedBall,dist_zero_right]
  exact (Real.le_sqrt (norm_nonneg _) ((total37_nn _).trans hx)).mpr ((norm37_sq _).trans hx)

private theorem sub_lip (F : Pair25 → Pair25) (hd : ContDiff ℝ ω F)
    {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ x v, ‖fderiv ℝ F x v - v‖ ≤ a * ‖x‖^2 * ‖v‖)
    (hx : total37 x ≤ R) (hy : total37 y ≤ R) :
    dist (F x) (F y) ≤ Real.exp (a*R) * dist x y := by
  have hr := (total37_nn _).trans hx
  rw [dist_eq_norm,dist_eq_norm]
  refine (convex_closedBall (0:Pair25) (Real.sqrt R)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd.differentiable (by simp) z) ?_ (state_mem hy) (state_mem hx)
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  have he := (Real.le_sqrt (norm_nonneg _) hr).mp hz
  apply (norm_le_norm_sub_add _ (ContinuousLinearMap.id ℝ Pair25)).trans
  apply le_trans _ (Real.add_one_le_exp _)
  refine add_le_add ?_ ContinuousLinearMap.norm_id_le
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ha hr) fun v => ?_
  exact (hb z v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ha)
    (norm_nonneg _))

theorem inverse_lip (hx : total37 x ≤ R) (hy : total37 y ≤ R) (n : ℕ) :
    dist (undo39 (T.r n) (T.s n) x) (undo39 (T.r n) (T.s n) y) ≤
      Real.exp (60 * R * T.c n) * dist x y := by
  have h := (total37_nn _).trans hx
  have h₁ : ContDiff ℝ ω (twist39 (-T.r n)) :=
    twist39_family (contDiff_const (c:=-T.r n)) contDiff_id
  have h₂ : ContDiff ℝ ω (mix39 (-T.s n)) :=
    mix39_family (contDiff_const (c:=-T.s n)) contDiff_id
  have hu := sub_lip _ h₂ (a:=48*|-T.s n|) (by positivity) (mix39_linear_near _) hx hy
  have hv := sub_lip _ h₁ (a:=12*|-T.r n|) (by positivity) (twist39_linear_near _)
    ((mix39_total (-T.s n) x).trans_le hx) ((mix39_total (-T.s n) y).trans_le hy)
  apply hv.trans
  apply (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans
  rw [← mul_assoc,← Real.exp_add,abs_neg,abs_neg,← add_mul]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  rw [Real.exp_le_exp,mul_right_comm 60]
  exact mul_le_mul_of_nonneg_right (by linarith [T.hr n,T.hs n]) h

theorem back_lip (hx : total37 x ≤ R) (hy : total37 y ≤ R) (n : ℕ) :
    dist (T.back n x) (T.back n y) ≤ Real.exp (60 * R * T.size) * dist x y := by
  have h0 := (total37_nn _).trans hx
  have hl (m : ℕ) (x y : Pair25) (hu : total37 x ≤ R) (hv : total37 y ≤ R) :
      dist (T.back m x) (T.back m y) ≤
        Real.exp (60 * R * ∑ i ∈ Finset.range m, T.c i) * dist x y := by
    induction m generalizing x y with
    | zero => simp [back]
    | succ m ih =>
      apply (ih _ _ ((undo39_total (T.r m) (T.s m) x).trans_le hu)
        ((undo39_total (T.r m) (T.s m) y).trans_le hv)).trans
      rw [Finset.sum_range_succ,mul_add (60*R),Real.exp_add,mul_assoc (Real.exp _) (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (T.inverse_lip hu hv m) (Real.exp_pos _).le
  exact (hl n x y hx hy).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (T.summable.sum_le_tsum _ fun i _ => T.cn i) (by positivity))) dist_nonneg)

theorem back_jump (hx : total37 x ≤ R) (n : ℕ) :
    dist (T.back n x) (T.back (n+1) x) ≤
      Real.exp (60 * R * T.size) * (20 * (Real.sqrt R)^3) * T.c n := by
  let y := T.back (n+1) x
  have hy : total37 y ≤ R := (T.back_mass (n+1) x).trans_le hx
  have he := T.back_lip ((T.preserved (n+1) y).trans_le hy)
    ((T.preserved n y).trans_le hy) n
  rw [show T.front (n+1) y = x from T.right _ _,T.left] at he
  apply he.trans
  rw [mul_assoc _ (20 * _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have ha := T.state_jump hy n
  rw [show T.front (n+1) y = x from T.right _ _,dist_comm] at ha
  exact ha

end KAMDrift.MatrixNF.Sequence39
