import AxisProgress40

/-! Inversion in reverse order. A common exponential Lipschitz estimate
on each mass ball lets the two identities pass to the infinite product. -/
noncomputable section
namespace KAMDrift.MatrixNF.Sequence40
open Filter Topology Metric
open scoped InnerProductSpace ContDiff

variable (T : Sequence40) {x y : Pair25} {R : ℝ}

def back : ℕ → Pair25 → Pair25
  | 0 => id
  | n+1 => back n ∘ atom40 (T.j n) (T.a n)

theorem back_mass (n : ℕ) (x : Pair25) : total37 (T.back n x) = total37 x := by
  induction n generalizing x with
  | zero => rfl
  | succ n h => rw [back,Function.comp_apply,h,atom40_total]

theorem left (n : ℕ) (x : Pair25) : T.back n (T.front n x) = x := by
  induction n with
  | zero => rfl
  | succ n h => rw [front,back,Function.comp_apply,Function.comp_apply,atom40_cancel,h]

theorem right (n : ℕ) (x : Pair25) : T.front n (T.back n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n h => rw [back,front,Function.comp_apply,Function.comp_apply,h,atom40_cancel']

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
    dist (atom40 (T.j n) (T.a n) x) (atom40 (T.j n) (T.a n) y) ≤
      Real.exp (48 * R * T.c n) * dist x y := by
  apply (sub_lip _ (atom40_smooth (T.j n) (T.a n)) (a:=48*|T.a n|) (by positivity)
    (atom40_linear _ _) hx hy).trans
  rw [mul_right_comm 48]
  gcongr
  · exact mul_nonneg (by norm_num) ((total37_nn _).trans hx)
  · exact T.ha n

theorem back_lip (hx : total37 x ≤ R) (hy : total37 y ≤ R) (n : ℕ) :
    dist (T.back n x) (T.back n y) ≤ Real.exp (48 * R * T.size) * dist x y := by
  have h0 := (total37_nn _).trans hx
  have hl (m : ℕ) (x y : Pair25) (hu : total37 x ≤ R) (hv : total37 y ≤ R) :
      dist (T.back m x) (T.back m y) ≤
        Real.exp (48 * R * ∑ i ∈ Finset.range m, T.c i) * dist x y := by
    induction m generalizing x y with
    | zero => simp [back]
    | succ m ih =>
      apply (ih _ _ ((atom40_total (T.j m) (T.a m) x).trans_le hu)
        ((atom40_total (T.j m) (T.a m) y).trans_le hv)).trans
      rw [Finset.sum_range_succ,mul_add (48*R),Real.exp_add,mul_assoc (Real.exp _) (Real.exp _)]
      exact mul_le_mul_of_nonneg_left (T.inverse_lip hu hv m) (Real.exp_pos _).le
  exact (hl n x y hx hy).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (T.summable.sum_le_tsum _ fun i _ => T.cn i) (by positivity))) dist_nonneg)

theorem back_jump (hx : total37 x ≤ R) (n : ℕ) :
    dist (T.back n x) (T.back (n+1) x) ≤
      Real.exp (48 * R * T.size) * (16 * (Real.sqrt R)^3) * T.c n := by
  let y := T.back (n+1) x
  have hy : total37 y ≤ R := (T.back_mass (n+1) x).trans_le hx
  have he := T.back_lip ((T.preserved (n+1) y).trans_le hy)
    ((T.preserved n y).trans_le hy) n
  rw [show T.front (n+1) y = x from T.right _ _,T.left] at he
  apply he.trans
  rw [mul_assoc _ (16 * _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have ha := T.state_jump hy n
  rw [show T.front (n+1) y = x from T.right _ _,dist_comm] at ha
  exact ha


def inverse (x : Pair25) := limUnder atTop (fun n => T.back n x)

theorem back_tends (x : Pair25) : Tendsto (fun n => T.back n x) atTop (𝓝 (T.inverse x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ (T.back_jump (le_refl (total37 x)))
      (T.summable.mul_left _)))

theorem inverse_mass (x : Pair25) : total37 (T.inverse x) = total37 x := by
  have h := (total37_continuous.tendsto _).comp (T.back_tends x)
  simp only [Function.comp_def,back_mass] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem inverse_error (hx : total37 x ≤ R) (n : ℕ) :
    dist (T.inverse x) (T.back n x) ≤
      Real.exp (48 * R * T.size) * (16 * (Real.sqrt R)^3) * T.tail n := by
  rw [dist_comm,tail,← tsum_mul_left]
  exact dist_le_tsum_of_dist_le_of_tendsto _ (T.back_jump hx) (T.summable.mul_left _)
    (T.back_tends x) n

theorem inverse_bound (hx : total37 x ≤ R) (hy : total37 y ≤ R) :
    dist (T.inverse x) (T.inverse y) ≤ Real.exp (48 * R * T.size) * dist x y :=
  le_of_tendsto ((T.back_tends x).dist (T.back_tends y))
    (Eventually.of_forall (T.back_lip hx hy))

theorem inverse_continuous : Continuous T.inverse := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let R := total37 x + 1
  have hx : total37 x < R := by unfold R; linarith
  have h : Tendsto (fun y => Real.exp (48 * R * T.size) * dist y x) (𝓝 x) (𝓝 0) := by
    simpa only [id_eq,dist_self,mul_zero] using
      ((show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id).dist (tendsto_const_nhds (x:=x))).const_mul (Real.exp (48 * R * T.size))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ h
  filter_upwards [(total37_continuous.tendsto x).eventually (ge_mem_nhds hx)] with y hy
  exact T.inverse_bound hy hx.le

theorem inverse_limit (x : Pair25) : T.inverse (T.limit x) = x := by
  have h := (T.inverse_continuous.tendsto _).comp (T.tends x)
  let R := total37 x
  have he : Tendsto (fun n => Real.exp (48 * R * T.size) * (16 * (Real.sqrt R)^3) * T.tail n)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      T.tail_tends.const_mul (Real.exp (48 * R * T.size) * (16 * (Real.sqrt R)^3))
  apply tendsto_nhds_unique h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) (Eventually.of_forall ?_) he
  intro n
  simpa only [left,Function.comp_apply] using T.inverse_error (T.preserved n x).le n

theorem limit_inverse (x : Pair25) : T.limit (T.inverse x) = x := by
  have h := (T.limit_c1.continuous.tendsto _).comp (T.back_tends x)
  let R := total37 x
  have he : Tendsto (fun n => 16 * (Real.sqrt R)^3 * T.tail n) atTop (𝓝 0) := by
    simpa only [mul_zero] using T.tail_tends.const_mul (16 * (Real.sqrt R)^3)
  apply tendsto_nhds_unique h
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) (Eventually.of_forall ?_) he
  intro n
  simpa only [right,Function.comp_apply] using T.state_error (T.back_mass n x).le n

def homeo : Pair25 ≃ₜ Pair25 where
  toFun := T.limit
  invFun := T.inverse
  left_inv := T.inverse_limit
  right_inv := T.limit_inverse
  continuous_toFun := T.limit_c1.continuous
  continuous_invFun := T.inverse_continuous

end KAMDrift.MatrixNF.Sequence40
