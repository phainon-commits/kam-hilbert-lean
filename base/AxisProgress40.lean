import AxisAtom40

/-! Inverse factors are multiplied on the left. The state and tangent
increments are summable uniformly on mass balls. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology
open scoped InnerProductSpace ContDiff
namespace Sequence40
variable (T : Sequence40) {x : Pair25} {R : ℝ}

def front : ℕ → Pair25 → Pair25
  | 0 => id
  | n+1 => atom40 (T.j n) (-T.a n) ∘ front n

def tangent (n : ℕ) := fderiv ℝ (T.front n)

def size := ∑' i, T.c i

def tail (n : ℕ) := ∑' i, T.c (n+i)

def rate (_T : Sequence40) (R : ℝ) := 48 * R

def growth (R : ℝ) := Real.exp (T.rate R * T.size)

theorem cn (n : ℕ) : 0 ≤ T.c n := (abs_nonneg _).trans (T.ha n)

theorem size_nn : 0 ≤ T.size := tsum_nonneg T.cn

theorem rate_nn (h : 0 ≤ R) : 0 ≤ T.rate R := by
  unfold rate
  positivity

theorem preserved (n : ℕ) (x : Pair25) : total37 (T.front n x) = total37 x := by
  induction n with
  | zero => rfl
  | succ n h => rw [front,Function.comp_apply,atom40_total,h]

theorem regular (n : ℕ) : ContDiff ℝ ω (T.front n) := by
  induction n with
  | zero => exact contDiff_id
  | succ n h =>
    rw [front]
    exact (atom40_smooth _ _).comp h

theorem single (n : ℕ) (x : Pair25) :
    DifferentiableAt ℝ (atom40 (T.j n) (-T.a n)) x :=
  (atom40_smooth _ _).differentiable (by simp) x

theorem tangent_succ (n : ℕ) (x : Pair25) :
    T.tangent (n+1) x = (fderiv ℝ (atom40 (T.j n) (-T.a n)) (T.front n x)).comp
      (T.tangent n x) := by
  rw [tangent,front,fderiv_comp _ (T.single n _) ((T.regular n).differentiable (by simp) x)]
  rfl

theorem symp (n : ℕ) (x u v : Pair25) :
    pairing21 ((-Complex.I) • T.tangent n x u) (T.tangent n x v) =
      pairing21 ((-Complex.I) • u) v := by
  induction n with
  | zero => simp only [tangent,front,fderiv_id,ContinuousLinearMap.id_apply]
  | succ n h =>
    rw [tangent_succ,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      atom40_symp,h]

theorem state_jump (hx : total37 x ≤ R) (n : ℕ) :
    dist (T.front n x) (T.front (n+1) x) ≤ 16 * (Real.sqrt R)^3 * T.c n := by
  have hy : ‖T.front n x‖ ≤ Real.sqrt R :=
    (Real.le_sqrt (norm_nonneg _) ((total37_nn _).trans hx)).mpr
      ((norm37_sq _).trans ((T.preserved n x).trans_le hx))
  rw [dist_comm,dist_eq_norm,front,Function.comp_apply]
  apply (atom40_near _ _ _).trans
  rw [abs_neg,mul_right_comm 16]
  gcongr
  exact T.ha n

theorem field_jump (hx : total37 x ≤ R) (n : ℕ) :
    ‖fderiv ℝ (atom40 (T.j n) (-T.a n)) (T.front n x) - ContinuousLinearMap.id ℝ Pair25‖ ≤
      T.rate R * T.c n := by
  have hy : ‖T.front n x‖^2 ≤ R := (norm37_sq _).trans ((T.preserved n x).trans_le hx)
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (T.rate_nn ((total37_nn _).trans hx)) (T.cn n)) fun v => ?_
  have hr := (total37_nn _).trans hx
  apply (atom40_linear _ _ _ _).trans
  rw [abs_neg,mul_right_comm 48]
  unfold rate
  gcongr
  exact T.ha n

theorem tangent_bound (hx : total37 x ≤ R) (n : ℕ) :
    ‖T.tangent n x‖ ≤ T.growth R := by
  have h0 := T.rate_nn ((total37_nn _).trans hx)
  have aux (m : ℕ) : ‖T.tangent m x‖ ≤
      Real.exp (T.rate R * ∑ i ∈ Finset.range m, T.c i) := by
    induction m with
    | zero =>
      simp only [tangent,front,Finset.range_zero,Finset.sum_empty,mul_zero,Real.exp_zero,
        fderiv_id]
      exact ContinuousLinearMap.norm_id_le
    | succ m ih =>
      rw [tangent_succ,Finset.sum_range_succ,mul_add,add_comm,Real.exp_add]
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      refine mul_le_mul ?_ ih (norm_nonneg _) (Real.exp_pos _).le
      apply (norm_le_norm_sub_add _ (ContinuousLinearMap.id ℝ Pair25)).trans
      exact (add_le_add (T.field_jump hx m) ContinuousLinearMap.norm_id_le).trans
        (Real.add_one_le_exp _)
  exact (aux n).trans (Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left
    (T.summable.sum_le_tsum _ fun i _ => T.cn i) h0)

theorem tangent_jump (hx : total37 x ≤ R) (n : ℕ) :
    dist (T.tangent n x) (T.tangent (n+1) x) ≤ T.rate R * T.growth R * T.c n := by
  have := T.rate_nn ((total37_nn _).trans hx)
  have := T.cn n
  rw [dist_comm,dist_eq_norm,tangent_succ]
  have he (A B : Pair25 →L[ℝ] Pair25) :
      A.comp B - B = (A - ContinuousLinearMap.id ℝ Pair25).comp B := by
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.id_comp]
  rw [he]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  rw [mul_right_comm (T.rate R)]
  exact mul_le_mul (T.field_jump hx n) (T.tangent_bound hx n) (norm_nonneg _)
    (mul_nonneg (T.rate_nn ((total37_nn _).trans hx)) (T.cn n))



def limit (x : Pair25) : Pair25 := limUnder atTop (fun n => T.front n x)
def linearLimit (x : Pair25) := limUnder atTop (fun n => T.tangent n x)

theorem tends (x : Pair25) : Tendsto (fun n => T.front n x) atTop (𝓝 (T.limit x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ (T.state_jump (le_refl (total37 x)))
      (T.summable.mul_left _)))

theorem tangent_tends (x : Pair25) :
    Tendsto (fun n => T.tangent n x) atTop (𝓝 (T.linearLimit x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ (T.tangent_jump (le_refl (total37 x)))
      (T.summable.mul_left _)))

theorem limit_mass (x : Pair25) : total37 (T.limit x) = total37 x := by
  have h := (total37_continuous.tendsto _).comp (T.tends x)
  simp only [Function.comp_def,preserved] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem tail_tends : Tendsto T.tail atTop (𝓝 0) := by
  unfold tail
  simpa only [Nat.add_comm] using tendsto_sum_nat_add T.c

theorem state_error (hx : total37 x ≤ R) (n : ℕ) :
    dist (T.limit x) (T.front n x) ≤ 16 * (Real.sqrt R)^3 * T.tail n := by
  rw [dist_comm,tail,← tsum_mul_left]
  exact dist_le_tsum_of_dist_le_of_tendsto _ (T.state_jump hx) (T.summable.mul_left _)
    (T.tends x) n

theorem tangent_error (hx : total37 x ≤ R) (n : ℕ) :
    dist (T.linearLimit x) (T.tangent n x) ≤ T.rate R * T.growth R * T.tail n := by
  rw [dist_comm,tail,← tsum_mul_left]
  exact dist_le_tsum_of_dist_le_of_tendsto _ (T.tangent_jump hx) (T.summable.mul_left _)
    (T.tangent_tends x) n

theorem state_uniform (R : ℝ) :
    TendstoUniformlyOn T.front T.limit atTop {y | total37 y ≤ R} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  have h : Tendsto (fun n => 16 * (Real.sqrt R)^3 * T.tail n) atTop (𝓝 0) := by
    simpa only [mul_zero] using T.tail_tends.const_mul (16 * (Real.sqrt R)^3)
  filter_upwards [h.eventually (gt_mem_nhds he)] with n hn y hy
  exact (T.state_error hy n).trans_lt hn

theorem tangent_uniform (R : ℝ) :
    TendstoUniformlyOn T.tangent T.linearLimit atTop {y | total37 y ≤ R} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  have h : Tendsto (fun n => T.rate R * T.growth R * T.tail n) atTop (𝓝 0) := by
    simpa only [mul_zero] using T.tail_tends.const_mul (T.rate R * T.growth R)
  filter_upwards [h.eventually (gt_mem_nhds he)] with n hn y hy
  exact (T.tangent_error hy n).trans_lt hn

theorem hasDerivative (x : Pair25) : HasFDerivAt T.limit (T.linearLimit x) x := by
  let R := total37 x + 1
  have hp : IsOpen {y | total37 y < R} := isOpen_lt total37_continuous continuous_const
  exact hasFDerivAt_of_tendstoUniformlyOn (f:=T.front) hp
    ((T.tangent_uniform R).mono fun y hy => show total37 y ≤ R from (show total37 y < R from hy).le)
    (fun n y _ => ((T.regular n).differentiable (by simp) y).hasFDerivAt)
    (fun y _ => T.tends y) (show total37 x < total37 x + 1 by linarith)

theorem linear_eq : fderiv ℝ T.limit = T.linearLimit :=
  funext fun x => (T.hasDerivative x).fderiv

theorem limit_c1 : ContDiff ℝ 1 T.limit := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (T.hasDerivative x).differentiableAt,?_⟩
  rw [T.linear_eq]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let R := total37 x + 1
  have hc := (T.tangent_uniform R).continuousOn <|
    (Eventually.of_forall (fun n => ((T.regular n).fderiv_right (m:=ω)
      (by simp)).continuous.continuousOn)).frequently
  exact hc.continuousAt ((total37_continuous.tendsto x).eventually
    (ge_mem_nhds (show total37 x < total37 x + 1 by linarith)))

theorem limit_symp (x u v : Pair25) :
    pairing21 ((-Complex.I) • fderiv ℝ T.limit x u) (fderiv ℝ T.limit x v) =
      pairing21 ((-Complex.I) • u) v := by
  rw [T.linear_eq]
  let L := fun D : Pair25 →L[ℝ] Pair25 => pairing21 ((-Complex.I) • D u) (D v)
  have hc : Continuous L := by
    simp only [L,pairing21_apply,Fin.sum_univ_two,Pi.smul_apply]
    fun_prop
  have h := (hc.tendsto _).comp (T.tangent_tends x)
  simp only [Function.comp_def,L,symp] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem convergence (hx : total37 x ≤ R) (n : ℕ) :
    dist (T.limit x) (T.front n x) ≤ 16 * (Real.sqrt R)^3 * T.tail n ∧
    ‖fderiv ℝ T.limit x - fderiv ℝ (T.front n) x‖ ≤ T.rate R * T.growth R * T.tail n := by
  rw [T.linear_eq,← dist_eq_norm]
  exact ⟨T.state_error hx n,T.tangent_error hx n⟩

end Sequence40
end KAMDrift.MatrixNF
