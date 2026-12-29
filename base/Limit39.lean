import Composition39

/-! The infinite composition has the actual derivative given by the operator
limit. Its convergence and derivative convergence are uniform in bounded
mass sets, with explicit tails. -/
noncomputable section
namespace KAMDrift.MatrixNF.Sequence39
open Filter Topology
open scoped InnerProductSpace ContDiff

variable (T : Sequence39) {x : Pair25} {R : ℝ}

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
    dist (T.limit x) (T.front n x) ≤ 20 * (Real.sqrt R)^3 * T.tail n := by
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
  have h : Tendsto (fun n => 20 * (Real.sqrt R)^3 * T.tail n) atTop (𝓝 0) := by
    simpa only [mul_zero] using T.tail_tends.const_mul (20 * (Real.sqrt R)^3)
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
    dist (T.limit x) (T.front n x) ≤ 20 * (Real.sqrt R)^3 * T.tail n ∧
    ‖fderiv ℝ T.limit x - fderiv ℝ (T.front n) x‖ ≤ T.rate R * T.growth R * T.tail n := by
  rw [T.linear_eq,← dist_eq_norm]
  exact ⟨T.state_error hx n,T.tangent_error hx n⟩

end KAMDrift.MatrixNF.Sequence39
