import AxisJet40

/-! Uniform C¹ convergence of the right products at the same arguments.
The derivative of each finite product is uniformly continuous on mass balls.
The duality estimate passes to the limit without a uniform compactness hypothesis. -/
noncomputable section
namespace KAMDrift.MatrixNF.Sequence40
open Filter Topology Metric
open scoped ContDiff

variable (T : Sequence40)

theorem reverse_spatial (n : ℕ) (x y : Pair25) :
    dist (T.reverseJet n x) (T.reverseJet n y) ≤ 2 * dist (T.tangent n x) (T.tangent n y) := by
  rw [dist_eq_norm,dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  let z := (T.reverseJet n x - T.reverseJet n y) v
  let u := Complex.I • z
  let A := T.tangent n x - T.tangent n y
  have h0 : (-Complex.I) • u = z := by
    rw [show u = Complex.I • z by rfl,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  have he : pairing21 ((-Complex.I) • A u) v = total37 z := by
    have hs : pairing21 ((-Complex.I) • A u) v =
        pairing21 ((-Complex.I) • T.tangent n x u) v -
          pairing21 ((-Complex.I) • T.tangent n y u) v := by
      simp only [A,sub_apply,smul_sub,pairing21_apply,Pi.sub_apply,inner_sub_left,
        Finset.sum_sub_distrib]
    rw [hs,reciprocal,reciprocal,h0,← map_sub]
    exact pairing37_self z
  have hn : ‖(-Complex.I) • A u‖ ≤ ‖A‖ * ‖z‖ := by
    simpa [u,norm_smul] using A.le_opNorm u
  change ‖z‖ ≤ 2 * ‖A‖ * ‖v‖
  by_cases hz : z = 0
  · rw [hz,norm_zero]; positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  rw [← sq]
  apply (norm37_sq _).trans
  rw [← he]
  apply (le_abs_self _).trans
  apply (pairing37_bound _ _).trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2))
    (norm_nonneg v)).trans_eq (by ring)

theorem reverse_uniform (R : ℝ) :
    TendstoUniformlyOn T.reverseJet T.linearInverse atTop {x | total37 x ≤ R} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  have h : Tendsto (fun n => 2 * (T.rate R * T.growth R * T.tail n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (T.tail_tends.const_mul (T.rate R * T.growth R)).const_mul 2
  filter_upwards [h.eventually (gt_mem_nhds he)] with n hn y hy
  rw [dist_eq_norm,← T.inverse_derivative]
  exact (T.inverse_jet_error hy n).trans_lt hn

theorem reverse_continuous (R : ℝ) :
    UniformContinuousOn T.linearInverse {x | total37 x ≤ R} := by
  refine (T.reverse_uniform R).uniformContinuousOn (Eventually.of_forall ?_).frequently
  intro n
  obtain ⟨C,hc,hC⟩ := (JetLip40.front T n).2 (Real.sqrt R) (Real.sqrt_nonneg _)
  have hm (x : Pair25) (hx : total37 x ≤ R) : ‖x‖ ≤ Real.sqrt R :=
    (Real.le_sqrt (norm_nonneg _) ((total37_nn _).trans hx)).mpr ((norm37_sq _).trans hx)
  refine Metric.uniformContinuousOn_iff.mpr fun ε he => ⟨ε/(2*C+1),by positivity,?_⟩
  intro x hx y hy hxy
  have hz := (lt_div_iff₀ (by positivity : 0 < 2*C+1)).mp hxy
  refine (T.reverse_spatial n x y).trans_lt ?_
  rw [dist_eq_norm,tangent]
  apply (mul_le_mul_of_nonneg_left (hC x y (hm _ hx) (hm _ hy)) (by norm_num : (0:ℝ) ≤ 2)).trans_lt
  rw [← dist_eq_norm]
  nlinarith [show 0 ≤ dist x y from dist_nonneg]

theorem back_derivative_uniform (R : ℝ) :
    TendstoUniformlyOn (fun n => fderiv ℝ (T.back n)) (fderiv ℝ T.inverse)
      atTop {x | total37 x ≤ R} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp (T.reverse_continuous R) (ε/2) (half_pos he)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (T.back_uniform R) δ hd,
    Metric.tendstoUniformlyOn_iff.mp (T.reverse_uniform R) (ε/2) (half_pos he)] with n hn hm x hx
  have hu : total37 (T.inverse x) ≤ R := (T.inverse_mass _).trans_le hx
  have hv : total37 (T.back n x) ≤ R := (T.back_mass _ _).trans_le hx
  have ha := hδ _ hu _ hv (hn x hx)
  have hb := hm _ hv
  have ht := (dist_triangle _ _ _).trans_lt (add_lt_add ha hb)
  rw [show ε/2 + ε/2 = ε by ring,← T.inverse_derivative,T.limit_inverse,reverseJet,T.right] at ht
  exact ht

end KAMDrift.MatrixNF.Sequence40
