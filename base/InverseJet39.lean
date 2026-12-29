import Infinity39

/-! A strong symplectic form controls differences of inverse derivatives.
This avoids differentiating an inverse series at moving points. -/
noncomputable section
namespace KAMDrift.MatrixNF.Sequence39
open Filter Topology Metric
open scoped InnerProductSpace ContDiff

variable (T : Sequence39)

theorem back_regular (n : ℕ) : ContDiff ℝ ω (T.back n) := by
  induction n with
  | zero => exact contDiff_id
  | succ n h =>
    have hu : ContDiff ℝ ω (undo39 (T.r n) (T.s n)) := by
      unfold undo39
      exact twist39_family contDiff_const (mix39_family contDiff_const contDiff_id)
    rw [back]
    exact h.comp hu

def reverseJet (n : ℕ) (x : Pair25) := fderiv ℝ (T.back n) (T.front n x)

theorem jet_left (n : ℕ) (x : Pair25) :
    (T.reverseJet n x).comp (T.tangent n x) = ContinuousLinearMap.id ℝ Pair25 := by
  have h := ((T.back_regular n).differentiable (by simp) _).hasFDerivAt.comp x
    ((T.regular n).differentiable (by simp) x).hasFDerivAt
  rw [show T.back n ∘ T.front n = id from funext (T.left n)] at h
  exact h.unique (hasFDerivAt_id _)

theorem jet_right (n : ℕ) (x : Pair25) :
    (T.tangent n x).comp (T.reverseJet n x) = ContinuousLinearMap.id ℝ Pair25 := by
  have h := ((T.regular n).differentiable (by simp) _).hasFDerivAt.comp (T.front n x)
    ((T.back_regular n).differentiable (by simp) (T.front n x)).hasFDerivAt
  rw [show T.front n ∘ T.back n = id from funext (T.right n),T.left] at h
  exact h.unique (hasFDerivAt_id _)

theorem reciprocal (n : ℕ) (x u v : Pair25) :
    pairing21 ((-Complex.I) • T.tangent n x u) v =
      pairing21 ((-Complex.I) • u) (T.reverseJet n x v) := by
  have h := T.symp n x u (T.reverseJet n x v)
  have he : T.tangent n x (T.reverseJet n x v) = v := by
    rw [← ContinuousLinearMap.comp_apply,T.jet_right,ContinuousLinearMap.id_apply]
  rw [he] at h
  exact h

theorem reverse_bound (n m : ℕ) (x : Pair25) :
    dist (T.reverseJet n x) (T.reverseJet m x) ≤ 2 * dist (T.tangent n x) (T.tangent m x) := by
  rw [dist_eq_norm,dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  let z := (T.reverseJet n x - T.reverseJet m x) v
  let u := Complex.I • z
  let A := T.tangent n x - T.tangent m x
  have h0 : (-Complex.I) • u = z := by
    rw [show u = Complex.I • z by rfl,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  have he : pairing21 ((-Complex.I) • A u) v = total37 z := by
    have hs : pairing21 ((-Complex.I) • A u) v =
        pairing21 ((-Complex.I) • T.tangent n x u) v -
          pairing21 ((-Complex.I) • T.tangent m x u) v := by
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

def linearInverse (x : Pair25) := limUnder atTop (fun n => T.reverseJet n x)

theorem reverse_tends (x : Pair25) :
    Tendsto (fun n => T.reverseJet n x) atTop (𝓝 (T.linearInverse x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  have h := (T.summable.mul_left (T.rate (total37 x) * T.growth (total37 x))).mul_left 2
  exact cauchySeq_of_dist_le_of_summable _ (fun i => (T.reverse_bound i (i+1) x).trans
    (mul_le_mul_of_nonneg_left (T.tangent_jump le_rfl i) (by norm_num))) h

end KAMDrift.MatrixNF.Sequence39
