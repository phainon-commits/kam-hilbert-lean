import AxisReverse40

/-! A strong symplectic form controls differences of inverse derivatives.
This avoids differentiating an inverse series at moving points. -/
noncomputable section
namespace KAMDrift.MatrixNF.Sequence40
open Filter Topology Metric
open scoped InnerProductSpace ContDiff

variable (T : Sequence40)

theorem back_regular (n : ℕ) : ContDiff ℝ ω (T.back n) := by
  induction n with
  | zero => exact contDiff_id
  | succ n h =>
    have hu := atom40_smooth (T.j n) (T.a n)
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


private theorem comp_limit39 {A B : ℕ → Pair25 →L[ℝ] Pair25} {U V : Pair25 →L[ℝ] Pair25}
    (ha : Tendsto A atTop (𝓝 U)) (hb : Tendsto B atTop (𝓝 V))
    (h : ∀ i, (A i).comp (B i) = ContinuousLinearMap.id ℝ Pair25) :
    U.comp V = ContinuousLinearMap.id ℝ Pair25 := by
  have hc : Continuous (fun p : (Pair25 →L[ℝ] Pair25) × (Pair25 →L[ℝ] Pair25) =>
      p.1.comp p.2) := continuous_fst.clm_comp continuous_snd
  have ht := (hc.tendsto _).comp (ha.prodMk_nhds hb)
  simp only [Function.comp_def,h] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

def tangentIso (x : Pair25) : Pair25 ≃L[ℝ] Pair25 :=
  ContinuousLinearEquiv.equivOfInverse' (T.linearLimit x) (T.linearInverse x)
    (comp_limit39 (T.tangent_tends x) (T.reverse_tends x) (fun n => T.jet_right n x))
    (comp_limit39 (T.reverse_tends x) (T.tangent_tends x) (fun n => T.jet_left n x))

theorem inverse_c1 : ContDiff ℝ 1 T.inverse :=
  T.homeo.contDiff_symm (f₀':=T.tangentIso) (fun x => T.hasDerivative x) T.limit_c1

theorem inverse_derivative (x : Pair25) :
    fderiv ℝ T.inverse (T.limit x) = T.linearInverse x := by
  have h := (T.inverse_c1.differentiable (by simp) _).hasFDerivAt.comp x (T.hasDerivative x)
  rw [show T.inverse ∘ T.limit = id from funext T.inverse_limit] at h
  have he := h.unique (hasFDerivAt_id _)
  have hh := comp_limit39 (T.tangent_tends x) (T.reverse_tends x) (fun n => T.jet_right n x)
  ext v : 1
  have hz : T.linearLimit x (T.linearInverse x v) = v := by
    rw [← ContinuousLinearMap.comp_apply,hh,ContinuousLinearMap.id_apply]
  have hu := congrArg (fun D : Pair25 →L[ℝ] Pair25 => D (T.linearInverse x v)) he
  simpa only [ContinuousLinearMap.comp_apply,hz,ContinuousLinearMap.id_apply] using hu

theorem inverse_jet_error {R : ℝ} {x : Pair25} (hx : total37 x ≤ R) (n : ℕ) :
    ‖fderiv ℝ T.inverse (T.limit x) - fderiv ℝ (T.back n) (T.front n x)‖ ≤
      2 * (T.rate R * T.growth R * T.tail n) := by
  rw [T.inverse_derivative,← dist_eq_norm]
  have h := le_of_tendsto_of_tendsto
    ((T.reverse_tends x).dist (tendsto_const_nhds (x:=T.reverseJet n x)))
    (((T.tangent_tends x).dist (tendsto_const_nhds (x:=T.tangent n x))).const_mul 2)
    (Eventually.of_forall fun m => T.reverse_bound m n x)
  exact h.trans (mul_le_mul_of_nonneg_left (T.tangent_error hx n) (by norm_num))

theorem infinite_product :
    ContDiff ℝ 1 T.limit ∧ ContDiff ℝ 1 T.inverse ∧
    Function.LeftInverse T.inverse T.limit ∧ Function.RightInverse T.inverse T.limit ∧
    (∀ x, total37 (T.limit x) = total37 x) ∧
    (∀ x u v, pairing21 ((-Complex.I) • fderiv ℝ T.limit x u) (fderiv ℝ T.limit x v) =
      pairing21 ((-Complex.I) • u) v) ∧
    ∀ R, TendstoUniformlyOn T.front T.limit atTop {y | total37 y ≤ R} ∧
      TendstoUniformlyOn T.tangent (fderiv ℝ T.limit) atTop {y | total37 y ≤ R} := by
  refine ⟨T.limit_c1,T.inverse_c1,T.inverse_limit,T.limit_inverse,T.limit_mass,T.limit_symp,
    fun R => ⟨T.state_uniform R,?_⟩⟩
  rw [T.linear_eq]
  exact T.tangent_uniform R

end KAMDrift.MatrixNF.Sequence40
