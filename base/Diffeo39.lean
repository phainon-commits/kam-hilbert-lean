import InverseJet39

/-! The limiting map and its inverse are C¹ on the entire fibre.
The estimate for the inverse jet is at corresponding image points. -/
noncomputable section
namespace KAMDrift.MatrixNF.Sequence39
open Filter Topology Metric
open scoped InnerProductSpace ContDiff

variable (T : Sequence39)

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

end KAMDrift.MatrixNF.Sequence39
