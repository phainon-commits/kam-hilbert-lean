import AxisDiffeo40
import AxisLiouville40

/-! After 3n factors the right product is exactly the Hamiltonian pullback
through n ordered triples. Both product orders converge on each mass ball.
The two limits are mutually inverse C¹ symplectomorphisms. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology Metric
open scoped ContDiff

namespace Sequence40
variable (T : Sequence40)

theorem back_uniform (R : ℝ) :
    TendstoUniformlyOn T.back T.inverse atTop {y | total37 y ≤ R} := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  have h : Tendsto (fun n => Real.exp (48 * R * T.size) * (16 * (Real.sqrt R)^3) * T.tail n)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      T.tail_tends.const_mul (Real.exp (48 * R * T.size) * (16 * (Real.sqrt R)^3))
  filter_upwards [h.eventually (gt_mem_nhds he)] with n hn y hy
  exact (T.inverse_error hy n).trans_lt hn

theorem back_derivative_tends (x : Pair25) :
    Tendsto (fun n => fderiv ℝ (T.back n) x) atTop (𝓝 (fderiv ℝ T.inverse x)) := by
  have hc := (contDiff_one_iff_fderiv.mp T.inverse_c1).2
  have hv := (T.limit_c1.continuous.tendsto _).comp (T.back_tends x)
  rw [T.limit_inverse] at hv
  apply ((hc.tendsto _).comp hv).congr_dist
  let R := total37 x
  have h : Tendsto (fun n => 2 * (T.rate R * T.growth R * T.tail n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (T.tail_tends.const_mul (T.rate R * T.growth R)).const_mul 2
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) (Eventually.of_forall ?_) h
  intro n
  have hb := T.inverse_jet_error (T.back_mass n x).le n
  rw [T.right] at hb
  rw [dist_eq_norm]
  exact hb

theorem inverse_symp (x u v : Pair25) :
    pairing21 ((-Complex.I) • fderiv ℝ T.inverse x u) (fderiv ℝ T.inverse x v) =
      pairing21 ((-Complex.I) • u) v := by
  have hd := (T.limit_c1.differentiable (by simp) _).hasFDerivAt.comp x
    (T.inverse_c1.differentiable (by simp) x).hasFDerivAt
  rw [show T.limit ∘ T.inverse = id from funext T.limit_inverse] at hd
  have he := hd.unique (hasFDerivAt_id _)
  have h := T.limit_symp (T.inverse x) (fderiv ℝ T.inverse x u) (fderiv ℝ T.inverse x v)
  have hz (w : Pair25) : fderiv ℝ T.limit (T.inverse x) (fderiv ℝ T.inverse x w) = w := by
    rw [← ContinuousLinearMap.comp_apply,he,ContinuousLinearMap.id_apply]
  rw [hz,hz] at h
  exact h.symm

end Sequence40

variable (r s t c : ℕ → ℝ) (hr : ∀ n, |r n| ≤ c n)
  (hs : ∀ n, |s n| ≤ c n) (ht : ∀ n, |t n| ≤ c n) (hc : Summable c)

theorem tripleSequence40_back (n : ℕ) (x : Pair25) :
    let T := tripleSequence40 r s t c hr hs ht hc
    T.back (3*(n+1)) x = T.back (3*n) (tripleFlow40 (r n) (s n) (t n) x) := by
  have h₀ : Fin.ofNat 3 (3*n) = 0 := by apply Fin.ext; change (3*n)%3 = 0; omega
  have h₁ : Fin.ofNat 3 (3*n+1) = 1 := by apply Fin.ext; change (3*n+1)%3 = 1; omega
  have h₂ : Fin.ofNat 3 (3*n+1+1) = 2 := by apply Fin.ext; change (3*n+1+1)%3 = 2; omega
  dsimp only
  rw [show 3*(n+1) = 3*n+1+1+1 by omega,Sequence40.back,Function.comp_apply,
    Sequence40.back,Function.comp_apply,Sequence40.back,Function.comp_apply]
  simp only [tripleSequence40,h₀,h₁,h₂,show 3*n/3=n by omega,
    show (3*n+1)/3=n by omega,show (3*n+1+1)/3=n by omega]
  rfl

theorem subseq40 : Tendsto (fun n : ℕ => 3*n) atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun _ h => by omega

private theorem triplesUniform40 {Y : Type} [MetricSpace Y] {f : ℕ → Pair25 → Y}
    {g : Pair25 → Y} {S : Set Pair25} (h : TendstoUniformlyOn f g atTop S) :
    TendstoUniformlyOn (fun n => f (3*n)) g atTop S :=
  Metric.tendstoUniformlyOn_iff.mpr fun ε he =>
    subseq40.eventually (Metric.tendstoUniformlyOn_iff.mp h ε he)

theorem tripleSequence40_product :
    let T := tripleSequence40 r s t c hr hs ht hc
    ContDiff ℝ 1 T.inverse ∧ ContDiff ℝ 1 T.limit ∧
    Function.LeftInverse T.inverse T.limit ∧ Function.RightInverse T.inverse T.limit ∧
    (∀ x, total37 (T.inverse x) = total37 x) ∧
    (∀ x u v, pairing21 ((-Complex.I) • fderiv ℝ T.inverse x u) (fderiv ℝ T.inverse x v) =
      pairing21 ((-Complex.I) • u) v) ∧
    (∀ x, Tendsto (fun n => fderiv ℝ (T.back (3*n)) x) atTop (𝓝 (fderiv ℝ T.inverse x))) ∧
    ∀ R, TendstoUniformlyOn (fun n => T.back (3*n)) T.inverse atTop {y | total37 y ≤ R} ∧
      TendstoUniformlyOn (fun n => T.front (3*n)) T.limit atTop {y | total37 y ≤ R} ∧
      TendstoUniformlyOn (fun n => T.tangent (3*n)) (fderiv ℝ T.limit)
        atTop {y | total37 y ≤ R} := by
  let T := tripleSequence40 r s t c hr hs ht hc
  refine ⟨T.inverse_c1,T.limit_c1,T.inverse_limit,T.limit_inverse,T.inverse_mass,T.inverse_symp,
    fun x => (T.back_derivative_tends x).comp subseq40,fun R => ⟨triplesUniform40 (T.back_uniform R),
      triplesUniform40 (T.state_uniform R),?_⟩⟩
  exact triplesUniform40 (T.infinite_product.2.2.2.2.2.2 R).2

end KAMDrift.MatrixNF
