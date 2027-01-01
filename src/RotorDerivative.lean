import RotorCore
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Directional derivatives of bounded regular rotor data. -/

noncomputable section

open Filter KAMGeneral.Band KAMGeneral.Divisor
open scoped Topology

namespace KAMRotor

variable {d : ℕ}

private theorem eventually_synth_modes {r M : ℝ} {f : Fn d} (hf : Regular r f)
    (hb : Bnd r f M) (hr : 0 < r) {z : Point d} (hz : z ∈ strip d r) :
    f =ᶠ[𝓝 z] synth (modes f) := by
  exact Filter.eventually_of_mem ((open_strip d r).mem_nhds hz)
    (fun x hx => (hf.inversion hr hb hx).symm)

private theorem has_second_fderiv {r M : ℝ} {f : Fn d} (hf : Regular r f)
    (hb : Bnd r f M) (hr : 0 < r) {z : Point d} (hz : z ∈ strip d r) :
    ∃ D : Point d →L[ℂ] (Point d →L[ℂ] ℂ), HasFDerivAt (fderiv ℂ f) D z := by
  obtain ⟨δ, hδ, hδ₁, hmargin⟩ := inside_margin hz
  have hσ : 0 < δ / 2 := half_pos hδ
  have hσ₁ : δ / 2 ≤ 1 := by linarith only [hδ₁]
  have hz' : z ∈ strip d (r - δ / 2 - δ / 2 - δ / 2) :=
    mem_larger hmargin (by linarith only [hδ])
  have hw := (hf.wiener hr hb hσ hσ₁).1
  have hD := (hw.second hσ hz').1
  have he : fderiv ℂ f =ᶠ[𝓝 z] fderiv ℂ (synth (modes f)) :=
    (eventually_synth_modes hf hb hr hz).fderiv
  exact ⟨_, hD.congr_of_eventuallyEq he⟩

private theorem dir_hasFDerivAt {f : Fn d} {z : Point d}
    {D : Point d →L[ℂ] (Point d →L[ℂ] ℂ)}
    (hD : HasFDerivAt (fderiv ℂ f) D z) (v : Point d) :
    HasFDerivAt (dir v f) ((ContinuousLinearMap.apply ℂ ℂ v).comp D) z := by
  change HasFDerivAt ((ContinuousLinearMap.apply ℂ ℂ v) ∘ fderiv ℂ f)
    ((ContinuousLinearMap.apply ℂ ℂ v).comp D) z
  exact (ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp z hD

theorem dir_regular {r M : ℝ} {f : Fn d} (hf : Regular r f) (hb : Bnd r f M)
    (hr : 0 < r) (v : Point d) : Regular r (dir v f) := by
  constructor
  · intro z m
    let a : Point d := lift (fun j => 2 * Real.pi * (m j : ℝ))
    have ha : (fun x : Point d => f (x + a)) = f := funext (fun x => hf.periodic x m)
    change fderiv ℂ f (z + a) v = fderiv ℂ f z v
    rw [← fderiv_comp_add_right (𝕜 := ℂ) (f := f) (x := z) a, ha]
  · intro z hz
    obtain ⟨D, hD⟩ := has_second_fderiv hf hb hr hz
    exact (dir_hasFDerivAt hD v).differentiableAt.differentiableWithinAt

theorem dir_commute {r M : ℝ} {f : Fn d} (hf : Regular r f) (hb : Bnd r f M)
    (hr : 0 < r) (v w : Point d) :
    Set.EqOn (dir v (dir w f)) (dir w (dir v f)) (strip d r) := by
  intro z hz
  obtain ⟨D, hD⟩ := has_second_fderiv hf hb hr hz
  have hlocal : ∀ᶠ x in 𝓝 z, HasFDerivAt f (fderiv ℂ f x) x := by
    refine Filter.eventually_of_mem ((open_strip d r).mem_nhds hz) ?_
    intro x hx
    exact ((hf.hol x hx).differentiableAt ((open_strip d r).mem_nhds hx)).hasFDerivAt
  change fderiv ℂ (dir w f) z v = fderiv ℂ (dir v f) z w
  rw [(dir_hasFDerivAt hD w).fderiv, (dir_hasFDerivAt hD v).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact second_derivative_symmetric_of_eventually hlocal hD v w

theorem dbnd_of_bnd {r M : ℝ} {f : Fn d} (hf : Regular r f) (hb : Bnd r f M)
    (hr : 0 < r) {σ : ℝ} (hσ : 0 < σ) (hs : σ ≤ 1) :
    DBnd (r - 3 * σ) f (gradCost d σ * M) := by
  intro z hz
  have hz₁ : z ∈ strip d r := mem_larger hz (by linarith only [hσ])
  have hz₂ : z ∈ strip d (r - σ - σ) := mem_larger hz (by linarith only [hσ])
  have he : fderiv ℂ f z = fderiv ℂ (synth (modes f)) z :=
    (eventually_synth_modes hf hb hr hz₁).fderiv_eq
  obtain ⟨hw, hsize⟩ := hf.wiener hr hb hσ hs
  rw [he]
  calc
    _ ≤ loss 1 σ * size (r - σ) (modes f) := hw.derivative_bound hσ hz₂
    _ ≤ loss 1 σ * (M * (3 / σ)^d) :=
      mul_le_mul_of_nonneg_left hsize (loss_pos zero_lt_one hσ).le
    _ = _ := by unfold gradCost; ring

theorem rf_dir {r M : ℝ} {f : Fn d} (hf : RF r f) (hb : Bnd r f M) (hr : 0 < r)
    {v : Point d} (hv : RealPoint v) : RF r (dir v f) := by
  refine ⟨dir_regular hf.reg hb hr v, ?_⟩
  intro z hz
  have hz' := hz.mem hr
  have hd := (hf.reg.hol z hz').differentiableAt ((open_strip d r).mem_nhds hz')
  exact hf.real.direction hz hd hv

end KAMRotor
