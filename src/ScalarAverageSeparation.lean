import Rigidity
import Mathlib.Topology.Order.OrderClosed

/-! Scalar projection estimates for the time-averaged comparison of two unit orbits. -/
noncomputable section
open scoped Topology
open Filter

namespace KAMScalarCertificate

/-- Turning the squared, signed polynomial certificate into a projection lower bound. -/
theorem projection_lower_of_polynomial {B D W β βplus err : ℝ}
    (hD : 0 < D) (hW : 1 ≤ W) (hB : 0 ≤ B) (hβ : β ≤ βplus)
    (hs : βplus^2 * D * W ≤ B^2) (herr : err ≤ βplus-β) :
    β * Real.sqrt W ≤ B/Real.sqrt D-err := by
  have hDp : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  have hW₀ : 0 ≤ W := zero_le_one.trans hW
  have hW₁ : 1 ≤ Real.sqrt W := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hW
  have hP : βplus*Real.sqrt D*Real.sqrt W ≤ B := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hB
    simpa only [mul_pow,Real.sq_sqrt hD.le,Real.sq_sqrt hW₀] using hs
  have hQ : βplus*Real.sqrt W ≤ B/Real.sqrt D := by
    apply (le_div_iff₀ hDp).mpr
    calc
      _ = βplus*Real.sqrt D*Real.sqrt W := by ring
      _ ≤ _ := hP
  have hM := mul_le_mul_of_nonneg_left hW₁ (sub_nonneg.mpr hβ)
  nlinarith only [hQ,hM,herr]

/-- The optimized comparison takes the multiple C/W of the auxiliary curve. -/
theorem projected_comparison_margin {C W β η : ℝ} (hW : 0 < W)
    (hβ : β^2 ≤ C^2/W) (hmargin : η^2-η^4/4 < β^2) :
    1-2*(C/W)*C+(C/W)^2*W < (1-η^2/2)^2 := by
  have he : (C/W)^2*W = (C/W)*C := by
    rw [pow_two,mul_assoc,div_mul_cancel₀ _ hW.ne']
  have hform : 1-2*(C/W)*C+(C/W)^2*W = 1-C^2/W := by rw [he]; ring
  rw [hform]
  nlinarith only [hβ,hmargin]

/-- The vanishing mixed average and the Cauchy--Schwarz projection imply an eventual
lower bound for the mean square distance. The argument works along any filter. -/
theorem eventual_mean_square_separation {T : Type*} {l : Filter T}
    {corr cross energyError distanceSq : T → ℝ} {α C W threshold : ℝ}
    (ht : threshold < 2)
    (hmargin : 1-2*α*C+α^2*W < (1-threshold/2)^2)
    (hcross : Tendsto cross l (𝓝 0)) (herr : Tendsto energyError l (𝓝 0))
    (hCS : ∀ᶠ t in l, (corr t-α*cross t)^2 ≤ 1-2*α*C+α^2*W+energyError t)
    (hd : ∀ᶠ t in l, distanceSq t = 2-2*corr t) :
    ∀ᶠ t in l, threshold < distanceSq t := by
  let b := 1-threshold/2
  let L := 1-2*α*C+α^2*W
  have hb : 0 < b := by dsimp only [b]; linarith only [ht]
  have hscaled : Tendsto (fun t => α*cross t) l (𝓝 0) := by
    simpa only [mul_zero] using hcross.const_mul α
  have hleft : Tendsto (fun t => b-α*cross t) l (𝓝 b) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : T => b) l (𝓝 b)).sub hscaled
  have hright : Tendsto (fun t => L+energyError t) l (𝓝 L) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : T => L) l (𝓝 L)).add herr
  have hlt := hright.eventually_lt (hleft.pow 2) hmargin
  have hpos : ∀ᶠ t in l, 0 < b-α*cross t := hleft.eventually (Ioi_mem_nhds hb)
  filter_upwards [hpos,hlt,hCS,hd] with t htpos htlt htCS htd
  by_contra h
  have hbcor : b ≤ corr t := by
    have hupper := le_of_not_gt h
    dsimp only [b]
    linarith only [hupper,htd]
  exact (not_lt_of_ge ((pow_le_pow_left₀ htpos.le (sub_le_sub_right hbcor _) 2).trans htCS)) htlt

theorem high_order_mean_square_separation {T : Type*} {l : Filter T}
    {corr cross energyError distanceSq : T → ℝ}
    (hcross : Tendsto cross l (𝓝 0)) (herr : Tendsto energyError l (𝓝 0))
    (hCS : ∀ᶠ t in l, (corr t-(8/9:ℝ)*cross t)^2 ≤
      1-2*(8/9:ℝ)*(957/1000)+(8/9:ℝ)^2*(108/100)+energyError t)
    (hd : ∀ᶠ t in l, distanceSq t = 2-2*corr t) :
    ∀ᶠ t in l, (61:ℝ)/50 < distanceSq t :=
  eventual_mean_square_separation (α := 8/9) (C := 957/1000) (W := 108/100)
    (by norm_num) (by norm_num) hcross herr hCS hd

end KAMScalarCertificate
