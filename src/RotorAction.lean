import RotorHamiltonian
import RotorDerivative
import Mathlib.Tactic.Ring

/-! The generating function gives the Hamiltonian action equations. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor

namespace KAMRotor

variable {d : ℕ}

private theorem dir_pull_along {u V : Fn d} {z : Point d} (e v : Point d)
    (hu : DifferentiableAt ℂ u z) (hV : DifferentiableAt ℂ V (z + u z • e)) :
    dir v (pull e u V) z = pull e u (dir v V) z + dir v u z * pull e u (dir e V) z := by
  have hinner := (hasFDerivAt_id (𝕜 := ℂ) z).add (hu.hasFDerivAt.smul_const e)
  have hcomp := hV.hasFDerivAt.comp z hinner
  change fderiv ℂ (V ∘ (id + fun x => u x • e)) z v = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul, pull, dir]

private theorem dir_lagrangian_sub_const {u p V : Fn d} {z : Point d}
    (e v : Point d) (k : ℂ) (hp : DifferentiableAt ℂ p z)
    (hV : DifferentiableAt ℂ (pull e u V) z) :
    dir v (fun x => lagrangian e u p V x - k) z = dir v (pull e u V) z + p z * dir v p z := by
  let half : Fn d := fun _ => (1/2 : ℂ)
  have hhalf : DifferentiableAt ℂ half z := differentiableAt_const (1/2 : ℂ)
  have hhalf₀ : dir v half z = 0 := dir_const v (1/2 : ℂ) z
  have hsq : DifferentiableAt ℂ (p * p) z := hp.mul hp
  have hkinetic : DifferentiableAt ℂ (half * (p * p)) z := hhalf.mul hsq
  have heq : (fun x => lagrangian e u p V x - k) =
      pull e u V + half * (p * p) - (fun _ => k) := by
    funext x
    change pull e u V x + (p x)^2 / 2 - k = pull e u V x + (1/2 : ℂ) * (p x * p x) - k
    ring
  rw [heq, dir_sub v (hV.add hkinetic) (differentiableAt_const k), dir_const v k z, sub_zero,
    dir_add v hV hkinetic, dir_mul v hhalf hsq, hhalf₀, dir_mul v hp hp]
  change dir v (pull e u V) z +
      ((1/2 : ℂ) * (p z * dir v p z + p z * dir v p z) + (p z * p z) * 0) = _
  ring

/-- The directional derivative of each action component is the corresponding
component of the potential force evaluated on the parametrized torus. -/
theorem Solution.component_deriv {ω ν : Frequency d} {F u p V S : Fn d} {k : ℂ} {M : ℝ}
    (h : Solution (lift ω) (lift ν) F u p) (he : ‖lift ν‖ ≤ 1) (hV : RF 2 V)
    (hF : Set.EqOn (dir (lift ν) V) F (strip d 2))
    (hS : Generating (lift ω) (lift ν) u p V S k M) (c : Cov d) (v : Point d) :
    Set.EqOn (dir (lift ω) (component u p S c v)) (pull (lift ν) u (dir v V))
      (strip d (1/4)) := by
  intro z hz
  let w := lift ω
  let e := lift ν
  have hz' : z ∈ strip d (1/2) := mem_larger hz (by norm_num)
  have hub : Bnd (1/2) u (1/8) := h.ub.mono (by norm_num)
  have hsmall : (1/2 : ℝ) ≤ 1 := by norm_num
  have hpull := reg_pull he hsmall h.upr.reg hub hV.reg
  have hzV := pull_mem he hsmall hub hz'
  have hu := h.upr.diff hz'
  have hp := h.ppr.diff hz'
  have hu' := reg_diff (dir_regular h.upr.reg h.ub (by norm_num) v) hz'
  have hS' := reg_diff (dir_regular hS.reg.reg hS.bound (by norm_num) v) hz
  have hdu : dir w (dir v u) z = dir v p z :=
    (dir_commute h.upr.reg h.ub (by norm_num) w v hz').trans (dir_congr v h.first hz')
  have hdp : dir w p z = pull e u F z := h.second hz'
  have hforce : pull e u (dir e V) z = pull e u F z := hF hzV
  have hdV : dir v (pull e u V) z = pull e u (dir v V) z + dir v u z * pull e u F z := by
    rw [dir_pull_along e v hu (hV.diff hzV), hforce]
  have hdS : dir w (dir v S) z =
      pull e u (dir v V) z + dir v u z * pull e u F z + p z * dir v p z := by
    calc
      _ = dir v (dir w S) z := dir_commute hS.reg.reg hS.bound (by norm_num) w v hz
      _ = dir v (fun x => lagrangian e u p V x - k) z := dir_congr v hS.equation hz
      _ = _ := by rw [dir_lagrangian_sub_const e v k hp (reg_diff hpull hz'), hdV]
  let c₀ : Fn d := fun _ => c v
  have hc : DifferentiableAt ℂ c₀ z := differentiableAt_const _
  have hc₀ : dir w c₀ z = 0 := dir_const w (c v) z
  have hcomponent : component u p S c v = dir v S + c₀ - p * dir v u :=
    funext (component_apply u p S c v)
  change dir w (component u p S c v) z = pull e u (dir v V) z
  calc
    _ = dir w (dir v S) z - (p z * dir w (dir v u) z + dir v u z * dir w p z) := by
      rw [hcomponent, dir_sub w (hS'.add hc) (hp.mul hu'), dir_add w hS' hc,
        hc₀, add_zero, dir_mul w hp hu']
    _ = _ := by
      rw [hdS, hdu, hdp]
      ring

end KAMRotor
