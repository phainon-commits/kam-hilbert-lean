import RotorDerivative
import RotorMean
import RotorRules

/-! Exact directional identities for approximants of the forced rotor. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor

namespace KAMRotor

variable {d : ℕ}

set_option maxHeartbeats 1200000 in
/-- The exact first equation determines the differentiated frame and makes the
weighted defect a sum of directional derivatives with zero average. -/
theorem Approx.identities {ω ν : Frequency d} {r η b : ℝ} {F u p : Fn d}
    (h : Approx (lift ω) (lift ν) F r η u p) (hF : Force (lift ν) F b)
    (he : ‖lift ν‖ ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) :
    let w := lift ω
    let e := lift ν
    let B := frame e u
    let C := dir e p
    let E := defect w e F u p
    RF r B ∧ RF r C ∧ RF r E ∧
      Set.EqOn (dir w B) C (strip d r) ∧
      Set.EqOn (dir w C) (B * pull e u (dir e F) - dir e E) (strip d r) ∧
      modes (B * E) 0 = 0 := by
  let w := lift ω
  let e := lift ν
  let B := frame e u
  let C := dir e p
  let E := defect w e F u p
  have hwu : RealPoint w := real_lift ω
  have heu : RealPoint e := real_lift ν
  have hOne : RF r (1 : Fn d) := RF.one
  have hUe : RF r (dir e u) := rf_dir h.upr h.ub hr heu
  have hPw : RF r (dir w p) := rf_dir h.ppr h.pb hr hwu
  have hPull : RF r (pull e u F) := rf_pull he heu hr1 h.upr h.ub hF.regular
  have hBr : RF r B := hOne.add hUe
  have hCr : RF r C := rf_dir h.ppr h.pb hr heu
  have hEr : RF r E := hPull.sub hPw
  have hLB : Set.EqOn (dir w B) C (strip d r) := by
    intro z hz
    change dir w (1 + dir e u) z = dir e p z
    rw [dir_add w (hOne.diff hz) (hUe.diff hz), dir_one, zero_add]
    exact (dir_commute h.upr.reg h.ub hr w e hz).trans (dir_congr e h.first hz)
  have hLC : Set.EqOn (dir w C)
      (B * pull e u (dir e F) - dir e E) (strip d r) := by
    intro z hz
    have hFz := hF.regular.diff (pull_mem he hr1 h.ub hz)
    have hDE : dir e E z = dir e (pull e u F) z - dir e (dir w p) z :=
      dir_sub e (hPull.diff hz) (hPw.diff hz)
    change dir w C z = B z * pull e u (dir e F) z - dir e E z
    calc
      dir w C z = dir e (dir w p) z := dir_commute h.ppr.reg h.pb hr w e hz
      _ = B z * pull e u (dir e F) z - dir e E z := by
        rw [hDE, dir_pull e (h.upr.diff hz) hFz]
        change dir e (dir w p) z = B z * pull e u (dir e F) z -
          (B z * pull e u (dir e F) z - dir e (dir w p) z)
        ring
  refine ⟨hBr, hCr, hEr, hLB, hLC, ?_⟩
  change modes (B * E) 0 = 0
  obtain ⟨V, M, hVr, hVb, hVd⟩ := hF.primitive
  let Vp := pull e u V
  let half : Fn d := fun _ => (1 / 2 : ℂ)
  let G := Vp + half * (p * p)
  let Y := B * p
  have hOneB : Bnd r (1 : Fn d) 1 := by
    intro z _
    simp only [Pi.one_apply, norm_one, le_refl]
  have hBb : Bnd r B (1 + 1/16) := hOneB.add (h.du.direction he)
  have hYr : RF r Y := hBr.mul h.ppr
  have hYb : Bnd r Y ((1 + 1/16) * (1/8)) := hBb.mul h.pb
  have hVpr : Regular r Vp := reg_pull he hr1 h.upr.reg h.ub hVr
  have hVpb : Bnd r Vp M := fun z hz => hVb _ (pull_mem he hr1 h.ub hz)
  have hHalfr : RF r half :=
    RF.const (a := (1 / 2 : ℂ)) (by rw [star_div₀, star_one, star_ofNat])
  have hHalfb : Bnd r half ‖(1 / 2 : ℂ)‖ := fun _ _ => le_rfl
  have hP2r : RF r (p * p) := h.ppr.mul h.ppr
  have hKr : RF r (half * (p * p)) := hHalfr.mul hP2r
  have hGr : Regular r G := by
    refine ⟨?_, hVpr.hol.add hKr.reg.hol⟩
    intro z k
    simp only [G, Pi.add_apply, hVpr.periodic z k, hKr.reg.periodic z k]
  have hGb : Bnd r G (M + ‖(1 / 2 : ℂ)‖ * ((1/8) * (1/8))) :=
    hVpb.add (hHalfb.mul (h.pb.mul h.pb))
  have hPotential (z : Point d) (hz : z ∈ strip d r) :
      dir e Vp z = B z * pull e u F z := by
    have hz' := pull_mem he hr1 h.ub hz
    have hChain := dir_pull e (h.upr.diff hz) (reg_diff hVr hz')
    have hPrimitive : pull e u (dir e V) z = pull e u F z := hVd hz'
    exact hChain.trans (congrArg (fun a : ℂ => B z * a) hPrimitive)
  have hKinetic (z : Point d) (hz : z ∈ strip d r) :
      dir e (half * (p * p)) z = p z * C z := by
    have hdc : dir e half z = 0 := dir_const e (1 / 2 : ℂ) z
    rw [dir_mul e (hHalfr.diff hz) (hP2r.diff hz), hdc,
      dir_mul e (h.ppr.diff hz) (h.ppr.diff hz)]
    change (1 / 2 : ℂ) * (p z * C z + p z * C z) + (p z * p z) * 0 = p z * C z
    ring
  have hBalance : Set.EqOn (B * E + dir w Y) (dir e G) (strip d r) := by
    intro z hz
    change B z * E z + dir w (B * p) z = dir e (Vp + half * (p * p)) z
    rw [dir_mul w (hBr.diff hz) (h.ppr.diff hz), hLB hz,
      dir_add e (reg_diff hVpr hz) (hKr.diff hz), hPotential z hz, hKinetic z hz]
    change B z * (pull e u F z - dir w p z) + (B z * dir w p z + p z * C z) =
      B z * pull e u F z + p z * C z
    ring
  have havg := mode_zero_congr hr hBalance
  have hYmean : modes (dir w Y) 0 = 0 := dir_mean_zero hYr.reg hYb hr ω
  have hGmean : modes (dir e G) 0 = 0 := dir_mean_zero hGr hGb hr ν
  rw [mode_zero_add hr (hBr.mul hEr).reg (dir_regular hYr.reg hYb hr w),
    hYmean, hGmean, add_zero] at havg
  exact havg

end KAMRotor
