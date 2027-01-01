import RotorRules
import RotorDerivative

/-! A uniform quadratic bound for every nonlinear shift in the iteration. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor

namespace KAMRotor

variable {d : ℕ}

def taylorCeiling (d : ℕ) : ℝ := (loss 1 (1/8)^2 * (3 / (1/8))^d)⁻¹

theorem taylorCeiling_pos (d : ℕ) : 0 < taylorCeiling d := by
  have hl := loss_pos (a := 1) (σ := 1/8) (by norm_num) (by norm_num)
  unfold taylorCeiling
  positivity

private theorem wiener_small {b : ℝ} {e : Point d} {F : Fn d}
    (hF : Force e F b) (hb : b ≤ taylorCeiling d) :
    Wiener (2 - 1/8) (modes F) ∧
    loss 1 (1/8)^2 * size (2 - 1/8) (modes F) ≤ 1 := by
  obtain ⟨hw, hm⟩ := hF.regular.reg.wiener (by norm_num) hF.small
    (σ := 1/8) (by norm_num) (by norm_num)
  have hl := loss_pos (a := 1) (σ := 1/8) (by norm_num) (by norm_num)
  have hpos : 0 < loss 1 (1/8)^2 * (3 / (1/8))^d := by positivity
  refine ⟨hw, ?_⟩
  calc
    _ ≤ loss 1 (1/8)^2 * (b * (3 / (1/8))^d) :=
      mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    _ = b * (loss 1 (1/8)^2 * (3 / (1/8))^d) := by ring
    _ ≤ taylorCeiling d * (loss 1 (1/8)^2 * (3 / (1/8))^d) :=
      mul_le_mul_of_nonneg_right hb hpos.le
    _ = 1 := inv_mul_cancel₀ hpos.ne'

set_option maxHeartbeats 800000 in
theorem rotor_taylor {b r : ℝ} {e z : Point d} {u F : Fn d} {m : ℂ}
    (hF : Force e F b) (hb : b ≤ taylorCeiling d) (he : ‖e‖ ≤ 1) (hr : r ≤ 1)
    (hu : Bnd r u (1/8)) (hz : z ∈ strip d r) (hm : ‖m‖ ≤ 1/8) :
    ‖F (z + (u z + m) • e) - pull e u F z - pull e u (dir e F) z * m‖ ≤ ‖m‖^2 := by
  let x := z + u z • e
  have hux : ‖u z • e‖ ≤ 1/8 := by
    rw [norm_smul]
    exact (mul_le_mul (hu z hz) he (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have hx : x ∈ strip d (2 - 1/8 - 1/8 - 1/8 - 1/8) :=
    strip_shift (mem_larger hz (by linarith only [hr])) hux
  have hx' : x ∈ strip d 2 := mem_larger hx (by norm_num)
  have hme : ‖m • e‖ ≤ ‖m‖ := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (mul_one _)
  have hxa : x + m • e ∈ strip d 2 :=
    strip_shift (mem_larger hx (by norm_num)) (hme.trans hm)
  obtain ⟨hw, hcost⟩ := wiener_small hF hb
  have heq := hF.regular.reg.inversion (by norm_num) hF.small
  have ht := hw.quadratic (σ := 1/8) (δ := 1/8) (by norm_num) hx (by norm_num) (hme.trans hm)
  change ‖synth (modes F) (x + m • e) - synth (modes F) x -
    dir (m • e) (synth (modes F)) x‖ ≤ _ at ht
  rw [heq hxa, heq hx', dir_congr (m • e) heq hx'] at ht
  have hder : dir (m • e) F x = dir e F x * m := by
    unfold dir
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hder] at ht
  rw [add_smul, ← add_assoc]
  exact ht.trans ((mul_le_mul hcost (pow_le_pow_left₀ (norm_nonneg _) hme 2)
    (sq_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem fee_pay {W η : ℝ} (hW : 1 ≤ W) (hη : 0 ≤ η) :
    200*W^2*η ≤ stepPrice W * η ∧ W*(200*W^2*η) ≤ stepPrice W * η ∧
    (200*W^2*η)^2 + (W*η)*(72*W^2*η) ≤ stepPrice W * η^2 := by
  have hW0 := zero_le_one.trans hW
  have h23 : 200*W^2*η ≤ W*(200*W^2*η) :=
    le_mul_of_one_le_left (by positivity) hW
  have h34 : W^3 ≤ W^4 := pow_le_pow_right₀ hW (by decide)
  have hstep : W*(200*W^2*η) ≤ stepPrice W * η := by
    unfold stepPrice
    rw [show W * (200*W^2*η) = 200*W^3*η by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) h34
      (by positivity) (by norm_num)) hη
  refine ⟨h23.trans hstep, hstep, ?_⟩
  unfold stepPrice
  have ha := mul_le_mul_of_nonneg_right h34 (sq_nonneg η)
  linarith only [ha, mul_nonneg (show 0 ≤ W^4 by positivity) (sq_nonneg η)]

theorem move_cost {r γ τ σ W η : ℝ} {f : Fn d}
    (hfee : Fees d γ τ σ W) (hη : 0 ≤ η) (hr : 0 < r - 6*σ)
    (hσ : 0 < σ) (hs : σ ≤ 1)
    (hf : RF (r - 6*σ) f) (hm : Bnd (r - 6*σ) f (200*W^2*η)) :
    Bnd (r - 16*σ) f (stepPrice W * η) ∧ DBnd (r - 16*σ) f (stepPrice W * η) := by
  obtain ⟨h0, h1, _⟩ := fee_pay hfee.one hη
  have h2 := dbnd_of_bnd hf.reg hm hr hσ hs
  refine ⟨(hm.mono h0).shrink (by linarith only [hσ]), ?_⟩
  apply DBnd.shrink _ (show r - 16*σ ≤ r - 6*σ - 3*σ by linarith only [hσ])
  exact h2.mono ((mul_le_mul_of_nonneg_right hfee.grad (by positivity)).trans h1)

set_option maxHeartbeats 1200000 in
theorem rotor_quadratic {w e : Point d} {r b η W : ℝ} {F u p m q v : Fn d}
    (hF : Force e F b) (hb : b ≤ taylorCeiling d) (he : ‖e‖ ≤ 1) (hr : r ≤ 1)
    (hW : 1 ≤ W) (hη : 0 ≤ η) (hcost : stepPrice W * η ≤ 1/8)
    (hu : Bnd r u (1/8)) (hp : RF r p) (hq : RF r q)
    (hm : Bnd r m (200*W^2*η)) (hv : Bnd r v (72*W^2*η))
    (hE : Bnd r (dir e (defect w e F u p)) (W*η))
    (hL : Set.EqOn (dir w q) (pull e u (dir e F)*m - dir e (defect w e F u p)*v +
      defect w e F u p) (strip d r)) :
    Bnd r (defect w e F (u+m) (p+q)) (stepPrice W * η^2) := by
  intro z hz
  obtain ⟨h0, _, h2⟩ := fee_pay hW hη
  have ht := rotor_taylor hF hb he hr hu hz ((hm z hz).trans (h0.trans hcost))
  have hx := (hE.mul hv) z hz
  let T := F (z + (u z + m z) • e) - pull e u F z - pull e u (dir e F) z * m z
  have hdecomp : defect w e F (u+m) (p+q) z = T + (dir e (defect w e F u p)*v) z := by
    change F (z + (u z + m z) • e) - dir w (p+q) z = _
    rw [dir_add w (hp.diff hz) (hq.diff hz), hL hz]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, defect, T]
    ring
  rw [hdecomp]
  exact (norm_add_le _ _).trans ((add_le_add
    (ht.trans (pow_le_pow_left₀ (norm_nonneg _) (hm z hz) 2)) hx).trans h2)

end KAMRotor

