import RotorRules
import RotorMean

/-! The two cohomological solves for the rotor correction. -/

noncomputable section

open KAMGeneral.Band KAMGeneral.Divisor

namespace KAMRotor

variable {d : ℕ}

private theorem one_le_norm_add_distance (z : ℂ) : 1 ≤ ‖z‖ + ‖z - 1‖ := by
  have he : z + (1 - z) = 1 := by ring
  simpa only [he, norm_one, norm_sub_rev (1 : ℂ) z] using norm_add_le z (1 - z)

private theorem norm_le_distance_add_one (z : ℂ) : ‖z‖ ≤ ‖z - 1‖ + 1 := by
  simpa only [sub_add_cancel, norm_one] using norm_add_le (z - 1) (1 : ℂ)

private theorem near_one_inverse (z : ℂ) (hz : ‖z - 1‖ ≤ 1 / 16) :
    z ≠ 0 ∧ ‖z‖ ≤ 2 ∧ ‖z⁻¹‖ ≤ 2 ∧ ‖z⁻¹ * z⁻¹ - 1‖ ≤ 1 / 2 := by
  have hlo : 1 / 2 ≤ ‖z‖ := by linarith only [one_le_norm_add_distance z, hz]
  have hhi : ‖z‖ ≤ 2 := by linarith only [norm_le_distance_add_one z, hz]
  have hne : z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hlo)
  have hi : ‖z⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlo).trans_eq (by norm_num)
  have hdiff : z⁻¹ - 1 = z⁻¹ * (1 - z) := by
    rw [mul_sub, mul_one, inv_mul_cancel₀ hne]
  have hnear : ‖z⁻¹ - 1‖ ≤ 1 / 8 := by
    rw [hdiff, norm_mul, norm_sub_rev (1 : ℂ) z]
    exact (mul_le_mul hi hz (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hplus : ‖z⁻¹ + 1‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith only [hi]
  refine ⟨hne, hhi, hi, ?_⟩
  rw [show z⁻¹ * z⁻¹ - 1 = (z⁻¹ - 1) * (z⁻¹ + 1) by ring, norm_mul]
  exact (mul_le_mul hnear hplus (norm_nonneg _) (by norm_num)).trans (by norm_num)

private theorem solve_with_fee {r σ W γ τ M : ℝ} {ω : Frequency d} {f : Fn d}
    (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ)
    (hσ : 0 < σ) (hs : σ ≤ 1) (hr : 0 < r) (hfee : Fees d γ τ σ W)
    (hM : 0 ≤ M) (hf : RF r f) (hb : Bnd r f M) (hz : modes f 0 = 0) :
    RF (r - 3 * σ) (inverse ω f) ∧ Bnd (r - 3 * σ) (inverse ω f) (W * M) ∧
      Set.EqOn (dir (lift ω) (inverse ω f)) f (strip d (r - 3 * σ)) := by
  have hsolve := hf.reg.solve hr hb hz hω hγ hτ hσ hs
  have hwidth : r - σ - σ - σ = r - 3 * σ := by ring
  rw [hwidth] at hsolve
  have hcost : costValue d γ τ σ M = costValue d γ τ σ 1 * M := by
    unfold costValue
    ring
  refine ⟨⟨hsolve.regular, hf.real.inverse ω⟩, ?_, ?_⟩
  · intro z hz'
    exact (hsolve.value z hz').trans
      (hcost.le.trans (mul_le_mul_of_nonneg_right hfee.solve hM))
  · exact fun z hz' => hsolve.equation z hz'

set_option maxHeartbeats 1200000 in
private theorem center_product {r Q : ℝ} {f G : Fn d} (hr : 0 < r)
    (hf : RF r f) (bf : Bnd r f Q) (hG : RF r G)
    (bG : Bnd r G 4) (bnear : Bnd r (G - 1) (1 / 2)) :
    ∃ α : ℂ, RF r (f + fun _ => α) ∧ Bnd r (f + fun _ => α) (9 * Q) ∧
      modes ((f + fun _ => α) * G) 0 = 0 := by
  have hmode : modes (G - 1) 0 = modes G 0 - 1 := by
    simpa only [Pi.sub_apply, mode_zero_one] using congrFun
      (modes_sub hG.reg (RF.one (r := r) (d := d)).reg hr) 0
  have hnear : ‖modes G 0 - 1‖ ≤ 1 / 2 := by
    rw [← hmode]
    exact mode_zero_bound hr bnear
  have hlo : 1 / 2 ≤ ‖modes G 0‖ := by
    linarith only [one_le_norm_add_distance (modes G 0), hnear]
  have hne : modes G 0 ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hlo)
  have hinv : ‖(modes G 0)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hlo).trans_eq (by norm_num)
  let α : ℂ := -modes (f * G) 0 / modes G 0
  have hreal : star α = α := by
    simp only [α, star_div₀, star_neg, (hf.mul hG).real.zeroMode, hG.real.zeroMode]
  have hα : ‖α‖ ≤ 8 * Q := by
    have hnum := mode_zero_bound hr (bf.mul bG)
    calc
      ‖α‖ = ‖modes (f * G) 0‖ * ‖(modes G 0)⁻¹‖ := by
        simp only [α, div_eq_mul_inv, norm_mul, norm_neg]
      _ ≤ (Q * 4) * 2 := mul_le_mul hnum hinv (norm_nonneg _) (by
        linarith only [hnum, norm_nonneg (modes (f * G) 0)])
      _ = 8 * Q := by ring
  have hconst : RF r (fun _ : Point d => α) := RF.const hreal
  have hbc : Bnd r (fun _ : Point d => α) (8 * Q) := fun _ _ => hα
  refine ⟨α, hf.add hconst, (bf.add hbc).mono (by linarith), ?_⟩
  have hsplit : (f + (fun _ => α)) * G = f * G + fun z => α * G z :=
    funext fun z => add_mul (f z) α (G z)
  have hreg : Regular r (fun z => α * G z) := (hconst.mul hG).reg
  rw [hsplit, mode_zero_add hr (hf.mul hG).reg hreg, mode_zero_const_mul]
  dsimp only [α]
  rw [div_mul_cancel₀ _ hne, add_neg_cancel]

set_option maxHeartbeats 1200000 in
/-- Solve first for the weighted defect and then for the angle correction, with
the integration constant chosen to center the second right-hand side. -/
theorem rotor_double_solve {r σ W γ τ η : ℝ} {ω : Frequency d} {B E : Fn d}
    (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ)
    (hσ : 0 < σ) (hs : σ ≤ 1) (hr : 0 < r - 6 * σ)
    (hfee : Fees d γ τ σ W) (hη : 0 ≤ η)
    (hB : RF r B) (hb : Bnd r (B - 1) (1 / 16))
    (hE : RF r E) (he : Bnd r E η) (hz : modes (B * E) 0 = 0) :
    ∃ v a : Fn d, RF (r - 6 * σ) v ∧ RF (r - 6 * σ) a ∧
      Bnd (r - 6 * σ) v (72 * W^2 * η) ∧ Bnd (r - 6 * σ) a (36 * W * η) ∧
      Set.EqOn (B * dir (lift ω) v) a (strip d (r - 6 * σ)) ∧
      Set.EqOn (dir (lift ω) (B * a)) (B * E) (strip d (r - 6 * σ)) := by
  have hr0 : 0 < r := by linarith only [hr, hσ]
  have hr1 : 0 < r - 3 * σ := by linarith only [hr, hσ]
  have hs1 : r - 3 * σ ≤ r := by linarith only [hσ]
  have hs2 : r - 6 * σ ≤ r - 3 * σ := by linarith only [hσ]
  have hW : 0 ≤ W := zero_le_one.trans hfee.one
  have hnear (z : Point d) (hz' : z ∈ strip d r) :=
    near_one_inverse (B z) (hb z hz')
  let I : Fn d := B⁻¹
  let G : Fn d := I * I
  have hI : RF r I := hB.inv (fun z hz' => (hnear z hz').1)
  have bB : Bnd r B 2 := fun z hz' => (hnear z hz').2.1
  have bI : Bnd r I 2 := fun z hz' => (hnear z hz').2.2.1
  have hG : RF r G := hI.mul hI
  have bG : Bnd r G 4 := (bI.mul bI).mono (by norm_num)
  have bnear : Bnd r (G - 1) (1 / 2) := fun z hz' => (hnear z hz').2.2.2
  let h : Fn d := inverse ω (B * E)
  obtain ⟨hh, bh, eh⟩ :=
    solve_with_fee hω hγ hτ hσ hs hr0 hfee (mul_nonneg (by norm_num) hη)
      (hB.mul hE) (bB.mul he) hz
  have bh' : Bnd (r - 3 * σ) h (2 * W * η) := bh.mono (by ring_nf; exact le_rfl)
  obtain ⟨α, hH, bH, hmean⟩ :=
    center_product hr1 hh bh' (hG.shrink hs1) (bG.shrink hs1) (bnear.shrink hs1)
  let H : Fn d := h + fun _ => α
  have bH' : Bnd (r - 3 * σ) H (18 * W * η) := bH.mono (by ring_nf; exact le_rfl)
  have hHG : RF (r - 3 * σ) (H * G) := hH.mul (hG.shrink hs1)
  have bHG : Bnd (r - 3 * σ) (H * G) (72 * W * η) :=
    (bH'.mul (bG.shrink hs1)).mono (by ring_nf; exact le_rfl)
  let v : Fn d := inverse ω (H * G)
  let a : Fn d := H * I
  obtain ⟨hv, bv, ev⟩ :=
    solve_with_fee hω hγ hτ hσ hs hr1 hfee
      (mul_nonneg (mul_nonneg (by norm_num) hW) hη) hHG bHG hmean
  have hwidth : r - 3 * σ - 3 * σ = r - 6 * σ := by ring
  rw [hwidth] at hv bv ev
  have ha : RF (r - 3 * σ) a := hH.mul (hI.shrink hs1)
  have ba : Bnd (r - 3 * σ) a (36 * W * η) :=
    (bH'.mul (bI.shrink hs1)).mono (by ring_nf; exact le_rfl)
  have hcancel (z : Point d) (hz' : z ∈ strip d (r - 3 * σ)) : B z * I z = 1 :=
    mul_inv_cancel₀ (hnear z (mem_larger hz' hs1)).1
  have hBa : Set.EqOn (B * a) H (strip d (r - 3 * σ)) := by
    intro z hz'
    change B z * (H z * I z) = H z
    rw [mul_left_comm, hcancel z hz', mul_one]
  refine ⟨v, a, hv, ha.shrink hs2, bv.mono (by ring_nf; exact le_rfl), ba.shrink hs2, ?_, ?_⟩
  · intro z hz'
    change B z * dir (lift ω) v z = H z * I z
    rw [ev hz']
    change B z * (H z * (I z * I z)) = H z * I z
    calc
      _ = H z * (I z * (B z * I z)) := by ring
      _ = _ := by rw [hcancel z (mem_larger hz' hs2), mul_one]
  · intro z hz'
    have hz1 := mem_larger hz' hs2
    rw [dir_congr (lift ω) hBa hz1]
    change dir (lift ω) (h + (fun _ => α)) z = (B * E) z
    rw [dir_add (lift ω) (hh.diff hz1) (differentiableAt_const α), dir_const, add_zero]
    exact eh hz1

end KAMRotor
