import Base32.Part04

/- KAMBridge.Record -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {γ τ ρ σ δ r N M K : ℝ}
variable {a b : ℕ → ℝ} {F X R G Y S : MatrixData d}

private theorem recover_encode (ρ : ℝ) (y : W d) :
    encode (raw_wiener ρ y) = y := by
  apply lp.ext
  funext k
  have h : (stripWeight ρ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact smul_inv_smul₀ h (y k)

theorem Correction.obtain (hr : 0 ≤ ρ) (hf : Wiener ρ F) (hx : Wiener ρ X)
    (hF : size ρ F ≤ M) (hX : size ρ X ≤ K*M) (hs : K*M ≤ 1/2)
    (he : size ρ (F - cut N F) ≤ δ) (a : ℕ → ℝ) :
    ∃ R, Correction ρ N a F X R ∧ size ρ R ≤ 2*δ + 4*M*(K*M) := by
  let c : W d := lp.single 1 (0 : Mode d) (block (diff a) F)
  have h₁ : ‖encode hf‖ ≤ M := (norm_encode hf).trans_le hF
  have h₂ : ‖encode hx‖ ≤ K*M := (norm_encode hx).trans_le hX
  have h₃ : ‖c‖ ≤ M := (lp.norm_single zero_lt_one _ _).trans_le
    ((norm_block_le _ hf).trans hF)
  have h₄ : ‖encode (hf.sub (cut_wiener N hf).1)‖ ≤ δ := (norm_encode _).trans_le he
  obtain ⟨y,hy,hEq,_⟩ := solve_wiener_correction hr h₁ h₂ hs h₃ h₄
  refine ⟨raw ρ y,⟨hr,hf,hx,raw_wiener _ _,?_⟩,(raw_size _ _).trans_le hy⟩
  rw [recover_encode]
  exact hEq

private theorem eval_data_Record {z : Point d} (hz : z ∈ strip d ρ) (hf : Wiener ρ F) :
    evalW hz (encode hf) = synth F z := by rw [evalW_apply,raw_encode]

theorem Correction.identity (h : Correction ρ N a F X R) {z : Point d}
    (hz : z ∈ strip d ρ) :
    rhs (synth F) (synth X) (fun v => block (diff a) F + synth R v) z =
      synth (cut N F) z - block (diff a) F := by
  let c : W d := lp.single 1 (0 : Mode d) (block (diff a) F)
  have hc : evalW hz c = block (diff a) F := by
    simpa [c,stripWeight,length₁,plane,phase_apply] using
      evalW_single hz (0 : Mode d) (block (diff a) F)
  have hsub : evalW hz (encode (h.input.sub (cut_wiener N h.input).1)) =
      synth F z - synth (cut N F) z := by
    rw [eval_data_Record,h.input.synth_sub (cut_wiener N h.input).1 hz]
  have hmul (x y : W d) : evalW hz (conv h.pos x y) = mm (evalW hz x) (evalW hz y) :=
    conv_synth h.pos x y hz
  have he := congrArg (evalW hz) h.equation
  rw [map_add,map_sub,map_add,hmul,hmul,hmul,hsub,eval_data_Record,eval_data_Record,
    eval_data_Record,show evalW hz (lp.single 1 (0 : Mode d) (block (diff a) F)) = _ from hc] at he
  dsimp only [rhs]
  rw [map_add,show mm (synth X z) (synth R z) = _ from eq_sub_of_add_eq' he]
  abel


theorem price_dominated (hg : 0 < γ) (ht : 0 < τ) (hs : 0 < σ)
    (hk : price γ τ σ + diffPrice γ τ σ 1 1 ≤ K) :
    price γ τ σ ≤ K := by
  apply le_trans _ hk
  refine le_add_of_nonneg_right ?_
  unfold diffPrice
  have h₁ := loss_pos (by positivity : 0 < 2*τ+1) hs
  have h₂ := price_pos (by positivity : 0 < γ^2) (by positivity : 0 < 2*τ) hs
  positivity

def envelope (σ N K M : ℝ) := 2*Real.exp (-σ*N)*M + 32*K*M^2

structure Accepted (γ τ ρ σ r N K M : ℝ) (ω : Frequency d) (a : ℕ → ℝ)
    (F R : MatrixData d) : Prop where
  output : Wiener (ρ-σ) R
  bound : size (ρ-σ) R ≤ envelope σ N K M
  coarse : size (ρ-σ) R ≤ 4*M
  control : ∀ (h : UpTo γ τ N ω a) (ha : Near a) (hg : 0 < γ) (hu : γ ≤ 2),
    Correction (ρ-σ) N a F (bandInverse h.band (ha.separated hu) hg F) R
  change : ∀ (h : UpTo γ τ N ω a) (ha : Near a) (hg : 0 < γ) (hu : γ ≤ 2),
    Recentered ω a F R (bandResponse h.band (ha.separated hu) hg F) r (K*M)

theorem accept (h : UpTo γ τ N ω a) (ha : Near a) (hg : 0 < γ) (hu : γ ≤ 2)
    (ht : 0 < τ) (hn : 0 ≤ N) (hs : 0 < σ) (hr : 0 < r) (hw : r < ρ-σ)
    (hf : Wiener ρ F) (hi : Reversible F) (hM : size ρ F ≤ M)
    (hk : price γ τ σ + diffPrice γ τ σ 1 1 ≤ K) (hb : K*M ≤ 1/4) :
    ∃ R, Accepted γ τ ρ σ r N K M ω a F R := by
  have hp := ha.separated hu
  have hd : 0 < ρ-σ-r := sub_pos.mpr hw
  let X := bandInverse h.band hp hg F
  have hsol : RealSolution ω (diff a) (cut N F) (synth X) r
      (price γ τ σ * size ρ F) (loss 1 (ρ-σ-r) * (price γ τ σ * size ρ F)) := by
    have ht' := solve_cut h.band hp hg hn ht hs hd hf
    rw [sub_sub_cancel] at ht'
    exact ht'
  have hm := (nonneg_size _ _).trans hM
  have hk' := price_dominated hg ht hs hk
  have hK := (price_pos hg ht hs).le.trans hk'
  have hcost := mul_le_mul hk' hM (nonneg_size _ _) hK
  have hlow := sub_le_self ρ hs.le
  have hX := band_wiener h.band hp hg ht hs hf
  have htail := (cut_remainder N hs hf).trans (mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le)
  obtain ⟨R,hR,hh⟩ := Correction.obtain (hr.le.trans hw.le) (hf.restrict hlow) hX.1
    ((size_restrict_le hf hlow).trans hM) (hX.2.trans hcost) (by linarith) htail a
  have hz (z) (h : z ∈ strip d r) := (hsol.bound z h).trans hcost
  refine ⟨R,hR.output,hh.trans ?_,hh.trans ?_,fun _ _ _ _ => hR,fun _ _ _ _ =>
    ⟨⟨⟨hsol.hol,?_⟩,hsol.periodic,hz,fun z hy => invert_gauge ((hz z hy).trans (by linarith))⟩,
    fun z => retune_output ha (fun i => hi 0 (i,i)) (synth R z)⟩⟩
  · unfold envelope
    nlinarith [mul_nonneg hK (sq_nonneg M)]
  · have h0 : Real.exp (-σ*N) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right h0 hm,mul_le_mul_of_nonneg_left hb hm]
  · intro z hy i
    unfold bandResponse
    rw [hR.identity (mem_larger hy hw.le)]
    have ho := hsol.equation z hy i
    rw [cut_block hn] at ho
    exact ho


end KAMDrift

end
end

/- KAMBridge.Plan -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {γ τ ρ σ δ r N M K : ℝ}
variable {a b : ℕ → ℝ} {F X R G Y S : MatrixData d}

/-- Numerical data for every step, independent of the frequency label. -/
structure Plan (γ τ ρ r q : ℝ) where
  width : ℕ → ℝ
  lossAt : ℕ → ℝ
  cost : ℕ → ℝ
  cap : ℕ → ℝ
  init : width 0 = ρ
  positive : 0 < r
  room : ∀ j, r < width j
  loss_pos : ∀ j, 0 < lossAt j
  next : ∀ j, width (j+1) = width j - lossAt j
  budget : ∀ j, price (dyadicGap γ j) τ (lossAt j) +
    diffPrice (dyadicGap γ j) τ (lossAt j) 1 1 ≤ cost j
  cost_pos : ∀ j, 0 < cost j
  cap_pos : ∀ j, 0 < cap j
  fits : ∀ j, cap j ≤ dyadicDrift γ τ j
  advance : ∀ j, envelope (lossAt j) (dyadicCut j) (cost j) (cap j) ≤ cap (j+1)
  bound : ∀ j, cost j * cap j ≤ q * ((1/8:ℝ)*(1/2:ℝ)^j)

end KAMDrift

end
end

/- KAMBridge.Lipschitz -/
section

/-! The Lipschitz cost of solving the new perturbation in the
weighted convolution algebra, including the moving left multiplier. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ρ M B D t : ℝ}

private theorem conv_change (hr : 0 ≤ ρ) {x x' y y' : W d}
    {a b u v : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y'‖ ≤ b)
    (hdx : ‖x-x'‖ ≤ u) (hdy : ‖y-y'‖ ≤ v) :
    ‖conv hr x y - conv hr x' y'‖ ≤ a*v + u*b := by
  have hi : conv hr x y - conv hr x' y' = conv hr x (y-y') + conv hr (x-x') y' := by
    rw [map_sub,map_sub,sub_apply]
    abel
  rw [hi]
  exact (norm_add_le _ _).trans (add_le_add
    ((conv_bound hr _ _).trans (mul_le_mul hx hdy (norm_nonneg _) ((norm_nonneg _).trans hx)))
    ((conv_bound hr _ _).trans (mul_le_mul hdx hy (norm_nonneg _) ((norm_nonneg _).trans hdx))))

private theorem conv_residual_lip (hr : 0 ≤ ρ) {p p' c c' x x' f f' y y' : W d}
    (h : y + conv hr x y = f + conv hr p x - conv hr x c)
    (h' : y' + conv hr x' y' = f' + conv hr p' x' - conv hr x' c')
    (hp : ‖p‖ ≤ M) (hc : ‖c'‖ ≤ M) (hx : ‖x‖ ≤ B) (hx' : ‖x'‖ ≤ B)
    (hdp : ‖p-p'‖ ≤ M * D) (hdc : ‖c-c'‖ ≤ M * D)
    (hdx : ‖x-x'‖ ≤ B * D) (hdf : ‖f-f'‖ ≤ t * M * D)
    (hy : ‖y'‖ ≤ 4 * M) (hs : B ≤ 1/2) (hd : 0 ≤ D) :
    ‖y-y'‖ ≤ (2 * t * M + 20 * B * M) * D := by
  have ha := conv_change hr hp hx' hdp hdx
  have hb := conv_change hr hx hc hdx hdc
  have hh := conv_change hr (hx.trans hs) hy hdx (le_refl ‖y-y'‖)
  have he : y - y' = f - f' + (conv hr p x - conv hr p' x') -
      (conv hr x c - conv hr x' c') - (conv hr x y - conv hr x' y') := by
    conv_lhs =>
      lhs; rw [eq_sub_of_add_eq h]
    conv_lhs =>
      rhs; rw [eq_sub_of_add_eq h']
    abel
  have hi : ‖y-y'‖ ≤ t * M * D + (M * (B * D) + M * D * B)
      + (B * (M * D) + B * D * M) + (1/2 * ‖y-y'‖ + B * D * (4 * M)) := by
    conv_lhs => rw [he]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hdf ha)) hb)) hh)
  linarith only [hi, mul_nonneg (mul_nonneg ((norm_nonneg _).trans hx)
    ((norm_nonneg _).trans hp)) hd]

variable {ω ν : Frequency d} {γ τ σ N K : ℝ}
variable {a b : ℕ → ℝ} {F G R S : MatrixData d}

private theorem encode_distance (hf : Wiener ρ F) (hg : Wiener ρ G) :
    ‖encode hf - encode hg‖ = size ρ (F-G) := by
  suffices encode hf - encode hg = encode (hf.sub hg) by rw [this,norm_encode]
  apply lp.ext
  funext k
  rw [lp.coeFn_sub]
  exact (smul_sub (stripWeight ρ k : ℂ) (F k) (G k)).symm

private theorem block_distance (ha : Near a) (hb : Near b)
    (hf : Wiener ρ F) (hg : Wiener ρ G) :
    ‖(lp.single 1 (0 : Mode d) (block (diff a) F) : W d) -
      lp.single 1 0 (block (diff b) G)‖ ≤ size ρ (F-G) := by
  have h : block (diff b) G = block (diff a) G := by
    apply lp.ext
    funext i
    simp only [block_apply,diff,sub_eq_zero,ha.no_collision.eq_iff,hb.no_collision.eq_iff]
  rw [← lp.single_sub,lp.norm_single zero_lt_one,h,← block_sub]
  exact norm_block_le _ (hf.sub hg)

private theorem tail_distance (N : ℝ) (hs : 0 < σ)
    (hf : Wiener ρ F) (hg : Wiener ρ G) :
    size (ρ-σ) ((F-cut N F)-(G-cut N G)) ≤ Real.exp (-σ*N)*size ρ (F-G) := by
  have h : cut N (F-G) = cut N F - cut N G := by
    funext k
    simp only [cut,Pi.sub_apply]
    split <;> simp
  have he : (F-cut N F)-(G-cut N G) = F-G-cut N (F-G) := by rw [h]; abel
  rw [he]
  exact cut_remainder N hs (hf.sub hg)

theorem band_response_lip (h : UpTo γ τ N ω a) (j : UpTo γ τ N ν b)
    (ha : Near a) (hb : Near b) (hg : 0 < γ) (hu : γ ≤ 2) (ht : 0 < τ) (hs : 0 < σ)
    (hd : ∀ i, |a i - b i| ≤ (1/4)*‖ω-ν‖) (hf : Wiener ρ F) (hg' : Wiener ρ G)
    (hgM : size ρ G ≤ M) (hl : size ρ (F-G) ≤ M*‖ω-ν‖)
    (hk : price γ τ σ + diffPrice γ τ σ 1 1 ≤ K) :
    size (ρ-σ) (bandInverse h.band (ha.separated hu) hg F -
       bandInverse j.band (hb.separated hu) hg G) ≤ K*M*‖ω-ν‖ := by
  have hD (i : ℕ × ℕ) : |diff a i - diff b i| ≤ ‖ω-ν‖ := by
    rw [diff,diff,sub_sub_sub_comm]
    exact (abs_sub _ _).trans (by linarith [hd i.1,hd i.2,norm_nonneg (ω-ν)])
  have hp := price_pos hg ht hs
  have hq : 0 ≤ diffPrice γ τ σ ‖ω-ν‖ ‖ω-ν‖ := by
    have h1 := loss_pos (show 0 < 2*τ+1 by positivity) hs
    have h2 := price_pos (show 0 < γ^2 by positivity) (show 0 < 2*τ by positivity) hs
    unfold diffPrice
    positivity
  have hm := ((norm_nonneg _).trans (norm_encode hg').le).trans hgM
  refine (band_mixed h.band j.band (ha.separated hu) (hb.separated hu) hg ht hs
    (norm_nonneg _) hD hf hg').trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hl hp.le)
    (mul_le_mul_of_nonneg_left hgM hq)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hm)
    (norm_nonneg _))
  unfold diffPrice
  exact le_of_eq (by ring)

/-- For real near-square spectra the resonant block projection is fixed.
The remainder bound includes the variation of the inverse of I+X. -/
theorem correction_lip (h : UpTo γ τ N ω a) (j : UpTo γ τ N ν b)
    (ha : Near a) (hb : Near b) (hg : 0 < γ) (hu : γ ≤ 2)
    (ht : 0 < τ) (hs : 0 < σ) (_hn : 0 ≤ N)
    (hd : ∀ i, |a i - b i| ≤ (1/4)*‖ω-ν‖)
    (hf : Wiener ρ F) (hg' : Wiener ρ G) (hfM : size ρ F ≤ M) (hgM : size ρ G ≤ M)
    (hl : size ρ (F-G) ≤ M*‖ω-ν‖)
    (hk : price γ τ σ + diffPrice γ τ σ 1 1 ≤ K) (hsmall : K*M ≤ 1/4)
    (hR : Correction (ρ-σ) N a F (bandInverse h.band (ha.separated hu) hg F) R)
    (hS : Correction (ρ-σ) N b G (bandInverse j.band (hb.separated hu) hg G) S)
    (hSM : size (ρ-σ) S ≤ 4*M) :
    size (ρ-σ) (R-S) ≤ (2*Real.exp (-σ*N)*M + 20*K*M^2)*‖ω-ν‖ := by
  have hp := price_pos hg ht hs
  have hq : 0 ≤ diffPrice γ τ σ 1 1 := by
    have h1 := loss_pos (show 0 < 2*τ+1 by positivity) hs
    have h2 := price_pos (show 0 < γ^2 by positivity) (show 0 < 2*τ by positivity) hs
    unfold diffPrice
    positivity
  have hpk : price γ τ σ ≤ K := (le_add_of_nonneg_right hq).trans hk
  have hmk : 0 ≤ K := hp.le.trans hpk
  have h1 := ((norm_encode hR.input).le.trans
    (size_restrict_le hf (sub_le_self _ hs.le))).trans hfM
  have h2 : ‖(lp.single 1 (0 : Mode d) (block (diff b) G) : W d)‖ ≤ M :=
    (lp.norm_single zero_lt_one _ _).le.trans ((norm_block_le _ hg').trans hgM)
  have h3 : ‖encode hR.gauge‖ ≤ K*M := by
    rw [norm_encode]
    refine (band_wiener h.band (ha.separated hu) hg ht hs hf).2.trans ?_
    exact mul_le_mul hpk hfM ((norm_nonneg _).trans (norm_encode hf).le) hmk
  have h4 : ‖encode hS.gauge‖ ≤ K*M := by
    rw [norm_encode]
    refine (band_wiener j.band (hb.separated hu) hg ht hs hg').2.trans ?_
    exact mul_le_mul hpk hgM ((norm_nonneg _).trans (norm_encode hg').le) hmk
  have h5 := ((encode_distance hR.input hS.input).le.trans
    (size_restrict_le (hf.sub hg') (sub_le_self _ hs.le))).trans hl
  have h6 := (block_distance ha hb hf hg').trans hl
  have h7 := (encode_distance hR.gauge hS.gauge).le.trans
    (band_response_lip h j ha hb hg hu ht hs hd hf hg' hgM hl hk)
  have h8 := (encode_distance (hR.input.sub (cut_wiener N hR.input).1)
    (hS.input.sub (cut_wiener N hS.input).1)).le.trans ((tail_distance N hs hf hg').trans
      (mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le))
  rw [← mul_assoc] at h8
  have h9 := (norm_encode hS.output).le.trans hSM
  rw [← encode_distance hR.output hS.output]
  exact (conv_residual_lip hR.pos hR.equation hS.equation h1 h2 h3 h4 h5 h6 h7 h8 h9
    (by linarith only [hsmall]) (norm_nonneg _)).trans_eq (by ring)

end KAMDrift

end
end

/- KAMBridge.Generate -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {γ τ ρ σ δ r N M K : ℝ}
variable {a b : ℕ → ℝ} {F X R G Y S : MatrixData d}

structure SmallFamily (Ω : Set (Frequency d)) (ρ M : ℝ) (f : Frequency d → MatrixData d) : Prop where
  analytic : ∀ ω ∈ Ω, Wiener ρ (f ω)
  reversible : ∀ ω ∈ Ω, Reversible (f ω)
  bound : ∀ ω ∈ Ω, size ρ (f ω) ≤ M
  lip : ∀ ω ∈ Ω, ∀ ν ∈ Ω, size ρ (f ω - f ν) ≤ M * ‖ω-ν‖

variable {q : ℝ} {Ω : Set (Frequency d)} {f : Frequency d → MatrixData d}
namespace Plan
variable (P : Plan γ τ ρ r q)

def factor (j : ℕ) := P.cost j * P.cap j

theorem small (hq : q ≤ 1) (j : ℕ) : P.factor j ≤ 1/4 := by
  have hh : (1/2:ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  apply (P.bound j).trans
  nlinarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ (1/2:ℝ)^j by positivity)]

theorem gap_range (hg : 0 < γ) (hu : γ ≤ 1) (j : ℕ) :
    0 < dyadicGap γ j ∧ dyadicGap γ j ≤ 2 := by
  refine ⟨?_,((dyadic_schedule hg 1).bound j).trans (by linarith)⟩
  unfold dyadicGap
  positivity

def good (j : ℕ) (ω : Frequency d) (a : ℕ → ℝ) (F R : MatrixData d) :=
  Accepted (dyadicGap γ j) τ (P.width j) (P.lossAt j) r (dyadicCut j)
    (P.cost j) (P.cap j) ω a F R

/-- The zero fallback totalizes the recursion outside the retained set. -/
def out (j : ℕ) (ω : Frequency d) (a : ℕ → ℝ) (F : MatrixData d) : MatrixData d := by
  classical
  exact if h : ∃ R, P.good j ω a F R then h.choose else 0

theorem out_spec {j : ℕ} (ex : ∃ R, P.good j ω a F R) :
    P.good j ω a F (P.out j ω a F) := by
  rw [out,dif_pos ex]
  exact ex.choose_spec

def pairSeq (f : Frequency d → MatrixData d) (ω : Frequency d) :
    ℕ → (ℕ → ℝ) × MatrixData d :=
  Nat.rec ((fun i => ((i:ℝ)+1)^2), f ω) (fun j p =>
    (retune p.1 p.2, P.out j ω p.1 p.2))

def data (f : Frequency d → MatrixData d) (j : ℕ) (ω : Frequency d) :=
  (P.pairSeq f ω j).2

theorem roots (f : Frequency d → MatrixData d) (ω : Frequency d) (j : ℕ) :
    (P.pairSeq f ω j).1 = retuned (P.data f) j ω := by
  induction j with
  | zero => rw [retuned]; rfl
  | succ j ih =>
    change retune (P.pairSeq f ω j).1 (P.data f j ω) = _
    rw [ih,retuned]

theorem data_next (f : Frequency d → MatrixData d) (j : ℕ) (ω : Frequency d) :
    P.data f (j+1) ω = P.out j ω (retuned (P.data f) j ω) (P.data f j ω) := by
  rw [← P.roots]
  rfl

abbrev zone (Ω : Set (Frequency d)) (f : Frequency d → MatrixData d) (m : ℕ) :=
  prior Ω τ (dyadicGap γ) dyadicCut (retuned (P.data f)) m

abbrev kept (Ω : Set (Frequency d)) (f : Frequency d → MatrixData d) :=
  survives Ω τ (dyadicGap γ) dyadicCut (retuned (P.data f))

abbrev stage (Ω : Set (Frequency d)) (f : Frequency d → MatrixData d) (j : ℕ) :=
  SmallFamily (P.zone Ω f j) (P.width j) (P.cap j) (P.data f j)

theorem before {i j : ℕ} (hw : ω ∈ P.zone Ω f j) (h : i ≤ j) : ω ∈ P.zone Ω f i :=
  ⟨hw.1,fun k hk => hw.2 k (lt_of_lt_of_le hk h)⟩

theorem kept_at {j : ℕ} (hw : ω ∈ P.kept Ω f) : ω ∈ P.zone Ω f j :=
  ⟨hw.1,fun k _ => hw.2 k⟩

theorem regular (hg : 0 < γ) (hu : γ ≤ 1) (ht : 0 < τ)
    (m : ℕ) (ih : ∀ j < m, P.stage Ω f j) :
    RegularOn (P.zone Ω f m) (retuned (P.data f) m) := by
  have hb := dyadicDrift_partial hg hu ht.le m
  constructor
  · intro x hx i
    rw [retuned_sum,sub_right_comm,sub_self,zero_sub,abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans hb)
    intro j hj
    have h := Finset.mem_range.mp hj
    have fx := P.before hx h.le
    exact (diagonal_size ((ih j h).analytic x fx) i).trans
      (((ih j h).bound x fx).trans (P.fits j))
  · intro x hx y hy i
    rw [retuned_sum,retuned_sum,sub_sub_sub_cancel_left,abs_sub_comm,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (norm_nonneg (x-y)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have h := Finset.mem_range.mp hj
    have fx := P.before hx h.le
    have fy := P.before hy h.le
    have hh := diagonal_size (((ih j h).analytic x fx).sub ((ih j h).analytic y fy)) i
    simp only [lp.coeFn_sub,Pi.sub_apply,Complex.sub_im] at hh
    exact hh.trans (((ih j h).lip x fx y fy).trans
      (mul_le_mul_of_nonneg_right (P.fits j) (norm_nonneg _)))


variable {j : ℕ} {P}

theorem stage_out (hg : 0 < γ) (hu : γ ≤ 1) (ht : 0 < τ) (hq : q ≤ 1)
    (H : P.stage Ω f j) (ha : RegularOn (P.zone Ω f j) (retuned (P.data f) j))
    (hw : ω ∈ P.zone Ω f (j+1)) :
    P.good j ω (retuned (P.data f) j ω) (P.data f j ω) (P.data f (j+1) ω) := by
  have hh := P.before hw (Nat.le_succ j)
  have hg' := gap_range hg hu j
  rw [P.data_next]
  apply P.out_spec
  exact accept (hw.2 j (Nat.lt_succ_self j)) (ha.near ω hh) hg'.1 hg'.2 ht
    (by unfold dyadicCut; positivity) (P.loss_pos j) P.positive
    (by rw [← P.next]; exact P.room _) (H.analytic _ hh) (H.reversible _ hh)
    (H.bound _ hh) (P.budget j) (P.small hq j)

theorem advance_stage (hg : 0 < γ) (hu : γ ≤ 1) (ht : 0 < τ) (hq : q ≤ 1)
    (H : P.stage Ω f j) (ha : RegularOn (P.zone Ω f j) (retuned (P.data f) j)) :
    P.stage Ω f (j+1) := by
  have g := gap_range hg hu j
  have out (x) (hx : x ∈ P.zone Ω f (j+1)) :=
    stage_out hg hu ht hq H ha hx
  have pre (x) (hx : x ∈ P.zone Ω f (j+1)) := P.before hx (Nat.le_succ j)
  have test (x) (hx : x ∈ P.zone Ω f (j+1)) := hx.2 j (Nat.lt_succ_self j)
  have near (x) (hx : x ∈ P.zone Ω f (j+1)) := ha.near x (pre x hx)
  have cert (x) (hx : x ∈ P.zone Ω f (j+1)) :=
    (out x hx).control (test x hx) (near x hx) g.1 g.2
  have hs := P.loss_pos j
  have hb := P.budget j
  have hk := (P.cost_pos j).le
  have hm : P.cost j * P.cap j ≤ 1/4 := P.small hq j
  unfold stage
  rw [P.next]
  constructor
  · exact fun x hx => (out x hx).output
  · intro x hx
    have hp := (near x hx).separated g.2
    have h := (test x hx).band
    have hr := H.reversible x (pre x hx)
    apply (cert x hx).reversible hr (real_band (test x hx) hp g.1 hr)
    refine (band_wiener h hp g.1 ht hs (H.analytic x (pre x hx))).2.trans ?_
    exact (mul_le_mul (price_dominated g.1 ht hs hb) (H.bound x (pre x hx))
      (nonneg_size _ _) hk).trans (by linarith)
  · exact fun x hx => (out x hx).bound.trans (P.advance j)
  · intro x hx y hy
    have px := pre x hx
    have py := pre y hy
    have hl := correction_lip (test x hx) (test y hy) (near x hx) (near y hy)
      g.1 g.2 ht hs (by unfold dyadicCut; positivity) (ha.slow x px y py)
      (H.analytic x px) (H.analytic y py) (H.bound x px) (H.bound y py)
      (H.lip x px y py) hb hm (cert x hx) (cert y hy) (out y hy).coarse
    refine hl.trans (mul_le_mul_of_nonneg_right (le_trans ?_ (P.advance j)) (norm_nonneg _))
    unfold envelope
    nlinarith [mul_nonneg hk (sq_nonneg (P.cap j))]



theorem all_stages (hg : 0 < γ) (hu : γ ≤ 1) (ht : 0 < τ) (hq : q ≤ 1)
    (hf : SmallFamily Ω ρ (P.cap 0) f) (m : ℕ) :
    P.stage Ω f m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      unfold stage
      rw [P.init]
      exact ⟨fun x hx => hf.analytic x hx.1,fun x hx => hf.reversible x hx.1,
        fun x hx => hf.bound x hx.1,fun x hx y hy => hf.lip x hx.1 y hy.1⟩
    | succ m =>
      exact advance_stage hg hu ht hq (ih m (Nat.lt_succ_self m))
        (P.regular hg hu ht m (fun i hi => ih i (Nat.lt_succ_of_lt hi)))

theorem updates (hg : 0 < γ) (hu : γ ≤ 1) (ht : 0 < τ)
    (H : ∀ j, P.stage Ω f j) :
    UpdateBounds Ω τ (dyadicGap γ) dyadicCut (dyadicDrift γ τ)
      P.width (dyadicDrift γ τ) (P.data f) := by
  refine ⟨dyadicDrift_partial hg hu ht.le,dyadicDrift_partial hg hu ht.le,?_,?_⟩
  · intro j x hx
    have h := P.before hx (Nat.le_succ j)
    exact ⟨(H j).analytic x h,((H j).bound x h).trans (P.fits j),
      fun i => (H j).reversible x h 0 (i,i)⟩
  · intro j x hx y hy
    exact ((H j).lip x (P.before hx (Nat.le_succ j)) y (P.before hy (Nat.le_succ j))).trans
      (mul_le_mul_of_nonneg_right (P.fits j) (norm_nonneg _))


end Plan
end KAMDrift

end
end

/- KAMDrift.Rotation -/
section

/-! Strongly continuous diagonal rotations on the Hilbert space of normal modes.
The real spectrum can be unbounded, with arbitrary multiplicities. -/

noncomputable section
namespace KAMDrift
open KAMInfinite
open KAMGeneral.Divisor Filter Topology

variable {ι : Type}

private theorem phase_norm_Rotation (a : ℝ) (t : ℝ) :
    ‖Complex.exp (-(symbol a) * t)‖ = 1 := by
  simp [Complex.norm_exp, symbol]

/-- The free flow of a real-valued normal spectrum. -/
def rotateR (p : ι → ℝ) (t : ℝ) (x : H ι) : H ι :=
  ⟨fun i => Complex.exp (-(symbol (p i)) * t) * x i,
    mem_bound (x := x) (C := 1) zero_le_one (fun i => by
      rw [norm_mul, phase_norm_Rotation])⟩

theorem rotateR_apply (p : ι → ℝ) (t : ℝ) (x : H ι) (i : ι) :
    rotateR p t x i = Complex.exp (-(symbol (p i)) * t) * x i := rfl

theorem rotateR_zero (p : ι → ℝ) (x : H ι) : rotateR p 0 x = x := by
  apply lp.ext
  funext i
  simp [rotateR_apply]

theorem rotateR_add (p : ι → ℝ) (s t : ℝ) (x : H ι) :
    rotateR p (s+t) x = rotateR p s (rotateR p t x) := by
  apply lp.ext
  funext i
  rw [rotateR_apply, rotateR_apply, rotateR_apply, Complex.ofReal_add, mul_add,
    Complex.exp_add, mul_assoc]

theorem norm_rotateR_apply (p : ι → ℝ) (t : ℝ) (x : H ι) (i : ι) :
    ‖rotateR p t x i‖ = ‖x i‖ := by
  rw [rotateR_apply, norm_mul, phase_norm_Rotation, one_mul]

theorem norm_rotateR (p : ι → ℝ) (t : ℝ) (x : H ι) : ‖rotateR p t x‖ = ‖x‖ := by
  apply le_antisymm
  · exact lp.norm_mono (by norm_num) fun i => (norm_rotateR_apply p t x i).le
  · exact lp.norm_mono (by norm_num) fun i => (norm_rotateR_apply p t x i).ge

theorem rotateR_sub (p : ι → ℝ) (t : ℝ) (x y : H ι) :
    rotateR p t (x - y) = rotateR p t x - rotateR p t y := by
  apply lp.ext
  funext i
  change _ * (x i - y i) = _ * x i - _ * y i
  rw [mul_sub]

theorem rotateR_dist (p : ι → ℝ) (t : ℝ) (x y : H ι) :
    dist (rotateR p t x) (rotateR p t y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← rotateR_sub, norm_rotateR]

theorem rotateR_coord (p : ι → ℝ) (x : H ι) (i : ι) (t : ℝ) :
    HasDerivAt (fun s => rotateR p s x i) (-(symbol (p i)) * rotateR p t x i) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := t)
  have he : -(symbol (p i)) * rotateR p t x i =
      Complex.exp (-(symbol (p i)) * t) * (-(symbol (p i)) * 1) * x i := by
    rw [rotateR_apply]
    ring
  rw [he]
  exact ((h.const_mul (-(symbol (p i)))).cexp.mul_const (x i))

/-- Each orbit is norm continuous by uniform summability of its squared distances. -/
theorem rotateR_orbit_continuous (p : ι → ℝ) (x : H ι) :
    Continuous (fun t => rotateR p t x) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  apply continuous_iff_continuousAt.mpr
  intro t
  let f : ι → ℝ → ℝ := fun i s => ‖rotateR p s x i - rotateR p t x i‖ ^ (2 : ENNReal).toReal
  have hc (i : ι) : Continuous (f i) := by
    have hi : Continuous (fun s => rotateR p s x i) :=
      continuous_iff_continuousAt.mpr fun s => (rotateR_coord p x i s).continuousAt
    exact (hi.sub continuous_const).norm.rpow_const (fun _ => Or.inr hp.le)
  have hu := (lp.memℓp ((2 : ℝ) • x)).summable hp
  have hs : Continuous (fun s => ∑' i, f i s) := by
    apply continuous_tsum hc hu
    intro i s
    dsimp only [f]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
    change _ ≤ ‖(2 : ℝ) • x i‖
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), two_mul]
    simpa only [norm_rotateR_apply] using norm_sub_le (rotateR p s x i) (rotateR p t x i)
  have ht : Continuous (fun s => ‖rotateR p s x - rotateR p t x‖) := by
    simp_rw [lp.norm_eq_tsum_rpow hp]
    exact hs.rpow_const (fun _ => Or.inr (by positivity))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa [ContinuousAt] using ht.continuousAt (x := t)

/-- Joint strong continuity, including for unbounded spectra. -/
theorem rotateR_continuous (p : ι → ℝ) :
    Continuous (fun y : ℝ × H ι => rotateR p y.1 y.2) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  have hc : Continuous (fun y : ℝ × H ι =>
      dist y.2 w.2 + dist (rotateR p y.1 w.2) (rotateR p w.1 w.2)) :=
    (continuous_snd.dist continuous_const).add
      (((rotateR_orbit_continuous p w.2).comp continuous_fst).dist continuous_const)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun y : ℝ × H ι =>
    dist y.2 w.2 + dist (rotateR p y.1 w.2) (rotateR p w.1 w.2)) (fun _ => dist_nonneg) (fun y => ?_) ?_
  · exact (dist_triangle _ (rotateR p y.1 w.2) _).trans (by rw [rotateR_dist])
  · simpa [ContinuousAt] using hc.continuousAt (x := w)

/-- On the generator domain, coordinate differentiation upgrades to a strong
derivative by integrating the continuous orbit of the generator in the Hilbert norm. -/
theorem rotateR_deriv (p : ι → ℝ) {x y : H ι}
    (h : ∀ i, y i = -(symbol (p i)) * x i) (t : ℝ) :
    HasDerivAt (fun s => rotateR p s x) (rotateR p t y) t := by
  have hg := rotateR_orbit_continuous p y
  have hi (i : ι) (s : ℝ) :
      HasDerivAt (fun r => rotateR p r x i) (atSite i (rotateR p s y)) s := by
    have hsite : atSite i (rotateR p s y) = -(symbol (p i)) * rotateR p s x i := by
      change rotateR p s y i = _
      rw [rotateR_apply, h, rotateR_apply]
      ring
    rw [hsite]
    exact rotateR_coord p x i s
  have heq : (fun s => rotateR p s x) =
      fun u => (∫ s in (0 : ℝ)..u, rotateR p s y) + x := by
    funext u
    apply lp.ext
    funext i
    change rotateR p u x i = atSite i (∫ s in (0 : ℝ)..u, rotateR p s y) + x i
    rw [← (atSite i).intervalIntegral_comp_comm (hg.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hi i r)
        (((atSite i).continuous.comp hg).intervalIntegrable _ _), rotateR_zero, sub_add_cancel]
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).add_const x

/-- Differentiability in norm at even a single time characterizes the
domain of the diagonal generator. -/
theorem rotateR_differentiableAt_iff (p : ι → ℝ) (x : H ι) (t : ℝ) :
    DifferentiableAt ℝ (fun s => rotateR p s x) t ↔
      Memℓp (fun i => symbol (p i) * x i) 2 := by
  constructor
  · intro h
    let y := deriv (fun s => rotateR p s x) t
    have hy (i : ι) : y i = -(symbol (p i)) * rotateR p t x i := by
      have hd : HasDerivAt (fun s => rotateR p s x i) (y i) t :=
        ((atSite i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt
      exact hd.unique (rotateR_coord p x i t)
    apply (lp.memℓp y).mono'
    intro i
    rw [hy, norm_mul, norm_mul, norm_neg, norm_rotateR_apply]
  · intro h
    let z : H ι := ⟨fun i => symbol (p i) * x i, h⟩
    refine (rotateR_deriv p (x := x) (y := -z) (fun i => ?_) t).differentiableAt
    rw [neg_mul]
    rfl

end KAMDrift


end
end

/- KAMInfinite.Inverse -/
section

noncomputable section
namespace KAMInfinite
open KAMGeneral.Band KAMGeneral.Divisor
open Filter Topology

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}

variable {p : ι → ℤ} {F : Data d ι}

theorem FullGap.estimate (h : FullGap γ τ ω) (hg : 0 < γ)
    (k : Mode d) (p : ℤ) (x : ℂ) :
    ‖solve (den ω k p) x‖ ≤ (lower γ τ k)⁻¹ * ‖x‖ := by
  obtain ⟨ha,hs⟩ := h.sep hg k p
  by_cases he : k ≠ 0 ∨ p ≠ 0
  · rw [inv_mul_eq_div]
    exact norm_solve ha (hs he) x
  push Not at he
  rw [he.1,he.2]
  simp [solve,den,mode,symbol,lower]

def invert (h : FullGap γ τ ω) (hg : 0 < γ) (p : ι → ℤ) (F : Data d ι) : Data d ι :=
  fun k => ⟨fun i => solve (den ω k (p i)) (F k i),
    mem_bound (x := F k) (inv_pos.mpr (h.sep hg k 0).1).le
      (fun i => h.estimate hg k (p i) (F k i))⟩

theorem recover (h : FullGap γ τ ω) (hg : 0 < γ) (ha : Compatible p F) (k : Mode d) (i : ι) :
    symbol (den ω k (p i)) * invert h hg p F k i = F k i := by
  obtain ⟨hp,hs⟩ := h.sep hg k (p i)
  by_cases he : k ≠ 0 ∨ p i ≠ 0
  · exact symbol_solve hp (hs he) _
  push Not at he
  rw [he.1]
  change _ * solve _ (F 0 i) = _
  rw [ha i he.2,solve,zero_div,mul_zero]

def cost (γ τ σ : ℝ) := 1 + loss τ σ / γ

theorem lower_bound (ρ : ℝ) (hg : 0 < γ) (ht : 0 < τ) (hs : 0 < σ) (k : Mode d) :
    stripWeight (ρ - σ) k * (lower γ τ k)⁻¹ ≤ cost γ τ σ * stripWeight ρ k := by
  have hl := loss_pos ht hs
  by_cases hk : k = 0
  · simp [hk,lower,stripWeight,length₁,cost,(div_pos hl hg).le]
  rw [lower,if_neg hk,← div_eq_mul_inv]
  exact (strip_first ρ hg ht hs k).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le)

theorem wiener_inverse (h : FullGap γ τ ω) (hg : 0 < γ) (ht : 0 < τ) (hs : 0 < σ)
    (p : ι → ℤ) (hf : Wiener ρ F) :
    Wiener (ρ-σ) (invert h hg p F) ∧
    size (ρ-σ) (invert h hg p F) ≤ cost γ τ σ * size ρ F := by
  have hb (k : Mode d) :
      stripWeight (ρ-σ) k * ‖invert h hg p F k‖ ≤
      cost γ τ σ * (stripWeight ρ k * ‖F k‖) := by
    have hi : ‖invert h hg p F k‖ ≤ (lower γ τ k)⁻¹ * ‖F k‖ :=
      norm_bound (inv_pos.mpr (h.sep hg k 0).1).le (fun i => h.estimate hg k (p i) (F k i))
    exact (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans (by
      rw [← mul_assoc,← mul_assoc]; exact mul_le_mul_of_nonneg_right
        (lower_bound ρ hg ht hs k) (norm_nonneg _))
  unfold Wiener at hf
  have hx := hf.mul_left (cost γ τ σ)
  have hy := hx.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hb
  exact ⟨hy,(hy.tsum_le_tsum hb hx).trans_eq tsum_mul_left⟩

end KAMInfinite

end
end

/- KAMInfinite.Equation -/
section

noncomputable section
namespace KAMInfinite
open KAMGeneral.Band KAMGeneral.Divisor
open Filter Topology

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}
variable {p : ι → ℤ} {F : Data d ι}

def InDomain (p : ι → ℤ) (x : H ι) : Prop :=
  Memℓp (fun i => symbol (p i) * x i) 2

def response (h : FullGap γ τ ω) (hg : 0 < γ) (p : ι → ℤ) (F : Data d ι) :=
  synth (invert h hg p F)

theorem synth_balance {U : Data d ι} (hf : Wiener ρ F) (hu : Wiener σ U)
    (hc : ∀ k i, symbol (den ω k (p i)) * U k i = F k i)
    (hd : 0 < δ) (hz : z ∈ strip d (σ - δ)) (hz' : z ∈ strip d ρ) (i : ι) :
    (fderiv ℂ (synth U) z (lift ω)) i + symbol (p i) * (synth U z) i = (synth F z) i := by
  let E := atSite i
  let A := E.comp (ContinuousLinearMap.apply ℂ (H ι) (lift ω))
  have h1 := ((hu.grad_estimate hd).1.summable hz).hasSum.mapL A
  have h2 := (hu.summable (mem_larger hz (sub_le_self _ hd.le))).hasSum.mapL E
  have h3 := (hf.summable hz').hasSum.mapL E
  rw [(hu.derivative hd hz).fderiv]
  apply (h1.add (h2.mul_left (symbol (p i)))).unique
  refine h3.congr_fun ?_
  intro k
  symm
  change (plane k z • F k) i = ((plane k z • grad U k) (lift ω)) i +
    symbol (p i) * (plane k z • U k) i
  simp only [grad,ContinuousLinearMap.smulRight_apply,smul_apply,phase_lift,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,← hc k i,den,symbol,Complex.ofReal_add]
  ring

structure Solution (ω : Frequency d) (p : ι → ℤ) (F : Data d ι)
    (u : Point d → H ι) (r B L : ℝ) : Prop where
  hol : DifferentiableOn ℂ u (strip d r)
  periodic : ∀ z (m : Mode d), u (z + lift (fun j => 2*Real.pi*(m j : ℝ))) = u z
  bound : ∀ z ∈ strip d r, ‖u z‖ ≤ B
  slope : ∀ z ∈ strip d r, ‖fderiv ℂ u z‖ ≤ L
  domain : ∀ z ∈ strip d r, InDomain p (u z)
  equation : ∀ z ∈ strip d r, ∀ i,
    (fderiv ℂ u z (lift ω)) i + symbol (p i) * u z i = (synth F z) i

theorem solve_all (h : FullGap γ τ ω) (hg : 0 < γ) (ht : 0 < τ) (hs : 0 < σ)
    (hd : 0 < δ) (hf : Wiener ρ F) (ha : Compatible p F) :
    Solution ω p F (response h hg p F) (ρ-σ-δ) (cost γ τ σ * size ρ F)
      (loss 1 δ * (cost γ τ σ * size ρ F)) := by
  obtain ⟨hu,hb⟩ := wiener_inverse h hg ht hs p hf
  have he (z : Point d) (hz : z ∈ strip d (ρ-σ-δ)) :=
    synth_balance hf hu (recover h hg ha) hd hz
      (mem_larger hz (by linarith : ρ-σ-δ ≤ ρ))
  exact ⟨fun _ hz => (hu.derivative hd hz).differentiableAt.differentiableWithinAt,
    synth_period_shift _,
    fun _ hz => (hu.norm_synth (mem_larger hz (sub_le_self _ hd.le))).trans hb,
    fun _ hz => (hu.derivative_bound hd hz).trans
      (mul_le_mul_of_nonneg_left hb (loss_pos zero_lt_one hd).le),by
        intro z hz
        let y := synth F z - fderiv ℂ (response h hg p F) z (lift ω)
        have hy : (fun i => symbol (p i) * response h hg p F z i) = ⇑y := by
          funext i
          exact eq_sub_of_add_eq' (he z hz i)
        unfold InDomain
        rw [hy]; exact lp.memℓp y, he⟩

end KAMInfinite

end
end

/- KAMDrift.Frame -/
section

/-! The movingFrame picture for a continuously forced Hilbert-space
oscillator. All equations in the original coordinates are scalar, including
for data outside the domain of the diagonal generator. -/

noncomputable section
namespace KAMDrift
open KAMInfinite
open KAMGeneral.Divisor Filter Topology

variable {ι : Type}

/-- Continuous Hilbert-space velocities can be integrated in norm even if
only their coordinatewise derivative identities are known. -/
theorem strong_from_sites {u v : ℝ → H ι} (hc : Continuous v)
    (he : ∀ t i, HasDerivAt (fun s => u s i) (v t i) t) (t : ℝ) :
    HasDerivAt u (v t) t := by
  have heq : u = fun r => (∫ s in (0 : ℝ)..r, v s) + u 0 := by
    funext r
    apply lp.ext
    funext i
    change u r i = atSite i (∫ s in (0 : ℝ)..r, v s) + u 0 i
    have hi (s : ℝ) : HasDerivAt (fun a => u a i) (atSite i (v s)) s := he s i
    rw [← (atSite i).intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hi s)
        (((atSite i).continuous.comp hc).intervalIntegrable _ _), sub_add_cancel]
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const (u 0)

private theorem phase_deriv_Frame (a : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-(symbol a) * s))
      (-(symbol a) * Complex.exp (-(symbol a) * t)) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := t)
  rw [mul_comm (-(symbol a)) (Complex.exp _)]
  simpa only [mul_one] using! (h.const_mul (-(symbol a))).cexp

/-- After the free rotation is removed the equation holds in the Hilbert norm. -/
theorem movingFrame (p : ι → ℝ) {u v : ℝ → H ι} (hc : Continuous v)
    (he : ∀ t i, HasDerivAt (fun s => u s i) (v t i - symbol (p i) * u t i) t)
    (t : ℝ) : HasDerivAt (fun s => rotateR p (-s) (u s)) (rotateR p (-t) (v t)) t := by
  have hv : Continuous (fun s => rotateR p (-s) (v s)) :=
    (rotateR_continuous p).comp (continuous_id.neg.prodMk hc)
  refine strong_from_sites hv (fun s i => ?_) t
  have hn : HasDerivAt (fun r : ℝ => -r) (-1) s := (hasDerivAt_id' s).neg
  have hd := ((phase_deriv_Frame (p i) (-s)).scomp s hn).mul (he s i)
  simp only [Function.comp_def, Complex.ofReal_neg, Complex.real_smul, Complex.ofReal_one] at hd
  simp only [rotateR_apply, Complex.ofReal_neg]
  convert! hd using 1
  ring

/-- A strong movingFrame-picture derivative implies the oscillator equation
at every site. No domain hypothesis is needed. -/
theorem unframe (p : ι → ℝ) {u v : ℝ → H ι} {t : ℝ}
    (h : HasDerivAt (fun s => rotateR p (-s) (u s)) (rotateR p (-t) (v t)) t)
    (i : ι) : HasDerivAt (fun s => u s i) (v t i - symbol (p i) * u t i) t := by
  have hi : HasDerivAt (fun s => rotateR p (-s) (u s) i) (rotateR p (-t) (v t) i) t :=
    ((atSite i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  have hd := (phase_deriv_Frame (p i) t).mul hi
  have hc (s : ℝ) (x : H ι) :
      Complex.exp (-(symbol (p i)) * s) * rotateR p (-s) x i = x i := by
    rw [← rotateR_apply, ← rotateR_add, add_neg_cancel, rotateR_zero]
  simp only [Pi.mul_def, mul_assoc, hc] at hd
  convert! hd using 1
  ring

/-- A variation of constants formula holds for any coordinatewise solution. -/
theorem movingFrame_integral (p : ι → ℝ) {u v : ℝ → H ι} (hc : Continuous v)
    (he : ∀ t i, HasDerivAt (fun s => u s i) (v t i - symbol (p i) * u t i) t)
    (a t : ℝ) :
    rotateR p (-t) (u t) - rotateR p (-a) (u a) = ∫ s in a..t, rotateR p (-s) (v s) := by
  have hv : Continuous (fun s => rotateR p (-s) (v s)) :=
    (rotateR_continuous p).comp (continuous_id.neg.prodMk hc)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => movingFrame p hc he s) (hv.intervalIntegrable a t)).symm

/-- Uniqueness for forced oscillators, even among coordinatewise solutions. -/
theorem movingFrame_unique (p : ι → ℝ) {u w v : ℝ → H ι} (hc : Continuous v)
    (hu : ∀ t i, HasDerivAt (fun s => u s i) (v t i - symbol (p i) * u t i) t)
    (hw : ∀ t i, HasDerivAt (fun s => w s i) (v t i - symbol (p i) * w t i) t)
    {a : ℝ} (h : u a = w a) : u = w := by
  funext t
  have he := (movingFrame_integral p hc hu a t).trans (movingFrame_integral p hc hw a t).symm
  rw [h] at he
  have hd := congrArg (rotateR p t) (sub_left_inj.mp he)
  rwa [← rotateR_add, ← rotateR_add, add_neg_cancel, rotateR_zero, rotateR_zero] at hd

end KAMDrift


end
end

/- KAMInfinite.Rotation -/
section

/-! Strongly continuous diagonal rotations on the Hilbert space of normal modes.
The integer spectrum can be unbounded, with arbitrary multiplicities. -/

noncomputable section
namespace KAMInfinite
open KAMGeneral.Divisor Filter Topology

variable {ι : Type}

private theorem phase_norm_Rotation (a : ℤ) (t : ℝ) :
    ‖Complex.exp (-(symbol a) * t)‖ = 1 := by
  simp [Complex.norm_exp, symbol]

/-- The free flow of an integer-valued normal spectrum. -/
def spin (p : ι → ℤ) (t : ℝ) (x : H ι) : H ι :=
  ⟨fun i => Complex.exp (-(symbol (p i)) * t) * x i,
    mem_bound (x := x) (C := 1) zero_le_one (fun i => by
      rw [norm_mul, phase_norm_Rotation])⟩

theorem spin_apply (p : ι → ℤ) (t : ℝ) (x : H ι) (i : ι) :
    spin p t x i = Complex.exp (-(symbol (p i)) * t) * x i := rfl

theorem spin_zero (p : ι → ℤ) (x : H ι) : spin p 0 x = x := by
  apply lp.ext
  funext i
  simp [spin_apply]

theorem spin_add (p : ι → ℤ) (s t : ℝ) (x : H ι) :
    spin p (s+t) x = spin p s (spin p t x) := by
  apply lp.ext
  funext i
  rw [spin_apply, spin_apply, spin_apply, Complex.ofReal_add, mul_add,
    Complex.exp_add, mul_assoc]

theorem norm_spin_apply (p : ι → ℤ) (t : ℝ) (x : H ι) (i : ι) :
    ‖spin p t x i‖ = ‖x i‖ := by
  rw [spin_apply, norm_mul, phase_norm_Rotation, one_mul]

theorem norm_spin (p : ι → ℤ) (t : ℝ) (x : H ι) : ‖spin p t x‖ = ‖x‖ := by
  apply le_antisymm
  · exact lp.norm_mono (by norm_num) fun i => (norm_spin_apply p t x i).le
  · exact lp.norm_mono (by norm_num) fun i => (norm_spin_apply p t x i).ge

theorem spin_sub (p : ι → ℤ) (t : ℝ) (x y : H ι) :
    spin p t (x - y) = spin p t x - spin p t y := by
  apply lp.ext
  funext i
  change _ * (x i - y i) = _ * x i - _ * y i
  rw [mul_sub]

theorem spin_dist (p : ι → ℤ) (t : ℝ) (x y : H ι) :
    dist (spin p t x) (spin p t y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← spin_sub, norm_spin]

theorem spin_coord (p : ι → ℤ) (x : H ι) (i : ι) (t : ℝ) :
    HasDerivAt (fun s => spin p s x i) (-(symbol (p i)) * spin p t x i) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := t)
  have he : -(symbol (p i)) * spin p t x i =
      Complex.exp (-(symbol (p i)) * t) * (-(symbol (p i)) * 1) * x i := by
    rw [spin_apply]
    ring
  rw [he]
  exact ((h.const_mul (-(symbol (p i)))).cexp.mul_const (x i))

/-- Each orbit is norm continuous by uniform summability of its squared distances. -/
theorem spin_orbit_continuous (p : ι → ℤ) (x : H ι) :
    Continuous (fun t => spin p t x) := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  apply continuous_iff_continuousAt.mpr
  intro t
  let f : ι → ℝ → ℝ := fun i s => ‖spin p s x i - spin p t x i‖ ^ (2 : ENNReal).toReal
  have hc (i : ι) : Continuous (f i) := by
    have hi : Continuous (fun s => spin p s x i) :=
      continuous_iff_continuousAt.mpr fun s => (spin_coord p x i s).continuousAt
    exact (hi.sub continuous_const).norm.rpow_const (fun _ => Or.inr hp.le)
  have hu := (lp.memℓp ((2 : ℝ) • x)).summable hp
  have hs : Continuous (fun s => ∑' i, f i s) := by
    apply continuous_tsum hc hu
    intro i s
    dsimp only [f]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp.le
    change _ ≤ ‖(2 : ℝ) • x i‖
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), two_mul]
    simpa only [norm_spin_apply] using norm_sub_le (spin p s x i) (spin p t x i)
  have ht : Continuous (fun s => ‖spin p s x - spin p t x‖) := by
    simp_rw [lp.norm_eq_tsum_rpow hp]
    exact hs.rpow_const (fun _ => Or.inr (by positivity))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa [ContinuousAt] using ht.continuousAt (x := t)

/-- Joint strong continuity, including for unbounded spectra. -/
theorem spin_continuous (p : ι → ℤ) :
    Continuous (fun y : ℝ × H ι => spin p y.1 y.2) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  have hc : Continuous (fun y : ℝ × H ι =>
      dist y.2 w.2 + dist (spin p y.1 w.2) (spin p w.1 w.2)) :=
    (continuous_snd.dist continuous_const).add
      (((spin_orbit_continuous p w.2).comp continuous_fst).dist continuous_const)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun y : ℝ × H ι =>
    dist y.2 w.2 + dist (spin p y.1 w.2) (spin p w.1 w.2)) (fun _ => dist_nonneg) (fun y => ?_) ?_
  · exact (dist_triangle _ (spin p y.1 w.2) _).trans (by rw [spin_dist])
  · simpa [ContinuousAt] using hc.continuousAt (x := w)

/-- On the generator domain, coordinate differentiation upgrades to a strong
derivative by integrating the continuous orbit of the generator in the Hilbert norm. -/
theorem spin_deriv (p : ι → ℤ) {x y : H ι}
    (h : ∀ i, y i = -(symbol (p i)) * x i) (t : ℝ) :
    HasDerivAt (fun s => spin p s x) (spin p t y) t := by
  have hg := spin_orbit_continuous p y
  have hi (i : ι) (s : ℝ) :
      HasDerivAt (fun r => spin p r x i) (atSite i (spin p s y)) s := by
    have hsite : atSite i (spin p s y) = -(symbol (p i)) * spin p s x i := by
      change spin p s y i = _
      rw [spin_apply, h, spin_apply]
      ring
    rw [hsite]
    exact spin_coord p x i s
  have heq : (fun s => spin p s x) =
      fun u => (∫ s in (0 : ℝ)..u, spin p s y) + x := by
    funext u
    apply lp.ext
    funext i
    change spin p u x i = atSite i (∫ s in (0 : ℝ)..u, spin p s y) + x i
    rw [← (atSite i).intervalIntegral_comp_comm (hg.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hi i r)
        (((atSite i).continuous.comp hg).intervalIntegrable _ _), spin_zero, sub_add_cancel]
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).add_const x

/-- Differentiability in norm at even a single time characterizes the
domain of the diagonal generator. -/
theorem spin_differentiableAt_iff (p : ι → ℤ) (x : H ι) (t : ℝ) :
    DifferentiableAt ℝ (fun s => spin p s x) t ↔
      Memℓp (fun i => symbol (p i) * x i) 2 := by
  constructor
  · intro h
    let y := deriv (fun s => spin p s x) t
    have hy (i : ι) : y i = -(symbol (p i)) * spin p t x i := by
      have hd : HasDerivAt (fun s => spin p s x i) (y i) t :=
        ((atSite i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt
      exact hd.unique (spin_coord p x i t)
    apply (lp.memℓp y).mono'
    intro i
    rw [hy, norm_mul, norm_mul, norm_neg, norm_spin_apply]
  · intro h
    let z : H ι := ⟨fun i => symbol (p i) * x i, h⟩
    refine (spin_deriv p (x := x) (y := -z) (fun i => ?_) t).differentiableAt
    rw [neg_mul]
    rfl

end KAMInfinite

end
end

/- KAMInfinite.Interaction -/
section

/-! The interaction picture for a continuously forced Hilbert-space
oscillator. All equations in the original coordinates are scalar, including
for data outside the domain of the diagonal generator. -/

noncomputable section
namespace KAMInfinite
open KAMGeneral.Divisor Filter Topology

variable {ι : Type}

/-- Continuous Hilbert-space velocities can be integrated in norm even if
only their coordinatewise derivative identities are known. -/
theorem strong_of_site_deriv {u v : ℝ → H ι} (hc : Continuous v)
    (he : ∀ t i, HasDerivAt (fun s => u s i) (v t i) t) (t : ℝ) :
    HasDerivAt u (v t) t := by
  have heq : u = fun r => (∫ s in (0 : ℝ)..r, v s) + u 0 := by
    funext r
    apply lp.ext
    funext i
    change u r i = atSite i (∫ s in (0 : ℝ)..r, v s) + u 0 i
    have hi (s : ℝ) : HasDerivAt (fun a => u a i) (atSite i (v s)) s := he s i
    rw [← (atSite i).intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hi s)
        (((atSite i).continuous.comp hc).intervalIntegrable _ _), sub_add_cancel]
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const (u 0)

private theorem phase_deriv_Interaction (a : ℤ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (-(symbol a) * s))
      (-(symbol a) * Complex.exp (-(symbol a) * t)) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using! Complex.ofRealCLM.hasDerivAt (x := t)
  rw [mul_comm (-(symbol a)) (Complex.exp _)]
  simpa only [mul_one] using! (h.const_mul (-(symbol a))).cexp

/-- After the free rotation is removed the equation holds in the Hilbert norm. -/
theorem interaction (p : ι → ℤ) {u v : ℝ → H ι} (hc : Continuous v)
    (he : ∀ t i, HasDerivAt (fun s => u s i) (v t i - symbol (p i) * u t i) t)
    (t : ℝ) : HasDerivAt (fun s => spin p (-s) (u s)) (spin p (-t) (v t)) t := by
  have hv : Continuous (fun s => spin p (-s) (v s)) :=
    (spin_continuous p).comp (continuous_id.neg.prodMk hc)
  refine strong_of_site_deriv hv (fun s i => ?_) t
  have hn : HasDerivAt (fun r : ℝ => -r) (-1) s := (hasDerivAt_id' s).neg
  have hd := ((phase_deriv_Interaction (p i) (-s)).scomp s hn).mul (he s i)
  simp only [Function.comp_def, Complex.ofReal_neg, Complex.real_smul, Complex.ofReal_one] at hd
  simp only [spin_apply, Complex.ofReal_neg]
  convert! hd using 1
  ring

/-- A strong interaction-picture derivative implies the oscillator equation
at every site. No domain hypothesis is needed. -/
theorem unrotate (p : ι → ℤ) {u v : ℝ → H ι} {t : ℝ}
    (h : HasDerivAt (fun s => spin p (-s) (u s)) (spin p (-t) (v t)) t)
    (i : ι) : HasDerivAt (fun s => u s i) (v t i - symbol (p i) * u t i) t := by
  have hi : HasDerivAt (fun s => spin p (-s) (u s) i) (spin p (-t) (v t) i) t :=
    ((atSite i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h
  have hd := (phase_deriv_Interaction (p i) t).mul hi
  have hc (s : ℝ) (x : H ι) :
      Complex.exp (-(symbol (p i)) * s) * spin p (-s) x i = x i := by
    rw [← spin_apply, ← spin_add, add_neg_cancel, spin_zero]
  simp only [Pi.mul_def, mul_assoc, hc] at hd
  convert! hd using 1
  ring

/-- A variation of constants formula holds for any coordinatewise solution. -/
theorem interaction_integral (p : ι → ℤ) {u v : ℝ → H ι} (hc : Continuous v)
    (he : ∀ t i, HasDerivAt (fun s => u s i) (v t i - symbol (p i) * u t i) t)
    (a t : ℝ) :
    spin p (-t) (u t) - spin p (-a) (u a) = ∫ s in a..t, spin p (-s) (v s) := by
  have hv : Continuous (fun s => spin p (-s) (v s)) :=
    (spin_continuous p).comp (continuous_id.neg.prodMk hc)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => interaction p hc he s) (hv.intervalIntegrable a t)).symm

/-- Uniqueness for forced oscillators, even among coordinatewise solutions. -/
theorem interaction_unique (p : ι → ℤ) {u w v : ℝ → H ι} (hc : Continuous v)
    (hu : ∀ t i, HasDerivAt (fun s => u s i) (v t i - symbol (p i) * u t i) t)
    (hw : ∀ t i, HasDerivAt (fun s => w s i) (v t i - symbol (p i) * w t i) t)
    {a : ℝ} (h : u a = w a) : u = w := by
  funext t
  have he := (interaction_integral p hc hu a t).trans (interaction_integral p hc hw a t).symm
  rw [h] at he
  have hd := congrArg (spin p t) (sub_left_inj.mp he)
  rwa [← spin_add, ← spin_add, add_neg_cancel, spin_zero, spin_zero] at hd

end KAMInfinite

end
end

/- KAMInfinite.Path -/
section

noncomputable section
namespace KAMInfinite
open KAMGeneral.Band KAMGeneral.Divisor
open Filter Topology

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}
variable {p : ι → ℤ} {F : Data d ι}
variable {r B L : ℝ} {u : Point d → H ι}

def path (ω : Frequency d) (z : Point d) (t : ℝ) : Point d := z + t • lift ω

@[simp] theorem path_zero (ω : Frequency d) (z : Point d) : path ω z 0 = z := by simp [path]

theorem path_add (ω : Frequency d) (z : Point d) (s t : ℝ) :
    path ω z (s+t) = path ω (path ω z s) t := by simp [path,add_smul,add_assoc]

theorem path_mem (hz : z ∈ strip d r) (ω : Frequency d) (t : ℝ) :
    path ω z t ∈ strip d r := by
  intro i
  simpa [path,lift,Complex.real_smul] using hz i

theorem path_deriv (ω : Frequency d) (z : Point d) (t : ℝ) :
    HasDerivAt (path ω z) (lift ω) t := by
  have h := ((hasDerivAt_id' t).smul_const (lift ω)).const_add z
  rw [one_smul] at h
  exact h

theorem path_cont (ω : Frequency d) (z : Point d) : Continuous (path ω z) :=
  continuous_iff_continuousAt.mpr fun t => (path_deriv ω z t).continuousAt

theorem along_cont (hf : Wiener ρ F) (hr : r < ρ) (hz : z ∈ strip d r) (ω : Frequency d) :
    Continuous (fun s => synth F (path ω z s)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have ht : path ω z t ∈ strip d (ρ-(ρ-r)) := by
    rw [sub_sub_cancel]; exact path_mem hz ω t
  exact (hf.derivative (sub_pos.mpr hr) ht).continuousAt.comp (path_cont ω z).continuousAt

theorem Solution.orbit (hu : Solution ω p F u r B L) (hz : z ∈ strip d r) (t : ℝ) (i : ι) :
    HasDerivAt (fun s => u (path ω z s) i)
      (synth F (path ω z t) i - symbol (p i) * u (path ω z t) i) t := by
  have hm := path_mem hz ω t
  have hd := (hu.hol.differentiableAt ((open_strip d r).mem_nhds hm)).hasFDerivAt
  have ho := (hd.restrictScalars ℝ).comp_hasDerivAt t (path_deriv ω z t)
  rw [← hu.equation _ hm i,add_sub_cancel_right]
  exact ((atSite i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ho

theorem Solution.rotated (hu : Solution ω p F u r B L) (hf : Wiener ρ F) (hr : r < ρ)
    (hz : z ∈ strip d r) (t : ℝ) :
    HasDerivAt (fun s => spin p (-s) (u (path ω z s)))
      (spin p (-t) (synth F (path ω z t))) t :=
  interaction p (u := fun s => u (path ω z s)) (along_cont hf hr hz ω) (hu.orbit hz) t

end KAMInfinite

end
end

/- KAMDrift.Rotated -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ι : Type} {ω : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}

variable {a : ℕ → ℝ} {κ r : ℝ} {F : MatrixData d}
variable {X P G Z : Point d → HS}


theorem rotate_plus (p : ι → ℝ) (t : ℝ) (x y : H ι) :
    rotateR p t (x+y) = rotateR p t x + rotateR p t y := by
  apply lp.ext; funext i
  simp [rotateR_apply,mul_add]

theorem rotate_mat (a : ℕ → ℝ) (t : ℝ) (Q : HS) (x : V) :
    rotateR a (-t) (mv Q (rotateR a t x)) = mv (rotateR (diff a) (-t) Q) x := by
  apply lp.ext
  funext i
  rw [rotateR_apply,mv_apply,mv_apply,← tsum_mul_left]
  apply tsum_congr
  intro j
  simp only [rotateR_apply,diff,symbol,Complex.ofReal_sub,Complex.ofReal_neg]
  rw [show -(Complex.I * ((a i : ℂ) - a j)) * -(t:ℂ) =
      -(Complex.I * a i) * -(t:ℂ) + -(Complex.I * a j) * (t:ℂ) by ring, Complex.exp_add]
  ring

theorem rotate_mm (a : ℕ → ℝ) (t : ℝ) (A B : HS) :
    rotateR (diff a) (-t) (mm A B) = mm (rotateR (diff a) (-t) A) (rotateR (diff a) (-t) B) := by
  apply mv_injective
  ext x : 1
  rw [mm_apply,← rotate_mat,← rotate_mat,← rotate_mat,mm_apply,
    ← rotateR_add,add_neg_cancel,rotateR_zero]

def moving (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS) (z : Point d) (t : ℝ) :=
  rotateR (diff a) (-t) (P (path ω z t))

theorem moving_cont (hp : ContinuousOn P (strip d r)) (hz : z ∈ strip d r) :
    Continuous (moving ω a P z) :=
  (rotateR_continuous _).comp (continuous_id.neg.prodMk
    (hp.comp_continuous (path_cont _ z) (path_mem hz _)))

theorem Covariant.derivative (hc : Covariant ω a X G r) (hz : z ∈ strip d r)
    (hg : ContinuousOn G (strip d r)) (t : ℝ) :
    HasDerivAt (moving ω a X z) (moving ω a G z t) t := by
  refine movingFrame (diff a) (u := fun s => X (path ω z s))
    (v := fun s => G (path ω z s)) (hg.comp_continuous (path_cont ω z) (path_mem hz ω)) ?_ t
  intro s i
  have hm := path_mem hz ω s
  have hd := (hc.1.differentiableAt ((open_strip d r).mem_nhds hm)).hasFDerivAt
  have ho := (hd.restrictScalars ℝ).comp_hasDerivAt s (path_deriv ω z s)
  rw [← hc.2 _ hm i,add_sub_cancel_right]
  exact ((atSite i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s ho

theorem Covariant.constant (hc : Covariant ω a Z 0 r) (hz : z ∈ strip d r) (t : ℝ) :
    moving ω a Z z t = Z z := by
  have h (s : ℝ) : HasDerivAt (moving ω a Z z) 0 s := by
    have he : moving ω a 0 z s = 0 := by
      apply lp.ext; funext i; simp [moving,rotateR_apply]
    rw [← he]; exact hc.derivative hz continuousOn_const s
  have he := is_const_of_deriv_eq_zero (f := moving ω a Z z) (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  exact he.trans (by simp [moving,rotateR_zero])

end KAMDrift

end
end

/- KAMDrift.Fixed -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ι : Type} {ω : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}

variable {a : ℕ → ℝ} {κ r : ℝ} {F : MatrixData d}
variable {X P G Z : Point d → HS}


def physical (κ : ℝ) (ρ : ℝ) (b : W d) (z : Point d) :=
  (κ : ℂ) • synth (raw ρ b) z

theorem cov_zero {Y : MatrixData d} (hy : Wiener ρ Y) (h : Resonant ω a Y)
    (hd : 0 < δ) : Covariant ω a (synth Y) 0 (ρ-δ) := by
  refine ⟨fun _ hz => (hy.derivative hd hz).differentiableAt.differentiableWithinAt,?_⟩
  intro z hz p
  have e (k : Mode d) (i : Pair) :
      symbol (energyGap ω a k i) * Y k i = ((0:ℝ):ℂ) * (Y k i - Y k i) := by
    by_cases ht : energyGap ω a k i = 0
    · simp [ht,symbol]
    · simp [h k i ht]
  simpa using split_equation hy hy hy e hd hz p

theorem cov_scaled (h : Covariant ω a Z 0 r) (κ : ℝ) :
    Covariant ω a (fun z => (κ:ℂ) • Z z) 0 r := by
  refine ⟨h.1.const_smul (κ:ℂ),?_⟩
  intro z hz p
  have hd := (h.1.differentiableAt ((open_strip _ _).mem_nhds hz)).hasFDerivAt
  change fderiv ℂ ((κ:ℂ) • Z) z (lift ω) p + symbol (diff a p) * ((κ:ℂ) • Z z) p = _
  rw [(hd.const_smul (κ:ℂ)).fderiv]
  have he := h.2 z hz p
  simp only [smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    Pi.zero_apply,lp.coeFn_zero] at he ⊢
  linear_combination (κ:ℂ) * he

theorem reduced_balance (hr : 0 ≤ ρ) (h : Uniform κ ω a) (hk : 0 < κ)
    {f b : W d} (he : (method hr h hk).error f b = 0) (hd : 0 < δ) :
    let X := synth (raw ρ ((method hr h hk).T b))
    let N := physical κ ρ ((method hr h hk).P b)
    Covariant ω a X (rhs (physical κ ρ f) X N) (ρ-δ) := by
  let S := method hr h hk
  have hw := raw_wiener ρ (S.T b)
  refine ⟨fun _ hz => (hw.derivative hd hz).differentiableAt.differentiableWithinAt,?_⟩
  intro z hz p
  have h0 := mem_larger hz (sub_le_self _ hd.le)
  have eq := resolved hr h hk he h0
  simp only [evalW_apply] at eq
  have eb := split_equation hw (raw_wiener ρ b) (raw_wiener ρ (S.P b))
    (recover_energy hr h hk b) hd hz p
  rw [eq] at eb
  refine eb.trans ?_
  simp only [rhs,physical,map_smul,smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    lp.coeFn_add,Pi.add_apply,lp.coeFn_sub,Pi.sub_apply,S]
  ring

theorem eval_bound (x : W d) (hz : z ∈ strip d ρ) : ‖synth (raw ρ x) z‖ ≤ ‖x‖ :=
  ((raw_wiener ρ x).norm_synth hz).trans_eq (raw_size ρ x)

structure Normalized (ω : Frequency d) (a : ℕ → ℝ) (P X Z : Point d → HS) (r B M : ℝ) : Prop where
  change : Change ω a P X Z r B
  normal : Covariant ω a Z 0 r
  normalBound : ∀ z ∈ strip d r, ‖Z z‖ ≤ M
  normalPeriodic : ∀ z (m : Mode d), Z (z + lift (fun j => 2*Real.pi*(m j : ℝ))) = Z z

theorem from_fixed_point (hr : 0 ≤ ρ) (h : Uniform κ ω a) (hk : 0 < κ)
    {f b : W d} (hf : ‖f‖ ≤ 1/32) (hb : ‖b‖ ≤ 4 * ‖f‖) (he : (method hr h hk).error f b = 0)
    (hd : 0 < δ) :
    Normalized ω a (physical κ ρ f) (synth (raw ρ ((method hr h hk).T b)))
      (physical κ ρ ((method hr h hk).P b)) (ρ-δ) (4*‖f‖) (κ*(4*‖f‖)) := by
  let S := method hr h hk
  have hX (z : Point d) (hz : z ∈ strip d (ρ-δ)) :
      ‖synth (raw ρ (S.T b)) z‖ ≤ 4*‖f‖ :=
    (eval_bound _ (mem_larger hz (sub_le_self _ hd.le))).trans ((S.ht b).trans hb)
  refine ⟨⟨reduced_balance hr h hk he hd,synth_period_shift _,hX,
    fun z hz => invert_gauge ((hX z hz).trans (by linarith))⟩,
    cov_scaled (cov_zero (raw_wiener ρ (S.P b)) (projected hr h hk b) hd) κ,?_,?_⟩
  · intro z hz
    rw [physical,norm_smul,Complex.norm_real,Real.norm_of_nonneg hk.le]
    exact mul_le_mul_of_nonneg_left ((eval_bound _ (mem_larger hz (sub_le_self _ hd.le))).trans
      ((S.hp b).trans hb)) hk.le
  · intro z m
    simp only [physical,synth_period_shift]


theorem physical_encoded (hk : 0 < κ) (hf : Wiener ρ F) :
    physical κ ρ ((κ : ℂ)⁻¹ • encode hf) = synth F := by
  have hn : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have he : raw ρ ((κ : ℂ)⁻¹ • encode hf) = fun k => (κ:ℂ)⁻¹ • F k := by
    funext k
    change ((stripWeight ρ k:ℂ)⁻¹) • ((κ : ℂ)⁻¹ • encode hf k) = _
    rw [smul_comm]
    exact congrArg ((κ:ℂ)⁻¹ • ·) (congrFun (raw_encode hf) k)
  funext z
  rw [physical,he]
  have h1 : synth (fun k => (κ : ℂ)⁻¹ • F k) z = (κ:ℂ)⁻¹ • synth F z := by
    unfold synth
    simp only [smul_comm _ ((κ:ℂ)⁻¹),tsum_const_smul'']
  rw [h1,smul_inv_smul₀ hn]

theorem uniform_reduction (hr : 0 ≤ ρ) (h : Uniform κ ω a) (hk : 0 < κ)
    (hf : Wiener ρ F) (he : size ρ F ≤ κ/32) :
    ∃ X Z, ∀ δ : ℝ, 0 < δ →
      Normalized ω a (synth F) X Z (ρ-δ) (4*size ρ F/κ) (4*size ρ F) := by
  let f : W d := (κ : ℂ)⁻¹ • encode hf
  have hen : ‖f‖ = size ρ F/κ := by
    unfold f
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hk.le,norm_encode,inv_mul_eq_div]
  have hsmall : ‖f‖ ≤ 1/32 := by
    rw [hen,div_le_iff₀ hk]; linarith
  let S := method hr h hk
  obtain ⟨b,_,hb,hes⟩ := S.convergence f hsmall
  refine ⟨synth (raw ρ (S.T b)),physical κ ρ (S.P b),fun δ hd => ?_⟩
  have e := from_fixed_point hr h hk hsmall hb hes hd
  have heq : physical κ ρ f = synth F := physical_encoded hk hf
  rw [heq,hen,← mul_div_assoc,show κ*(4 * size ρ F / κ) = 4 * size ρ F by field_simp] at e
  exact e


end KAMDrift

end
end

/- KAMDrift.Orbit -/
section

/-! Strong autonomous evolution for a bounded Hilbert–Schmidt generator.
No diagonalization or normality hypothesis is needed. -/

noncomputable section
namespace KAMDrift
open KAMInfinite NormedSpace

private theorem exp_norm_le (A : V →L[ℝ] V) : ‖exp A‖ ≤ Real.exp ‖A‖ := by
  have hp (n : ℕ) : ‖A^n‖ ≤ ‖A‖^n := by
    induction n with
    | zero =>
      rw [pow_zero,pow_zero]
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_apply_eq_self,one_mul]
    | succ n ih =>
      rw [pow_succ,pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  rw [exp_eq_tsum ℝ,Real.exp_eq_exp_ℝ,exp_eq_tsum ℝ]
  apply tsum_of_norm_bounded (expSeries_summable' (𝕂 := ℝ) ‖A‖).hasSum
  intro n
  rw [norm_smul,Real.norm_of_nonneg (by positivity),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hp n) (by positivity)

private def gen (Z : HS) := (mv Z).restrictScalars ℝ

def orbit (Z : HS) (w : V) (t : ℝ) : V := exp (t • gen Z) w

theorem orbit_zero (Z : HS) (w : V) : orbit Z w 0 = w := by
  rw [orbit,zero_smul,exp_zero,one_apply_eq_self]

theorem orbit_add (Z : HS) (w : V) (s t : ℝ) :
    orbit Z w (s+t) = orbit Z (orbit Z w t) s := by
  have hm (A : V →L[ℝ] V) : A ∈ Metric.eball 0 (expSeries ℝ (V →L[ℝ] V)).radius := by
    rw [expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have hc := ((Commute.refl (gen Z)).smul_right t).smul_left s
  simp only [orbit,add_smul,exp_add_of_commute_of_mem_ball hc (hm _) (hm _),
    mul_apply_eq_comp]

theorem orbit_bound (Z : HS) (w : V) (t : ℝ) :
    ‖orbit Z w t‖ ≤ Real.exp (|t| * ‖Z‖) * ‖w‖ := by
  have hg : ‖gen Z‖ ≤ ‖Z‖ := (gen Z).opNorm_le_bound (norm_nonneg _) (mv_bound Z)
  apply ((exp (t • gen Z)).le_opNorm w).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
  apply (exp_norm_le _).trans
  rw [Real.exp_le_exp,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hg (abs_nonneg _)

theorem orbit_deriv (Z : HS) (w : V) (t : ℝ) :
    HasDerivAt (orbit Z w) (mv Z (orbit Z w t)) t := by
  have h := (hasDerivAt_exp_smul_const' (gen Z) t).clm_apply (hasDerivAt_const t w)
  rw [map_zero,add_zero,mul_apply_eq_comp] at h
  exact h

theorem orbit_unique (Z : HS) (w : V) (v : ℝ → V) (hv : v 0 = w)
    (hd : ∀ t, HasDerivAt v (mv Z (v t)) t) : v = orbit Z w := by
  let F := fun s : ℝ => exp (s • (-gen Z)) (v s)
  have h (t : ℝ) : HasDerivAt F 0 t := by
    have e := (hasDerivAt_exp_smul_const (-gen Z) t).clm_apply (hd t)
    rw [mul_apply_eq_comp,neg_apply,map_neg] at e
    change HasDerivAt F (-(exp (t • -gen Z) (mv Z (v t))) + exp (t • -gen Z) (mv Z (v t))) t at e
    rwa [neg_add_cancel] at e
  funext t
  have eq := is_const_of_deriv_eq_zero (f := F) (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  have e : orbit Z (v t) (-t) = w := by
    simpa only [F,smul_neg,zero_smul,neg_zero,exp_zero,one_apply_eq_self,hv,orbit,neg_smul]
      using eq
  rw [← e,← orbit_add,add_neg_cancel,orbit_zero]

theorem autonomous (Z : HS) (w : V) :
    ∃ u : ℝ → V, u 0 = w ∧ (∀ t, HasDerivAt u (mv Z (u t)) t) ∧
      ∀ v : ℝ → V, v 0 = w → (∀ t, HasDerivAt v (mv Z (v t)) t) → v = u :=
  ⟨orbit Z w,orbit_zero Z w,orbit_deriv Z w,orbit_unique Z w⟩

theorem autonomous_bound (Z : HS) {v : ℝ → V}
    (hd : ∀ t, HasDerivAt v (mv Z (v t)) t) (t : ℝ) :
    ‖v t‖ ≤ Real.exp (|t| * ‖Z‖) * ‖v 0‖ := by
  have h := congrFun (orbit_unique Z (v 0) v rfl hd) t
  rw [h]
  exact orbit_bound Z (v 0) t

end KAMDrift

end
end

/- KAMDrift.Motion -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ι : Type} {ω : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}

variable {a : ℕ → ℝ} {κ r : ℝ} {F : MatrixData d}
variable {X P G Z : Point d → HS}

variable {B M : ℝ}

theorem moving_rhs (ω : Frequency d) (a : ℕ → ℝ) (P X Z : Point d → HS)
    (z : Point d) (t : ℝ) :
    moving ω a (rhs P X Z) z t =
    moving ω a P z t + mm (moving ω a P z t) (moving ω a X z t) -
      moving ω a Z z t - mm (moving ω a X z t) (moving ω a Z z t) := by
  simp only [moving,rhs,rotateR_sub,rotate_plus,rotate_mm]

theorem Normalized.frame (J : Normalized ω a P X Z r B M)
    (hp : ContinuousOn P (strip d r)) (hz : z ∈ strip d r) (t : ℝ) :
    let A := moving ω a P z t
    let L := moving ω a X z t
    HasDerivAt (moving ω a X z) (A + mm A L - Z z - mm L (Z z)) t := by
  have hX := J.change.equation.1.continuousOn
  have hZ := J.normal.1.continuousOn
  have hc : ContinuousOn (rhs P X Z) (strip d r) :=
    ((hp.add ((mm.continuous.comp_continuousOn hp).clm_apply hX)).sub hZ).sub
      ((mm.continuous.comp_continuousOn hX).clm_apply hZ)
  have h := J.change.equation.derivative hz hc t
  rw [moving_rhs,J.normal.constant hz] at h
  exact h

def normalizedWave (ω : Frequency d) (a : ℕ → ℝ) (X Z : Point d → HS)
    (z : Point d) (w : V) (t : ℝ) :=
  Gauge (X (path ω z t)) (rotateR a t (orbit (Z z) w t))

def unperturb (a : ℕ → ℝ) (u : ℝ → V) (t : ℝ) := rotateR a (-t) (u t)

theorem wave_identity (ω : Frequency d) (a : ℕ → ℝ) (X Z : Point d → HS)
    (z : Point d) (w : V) :
    unperturb a (normalizedWave ω a X Z z w) =
      fun t => Gauge (moving ω a X z t) (orbit (Z z) w t) := by
  funext t
  simp only [unperturb,normalizedWave,Gauge,rotate_plus,rotate_mat,moving,
    ← rotateR_add,neg_add_cancel,rotateR_zero]

theorem gauge_derivative {A : ℝ → HS} {v : ℝ → V} {T : HS} {t : ℝ}
    (ha : HasDerivAt A (T + mm T (A t) - Z z - mm (A t) (Z z)) t)
    (hv : HasDerivAt v (mv (Z z) (v t)) t) :
    HasDerivAt (fun s => Gauge (A s) (v s)) (mv T (Gauge (A t) (v t))) t := by
  let R := (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).comp (mv.restrictScalars ℝ)
  have hm := (R.hasFDerivAt.comp_hasDerivAt t ha).clm_apply hv
  have hh := hv.add hm
  change HasDerivAt (fun s => Gauge (A s) (v s))
    (mv (Z z) (v t) + (mv (T + mm T (A t) - Z z - mm (A t) (Z z)) (v t) +
      mv (A t) (mv (Z z) (v t)))) t at hh
  convert! hh using 1
  simp only [Gauge,map_sub,map_add,sub_apply,add_apply,mm_apply]
  abel

theorem Normalized.ode (J : Normalized ω a P X Z r B M)
    (hp : ContinuousOn P (strip d r)) (hz : z ∈ strip d r) (w : V) (t : ℝ) :
    let y := unperturb a (normalizedWave ω a X Z z w)
    HasDerivAt y (mv (moving ω a P z t) (y t)) t := by
  rw [wave_identity]
  exact gauge_derivative (Z := Z) (z := z) (J.frame hp hz t) (orbit_deriv _ _ t)


def IsTrajectory (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (z : Point d) (u : ℝ → V) : Prop :=
  Continuous u ∧ ∀ t i, HasDerivAt (fun s => u s i)
    (mv (P (path ω z t)) (u t) i - symbol (a i) * u t i) t

theorem pulled (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (z : Point d) (u : ℝ → V) (t : ℝ) :
    rotateR a (-t) (mv (P (path ω z t)) (u t)) =
      mv (moving ω a P z t) (unperturb a u t) := by
  rw [moving,unperturb,← rotate_mat,← rotateR_add,add_neg_cancel,rotateR_zero]

theorem IsTrajectory.ode {u : ℝ → V} (hu : IsTrajectory ω a P z u)
    (hp : ContinuousOn P (strip d r)) (hz : z ∈ strip d r) (t : ℝ) :
    HasDerivAt (unperturb a u) (mv (moving ω a P z t) (unperturb a u t)) t := by
  have hc : Continuous (fun s => mv (P (path ω z s)) (u s)) :=
    (mv.continuous.comp (hp.comp_continuous (path_cont ω z) (path_mem hz ω))).clm_apply hu.1
  rw [← pulled]; exact movingFrame a hc hu.2 t

theorem Normalized.trajectory (J : Normalized ω a P X Z r B M)
    (hp : ContinuousOn P (strip d r)) (hz : z ∈ strip d r) (w : V) :
    IsTrajectory ω a P z (normalizedWave ω a X Z z w) := by
  let u := normalizedWave ω a X Z z w
  have hd (t : ℝ) : HasDerivAt (unperturb a u)
      (rotateR a (-t) (mv (P (path ω z t)) (u t))) t := by
    rw [pulled]; exact J.ode hp hz w t
  have hc : Continuous (unperturb a u) :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have he : u = fun t => rotateR a t (unperturb a u t) := by
    funext t; simp only [unperturb,← rotateR_add,add_neg_cancel,rotateR_zero]
  refine ⟨?_,fun t => unframe a (u := u) (v := fun s => mv (P (path ω z s)) (u s)) (hd t)⟩
  change Continuous u
  rw [he]
  exact (rotateR_continuous a).comp (continuous_id.prodMk hc)

theorem wave_initial (ω : Frequency d) (a : ℕ → ℝ) (X Z : Point d → HS)
    (z : Point d) (w : V) : normalizedWave ω a X Z z w 0 = Gauge (X z) w := by
  simp only [normalizedWave,path_zero,orbit_zero,rotateR_zero]

theorem Normalized.wave_bound (J : Normalized ω a P X Z r B M)
    (hz : z ∈ strip d r) (w : V) (t : ℝ) :
    ‖normalizedWave ω a X Z z w t‖ ≤ (1+B) * (Real.exp (|t| * M) * ‖w‖) := by
  have hB := (norm_nonneg _).trans (J.change.close z hz)
  let u := rotateR a t (orbit (Z z) w t)
  have hu : ‖u‖ ≤ Real.exp (|t| * M) * ‖w‖ := by
    unfold u
    rw [norm_rotateR]
    exact (orbit_bound _ _ _).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (J.normalBound z hz) (abs_nonneg _)))
      (norm_nonneg _))
  refine (norm_add_le u (mv (X (path ω z t)) u)).trans ?_
  have hb := (mv_bound (X (path ω z t)) u).trans
    (mul_le_mul (J.change.close _ (path_mem hz ω t)) hu (norm_nonneg _) hB)
  rw [add_mul,one_mul]; exact add_le_add hu hb


end KAMDrift

end
end

/- KAMDrift.Dynamics -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ι : Type} {ω : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}

variable {a : ℕ → ℝ} {κ r : ℝ} {F : MatrixData d}
variable {X P G Z : Point d → HS}


variable {B M : ℝ}

theorem IsTrajectory.unique {u v : ℝ → V} (hu : IsTrajectory ω a P z u) (hv : IsTrajectory ω a P z v)
    (hp : ContinuousOn P (strip d r)) (hb : ∀ z ∈ strip d r, ‖P z‖ ≤ M)
    (hz : z ∈ strip d r) (he : u 0 = v 0) : u = v := by
  let L : NNReal := ⟨M,(norm_nonneg _).trans (hb _ hz)⟩
  have hc (t : ℝ) : LipschitzOnWith L (fun x => mv (moving ω a P z t) x) Set.univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    apply (mv_bound _ _).trans
    rw [moving,norm_rotateR]
    exact mul_le_mul_of_nonneg_right (hb _ (path_mem hz ω t)) (norm_nonneg _)
  have h0 : unperturb a u 0 = unperturb a v 0 := by simp only [unperturb,he]
  have h := ODE_solution_unique_univ (v := fun t x => mv (moving ω a P z t) x)
    (s := fun _ => Set.univ) hc (fun t => ⟨hu.ode hp hz t,Set.mem_univ _⟩)
    (fun t => ⟨hv.ode hp hz t,Set.mem_univ _⟩) h0
  funext t
  have e := congrArg (rotateR a t) (congrFun h t)
  simpa only [unperturb,← rotateR_add,add_neg_cancel,rotateR_zero] using e

structure AllTime (ω : Frequency d) (a : ℕ → ℝ) (P X Z : Point d → HS) (r B M : ℝ) : Prop where
  normal : Normalized ω a P X Z r B M
  dynamics : ∀ z ∈ strip d r, ∀ x : V, ∃ w : V, ‖w‖ ≤ 2*‖x‖ ∧
    let u := normalizedWave ω a X Z z w
    u 0 = x ∧ IsTrajectory ω a P z u ∧
    (∀ t, ‖u t‖ ≤ (1+B) * (Real.exp (|t| * M) * (2*‖x‖))) ∧
    ∀ v, IsTrajectory ω a P z v → v 0 = x → v = u

theorem Normalized.global (J : Normalized ω a P X Z r B M)
    (hp : ContinuousOn P (strip d r)) {C : ℝ} (hb : ∀ z ∈ strip d r, ‖P z‖ ≤ C) :
    AllTime ω a P X Z r B M := by
  refine ⟨J,?_⟩
  intro z hz x
  obtain ⟨Q,hQ⟩ := J.change.inverse z hz
  have hw := (Q.le_opNorm x).trans (mul_le_mul_of_nonneg_right hQ.1 (norm_nonneg x))
  have h0 := (wave_initial ω a X Z z (Q x)).trans (hQ.2 x).2
  have hu := J.trajectory hp hz (Q x)
  refine ⟨Q x,hw,h0,hu,?_,fun v hv he => hv.unique hu hp hb hz (he.trans h0.symm)⟩
  intro t
  have hB := (norm_nonneg _).trans (J.change.close z hz)
  exact (J.wave_bound hz _ t).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le) (by positivity))

theorem all_time (hr : 0 ≤ ρ) (h : Uniform κ ω a) (hk : 0 < κ)
    (hf : Wiener ρ F) (he : size ρ F ≤ κ/32) :
    ∃ X Z, ∀ δ : ℝ, 0 < δ →
      AllTime ω a (synth F) X Z (ρ-δ) (4*size ρ F/κ) (4*size ρ F) := by
  obtain ⟨X,Z,H⟩ := uniform_reduction hr h hk hf he
  exact ⟨X,Z,fun δ hd => (H δ hd).global
    (fun _ hz => (hf.derivative hd hz).continuousAt.continuousWithinAt)
    (fun _ hz => hf.norm_synth (mem_larger hz (sub_le_self _ hd.le)))⟩

end KAMDrift

end
end
