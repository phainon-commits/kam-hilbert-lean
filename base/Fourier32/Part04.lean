import Fourier32.Part03

/- KAMMesh.Excursion -/
section

/-! A fixed input sees the obstruction at every nonflat angle. The
midpoint of a block is a single rotation with a small angle but large
spectral gap. Whole blocks cancel exactly. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {r : ℝ}

def midpoint29 (k : ℕ) := begin29 k + 2^k

theorem midpoint29_tendsto : Tendsto midpoint29 atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) begin29_tendsto

theorem excursion29_first (c : Fin d) (r : ℝ) (p : Ang25 d) (x : Space25)
    (k i : ℕ) (hi : i ≤ 2^k) :
    (excursionTrain29 c r).front p (begin29 k + i) x =
      turn25 (start25 0) (highSpokes27.leaf (2^k))
        (Circle.exp ((i:ℝ) * (stroke29 r (2^k) * (p c:ℂ).im))) x := by
  induction i with
  | zero => simp [excursion29_reset,turn25_one]
  | succ i ih =>
    have hi' : i < 2^k := by omega
    rw [show begin29 k + (i+1) = begin29 k + i + 1 by omega,
      excursion29_step,ih (by omega),dyad29_block k i (by omega),
      excursion29_forward r k i hi',turn25_mul (highSpokes27.sep _)]
    simp only [ripple25,← Circle.coe_mul,← Circle.exp_add,Nat.cast_succ,add_mul,one_mul,
      add_comm]

theorem excursion29_mid (c : Fin d) (r : ℝ) (p : Ang25 d) (x : Space25) (k : ℕ) :
    (excursionTrain29 c r).front p (midpoint29 k) x =
      turn25 (start25 0) (highSpokes27.leaf (2^k))
        (Circle.exp ((r*(p c:ℂ).im) / highGap27 (2^k))) x := by
  rw [midpoint29,excursion29_first c r p x k _ le_rfl]
  have he (m : ℕ) (hm : 0 < m) :
      (m:ℝ) * (stroke29 r m * (p c:ℂ).im) = (r*(p c:ℂ).im) / highGap27 m := by
    have hm' : (m:ℝ) ≠ 0 := by positivity
    rw [stroke29,← mul_assoc,← mul_div_assoc,mul_div_cancel₀ _ hm']
    ring
  rw [he _ (by positivity)]

theorem excursion29_mid_back (c : Fin d) (r : ℝ) (p : Ang25 d) (x : Space25) (k : ℕ) :
    (excursionTrain29 c r).back p (midpoint29 k) x =
      turn25 (start25 0) (highSpokes27.leaf (2^k))
        (Circle.exp (-((r*(p c:ℂ).im) / highGap27 (2^k)))) x := by
  let T := excursionTrain29 c r
  let y := turn25 (start25 0) (highSpokes27.leaf (2^k))
    (Circle.exp (-((r*(p c:ℂ).im) / highGap27 (2^k)))) x
  have h : T.front p (midpoint29 k) y = x := by
    unfold T y
    rw [excursion29_mid,turn25_mul (highSpokes27.sep _),← Circle.coe_mul,← Circle.exp_add,
      add_neg_cancel]
    simp [turn25_one]
  exact (congrArg (T.back p (midpoint29 k)) h.symm).trans (T.back_front p _ _)

theorem excursion29_gap_limit :
    Tendsto (fun k : ℕ => highGap27 (2^k)) atTop atTop := by
  have h := highGap27_diverges.comp (tendsto_pow_atTop_atTop_of_one_lt
    (by decide : (1:ℕ)<2))
  simpa only [Function.comp_def,highGap27_exact] using h

theorem excursion29_mid_floor (c : Fin d) (r : ℝ) (p : Ang25 d) :
    let T := excursionTrain29 c r
    let y := atom25 (start25 0)
    ∀ᶠ k in atTop, |r*(p c:ℂ).im| / Real.pi ≤
      ‖free27 levels25 (T.back p (midpoint29 k) y) (highSpokes27.leaf (2^k))‖ := by
  let t := r*(p c:ℂ).im
  have ht : Tendsto (fun k : ℕ => -(t / highGap27 (2^k))) atTop (𝓝 0) := by
    simpa only [neg_zero] using ((tendsto_const_nhds (x := t)).div_atTop excursion29_gap_limit).neg
  have ht' := ht.abs
  rw [abs_zero] at ht'
  filter_upwards [ht'.eventually (gt_mem_nhds (half_pos Real.pi_pos))] with k hk
  have hch := phase28_lower hk.le
  let m := (2:ℕ)^k
  have hm := highGap27_pos m
  have hn : levels25 (highSpokes27.leaf m) = highGap27 m + 1 := by
    simp only [highSpokes27,levels25,Function.comp_apply,key_slot23,sizes20,levels20,repeats18,
      Nat.unpair_pair,highGap27,Nat.cast_add,Nat.cast_one]
    ring
  have hh : atom25 (start25 0) (start25 0) = 1 := lp.single_apply_self _ _ _
  have hl : atom25 (start25 0) (highSpokes27.leaf m) = 0 :=
    lp.single_apply_ne _ _ _ (highSpokes27.sep m).symm
  change |t| / Real.pi ≤ ‖free27 levels25 ((excursionTrain29 c r).back p (midpoint29 k)
    (atom25 (start25 0))) (highSpokes27.leaf m)‖
  rw [free27,excursion29_mid_back,turn25_apply,beam25_right (highSpokes27.sep m),avg25,
    hl,hh,zero_add,add_zero,mul_one,norm_mul,norm_neg,norm_symbol,hn,
    abs_of_pos (add_pos hm zero_lt_one),norm_mul,norm_div,norm_one,Complex.norm_ofNat]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg (norm_nonneg _) (by norm_num : 0 ≤ (1:ℝ)/2)))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hch (by norm_num : 0 ≤ (1:ℝ)/2)) hm.le)
  change |t| / Real.pi ≤ highGap27 m * ((2 / Real.pi * |-(t / highGap27 m)|) * (1/2))
  rw [abs_neg,abs_div,abs_of_pos hm]
  apply le_of_eq
  calc
    _ = (highGap27 m * (|t| / highGap27 m)) / Real.pi := by rw [mul_div_cancel₀ _ hm.ne']
    _ = _ := by ring

theorem excursion29_no_hub_limit (c : Fin d) (hr : r ≠ 0) (ω : Frequency d)
    (C : ℕ → Ang25 d → Op26)
    (hc : ∀ n, Defect27 ((excursionTrain29 c r).link n) levels25 ω (C n))
    (p : Ang25 d) (hp : (p c:ℂ).im ≠ 0) (B : Op26) :
    ¬ ∃ y : Space25, Tendsto (fun n => prefixRem28 (excursionTrain29 c r) C n p B
      (atom25 (start25 0))) atTop (𝓝 y) := by
  rintro ⟨v,hv⟩
  let T := excursionTrain29 c r
  let y := atom25 (start25 0)
  let Z : Control28 T (fun _ => 0) ω :=
    (excursion29.flat c _ (excursionAmp29_sum r) ω).some
  obtain ⟨w,hw⟩ := hub_atom28 levels25
  let f (n : ℕ) := T.back p n (w - prefixRem28 T Z.C n p B y + prefixRem28 T C n p B y)
  have he (n k : ℕ) : f n k = free27 levels25 (T.back p n y) k :=
    (diagonal28_raw C hc Z n p B y w hw k).symm
  have hz := (tendsto_const_nhds (x := w) |>.sub (op26_tendsto
    ((Z.prefix_uniform B).tendsto_at p) (tendsto_const_nhds (x := y)))).add hv
  have hf := op26_tendsto (T.back_lim p) hz
  have hrst (k : ℕ) : f (begin29 k) = w := by
    have hb : T.back p (begin29 k) y = y := by
      rw [← excursion29_reset c r p (T.back p (begin29 k) y) k]
      exact T.front_back _ _ _
    apply lp.ext
    funext j
    rw [he,hb,hw]
  have hl := tendsto_nhds_unique (hf.comp begin29_tendsto)
    (tendsto_const_nhds (x := w) |>.congr' (Eventually.of_forall fun k => (hrst k).symm))
  rw [hl] at hf
  have hm : Tendsto (fun k => f (midpoint29 k)) atTop (𝓝 w) := hf.comp midpoint29_tendsto
  have hδ := div_pos (abs_pos.mpr (mul_ne_zero hr hp)) Real.pi_pos
  obtain ⟨k,hk,hk'⟩ := ((excursion29_mid_floor c r p).and
    (Metric.tendsto_nhds.mp hm _ hδ)).exists
  rw [dist_eq_norm] at hk'
  apply (not_lt_of_ge hk)
  have hb := lp.norm_apply_le_norm (by norm_num) (f (midpoint29 k) - w : Space25)
    (highSpokes27.leaf (2^k))
  have h0 : w (highSpokes27.leaf (2^k)) = 0 := by
    rw [hw,free27,atom25,lp.single_apply_ne _ _ _ (highSpokes27.sep _).symm,mul_zero]
  rw [lp.coeFn_sub,Pi.sub_apply,h0,sub_zero,he] at hb
  exact hb.trans_lt hk'

theorem excursion29_hub_iff (c : Fin d) (hr : r ≠ 0) (ω : Frequency d)
    (C : ℕ → Ang25 d → Op26)
    (hc : ∀ n, Defect27 ((excursionTrain29 c r).link n) levels25 ω (C n))
    (p : Ang25 d) (B : Op26) :
    (∃ y : Space25, Tendsto (fun n => prefixRem28 (excursionTrain29 c r) C n p B
      (atom25 (start25 0))) atTop (𝓝 y)) ↔ (p c:ℂ).im = 0 := by
  constructor
  · intro h
    by_contra hp
    exact excursion29_no_hub_limit c hr ω C hc p hp B h
  intro h
  obtain ⟨R,hR⟩ := (excursion29.prefix_iff levels25 c _ (excursionAmp29_sum r)
    ω C hc p B).mpr (Or.inl h)
  exact ⟨_,op26_tendsto hR (tendsto_const_nhds (x := atom25 (start25 0)))⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMesh.Estimates -/
section

/-! Uniform error and stability from signed interval sums. The estimate
uses only the variation beyond the cut, even when an edge occurs infinitely often. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

theorem scale29_half (c : Fin d) (p : Ang25 d) : ‖scale29 c p‖ ≤ 1/2 := by
  rw [scale29,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _))
    zero_le_two

namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (c : Fin d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d) (H : Control28 (M.train c u hu) a ω)

/-- A bound for all signed partial sums starting at the cut. -/
def Radius29 (n : ℕ) (r : ℝ) : Prop :=
  ∀ j ≥ n, ‖∑ i ∈ Finset.Ico n j, M.term a u i‖ ≤ r

theorem interval29_le (p : Ang25 d) (n : ℕ) {r : ℝ} (hr : M.Radius29 a u n r)
    (m : ℕ) (hm : n ≤ m) :
    ‖∑ i ∈ Finset.Ico n m, H.C i p‖ ≤ r/2 + tail28 (fun i => |u i|) n * (‖ω‖ + 4*r) := by
  have hw (i : ℕ) (hi : n ≤ i) : |M.weight a u i| ≤ 2*r := by
    have e := norm_sub_le (∑ k ∈ Finset.Ico n (i+1), M.term a u k)
      (∑ k ∈ Finset.Ico n i, M.term a u k)
    apply (M.weight_le a u i).trans
    have b := e.trans (add_le_add (hr _ (Nat.le_succ_of_le hi)) (hr _ hi))
    rw [Finset.sum_Ico_succ_top hi,add_sub_cancel_left,← two_mul] at b
    exact b
  have herr : ‖∑ i ∈ Finset.Ico n m, M.error a c u H.C i p‖ ≤
      tail28 (fun i => |u i|) n * (‖ω‖ + 4*r) := by
    apply (norm_sum_le _ _).trans
    have hr0 := (norm_nonneg _).trans (hr n le_rfl)
    apply le_trans _ (mul_le_mul_of_nonneg_right (ico28_le hu (fun _ => abs_nonneg _) hm)
      (by positivity : 0 ≤ ‖ω‖ + 4*r))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    apply (M.error29 a c u hu ω i (H.defect i) p).trans
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith only [hw i (Finset.mem_Ico.mp hi).1]
  simp only [error,Finset.sum_sub_distrib,← Finset.smul_sum] at herr
  have hh := norm_add_le_of_le herr ((norm_smul_le _ _).trans
    (mul_le_mul (scale29_half c p) (hr m hm) (norm_nonneg _) (by norm_num : 0 ≤ (1:ℝ)/2)))
  rw [sub_add_cancel] at hh
  exact hh.trans_eq (by ring)

/-- Drift error budget. The signed radius need not control any absolute sum. -/
def budget29 (n : ℕ) (r : ℝ) : ℝ :=
  (1 + tail28 (M.train c u hu).variation28 n) *
    (r/2 + tail28 (fun i => |u i|) n * (‖ω‖ + 4*r))

theorem drift29_le (p : Ang25 d) (n : ℕ) {r : ℝ} (hr : M.Radius29 a u n r) :
    ‖H.total p - H.drift n p‖ ≤ M.budget29 c u hu ω n r := by
  let T := M.train c u hu
  have hb := M.interval29_le a c u hu ω H p n hr
  apply H.increment_bare.tail n p
  intro m hm
  apply (T.abel28 p (fun i => H.C i p) hm (fun j hj _ => hb j hj)).trans
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (ico28_le T.var28_sum T.var28_nn hm)) ((norm_nonneg _).trans (hb m hm))

theorem total29_le (p : Ang25 d) {s : ℝ} (hs : M.Radius29 a u 0 s) :
    ‖H.total p‖ ≤ M.budget29 c u hu ω 0 s := by
  simpa only [Control28.drift_zero,sub_zero] using M.drift29_le a c u hu ω H p 0 hs

theorem truncation29_le (p : Ang25 d) (n : ℕ) (B : Op26) {s r : ℝ}
    (hs : M.Radius29 a u 0 s) (hr : M.Radius29 a u n r) :
    ‖H.truncation n p B - H.remainder p B‖ ≤
      2 * (‖B‖ + M.budget29 c u hu ω 0 s) * (∑' j, |u (n+j)|) + M.budget29 c u hu ω n r := by
  apply (H.truncation_tail n p B).trans
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (M.total29_le a c u hu ω H p hs)) zero_le_two)
    (tsum_nonneg fun _ => abs_nonneg _)) (M.drift29_le a c u hu ω H p n hr)

theorem budget29_zero {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => M.budget29 c u hu ω n (r n)) atTop (𝓝 0) := by
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).add (tail28_zero (M.train c u hu).var28_sum)
  have h2 := (tendsto_const_nhds (x := ‖ω‖)).add (hr.const_mul 4)
  simpa only [budget29,zero_div,zero_mul,add_zero,mul_zero] using
    h1.mul ((hr.div_const 2).add ((tail28_zero hu).mul h2))

variable {a ω} {b : ℕ → ℝ} {ν : Frequency d} (K : Control28 (M.train c u hu) b ν)

def diff29 : Control28 (M.train c u hu) (a-b) (ω-ν) where
  C := H.C - K.C
  cont i := (H.cont i).sub (K.cont i)
  defect i := (H.defect i).sub_ripple (K.defect i) (c := c) (u := u i) rfl
  bare := by
    intro ε he
    obtain ⟨N,hN⟩ := H.bare _ (half_pos he)
    obtain ⟨L,hL⟩ := K.bare _ (half_pos he)
    refine ⟨max N L, fun n hn m hm p => ?_⟩
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    exact (norm_sub_le _ _).trans ((add_le_add (hN n (le_trans (le_max_left ..) hn) m hm p)
      (hL n (le_trans (le_max_right ..) hn) m hm p)).trans_eq (add_halves ε))

theorem diff29_total (p : Ang25 d) :
    (M.diff29 c u hu H K).total p = H.total p - K.total p := by
  apply tendsto_nhds_unique ((M.diff29 c u hu H K).drift_uniform.tendsto_at p)
  apply ((H.drift_uniform.tendsto_at p).sub (K.drift_uniform.tendsto_at p)).congr'
  filter_upwards with n
  dsimp only [Control28.drift]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let T := M.train c u hu
  change T.wrap28 p i (H.C i p) - T.wrap28 p i (K.C i p) = T.wrap28 p i (H.C i p - K.C i p)
  simp only [Train26.wrap28,sub_mul,mul_sub]

/-- Simultaneously vary spectrum, frequency and bounded input at fixed train.
The spectral contribution uses the signed sums of the difference spectrum. -/
theorem rem_diff29 (p : Ang25 d) (A B : Op26) {r : ℝ} (hr : M.Radius29 (a-b) u 0 r) :
    ‖H.remainder p A - K.remainder p B‖ ≤ ‖A-B‖ + M.budget29 c u hu (ω-ν) 0 r := by
  have ht := M.total29_le (a-b) c u hu (ω-ν) (M.diff29 c u hu H K) p hr
  rw [diff29_total] at ht
  let T := M.train c u hu
  have hb := norm_add_le_of_le (le_refl ‖A-B‖) ht
  rw [← add_sub_add_comm] at hb
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hb) fun x => ?_
  simp only [sub_apply,Control28.remainder,ContinuousLinearMap.comp_apply,← map_sub,
    Train26.top_norm]
  exact (((A + H.total p) - (B + K.total p)).le_of_opNorm_le hb (T.bottom p x)).trans_eq
    (by rw [T.bottom_norm])

end Mesh29
end KAMDrift.MatrixNF
end

end

/- KAMMesh.Sharp -/
section

/-! Sharp regimes for the two-centre quartet, including both endpoints.
Absolute convergence always fails because of the retained harmonic term. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}
variable {r s : ℝ}

theorem quartet29_front_cost (r s : ℝ) (k : ℕ) :
    |quad29.weight levels25 (quartet29 r s) (4*k)| =
      |r| / ((k:ℝ)+1)^s + |r| / ((k:ℝ)+1) := by
  rw [Mesh29.weight,quad29_gap,abs_mul,abs_neg,show 4*k/4 = k by omega,
    abs_of_pos (highGap27_pos k)]
  simp [quartet29,echoPart29,doubleAmp29,kept29,show 4*k/2 = 2*k by omega]
  unfold powerAmp28 midAmp28
  rw [← add_div,div_eq_mul_inv r,div_eq_mul_inv r,← mul_add,abs_div,
    abs_of_pos (highGap27_pos k),mul_div_cancel₀ _ (highGap27_pos k).ne',abs_mul,
    abs_of_pos (by positivity : 0 < (((k:ℝ)+1)^s)⁻¹ + ((k:ℝ)+1)⁻¹)]
  ring

theorem quartet29_never_abs (hr : r ≠ 0) (s : ℝ) :
    ¬Summable (fun i => |quad29.weight levels25 (quartet29 r s) i|) := by
  intro h
  apply midAmp28_not_abs hr
  apply (h.comp_injective (show Function.Injective (fun k : ℕ => 4*k) by
    intro a b he
    dsimp only at he
    omega)).of_nonneg_of_le
  · intro k
    rw [midAmp28_cost]
    positivity
  intro k
  rw [Function.comp_apply,quartet29_front_cost,midAmp28_cost]
  exact le_add_of_nonneg_left (by positivity)

theorem quartet29_ordered_iff (hr : r ≠ 0) (s : ℝ) :
    quad29.Ordered levels25 (quartet29 r s) ↔ 0 < s := by
  refine ⟨fun h => ?_,quartet29_ordered r⟩
  by_contra! hs
  obtain ⟨N,hN⟩ := (Metric.cauchySeq_iff.mp h) |r| (abs_pos.mpr hr)
  have he := hN (4*N+1) (by omega) (4*N) (by omega)
  rw [dist_eq_norm,Finset.sum_range_succ,add_sub_cancel_left] at he
  have hh := (quad29.weight_le levels25 (quartet29 r s) (4*N)).trans_lt he
  rw [quartet29_front_cost] at hh
  have h₀ : ((N:ℝ)+1)^s ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by simp) hs
  have h₁ : |r| ≤ |r| / ((N:ℝ)+1)^s :=
    (le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right (abs_nonneg _) h₀)
  exact hh.not_ge (h₁.trans (le_add_of_nonneg_right (by positivity)))

theorem quartet29_sum_iff (hr : r ≠ 0) (s : ℝ) :
    Summable (quad29.term levels25 (quartet29 r s)) ↔ 1/2 < s := by
  refine ⟨fun h => lt_of_not_ge (fun hs => quartet29_not_sum hr hs h),fun hs => ?_⟩
  have hv : Summable (quad29.term levels25 (echoPart29 r s)) := by
    apply quad29.summable_of_square levels25 _ quad29_centres quad29_twice
    have h := (powerAmp28_square_iff hr s).mpr hs
    unfold Square28 at h
    simp only [highGap27_exact] at h
    apply (repeat29_four _ h).congr
    intro n
    rw [← echoPart29_abs,sq_abs]
  exact (hv.add (kept29_sum r)).congr fun n => (quartet29_split r s n).symm

theorem quartet29_classification (c : Fin d) (hr : r ≠ 0) (hs : -2 < s)
    (ω : Frequency d) (C : ℕ → Ang25 d → Op26)
    (hc : ∀ n, Defect27 ((quad29.train c _ (quartet29_sum r hs)).link n) levels25 ω (C n))
    (p : Ang25 d) (hp : (p c : ℂ).im ≠ 0) (B : Op26) :
    let T := quad29.train c _ (quartet29_sum r hs)
    ((∃ R, Tendsto (fun n => prefixRem28 T C n p B) atTop (𝓝 R)) ↔ 0 < s) ∧
    (Summable (fun i => routed28 T C i p) ↔ 1/2 < s) ∧
    ¬Summable (fun i => ‖routed28 T C i p‖) := by
  have hu := quartet29_sum r hs
  refine ⟨?_,(quad29.summable_iff levels25 c _ hu ω C hc p hp).trans
    (quartet29_sum_iff hr s),mt (quad29.abs_iff levels25 c _ hu ω C hc p hp).mp
    (quartet29_never_abs hr s)⟩
  exact (quad29.prefix_iff levels25 c _ hu ω C hc p B).trans
    ((or_iff_right hp).trans (quartet29_ordered_iff hr s))

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMulti.Basic -/
section

/-! Each layer can independently choose any external angular coordinate. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

def at30 (σ : ℕ → Fin d) (u : ℕ → ℝ) (p : Ang25 d) (n : ℕ) : ℝ :=
  u n * (p (σ n) : ℂ).im

def part30 (σ : ℕ → Fin d) (u : ℕ → ℝ) (c : Fin d) (n : ℕ) : ℝ :=
  if σ n = c then u n else 0

def axis30 (c : Fin d) : Ang25 d :=
  fun j => if j = c then Circle.exp (Real.pi/2) else 1

theorem at30_le (σ : ℕ → Fin d) (u : ℕ → ℝ) (p : Ang25 d) (n : ℕ) :
    |at30 σ u p n| ≤ |u n| := by
  rw [at30,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _))

theorem at30_sum (σ : ℕ → Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (p : Ang25 d) :
    Summable fun n => |at30 σ u p n| :=
  hu.of_nonneg_of_le (fun _ => abs_nonneg _) (at30_le σ u p)

theorem part30_sum (σ : ℕ → Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (c : Fin d) :
    Summable fun n => |part30 σ u c n| := by
  apply hu.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro n
  unfold part30
  split <;> simp

theorem at30_axis (σ : ℕ → Fin d) (u : ℕ → ℝ) (c : Fin d) :
    at30 σ u (axis30 c) = part30 σ u c := by
  funext n
  by_cases h : σ n = c <;> simp [at30,axis30,part30,h,Circle.coe_exp]

theorem at30_crest (σ : ℕ → Fin d) (u : ℕ → ℝ) : at30 σ u (crest26 d) = u := by
  funext n
  simp [at30,crest26,Circle.coe_exp]

namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (σ : ℕ → Fin d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d)

def multi30 : Train26 d where
  link n := ⟨.pair (M.hub n) (M.leaf n) (M.sep n),ripple25 (σ n) (u n)⟩
  cost n := |u n|
  summable := hu
  bound n := ripple25_small (σ n) (u n)

def Split30 : Prop := ∀ c, M.Ordered a (part30 σ u c)

theorem onStrip30 (ρ : ℝ) : (M.multi30 σ u hu).OnStrip ρ :=
  (M.multi30 σ u hu).onStrip_ripple ρ σ u hu (fun _ => rfl)

theorem singles30 : (M.multi30 σ u hu).Singles := fun n => ⟨M.hub n,M.leaf n,M.sep n,rfl⟩

theorem defects30 :
    ∃ C : ℕ → Ang25 d → Op26, (∀ n, Continuous (C n)) ∧
      ∀ n, Defect27 ((M.multi30 σ u hu).link n) a ω (C n) := by
  choose C hc ht _ using fun i => defect27_exists ((M.multi30 σ u hu).link i) a ω
    |a (M.hub i)-a (M.leaf i)| (abs_nonneg _)
    (show Gap27 ((M.multi30 σ u hu).link i).mask a |a (M.hub i)-a (M.leaf i)| from le_rfl)
    (ripple27_rate (σ i) (u i) ω).1
  exact ⟨C,ht,hc⟩

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMMulti.Point -/
section

/-! At fixed angle only the velocity contributes a summable difference. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}
namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (σ : ℕ → Fin d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d)

variable (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((M.multi30 σ u hu).link n) a ω (C n))
include hc

theorem transfer30 (p : Ang25 d) (D : ℕ → Ang25 d → Op26)
    (hd : ∀ n, Defect27 ((M.train (σ 0) _ (at30_sum σ u hu p)).link n) a 0 (D n)) :
    Summable fun n => ‖C n p - D n (crest26 d)‖ := by
  obtain ⟨F,_,hf⟩ := M.defects30 a σ u hu 0
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hu.mul_right ‖ω‖)
  intro i
  have he : F i p = D i (crest26 d) := by
    rw [M.frozen a (σ i) u hu i (hf i) p,
      M.frozen a (σ 0) _ (at30_sum σ u hu p) i (hd i)]
    simp [factor,at30,ripple25,crest26,Circle.coe_exp]
  rw [← he]
  have hg : Gap27 ((M.multi30 σ u hu).link i).mask (a-a) 0 := by
    change |(a-a) (M.hub i) - (a-a) (M.leaf i)| ≤ 0
    simp
  simpa only [zero_div,zero_mul,zero_add,sub_zero] using
    (hc i).diff_bound (hf i) (c := σ i) (u := u i) rfl le_rfl hg p

theorem point30 (p : Ang25 d) :
    CauchySeq (fun n => partial28 C n p) ↔ M.Ordered a (at30 σ u p) := by
  have hv := at30_sum σ u hu p
  obtain ⟨D,_,hd⟩ := M.defects a (σ 0) _ hv 0
  have hp : ((crest26 d (σ 0)) : ℂ).im ≠ 0 := by simp [crest26,Circle.coe_exp]
  have he := M.transfer30 a σ u hu ω C hc p D hd
  have ht := he.of_norm.hasSum.tendsto_sum_nat
  refine Iff.trans ?_ ((M.observation_iff a (σ 0) _ hv 0 D hd (crest26 d)).trans (or_iff_right hp))
  constructor
  · intro h
    simpa only [partial28,Finset.sum_sub_distrib,sub_sub_cancel] using
      (h.tendsto_limUnder.sub ht).cauchySeq
  intro h
  simpa only [partial28,Finset.sum_sub_distrib,sub_add_cancel] using
    (ht.add h.tendsto_limUnder).cauchySeq

theorem prefix30 (p : Ang25 d) (B : Op26) :
    (∃ R, Tendsto (fun n => prefixRem28 (M.multi30 σ u hu) C n p B) atTop (𝓝 R)) ↔
      M.Ordered a (at30 σ u p) :=
  ((M.multi30 σ u hu).prefix_iff29 C p B).trans (M.point30 a σ u hu ω C hc p)

theorem summable30 (p : Ang25 d) :
    Summable (fun i => routed28 (M.multi30 σ u hu) C i p) ↔ Summable (M.term a (at30 σ u p)) := by
  have hv := at30_sum σ u hu p
  obtain ⟨D,_,hd⟩ := M.defects a (σ 0) _ hv 0
  have hp : ((crest26 d (σ 0)) : ℂ).im ≠ 0 := by simp [crest26,Circle.coe_exp]
  have he := M.transfer30 a σ u hu ω C hc p D hd
  rw [← M.summable_iff a (σ 0) _ hv 0 D hd _ hp,Train26.summable_iff29,Train26.summable_iff29]
  exact ⟨fun h => (h.sub he.of_norm).congr (by intro i; simp),
    fun h => (he.of_norm.add h).congr (by intro i; simp)⟩

theorem abs30 (p : Ang25 d) :
    Summable (fun i => ‖routed28 (M.multi30 σ u hu) C i p‖) ↔
      Summable (fun i => |M.weight a (at30 σ u p) i|) := by
  have hv := at30_sum σ u hu p
  obtain ⟨D,_,hd⟩ := M.defects a (σ 0) _ hv 0
  have hp : ((crest26 d (σ 0)) : ℂ).im ≠ 0 := by simp [crest26,Circle.coe_exp]
  have he := M.transfer30 a σ u hu ω C hc p D hd
  rw [← M.abs_iff a (σ 0) _ hv 0 D hd _ hp]
  simp only [routed28,Train26.wrap28_norm]
  constructor
  · intro h
    apply (h.add he).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    simpa only [sub_sub_cancel] using norm_sub_le (C i p) (C i p-D i (crest26 d))
  intro h
  apply (he.add h).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  simpa only [sub_add_cancel] using norm_add_le (C i p-D i (crest26 d)) (D i (crest26 d))

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMMulti.Signal -/
section

/-! Convergence at any given point is membership of its sine vector
in one real linear subspace of the coefficient space. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}
def sine30 (p : Ang25 d) : Fin d → ℝ := fun j => (p j : ℂ).im

theorem sine30_axis (j : Fin d) : sine30 (axis30 j) = Pi.single j (1:ℝ) := by
  funext i
  by_cases h : i = j <;> simp [sine30,axis30,h,Circle.coe_exp]

theorem submodule30_top (V : Submodule ℝ (Fin d → ℝ)) :
    V = ⊤ ↔ ∀ j, Pi.single j (1:ℝ) ∈ V := by
  refine ⟨fun h j => h.symm ▸ Submodule.mem_top, fun h => top_unique fun x _ => ?_⟩
  have he : x = ∑ j, x j • Pi.single j (1:ℝ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact V.sum_mem fun j _ => V.smul_mem _ (h j)

namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (σ : ℕ → Fin d) (u : ℕ → ℝ)

def signal30 (x : Fin d → ℝ) (n : ℕ) := u n * x (σ n)

def good30 : Submodule ℝ (Fin d → ℝ) where
  carrier := {x | M.Ordered a (signal30 σ u x)}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq,Ordered,term,weight,signal30,Pi.zero_apply,mul_zero,
      Complex.ofReal_zero,zero_smul,Finset.sum_const_zero]
    exact (tendsto_const_nhds (x := (0:Op26)) (f := (atTop : Filter ℕ))).cauchySeq
  add_mem' := by
    intro x y hx hy
    change M.Ordered a (signal30 σ u x) at hx
    change M.Ordered a (signal30 σ u y) at hy
    change M.Ordered a (signal30 σ u (x+y))
    unfold Ordered at *
    simpa only [term,weight,signal30,Pi.add_apply,mul_add,Complex.ofReal_add,add_smul,
      Finset.sum_add_distrib] using (hx.tendsto_limUnder.add hy.tendsto_limUnder).cauchySeq
  smul_mem' := by
    intro r x hx
    change M.Ordered a (signal30 σ u x) at hx
    change M.Ordered a (signal30 σ u (r • x))
    have he (i : ℕ) : M.term a (signal30 σ u (r • x)) i =
        (r : ℂ) • M.term a (signal30 σ u x) i := by
      simp only [term,weight,signal30,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,smul_smul]
      congr 1
      ring
    unfold Ordered at *
    simp only [he,← Finset.smul_sum]
    exact (hx.tendsto_limUnder.const_smul (r : ℂ)).cauchySeq

theorem good30_axis (j : Fin d) :
    Pi.single j (1:ℝ) ∈ M.good30 a σ u ↔ M.Ordered a (part30 σ u j) := by
  rw [← sine30_axis,← at30_axis]
  rfl

theorem good30_top : M.good30 a σ u = ⊤ ↔ M.Split30 a σ u := by
  simp only [submodule30_top,good30_axis,Split30]

theorem Split30.at_angle {M : Mesh29} {a u : ℕ → ℝ} {σ : ℕ → Fin d}
    (hs : M.Split30 a σ u) (p : Ang25 d) : M.Ordered a (at30 σ u p) := by
  change sine30 p ∈ M.good30 a σ u
  rw [(M.good30_top a σ u).mpr hs]
  exact Submodule.mem_top

theorem Split30.ordered {M : Mesh29} {a u : ℕ → ℝ} {σ : ℕ → Fin d}
    (hs : M.Split30 a σ u) : M.Ordered a u := by
  simpa only [at30_crest] using hs.at_angle (crest26 d)

variable (hu : Summable fun n => |u n|) (ω : Frequency d)
variable (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((M.multi30 σ u hu).link n) a ω (C n))
include hc

theorem locus30 (p : Ang25 d) (B : Op26) :
    (∃ R, Tendsto (fun n => prefixRem28 (M.multi30 σ u hu) C n p B) atTop (𝓝 R)) ↔
      sine30 p ∈ M.good30 a σ u :=
  M.prefix30 a σ u hu ω C hc p B

theorem span30 {P : Set (Ang25 d)} (hP : Submodule.span ℝ (sine30 '' P) = ⊤) (B : Op26) :
    (∀ p ∈ P, ∃ R, Tendsto (fun n => prefixRem28 (M.multi30 σ u hu) C n p B) atTop (𝓝 R)) ↔
      M.Split30 a σ u := by
  simp only [M.locus30 a σ u hu ω C hc,← M.good30_top a σ u]
  constructor
  · intro h
    apply top_unique
    rw [← hP,Submodule.span_le]
    rintro _ ⟨p,hp,rfl⟩
    exact h p hp
  intro h p _
  rw [h]
  exact Submodule.mem_top

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMMulti.Realize -/
section

/-! Every prescribed homogeneous real relation on the phase coefficients
occurs as the exact convergence condition. A single hub visits one fresh
leaf per round, once in each direction. Each leaf carries critical weight. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} (hd : 0 < d) (v x : Fin d → ℝ)

def cycleMesh30 (d : ℕ) : Mesh29 where
  hub _ := start25 0
  leaf n := highSpokes27.leaf (n/d)
  sep n := highSpokes27.sep (n/d)

def cycleDir30 (n : ℕ) : Fin d := ⟨n%d,Nat.mod_lt n hd⟩

def cycleAmp30 (n : ℕ) : ℝ := powerAmp28 1 (1/2) (n/d) * v (cycleDir30 hd n)

theorem cycleAmp30_sum : Summable (fun n => |cycleAmp30 hd v n|) := by
  let : NeZero d := ⟨hd.ne'⟩
  have h₁ := powerAmp28_sum 1 (show (-2:ℝ) < 1/2 by norm_num)
  have h₂ : Summable fun i => |v i| := (hasSum_fintype _).summable
  have h := (h₁.mul_of_nonneg h₂ (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).comp_injective
    (Nat.divModEquiv d).injective
  exact h.congr fun n => (abs_mul _ _).symm

theorem cycleDir30_at (k : ℕ) (j : Fin d) : cycleDir30 hd (k*d+j.val) = j :=
  Fin.ext (Nat.mul_add_mod_of_lt j.isLt)

def cycleItem30 :=
  (cycleMesh30 d).term levels25 (Mesh29.signal30 (cycleDir30 hd) (cycleAmp30 hd v) x)

def cycleBase30 (k : ℕ) := doubleTerm29 1 (1/2) false (2*k)

theorem cycleItem30_at (k : ℕ) (j : Fin d) :
    cycleItem30 hd v x (k*d+j.val) = ((v j * x j : ℝ) : ℂ) • cycleBase30 k := by
  have hdiv : (k*d+j.val)/d = k := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  simp only [cycleItem30,Mesh29.term,Mesh29.weight,Mesh29.signal30,cycleAmp30,
    cycleMesh30,cycleDir30_at,hdiv,cycleBase30,doubleTerm29,doubleAmp29,doubleMesh29,
    Bool.false_eq_true,false_and,if_false,show 2*k/2 = k by omega,Complex.ofReal_mul,smul_smul]
  congr 1
  ring

theorem cycleItem30_round (k : ℕ) :
    ∑ i ∈ Finset.range d, cycleItem30 hd v x (k*d+i) =
      ((∑ j, v j*x j : ℝ) : ℂ) • cycleBase30 k := by
  rw [← Fin.sum_univ_eq_sum_range,Complex.ofReal_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl (fun j _ => cycleItem30_at hd v x k j)

theorem cycleItem30_end (k : ℕ) :
    ∑ i ∈ Finset.range (k*d), cycleItem30 hd v x i =
      ((∑ j, v j*x j : ℝ) : ℂ) • ∑ i ∈ Finset.range k, cycleBase30 i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,cycleItem30_round,Finset.sum_range_succ,smul_add]

def cyclePartial30 (j : Fin d) : ℂ :=
  ∑ i ∈ Finset.range j.val, ((v (cycleDir30 hd i)*x (cycleDir30 hd i) : ℝ) : ℂ)

theorem cycleItem30_partial (k : ℕ) (j : Fin d) :
    ∑ i ∈ Finset.range j.val, cycleItem30 hd v x (k*d+i) =
      cyclePartial30 hd v x j • cycleBase30 k := by
  rw [cyclePartial30,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i < d := (Finset.mem_range.mp hi).trans j.isLt
  have e : (cycleDir30 hd i).val = i := Nat.mod_eq_of_lt h
  exact (congrArg (fun l => cycleItem30 hd v x (k*d+l)) e.symm).trans
    (cycleItem30_at hd v x k (cycleDir30 hd i))

theorem cycleItem30_limit (hx : ∑ j, v j*x j = 0) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, cycleItem30 hd v x i) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ => n/d) atTop atTop := by
    rw [tendsto_atTop]
    intro k
    filter_upwards [eventually_ge_atTop (k*d)] with n hn
    exact (Nat.le_div_iff_mul_le hd).mpr hn
  have ht : Tendsto (fun n => cycleBase30 (n/d)) atTop (𝓝 0) :=
    (doubleTerm29_even_small 1 (show (0:ℝ) < 1/2 by norm_num)).comp hdiv
  have hz := ht.norm.const_mul ‖cyclePartial30 hd v x‖
  rw [norm_zero,mul_zero] at hz
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ hz)
  intro n
  have he : n/d*d + (cycleDir30 hd n).val = n := Nat.div_add_mod' n d
  rw [← he,Finset.sum_range_add,cycleItem30_end,cycleItem30_partial,hx,
    Complex.ofReal_zero,zero_smul,zero_add,norm_smul,he]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm _ _) (norm_nonneg _)

theorem cycleItem30_escape (hx : ∑ j, v j*x j ≠ 0) :
    Tendsto (fun k => ‖∑ i ∈ Finset.range (k*d), cycleItem30 hd v x i‖) atTop atTop := by
  let z := ((∑ j, v j*x j : ℝ) : ℂ)
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hx)
  rw [tendsto_atTop]
  intro b
  filter_upwards [(doubleTerm29_escape one_ne_zero (le_refl (1/2:ℝ))).eventually
    (eventually_ge_atTop (b/‖z‖))] with k hk
  rw [cycleItem30_end,norm_smul]
  exact (div_le_iff₀' hz).mp hk

theorem cycleMesh30_good :
    x ∈ (cycleMesh30 d).good30 levels25 (cycleDir30 hd) (cycleAmp30 hd v) ↔
      ∑ j, v j*x j = 0 := by
  change CauchySeq (fun n => ∑ i ∈ Finset.range n, cycleItem30 hd v x i) ↔ _
  refine ⟨fun h => ?_,fun hx => (cycleItem30_limit hd v x hx).cauchySeq⟩
  by_contra hx
  obtain ⟨R,_,hR⟩ := cauchySeq_bdd h
  obtain ⟨k,hk⟩ := ((cycleItem30_escape hd v x hx).eventually (eventually_ge_atTop R)).exists
  have hh := hR (k*d) 0
  rw [Finset.range_zero,Finset.sum_empty,dist_zero_right] at hh
  exact hk.not_gt hh

include hd in
theorem exists30_hyperplane :
    ∃ (M : Mesh29) (σ : ℕ → Fin d) (u : ℕ → ℝ), (Summable fun n => |u n|) ∧
      ∀ x, x ∈ M.good30 levels25 σ u ↔ ∑ j, v j*x j = 0 :=
  ⟨cycleMesh30 d,cycleDir30 hd,cycleAmp30 hd v,cycleAmp30_sum hd v,cycleMesh30_good hd v⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMulti.Grid -/
section

/-! A finite sampling result for equally spaced points on a rotation orbit.
A second difference annihilates one unwanted frequency, at a cost of two samples. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

def wave30 (ω b : Frequency d) (t : ℝ) (i : Fin d) := Real.sin (b i + t * ω i)

theorem sine30_rot (ω b : Frequency d) (t : ℝ) :
    sine30 (rot25 ω (base25 b) t) = wave30 ω b t := by
  rw [rot25_base]
  funext i
  simp only [wave30,sine30,base25,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]

def Separate30 (ω : Frequency d) : Prop :=
  (∀ j, ω j ≠ 0) ∧ Function.Injective (fun j => |ω j|)

def Step30 (ω : Frequency d) (h : ℝ) : Prop :=
  (∀ j, Real.sin (h*ω j) ≠ 0) ∧ Function.Injective (fun j => Real.cos (h*ω j))

theorem Separate30.step {ω : Frequency d} (hs : Separate30 ω) {h : ℝ}
    (hp : 0 < h) (hb : ∀ j, |h*ω j| < Real.pi) : Step30 ω h := by
  constructor
  · intro j he
    have h₁ := Real.sin_pos_of_pos_of_lt_pi (abs_pos.mpr (mul_ne_zero hp.ne' (hs.1 j))) (hb j)
    rcases le_total 0 (h * ω j) with hj|hj
    · rw [abs_of_nonneg hj,he] at h₁
      exact lt_irrefl _ h₁
    rw [abs_of_nonpos hj,Real.sin_neg,he,neg_zero] at h₁
    exact lt_irrefl _ h₁
  intro i j he
  have e : |h*ω i| = |h*ω j| := Real.injOn_cos ⟨abs_nonneg _,(hb i).le⟩
    ⟨abs_nonneg _,(hb j).le⟩ (by simpa only [Real.cos_abs] using he)
  rw [abs_mul,abs_mul] at e
  exact hs.2 (mul_left_cancel₀ (abs_pos.mpr hp.ne').ne' e)

theorem Separate30.small {ω : Frequency d} (hs : Separate30 ω) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), Step30 ω h := by
  have h₀ : ∀ᶠ h in 𝓝 (0:ℝ), ∀ j, |h*ω j| < Real.pi := by
    apply eventually_all.mpr
    intro j
    have hx : Continuous (fun h : ℝ => |h*ω j|) := by fun_prop
    exact hx.continuousAt.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [h₀.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with h hb hp
  exact hs.step hp hb

namespace Grid30
variable (V : Submodule ℝ (Fin d → ℝ)) (ω b : Frequency d) (h : ℝ)

def signal (s : Finset (Fin d)) (n : ℕ) (i : Fin d) :=
  (∏ j ∈ s, (2*Real.cos (h*ω i)-2*Real.cos (h*ω j))) *
    wave30 ω b (((n+s.card : ℕ) : ℝ)*h) i

theorem recurrence (s : Finset (Fin d)) (j : Fin d) (hj : j ∉ s) (n : ℕ) :
    signal ω b h (insert j s) n = signal ω b h s (n+2) + signal ω b h s n -
      (2 * Real.cos (h*ω j)) • signal ω b h s (n+1) := by
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,signal,
    Finset.prod_insert hj,Finset.card_insert_of_notMem hj,wave30]
  let x := b i + ((n+1+s.card:ℕ):ℝ)*h*ω i
  rw [show b i + ((n+(s.card+1):ℕ):ℝ)*h*ω i = x by unfold x; push_cast; ring,
    show b i + ((n+2+s.card:ℕ):ℝ)*h*ω i = x + h*ω i by unfold x; push_cast; ring,
    show b i + ((n+s.card:ℕ):ℝ)*h*ω i = x - h*ω i by unfold x; push_cast; ring,
    Real.sin_add x,Real.sin_sub x]
  unfold x
  ring

theorem filter_mem (H : ∀ n : ℕ, n < 2*d → wave30 ω b (n*h) ∈ V)
    (s : Finset (Fin d)) (n : ℕ) (hn : n + 2*s.card < 2*d) : signal ω b h s n ∈ V := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [show signal ω b h ∅ n = wave30 ω b (n*h) by funext i; simp [signal]]
    exact H n (by simpa using hn)
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj] at hn
    rw [recurrence _ _ _ _ _ hj]
    exact V.sub_mem (V.add_mem (ih _ (by omega)) (ih _ (by omega))) (V.smul_mem _ (ih _ (by omega)))

theorem one_nonzero (x y : ℝ) (hy : Real.sin y ≠ 0) :
    Real.sin x ≠ 0 ∨ Real.sin (x+y) ≠ 0 := by
  by_cases hx : Real.sin x = 0
  · right
    rw [Real.sin_add,hx,zero_mul,zero_add]
    apply mul_ne_zero _ hy
    intro hc
    have e := Real.sin_sq_add_cos_sq x
    simp [hx,hc] at e
  exact Or.inl hx

theorem recover (hs : Step30 ω h) (H : ∀ n : ℕ, n < 2*d → wave30 ω b (n*h) ∈ V) :
    V = ⊤ := by
  rw [submodule30_top]
  intro i
  let s := Finset.univ.erase i
  have hcard : s.card = d - 1 := by simp [s]
  have hpos : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hn : ∃ n : ℕ, n ≤ 1 ∧ wave30 ω b (((n+s.card : ℕ) : ℝ)*h) i ≠ 0 := by
    rcases one_nonzero (b i + (s.card:ℝ)*h*ω i) (h*ω i) (hs.1 i) with he|he
    · exact ⟨0,by decide,by simpa [wave30] using he⟩
    refine ⟨1,le_rfl,?_⟩
    unfold wave30
    rw [show b i + ((1+s.card:ℕ):ℝ)*h*ω i = b i + (s.card:ℝ)*h*ω i + h*ω i by push_cast; ring]
    exact he
  obtain ⟨n,hn,hw⟩ := hn
  have hne : signal ω b h s n i ≠ 0 := by
    apply mul_ne_zero _ hw
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj he
    have e : Real.cos (h*ω i) = Real.cos (h*ω j) := by linarith
    exact (Finset.mem_erase.mp hj).1 (hs.2 e).symm
  have hm := V.smul_mem (signal ω b h s n i)⁻¹
    (filter_mem V ω b h H s n (by omega))
  convert hm using 1
  funext j
  by_cases hj : j = i
  · subst j
    simp [hne]
  have hj' : j ∈ s := Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩
  have he : signal ω b h s n j = 0 := by
    unfold signal
    rw [Finset.prod_eq_zero hj' (by simp),zero_mul]
  simp [he,Pi.single_eq_of_ne hj]

end Grid30
end KAMDrift.MatrixNF

end
end

/- KAMMulti.Lower -/
section

/-! Lower bounds on probing directions. Any undersized collection of
points has a nonzero annihilator. For an equally spaced grid, centring
its middle sample at the origin halves the dimension bound by oddness. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

theorem orthogonal30 {m : ℕ} (hm : m < d) (P : Fin m → Ang25 d) :
    ∃ v : Fin d → ℝ, v ≠ 0 ∧ ∀ i, ∑ j, v j * sine30 (P i) j = 0 := by
  let F : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun v i => ∑ j, v j * sine30 (P i) j
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        funext i
        simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum,RingHom.id_apply] }
  by_contra h
  have hz (x : Fin d → ℝ) (hx : F x = 0) : x = 0 := by
    by_contra hne
    exact h ⟨x,hne,fun i => congrFun hx i⟩
  have hi : Function.Injective F := by
    intro x y he
    exact sub_eq_zero.mp (hz (x-y) (by rw [map_sub,he,sub_self]))
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_pi,Fintype.card_fin] at hb
  exact (not_le.mpr hm) hb

theorem short_grid30 (hd : 0 < d) (ω : Frequency d) (h : ℝ) :
    ∃ (b : Frequency d) (v : Fin d → ℝ), v ≠ 0 ∧
      ∀ n : ℕ, n < 2*d-1 → ∑ j, v j * sine30 (rot25 ω (base25 b) (n*h)) j = 0 := by
  let k := d-1
  let b : Frequency d := fun j => -((k:ℝ)*h*ω j)
  let P : Fin k → Ang25 d := fun i => rot25 ω (base25 b) ((i.val:ℝ)*h)
  obtain ⟨v,hv,hP⟩ := orthogonal30 (show k < d by unfold k; omega) P
  have left (n : ℕ) (hn : n < k) :
      ∑ j, v j * wave30 ω b (n*h) j = 0 := by
    rw [← sine30_rot]
    exact hP ⟨n,hn⟩
  refine ⟨b,v,hv,fun n hn => ?_⟩
  rw [sine30_rot]
  rcases lt_trichotomy n k with hlt|heq|hgt
  · exact left n hlt
  · subst n
    simp [wave30,b]
  let q := 2*k - n
  have hq : q < k := by unfold q k at *; omega
  have he : (n:ℝ) + (q:ℝ) = 2*(k:ℝ) := by
    exact_mod_cast (show n + q = 2*k by unfold q k at *; omega)
  have hneg (j : Fin d) : wave30 ω b (n*h) j = -wave30 ω b (q*h) j := by
    unfold wave30
    rw [← Real.sin_neg]
    congr 1
    unfold b
    linear_combination h * ω j * he
  simp only [hneg,mul_neg,Finset.sum_neg_distrib,left q hq,neg_zero]

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMulti.Orbit -/
section

/-! Analytic continuation in real time. Even without separated frequencies,
successful times are locally finite unless the entire orbit is successful. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}
open MeasureTheory

theorem wave30_analytic (ω b : Frequency d) : AnalyticOnNhd ℝ (wave30 ω b) Set.univ := by
  intro t _
  apply AnalyticAt.pi (f := fun i t => Real.sin (b i + t * ω i))
  intro i
  exact Real.analyticAt_sin.comp (analyticAt_const.add (analyticAt_id.mul analyticAt_const))

theorem wave30_finite (V : Submodule ℝ (Fin d → ℝ)) (ω b : Frequency d)
    (h : ¬∀ t, wave30 ω b t ∈ V) {K : Set ℝ} (hK : IsCompact K) :
    {t ∈ K | wave30 ω b t ∈ V}.Finite := by
  have : IsClosed (V : Set (Fin d → ℝ)) := V.closed_of_finiteDimensional
  let f := V.mkQ.toContinuousLinearMap
  have he (t : ℝ) : f (wave30 ω b t) = 0 ↔ wave30 ω b t ∈ V :=
    Submodule.Quotient.mk_eq_zero V
  have ha : AnalyticOnNhd ℝ (fun t => f (wave30 ω b t)) Set.univ :=
    fun t ht => (f.analyticAt _).comp (wave30_analytic ω b t ht)
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with h₀|h₁
  · exact (h fun t => (he t).mp (h₀ (Set.mem_univ t))).elim
  have hv : {t | f (wave30 ω b t) ≠ 0} ∈ codiscreteWithin K :=
    (codiscreteWithin_mono (Set.subset_univ K)) h₁
  exact (hK.finite_sdiff_of_mem_codiscreteWithin hv).subset
    fun t ht => ⟨ht.1,fun hx => hx ((he t).mpr ht.2)⟩

theorem wave30_countable (V : Submodule ℝ (Fin d → ℝ)) (ω b : Frequency d)
    (h : ¬∀ t, wave30 ω b t ∈ V) : {t | wave30 ω b t ∈ V}.Countable := by
  have h₀ := Set.countable_iUnion fun k : ℕ =>
    (wave30_finite V ω b h (isCompact_Icc (a := -(k:ℝ)) (b := k))).countable
  apply h₀.mono
  intro t ht
  obtain ⟨k,hk⟩ := exists_nat_gt |t|
  exact Set.mem_iUnion.mpr ⟨k,abs_le.mp hk.le,ht⟩

theorem wave30_all {V : Submodule ℝ (Fin d → ℝ)} {ω : Frequency d} (hs : Separate30 ω)
    (b : Frequency d) : (∀ t, wave30 ω b t ∈ V) ↔ V = ⊤ := by
  constructor
  · intro ha
    obtain ⟨h,hh⟩ := hs.small.exists
    exact Grid30.recover V ω b h hh fun _ _ => ha _
  rintro rfl _
  exact Submodule.mem_top

namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (σ : ℕ → Fin d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d)

def Success30 (C : ℕ → Ang25 d → Op26) (p : Ang25 d) : Prop :=
  ∃ B R, Tendsto (fun n => prefixRem28 (M.multi30 σ u hu) C n p B) atTop (𝓝 R)

variable (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((M.multi30 σ u hu).link n) a ω (C n))
include hc

theorem success30_iff (p : Ang25 d) :
    M.Success30 σ u hu C p ↔ sine30 p ∈ M.good30 a σ u := by
  simp only [Success30,M.locus30 a σ u hu ω C hc,exists_const]

theorem grid30 (b : Frequency d) (h : ℝ) (hh : Step30 ω h) :
    (∀ n : ℕ, n < 2*d → M.Success30 σ u hu C (rot25 ω (base25 b) (n*h))) ↔
      M.Split30 a σ u := by
  simp only [M.success30_iff a σ u hu ω C hc,sine30_rot,← M.good30_top a σ u]
  refine ⟨Grid30.recover _ ω b h hh,fun hv _ _ => ?_⟩
  rw [hv]
  exact Submodule.mem_top

theorem short30 (b : Frequency d) (hs : Separate30 ω) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      ((∀ n : ℕ, n < 2*d → M.Success30 σ u hu C (rot25 ω (base25 b) (n*h))) ↔
        M.Split30 a σ u) :=
  hs.small.mono fun h hh => M.grid30 a σ u hu ω C hc b h hh

theorem finite30 (b : Frequency d) (hs : Separate30 ω) (h : ¬M.Split30 a σ u)
    {K : Set ℝ} (hK : IsCompact K) :
    {t ∈ K | M.Success30 σ u hu C (rot25 ω (base25 b) t)}.Finite := by
  simp only [M.success30_iff a σ u hu ω C hc,sine30_rot]
  exact wave30_finite _ ω b (mt ((wave30_all hs b).trans (M.good30_top a σ u)).mp h) hK

theorem ae_failure30 (b : Frequency d) (hs : Separate30 ω) (h : ¬M.Split30 a σ u) :
    ∀ᵐ t : ℝ ∂volume, ¬M.Success30 σ u hu C (rot25 ω (base25 b) t) := by
  rw [ae_iff]
  simp only [not_not,M.success30_iff a σ u hu ω C hc,sine30_rot]
  exact (wave30_countable _ ω b (mt ((wave30_all hs b).trans (M.good30_top a σ u)).mp h)).measure_zero volume

theorem infinite30 (b : Frequency d) (hs : Separate30 ω) {K : Set ℝ} (hK : IsCompact K)
    (hi : {t ∈ K | M.Success30 σ u hu C (rot25 ω (base25 b) t)}.Infinite) :
    M.Split30 a σ u := by
  by_contra h
  exact hi (M.finite30 a σ u hu ω C hc b hs h hK)

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMMulti.Control -/
section

/-! Exactly d coordinate probes suffice. The defects have disjoint
support in the layer index; the rotations are never reordered. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

theorem Bare28.sum30 {ι : Type} (s : Finset ι) (D : ι → ℕ → Ang25 d → Op26)
    (h : ∀ j, Bare28 (D j)) : Bare28 (fun n p => ∑ j ∈ s, D j n p) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun ε he => ⟨0,fun _ _ _ _ _ => by simpa using he.le⟩
  | @insert i s hi ih =>
    intro ε he
    obtain ⟨N,hN⟩ := h i _ (half_pos he)
    obtain ⟨L,hL⟩ := ih _ (half_pos he)
    refine ⟨max N L,fun n hn m hm p => ?_⟩
    simp only [Finset.sum_insert hi,Finset.sum_add_distrib]
    exact (norm_add_le_of_le (hN n (le_trans (le_max_left ..) hn) m hm p)
      (hL n (le_trans (le_max_right ..) hn) m hm p)).trans_eq (add_halves ε)

namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (σ : ℕ → Fin d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d)
variable (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((M.multi30 σ u hu).link n) a ω (C n))
include hc

theorem separate30 (D : Fin d → ℕ → Ang25 d → Op26)
    (hd : ∀ j n, Defect27 ((M.train j _ (part30_sum σ u hu j)).link n) a ω (D j n)) (n : ℕ) (p : Ang25 d) :
    C n p = ∑ j, D j n p := by
  rw [Finset.sum_eq_single (σ n)]
  · have he : (M.train (σ n) _ (part30_sum σ u hu (σ n))).link n = (M.multi30 σ u hu).link n := by
      simp [train,multi30,part30]
    exact congrFun ((hc n).unique (he ▸ hd (σ n) n)) p
  · intro j _ hj
    have h := M.error29 a j _ (part30_sum σ u hu j) ω n (hd j n) p
    simpa [term,weight,part30,Ne.symm hj] using h
  · simp

theorem bare30 (hs : M.Split30 a σ u) : Bare28 C := by
  choose D _ hd using fun j => M.defects a j _ (part30_sum σ u hu j) ω
  have hD := Bare28.sum30 Finset.univ D (fun j =>
    M.bare_of_ordered a j _ (part30_sum σ u hu j) ω _ (hd j) (hs j))
  have he : C = fun n p => ∑ j, D j n p :=
    funext fun n => funext (M.separate30 a σ u hu ω C hc D hd n)
  rwa [he]

theorem probes30 (B : Op26) :
    (∀ j, ∃ R, Tendsto (fun n => prefixRem28 (M.multi30 σ u hu) C n (axis30 j) B) atTop (𝓝 R)) ↔
    M.Split30 a σ u := by
  simp only [M.prefix30 a σ u hu ω C hc,at30_axis,Split30]

omit hc in
theorem control30 :
    Nonempty (Control28 (M.multi30 σ u hu) a ω) ↔ M.Split30 a σ u := by
  constructor
  · rintro ⟨H⟩ j
    simpa only [at30_axis] using (M.point30 a σ u hu ω H.C H.defect (axis30 j)).mp
      (H.bare.tendsto _).cauchySeq
  intro hs
  obtain ⟨D,ht,hd⟩ := M.defects30 a σ u hu ω
  exact ⟨⟨D,ht,hd,M.bare30 a σ u hu ω D hd hs⟩⟩

omit hc in
theorem flat30 : Nonempty (Control28 (M.multi30 σ u hu) (fun _ => 0) ω) := by
  rw [M.control30]
  intro j
  exact (M.control_iff _ j _ (part30_sum σ u hu j) ω).mp (M.flat j _ (part30_sum σ u hu j) ω)

omit hc in
theorem regular30 : Regular28 (M.multi30 σ u hu) a ω ↔ M.Split30 a σ u :=
  ⟨fun h => (M.control30 a σ u hu ω).mp h.1,fun h =>
    ⟨(M.control30 a σ u hu ω).mpr h,M.flat30 σ u hu ω⟩⟩

theorem uniform30 (B : Op26) :
    (∃ R, TendstoUniformly (fun n p => prefixRem28 (M.multi30 σ u hu) C n p B) R atTop) ↔
      M.Split30 a σ u := by
  constructor
  · rintro ⟨R,hR⟩
    exact (M.probes30 a σ u hu ω C hc B).mp fun j => ⟨_,hR.tendsto_at (axis30 j)⟩
  intro hs
  obtain ⟨H⟩ := (M.control30 a σ u hu ω).mpr hs
  rw [show C = H.C from funext fun i => (hc i).unique (H.defect i)]
  exact ⟨_,H.prefix_uniform B⟩

theorem compact30 (B : Op26) :
    (∃ R, TendstoUniformly (fun n p => prefixRem28 (M.multi30 σ u hu) C n p B) R atTop ∧
      ∀ p, IsCompactOperator (R p - B : Op26)) ↔ M.Split30 a σ u := by
  constructor
  · rintro ⟨R,hR,_⟩
    exact (M.uniform30 a σ u hu ω C hc B).mp ⟨R,hR⟩
  intro hs
  obtain ⟨H⟩ := (M.control30 a σ u hu ω).mpr hs
  rw [show C = H.C from funext fun i => (hc i).unique (H.defect i)]
  exact ⟨_,H.prefix_uniform B,fun p => H.rem_sub_compact (M.singles30 σ u hu) p B⟩

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMMulti.Minimal -/
section

/-! Universal tests at fixed spectrum and arbitrary given external frequency.
A missing sine direction can be detected by a single-hub example. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

def Test30 (ω : Frequency d) (P : Set (Ang25 d)) : Prop :=
  ∀ (M : Mesh29) (σ : ℕ → Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)
    (C : ℕ → Ang25 d → Op26), (∀ n, Defect27 ((M.multi30 σ u hu).link n) levels25 ω (C n)) →
    (∀ p ∈ P, M.Success30 σ u hu C p) →
    ∀ B, ∃ R, TendstoUniformly (fun n p => prefixRem28 (M.multi30 σ u hu) C n p B) R atTop

theorem miss30 (hd : 0 < d) (ω : Frequency d) (P : Set (Ang25 d)) (v : Fin d → ℝ)
    (hv : v ≠ 0) (hP : ∀ p ∈ P, ∑ j, v j * sine30 p j = 0) :
    ¬Test30 ω P := by
  intro H
  obtain ⟨M,σ,u,hu,hV⟩ := exists30_hyperplane hd v
  obtain ⟨C,_,hc⟩ := M.defects30 levels25 σ u hu ω
  have hk := H M σ u hu C hc (fun p hp =>
    (M.success30_iff levels25 σ u hu ω C hc p).mpr ((hV _).mpr (hP p hp))) 0
  have hs := (M.uniform30 levels25 σ u hu ω C hc 0).mp hk
  have ht := (M.good30_top levels25 σ u).mpr hs
  apply hv
  funext i
  have hz := (hV (Pi.single i (1:ℝ))).mp (by rw [ht]; exact Submodule.mem_top)
  simpa [Pi.single_apply] using hz

theorem test30_iff (hd : 0 < d) (ω : Frequency d) (P : Set (Ang25 d)) :
    Test30 ω P ↔ Submodule.span ℝ (sine30 '' P) = ⊤ := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨f,hf,hk⟩ := (Submodule.span ℝ (sine30 '' P)).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.mpr hn)
    let v (j : Fin d) := f (Pi.single j (1:ℝ))
    have he (x : Fin d → ℝ) : f x = ∑ j, v j * x j := by
      have hx : (∑ j, x j • Pi.single j (1:ℝ)) = x := by
        funext i
        simp [Finset.sum_apply,Pi.single_apply]
      calc
        _ = f (∑ j, x j • Pi.single j (1:ℝ)) := congrArg f hx.symm
        _ = _ := by simp [map_sum,map_smul,v,mul_comm]
    have hv : v ≠ 0 := by
      intro hz
      apply hf
      ext x
      simp [he,hz]
    apply miss30 hd ω P v hv _ h
    intro p hp
    rw [← he]
    exact hk (Submodule.subset_span (Set.mem_image_of_mem _ hp))
  intro h M σ u hu C hc hp B
  apply (M.uniform30 levels25 σ u hu ω C hc B).mpr
  apply (M.span30 levels25 σ u hu ω C hc h B).mp
  exact fun p hP => (M.locus30 levels25 σ u hu ω C hc p B).mpr
    ((M.success30_iff levels25 σ u hu ω C hc p).mp (hp p hP))

theorem axes30_test (ω : Frequency d) : Test30 ω (Set.range axis30) := by
  intro M σ u hu C hc hp B
  apply (M.uniform30 levels25 σ u hu ω C hc B).mpr
  intro j
  have hv := (M.success30_iff levels25 σ u hu ω C hc (axis30 j)).mp (hp _ ⟨j,rfl⟩)
  rw [sine30_axis,M.good30_axis] at hv
  exact hv

theorem fewer30 {m : ℕ} (hm : m < d) (ω : Frequency d) (P : Fin m → Ang25 d) :
    ¬Test30 ω (Set.range P) := by
  obtain ⟨v,hv,hP⟩ := orthogonal30 hm P
  apply miss30 (by omega) ω _ v hv
  rintro _ ⟨i,rfl⟩
  exact hP i

def probesAt30 (ω b : Frequency d) (h : ℝ) (m : ℕ) :=
  (fun n : ℕ => rot25 ω (base25 b) (n*h)) '' {n | n < m}

theorem grid30_test {ω : Frequency d} {h : ℝ} (hh : Step30 ω h) (b : Frequency d) :
    Test30 ω (probesAt30 ω b h (2*d)) := by
  intro M σ u hu C hc hp B
  apply (M.uniform30 levels25 σ u hu ω C hc B).mpr
  exact (M.grid30 levels25 σ u hu ω C hc b h hh).mp fun n hn => hp _ ⟨n,hn,rfl⟩

theorem grid30_miss (hd : 0 < d) (ω : Frequency d) (h : ℝ) :
    ∃ b, ¬Test30 ω (probesAt30 ω b h (2*d-1)) := by
  obtain ⟨b,v,hv,hb⟩ := short_grid30 hd ω h
  refine ⟨b,miss30 hd ω _ v hv ?_⟩
  rintro _ ⟨n,hn,rfl⟩
  exact hb n hn

theorem grid30_sharp (hd : 0 < d) {ω : Frequency d} (hs : Separate30 ω) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), (∀ b, Test30 ω (probesAt30 ω b h (2*d))) ∧
      ∃ b, ¬Test30 ω (probesAt30 ω b h (2*d-1)) :=
  hs.small.mono fun h hh => ⟨grid30_test hh,grid30_miss hd ω h⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMulti.Window -/
section

/-! Once the starting phase is known we can choose just d samples from
any infinite bounded set of times. No spacing hypothesis on that set. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

theorem extract30 (hd : 0 < d) (ω : Frequency d) {P : Set (Ang25 d)} (h : Test30 ω P) :
    ∃ f : Fin d → Ang25 d, (∀ i, f i ∈ P) ∧ Function.Injective f ∧ Test30 ω (Set.range f) := by
  have hs := (test30_iff hd ω P).mp h
  have he : Module.finrank ℝ (Submodule.span ℝ (sine30 '' P)) = d := by
    rw [hs,finrank_top,Module.finrank_pi,Fintype.card_fin]
  have hv := Submodule.exists_fun_fin_finrank_span_eq ℝ (sine30 '' P)
  rw [he] at hv
  obtain ⟨g,hg,hg',hi⟩ := hv
  choose f hf hf' using hg
  refine ⟨f,hf,fun i j hij => hi.injective ?_,(test30_iff hd ω _).mpr ?_⟩
  · rw [← hf',← hf',hij]
  have ht : sine30 '' Set.range f = Set.range g := by
    rw [← Set.range_comp,show sine30 ∘ f = g from funext hf']
  rw [ht,hg',hs]

theorem window30 (hd : 0 < d) {ω : Frequency d} (hs : Separate30 ω)
    (b : Frequency d) {K E : Set ℝ} (hK : IsCompact K) (hE : E ⊆ K) (hi : E.Infinite) :
    ∃ t : Fin d → ℝ, (∀ i, t i ∈ E) ∧ Function.Injective t ∧
      Test30 ω (Set.range (fun i => rot25 ω (base25 b) (t i))) := by
  let f := rot25 ω (base25 b)
  have ht : Test30 ω (f '' E) := by
    intro M σ u hu C hc hp B
    apply (M.uniform30 levels25 σ u hu ω C hc B).mpr
    apply M.infinite30 levels25 σ u hu ω C hc b hs hK
    exact hi.mono fun t h => ⟨hE h,hp _ ⟨t,h,rfl⟩⟩
  obtain ⟨g,hg,hg',h⟩ := extract30 hd ω ht
  choose t ht ht' using hg
  have hf : (fun i => rot25 ω (base25 b) (t i)) = g := funext ht'
  refine ⟨t,ht,fun i j he => hg' ?_,by rwa [hf]⟩
  rw [← ht',← ht',he]

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMulti.Quartet -/
section

/-! Different centres may use different angular directions. The signed row
criterion splits exactly by centre, and the derivative of each hub column at
zero remembers the frequency of its own direction. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
namespace Mesh29
variable {d : ℕ} (M : Mesh29) (a : ℕ → ℝ) (σ : ℕ → Fin d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|)

theorem row_part30 (h : ℕ) (c : Fin d) (hc : ∀ n, M.hub n = h → σ n = c) :
    M.row a (part30 σ u c) h = M.row a u h := by
  funext n
  by_cases e : M.hub n = h
  · simp only [row,weight,part30,if_pos (hc n e)]
  simp only [row,if_neg e]

theorem row_part30_zero (h : ℕ) (c : Fin d) (hc : ∀ n, M.hub n = h → σ n ≠ c) :
    M.row a (part30 σ u c) h = fun _ => 0 := by
  funext n
  by_cases e : M.hub n = h
  · simp only [row,weight,part30,if_pos e,if_neg (hc n e),mul_zero,Complex.ofReal_zero,zero_smul]
  simp only [row,if_neg e]

theorem split30_hubs {H : Finset ℕ} (hh : M.Centres H)
    (hσ : ∀ n m, M.hub n = M.hub m → σ n = σ m) :
    M.Split30 a σ u ↔ M.Ordered a u := by
  constructor
  · intro hs
    apply (M.ordered_iff_rows a u hh).mpr
    intro h he
    by_cases hi : ∃ i, M.hub i = h
    · obtain ⟨i,hi⟩ := hi
      have hb := (M.ordered_iff_rows a _ hh).mp (hs (σ i)) h he
      rw [M.row_part30 a σ u h (σ i) (fun n hn => hσ n i (hn.trans hi.symm))] at hb
      exact hb
    push Not at hi
    simp only [row,if_neg (hi _),Finset.sum_const_zero]
    exact (tendsto_const_nhds (x := (0:Space25)) (f := (atTop : Filter ℕ))).cauchySeq
  intro ho c
  apply (M.ordered_iff_rows a _ hh).mpr
  intro h he
  by_cases hi : ∃ i, M.hub i = h ∧ σ i = c
  · obtain ⟨i,hi,he'⟩ := hi
    rw [M.row_part30 a σ u h c (fun n hn => (hσ n i (hn.trans hi.symm)).trans he')]
    exact (M.ordered_iff_rows a u hh).mp ho h he
  push Not at hi
  rw [M.row_part30_zero a σ u h c hi]
  simp only [Finset.sum_const_zero]
  exact (tendsto_const_nhds (x := (0:Space25)) (f := (atTop : Filter ℕ))).cauchySeq

theorem multi_front_zero30 (x : Space25) (n : ℕ) :
    (M.multi30 σ u hu).front (base25 0) n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply,ih]
    change turn25 (M.hub n) (M.leaf n) ((ripple25 (σ n) (u n)).val (base25 0)) x = x
    simp [base25,ripple25,turn25_one]

theorem multi_bottom_zero30 (x : Space25) : (M.multi30 σ u hu).bottom (base25 0) x = x := by
  have ht : (M.multi30 σ u hu).top (base25 0) x = x := by
    refine tendsto_nhds_unique ((M.multi30 σ u hu).front_apply_lim (base25 0) x)
      (tendsto_const_nhds.congr' ?_)
    exact Eventually.of_forall fun n => (M.multi_front_zero30 σ u hu x n).symm
  have hb := (M.multi30 σ u hu).bottom_top (base25 0) x
  rwa [ht] at hb

theorem multi_jet_next30 (ω : Frequency d) (x : Space25) (v : ℕ → ℂ) (n k : ℕ) :
    (M.multi30 σ u hu).jet ω (base25 0) x v (n+1) k =
    (M.multi30 σ u hu).jet ω (base25 0) x v n k +
      symbol (u n * ω (σ n)) * avg25 (M.hub n) (M.leaf n) x * beam25 (M.hub n) (M.leaf n) k := by
  rw [Train26.jet,M.multi_front_zero30]
  simp [multi30,Mask25.push,push25,Link25.coeff,ripple25,base25]

theorem multi_column30 (c : Fin d) (i : ℕ) (hc : ∀ n, M.hub n = i → σ n = c)
    (hl : ∀ n, M.leaf n ≠ i) (ω : Frequency d) (G : Lin25 d) (m : Fin 2) :
    (M.multi30 σ u hu).change ω G 0 m (atom25 i) =
      (M.train c u hu).change ω G 0 m (atom25 i) := by
  have he (v : ℕ → ℂ) (n k : ℕ) :
      (M.multi30 σ u hu).jet ω (base25 0) (atom25 i) v n k =
      (M.train c u hu).jet ω (base25 0) (atom25 i) v n k := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [M.multi_jet_next30,M.jet_zero_next,ih]
      by_cases h : M.hub n = i
      · rw [hc n h]
      rw [avg25,atom25,lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ (hl n),
        add_zero,zero_div,mul_zero,mul_zero,zero_mul]
  funext k
  simp only [Train26.change,M.multi_bottom_zero30,M.bottom_zero,Train26.velocity,he]

end Mesh29
namespace TwoAngles

def quadDir30 (n : ℕ) : Fin 2 := ⟨n%2,Nat.mod_lt _ (by decide)⟩

theorem quadDir30_hub (n : ℕ) (j : Fin 2) (e : quad29.hub n = start25 j) :
    quadDir30 n = j := Fin.ext (duo29_start_inj e)

theorem quad30_split (u : ℕ → ℝ) :
    quad29.Split30 levels25 quadDir30 u ↔ quad29.Ordered levels25 u :=
  quad29.split30_hubs levels25 quadDir30 u quad29_centres
    (fun _ _ e => Fin.ext (duo29_start_inj e))

variable {r s : ℝ}

def quartetTrain30 (r : ℝ) (hs : 0 < s) :=
  quad29.multi30 quadDir30 (quartet29 r s) (quartet29_sum r (show -2 < s by linarith))

theorem quartet30_split (r : ℝ) (hs : 0 < s) :
    quad29.Split30 levels25 quadDir30 (quartet29 r s) :=
  (quad30_split _).mpr (quartet29_ordered r hs)

theorem quartet30_split_iff (hr : r ≠ 0) (s : ℝ) :
    quad29.Split30 levels25 quadDir30 (quartet29 r s) ↔ 0 < s :=
  (quad30_split _).trans (quartet29_ordered_iff hr s)

theorem quartet30_not_local (r : ℝ) (hs : 0 < s) : ¬(quartetTrain30 r hs).Local :=
  quad29_not_local (0 : Fin 2) _ (quartet29_sum r (show -2 < s by linarith))

theorem quartet30_crest (r : ℝ) (hs : 0 < s) (n : ℕ) :
    (quartetTrain30 r hs).stepOp (crest26 2) n =
      (quartetTrain29 0 r hs).stepOp (crest26 2) n := by
  apply ContinuousLinearMap.ext
  intro x
  rw [quartetTrain29,quad29_step,Train26.stepOp,Mask25.clm_apply]
  change turn25 _ _ ((ripple25 (quadDir30 n) (quartet29 r s n)).val
    (fun _ => Circle.exp (Real.pi/2))) x = _
  rw [ripple25_quarter]

theorem quartet30_noncommute (hr : r ≠ 0) (hs : 0 < s) :
    let T := quartetTrain30 r hs
    ∀ᶠ k in atTop, ¬Commute (T.stepOp (crest26 2) (4*k)) (T.stepOp (crest26 2) (4*k+1)) := by
  dsimp only
  simp only [quartet30_crest]
  exact quartet29_noncommute (0 : Fin 2) hr hs

theorem quartet30_entry (r : ℝ) (hs : 0 < s) (ω : Frequency 2) (h l : ℝ) (m j : Fin 2) (k : ℕ) :
    (quartetTrain30 r hs).generator ω levels25 drive23 h l 0 m (atom25 (start25 j))
      (highSpokes27.leaf k) = symbol (midAmp28 r k * ω j) := by
  have he := quad29.multi_column30 quadDir30 _ (quartet29_sum r (show -2 < s by linarith))
    j (start25 j) (fun n => quadDir30_hub n j) (fun n => (duo29_sep j (n/4)).symm)
    ω (source25 levels25 drive23 (blocks25 h l)) m
  rw [quartetTrain30,Train26.generator,he]
  exact quartet29_entry j r hs ω h l m j k j.isLt

theorem quartet30_nonzero (hr : r ≠ 0) (hs : 0 < s) (ω : Frequency 2)
    (h l : ℝ) (m j : Fin 2) (k : ℕ) (hw : ω j ≠ 0) :
    (quartetTrain30 r hs).generator ω levels25 drive23 h l 0 m (atom25 (start25 j))
      (highSpokes27.leaf k) ≠ 0 := by
  rw [quartet30_entry]
  exact symbol_ne_zero (abs_pos.mpr (mul_ne_zero
    (div_ne_zero (div_ne_zero hr (by positivity)) (highGap27_pos k).ne' : midAmp28 r k ≠ 0)
    hw)) le_rfl

theorem quartet30_not_sparse (hr : r ≠ 0) (hs : 0 < s) (ω : Frequency 2)
    (h l : ℝ) (hw : ω 0 ≠ 0) :
    ¬Column27 ((quartetTrain30 r hs).generator ω levels25 drive23 h l) := by
  intro hf
  obtain ⟨n,hn⟩ := ((hf 0 0 _ (atom27_sparse (start25 0))).off highSpokes27).exists
  exact quartet30_nonzero hr hs ω h l 0 0 n hw hn

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMMulti.QuadPoint -/
section

/-! For the quartet only one direction has to be active for sharpness.
The other coordinate may be exactly flat. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {r s : ℝ}

theorem quad30_weight_at (u : ℕ → ℝ) (p : Ang25 2) (n : ℕ) :
    quad29.weight levels25 (at30 quadDir30 u p) n =
      quad29.weight levels25 u n * (p (quadDir30 n) : ℂ).im := by
  rw [Mesh29.weight,Mesh29.weight,at30,mul_assoc]

theorem quad30_ordered_at (u : ℕ → ℝ) (p : Ang25 2) (ho : quad29.Ordered levels25 u) :
    quad29.Ordered levels25 (at30 quadDir30 u p) := by
  apply (quad29.ordered_iff_rows levels25 _ quad29_centres).mpr
  intro h he
  obtain ⟨j,hj⟩ : ∃ j : Fin 2, h = start25 j := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with he|he
    · exact ⟨0,he⟩
    exact ⟨1,he⟩
  let z : ℂ := (p j : ℂ).im
  have hh (n : ℕ) : quad29.row levels25 (at30 quadDir30 u p) h n =
      z • quad29.row levels25 u h n := by
    by_cases e : quad29.hub n = h
    · rw [Mesh29.row,if_pos e,Mesh29.row,if_pos e,quad30_weight_at,
        quadDir30_hub n j (e.trans hj),Complex.ofReal_mul,mul_comm,smul_smul]
    rw [Mesh29.row,if_neg e,Mesh29.row,if_neg e,smul_zero]
  simp only [hh,← Finset.smul_sum]
  exact (((quad29.ordered_iff_rows levels25 u quad29_centres).mp ho h he).tendsto_limUnder.const_smul z).cauchySeq

theorem quartet30_front_cost (r s : ℝ) (p : Ang25 2) (j : Fin 2) (k : ℕ) :
    |quad29.weight levels25 (at30 quadDir30 (quartet29 r s) p) (4*k+j)| =
      |r * (p j : ℂ).im| / ((k:ℝ)+1)^s + |r * (p j : ℂ).im| / ((k:ℝ)+1) := by
  have he : quadDir30 (4*k+j) = j := Fin.ext (show (4*k+j)%2 = j by omega)
  have ha : quad29.weight levels25 (quartet29 r s) (4*k+j) =
      quad29.weight levels25 (quartet29 r s) (4*k) := by
    simp only [Mesh29.weight,quad29_gap,quartet29,Pi.add_apply,echoPart29,kept29,
      show (4*k+j)/2 = 4*k/2 by omega,show (4*k+j)/4 = 4*k/4 by omega]
  rw [quad30_weight_at,abs_mul,he,ha,quartet29_front_cost,abs_mul]
  ring

theorem quartet30_ordered_at_iff (hr : r ≠ 0) (s : ℝ) (p : Ang25 2)
    (hp : ∃ j, (p j : ℂ).im ≠ 0) :
    quad29.Ordered levels25 (at30 quadDir30 (quartet29 r s) p) ↔ 0 < s := by
  refine ⟨fun h => ?_,fun hs => quad30_ordered_at _ p (quartet29_ordered r hs)⟩
  by_contra! hs
  obtain ⟨j,hj⟩ := hp
  let v := r * (p j : ℂ).im
  have hv : v ≠ 0 := mul_ne_zero hr hj
  obtain ⟨N,hN⟩ := (Metric.cauchySeq_iff.mp h) |v| (abs_pos.mpr hv)
  have he := hN (4*N+j+1) (by omega) (4*N+j) (by omega)
  rw [dist_eq_norm,Finset.sum_range_succ,add_sub_cancel_left] at he
  have hh := (quad29.weight_le levels25 _ (4*N+j)).trans_lt he
  rw [quartet30_front_cost] at hh
  have h₀ : ((N:ℝ)+1)^s ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by simp) hs
  have h₁ : |v| ≤ |v| / ((N:ℝ)+1)^s :=
    (le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right (abs_nonneg _) h₀)
  exact hh.not_ge (h₁.trans (le_add_of_nonneg_right (by positivity)))

theorem quartet30_sum_at_iff (hr : r ≠ 0) (s : ℝ) (p : Ang25 2)
    (hp : ∃ j, (p j : ℂ).im ≠ 0) :
    Summable (quad29.term levels25 (at30 quadDir30 (quartet29 r s) p)) ↔ 1/2 < s := by
  rw [quad29.summable_iff_square levels25 _ quad29_centres quad29_twice]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := hp
    apply (powerAmp28_square_iff (mul_ne_zero hr hj) s).mp
    simp only [Square28,highGap27_exact,powerAmp28_cost]
    apply (h.comp_injective (show Function.Injective (fun k : ℕ => 4*k+j) by
      intro a b he
      dsimp only at he
      omega)).of_nonneg_of_le (fun _ => sq_nonneg _)
    intro k
    rw [Function.comp_apply,← sq_abs (quad29.weight levels25 (at30 quadDir30 (quartet29 r s) p) (4*k+j)),
      quartet30_front_cost r s p j k]
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2
  intro hs
  have ht := quad29.square_of_summable levels25 _ quad29_centres ((quartet29_sum_iff hr s).mpr hs)
  apply ht.of_nonneg_of_le (fun _ => sq_nonneg _)
  intro n
  rw [quad30_weight_at,mul_pow]
  apply mul_le_of_le_one_right (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _))

theorem quartet30_never_abs_at (hr : r ≠ 0) (s : ℝ) (p : Ang25 2)
    (hp : ∃ j, (p j : ℂ).im ≠ 0) :
    ¬Summable (fun n => |quad29.weight levels25 (at30 quadDir30 (quartet29 r s) p) n|) := by
  intro h
  obtain ⟨j,hj⟩ := hp
  apply midAmp28_not_abs (mul_ne_zero hr hj)
  apply (h.comp_injective (show Function.Injective (fun k : ℕ => 4*k+j) by
    intro a b he
    dsimp only at he
    omega)).of_nonneg_of_le
  · intro k
    rw [midAmp28_cost]
    positivity
  intro k
  rw [Function.comp_apply,quartet30_front_cost,midAmp28_cost]
  exact le_add_of_nonneg_left (by positivity)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMulti.Summability -/
section

/-! Joint unconditional convergence has no loss when directions are split.
The fixed product is kept throughout. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}
namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (σ : ℕ → Fin d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d)
variable (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((M.multi30 σ u hu).link n) a ω (C n))
include hc

theorem all_sum30 :
    (∀ p, Summable (fun i => routed28 (M.multi30 σ u hu) C i p)) ↔
      Summable (M.term a u) := by
  simp only [M.summable30 a σ u hu ω C hc]
  constructor
  · intro h
    simpa only [at30_crest] using h (crest26 d)
  intro h p
  have ht (j : Fin d) : Summable (M.term a (part30 σ u j)) := by
    apply (h.indicator {i | σ i = j}).congr
    intro i
    by_cases hi : σ i = j <;> simp [Set.indicator,term,weight,part30,hi]
  apply (summable_sum (s := Finset.univ) (fun j _ =>
    (ht j).const_smul ((p j : ℂ).im : ℂ))).congr
  intro i
  rw [Finset.sum_eq_single (σ i)]
  · simp only [term,weight,at30,part30,if_true,Complex.ofReal_mul,smul_smul]
    congr 1
    ring
  · intro j _ hj
    simp [term,weight,part30,Ne.symm hj]
  · simp

theorem mass30 {H : Finset ℕ} (hh : M.Centres H) :
    (∀ p, Summable (fun i => routed28 (M.multi30 σ u hu) C i p)) ↔ M.Mass a u H :=
  (M.all_sum30 a σ u hu ω C hc).trans (M.summable_iff_mass a u hh hu)

theorem all_abs30 :
    (∀ p, Summable (fun i => ‖routed28 (M.multi30 σ u hu) C i p‖)) ↔
      Summable (fun i => |M.weight a u i|) := by
  simp only [M.abs30 a σ u hu ω C hc]
  constructor
  · intro h
    simpa only [at30_crest] using h (crest26 d)
  intro h p
  apply h.of_nonneg_of_le (fun _ => abs_nonneg _)
  intro i
  rw [weight,weight,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (at30_le σ u p i) (abs_nonneg _)

omit hc in
theorem absolute30 :
    Nonempty (Control27 (M.multi30 σ u hu) a ω) ↔ Summable (fun i => |M.weight a u i|) := by
  constructor
  · rintro ⟨H⟩
    apply (M.all_abs30 a σ u hu ω H.C H.defect).mp
    intro p
    simp only [routed28,Train26.wrap28_norm]
    exact H.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => H.bound i _)
  intro h
  refine (tame27_ripple _ a ω (fun n => |a (M.hub n) - a (M.leaf n)|)
    (fun _ => abs_nonneg _) (fun _ => le_rfl) ?_ σ u hu (fun _ => rfl)).control
  simpa only [weight,abs_mul,multi30] using h

end Mesh29
namespace TwoAngles
variable {r s : ℝ}

theorem quartet30_classification (hr : r ≠ 0) (hs : -2 < s)
    (ω : Frequency 2) (C : ℕ → Ang25 2 → Op26)
    (hc : ∀ n, Defect27 ((quad29.multi30 quadDir30 _ (quartet29_sum r hs)).link n) levels25 ω (C n))
    (p : Ang25 2) (hp : ∃ j, (p j : ℂ).im ≠ 0) (B : Op26) :
    let T := quad29.multi30 quadDir30 _ (quartet29_sum r hs)
    ((∃ R, Tendsto (fun n => prefixRem28 T C n p B) atTop (𝓝 R)) ↔ 0 < s) ∧
    (Summable (fun i => routed28 T C i p) ↔ 1/2 < s) ∧
    ¬Summable (fun i => ‖routed28 T C i p‖) := by
  have hu := quartet29_sum r hs
  exact ⟨(quad29.prefix30 levels25 quadDir30 _ hu ω C hc p B).trans
      (quartet30_ordered_at_iff hr s p hp),
    (quad29.summable30 levels25 quadDir30 _ hu ω C hc p).trans
      (quartet30_sum_at_iff hr s p hp),
    mt (quad29.abs30 levels25 quadDir30 _ hu ω C hc p).mp (quartet30_never_abs_at hr s p hp)⟩

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMMulti.Diagonal -/
section

/-! Two opposite visits to each leaf. Changing just the angular coordinate
of every second visit makes the exact convergence locus a sine diagonal. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {r s : ℝ}

def alternate30 (n : ℕ) : Fin 2 := if n%2 = 1 then 1 else 0

theorem alternate30_even (k : ℕ) : alternate30 (2*k) = 0 := by
  simp [alternate30]

theorem alternate30_odd (k : ℕ) : alternate30 (2*k+1) = 1 := by
  simp [alternate30,show (2*k+1)%2 = 1 by omega]

def diagonal30_term (r s : ℝ) (p : Ang25 2) :=
  doubleMesh29.term levels25 (at30 alternate30 (doubleAmp29 r s true) p)

theorem diagonal30_coeff (r s : ℝ) (p : Ang25 2) (n : ℕ) :
    diagonal30_term r s p n =
      ((p (alternate30 n) : ℂ).im : ℂ) • doubleTerm29 r s true n := by
  simp only [diagonal30_term,doubleTerm29,Mesh29.term,Mesh29.weight,at30,
    Complex.ofReal_mul,smul_smul]
  congr 1
  ring

theorem diagonal30_even (r s : ℝ) (p : Ang25 2) (n : ℕ) :
    ∑ j ∈ Finset.range (2*n), diagonal30_term r s p j =
      (((p 0 : ℂ).im : ℂ) - ((p 1 : ℂ).im : ℂ)) •
        ∑ i ∈ Finset.range n, doubleTerm29 r s false (2*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      diagonal30_coeff,diagonal30_coeff,alternate30_even,alternate30_odd,
      doubleTerm29_even,doubleTerm29_odd,if_pos rfl,Finset.sum_range_succ,smul_add,
      sub_smul,sub_smul,smul_neg]
    abel

theorem diagonal30_escape (hr : r ≠ 0) (hs : s ≤ 1/2) (p : Ang25 2)
    (hp : (p 0 : ℂ).im ≠ (p 1 : ℂ).im) :
    Tendsto (fun n => ‖∑ j ∈ Finset.range (2*n), diagonal30_term r s p j‖) atTop atTop := by
  have hz := norm_pos_iff.mpr (sub_ne_zero.mpr
    (Complex.ofReal_injective.ne hp))
  simp only [diagonal30_even,norm_smul]
  rw [tendsto_atTop]
  intro b
  filter_upwards [(doubleTerm29_escape hr hs).eventually
    (eventually_ge_atTop (b/‖((p 0 : ℂ).im : ℂ) - ((p 1 : ℂ).im : ℂ)‖))] with n hn
  exact (div_le_iff₀' hz).mp hn

theorem diagonal30_iff (hr : r ≠ 0) (hs : 0 < s) (hs' : s ≤ 1/2) (p : Ang25 2) :
    doubleMesh29.Ordered levels25 (at30 alternate30 (doubleAmp29 r s true) p) ↔
      (p 0 : ℂ).im = (p 1 : ℂ).im := by
  constructor
  · intro h
    by_contra hp
    obtain ⟨R,_,hR⟩ := cauchySeq_bdd h
    obtain ⟨n,hn⟩ := ((diagonal30_escape hr hs' p hp).eventually (eventually_ge_atTop R)).exists
    have h' := hR (2*n) 0
    rw [Finset.range_zero,Finset.sum_empty,dist_zero_right] at h'
    exact hn.not_gt h'
  intro hp
  have ht (n : ℕ) : (p (alternate30 n) : ℂ).im = (p 1 : ℂ).im := by
    unfold alternate30
    split <;> first | exact hp | rfl
  change CauchySeq (fun n => ∑ j ∈ Finset.range n, diagonal30_term r s p j)
  simp only [diagonal30_coeff,ht,← Finset.smul_sum]
  exact ((echo29_ordered r hs).tendsto_limUnder.const_smul ((p 1 : ℂ).im : ℂ)).cauchySeq

theorem diagonal30_not_split (hr : r ≠ 0) (hs : 0 < s) (hs' : s ≤ 1/2) :
    ¬doubleMesh29.Split30 levels25 alternate30 (doubleAmp29 r s true) := by
  intro h
  have h₀ := h 0
  rw [← at30_axis,diagonal30_iff hr hs hs'] at h₀
  simp [axis30,Circle.coe_exp] at h₀

theorem diagonal30_crest (hr : r ≠ 0) (hs : 0 < s) (hs' : s ≤ 1/2) :
    doubleMesh29.Ordered levels25 (at30 alternate30 (doubleAmp29 r s true) (crest26 2)) ∧
    ¬doubleMesh29.Split30 levels25 alternate30 (doubleAmp29 r s true) := by
  rw [at30_crest]
  exact ⟨echo29_ordered r hs,diagonal30_not_split hr hs hs'⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMulti.DiagonalDomain -/
section

/-! At a fixed angle, the two successive rotations of a leaf collapse
exactly to a single rotation. The effective scale is the sine difference.
This identifies the maximal-domain obstruction on a specific test vector. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {r s : ℝ}

def diagonalTrain30 (r : ℝ) (hs : -2 < s) :=
  doubleMesh29.multi30 alternate30 (doubleAmp29 r s true) (doubleAmp29_sum r hs true)

def diagonalScale30 (r : ℝ) (p : Ang25 2) : ℝ := r * ((p 0 : ℂ).im - (p 1 : ℂ).im)

theorem diagonal30_step (r : ℝ) (hs : -2 < s) (p : Ang25 2) (k : ℕ) (x : Space25) :
    (diagonalTrain30 r hs).front p (k+1) x =
      turn25 (start25 0) (highSpokes27.leaf (k/2))
        (Circle.exp (doubleAmp29 r s true k * (p (alternate30 k) : ℂ).im))
        ((diagonalTrain30 r hs).front p k x) := rfl

theorem diagonal30_pair (r : ℝ) (hs : -2 < s) (p : Ang25 2) (k : ℕ) (x : Space25) :
    (diagonalTrain30 r hs).front p (2*(k+1)) x =
      turn25 (start25 0) (highSpokes27.leaf k)
        (Circle.exp (powerAmp28 (diagonalScale30 r p) s k))
        ((diagonalTrain30 r hs).front p (2*k) x) := by
  rw [Nat.mul_succ,diagonal30_step,diagonal30_step,alternate30_odd,alternate30_even]
  simp only [doubleAmp29,true_and,show (2*k+1)%2 = 1 by omega,show 2*k%2 = 0 by omega,
    show (2*k+1)/2 = k by omega,show 2*k/2 = k by omega,if_true,if_neg zero_ne_one]
  rw [turn25_mul (highSpokes27.sep k),← Circle.coe_mul,← Circle.exp_add]
  have h : -powerAmp28 r s k * (p 1 : ℂ).im + powerAmp28 r s k * (p 0 : ℂ).im =
      powerAmp28 (diagonalScale30 r p) s k := by
    unfold powerAmp28 diagonalScale30
    ring
  rw [h]

theorem diagonal30_front (r : ℝ) (hs : -2 < s) (p : Ang25 2) (k : ℕ) (x : Space25) :
    (diagonalTrain30 r hs).front p (2*k) x =
      (powerStar28 0 (diagonalScale30 r p) hs).front (crest26 2) k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [diagonal30_pair,ih,powerStar28,star27_front_step]

theorem diagonal30_top (r : ℝ) (hs : -2 < s) (p : Ang25 2) :
    (diagonalTrain30 r hs).top p =
      (powerStar28 0 (diagonalScale30 r p) hs).top (crest26 2) := by
  apply ContinuousLinearMap.ext
  intro x
  have h : Tendsto (fun k : ℕ => 2*k) atTop atTop :=
    tendsto_atTop_mono (f := fun n => n) (fun n => by omega) tendsto_id
  have he := ((diagonalTrain30 r hs).front_apply_lim p x).comp h
  simp only [Function.comp_def,diagonal30_front] at he
  exact tendsto_nhds_unique he ((powerStar28 0 (diagonalScale30 r p) hs).front_apply_lim (crest26 2) x)

theorem diagonal30_bottom (r : ℝ) (hs : -2 < s) (p : Ang25 2) :
    (diagonalTrain30 r hs).bottom p =
      (powerStar28 0 (diagonalScale30 r p) hs).bottom (crest26 2) := by
  apply ContinuousLinearMap.ext
  intro x
  have he := (diagonalTrain30 r hs).top_bottom p x
  rw [diagonal30_top] at he
  have h := congrArg ((powerStar28 0 (diagonalScale30 r p) hs).bottom (crest26 2)) he
  rwa [Train26.bottom_top] at h

theorem diagonal30_square (hr : r ≠ 0) (s : ℝ) (p : Ang25 2) :
    Square28 highSpokes27 levels25 (powerAmp28 (diagonalScale30 r p) s) ↔
      (p 0 : ℂ).im = (p 1 : ℂ).im ∨ 1/2 < s := by
  by_cases hp : (p 0 : ℂ).im = (p 1 : ℂ).im
  · simp [Square28,powerAmp28,diagonalScale30,hp]
  rw [or_iff_right hp]
  exact powerAmp28_square_iff (mul_ne_zero hr (sub_ne_zero.mpr hp)) s

theorem diagonal30_domain (hr : r ≠ 0) (hs : -2 < s) (p : Ang25 2) :
    (∀ x, InDom27 levels25 x → InDom27 levels25 ((diagonalTrain30 r hs).top p x)) ↔
      (p 0 : ℂ).im = (p 1 : ℂ).im ∨ 1/2 < s := by
  rw [diagonal30_top,powerStar28,star28_domain_iff,or_iff_right
    (show (crest26 2 0 : ℂ).im ≠ 0 by simp [crest26,Circle.coe_exp])]
  exact diagonal30_square hr s p

theorem diagonal30_hub (hr : r ≠ 0) (hs : -2 < s) (p : Ang25 2) :
    InDom27 levels25 ((diagonalTrain30 r hs).bottom p (atom25 (start25 0))) ↔
      (p 0 : ℂ).im = (p 1 : ℂ).im ∨ 1/2 < s := by
  rw [diagonal30_bottom,powerStar28,star28_inverse_test _ _ _ _ _ _
    (show (crest26 2 0 : ℂ).im ≠ 0 by simp [crest26,Circle.coe_exp])]
  exact diagonal30_square hr s p

theorem diagonal30_vector_escape (hr : r ≠ 0) (hs : -2 < s) (hs' : s ≤ 1/2)
    (p : Ang25 2) (hp : (p 0 : ℂ).im ≠ (p 1 : ℂ).im)
    (ω : Frequency 2) (C : ℕ → Ang25 2 → Op26)
    (hc : ∀ n, Defect27 ((diagonalTrain30 r hs).link n) levels25 ω (C n)) (B : Op26) :
    Tendsto (fun n => ‖prefixRem28 (diagonalTrain30 r hs) C n p B (atom25 (start25 0))‖)
      atTop atTop := by
  have he := mt (diagonal30_hub hr hs p).mp (not_or.mpr ⟨hp,not_lt_of_ge hs'⟩)
  have hz : Tame27 (diagonalTrain30 r hs) (fun _ => 0) ω := by
    apply tame27_ripple _ _ _ (fun _ => 0) (fun _ => le_rfl) _ _ alternate30 _
      (doubleAmp29_sum r hs true) (fun _ => rfl)
    · intro n
      change |(0:ℝ) - 0| ≤ 0
      simp
    · simp
  exact vector28_escape C hc hz.regular28.1.some p B _ (hub_atom28 _) he

end KAMDrift.MatrixNF.TwoAngles

end
end
