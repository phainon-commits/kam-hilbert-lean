import Energy33

/- KAMShared.Basic -/
section

/-! One directed edge per step, with no restriction on the number of vertices. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ : ℝ}

structure Mesh34 (L : Layers32 d ρ) (M : Mesh29) : Prop where
  mask : ∀ n, L.mask n = Mask25.pair (M.hub n) (M.leaf n) (M.sep n)

def gap34 (M : Mesh29) (a : ℕ → ℝ) (n : ℕ) : ℝ := |a (M.hub n) - a (M.leaf n)|

def energy34 (L : Layers32 d ρ) (M : Mesh29) (a : ℕ → ℝ) (n : ℕ) :=
  (gap34 M a n * L.b n)^2

def square34 (M : Mesh29) (a α : ℕ → ℝ) := Summable fun n => (gap34 M a n * |α n|)^2

def bareCost34 (L : Layers32 d ρ) (M : Mesh29) (a : ℕ → ℝ) (m : ℕ)
    (Ω : Frequency d) (σ : ℝ) (n : ℕ) :=
  Real.exp L.A * (Real.sqrt ((m:ℝ) * tail28 (energy34 L M a) n) / 2 + tail28 (rateCost33 L Ω σ) n)

theorem bareCost34_zero (L : Layers32 d ρ) (M : Mesh29) (a : ℕ → ℝ) (m : ℕ)
    (Ω : Frequency d) (σ : ℝ) (he : Summable (energy34 L M a)) :
    Tendsto (bareCost34 L M a m Ω σ) atTop (𝓝 0) := by
  have hr : Summable (rateCost33 L Ω σ) := (L.summable.mul_right ‖Ω‖).div_const _
  unfold bareCost34
  simpa only [mul_zero,Real.sqrt_zero,zero_div,zero_add] using
    (((((tail28_zero he).const_mul (m:ℝ)).sqrt).div_const 2).add (tail28_zero hr)).const_mul (Real.exp L.A)

end KAMDrift.MatrixNF

end
end

/- KAMShared.Observation -/
section

/-! Freezing a single angle leaves an absolutely summable difference due
only to phase velocities.  The remaining real series is characterized by
ordered edge convergence, without finite-centre or incidence assumptions. -/
noncomputable section
namespace KAMDrift.MatrixNF.Mesh34
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ : ℝ} {L : Layers32 d ρ} {S : Mesh29}
  (h : Mesh34 L S) (q : Ang25 d)
include h

theorem freeze (c : Fin d) :
    let T := S.train c (value33 L q) (value33_sum L q)
    L.train.top q = T.top (crest26 d) ∧ L.train.bottom q = T.bottom (crest26 d) := by
  let T := S.train c (value33 L q) (value33_sum L q)
  have he (n : ℕ) : L.train.front q n = T.front (crest26 d) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Train26.front,Train26.front,ih]
      have hm : (L.train.link n).mask = Mask25.pair (S.hub n) (S.leaf n) (S.sep n) :=
        h.mask n
      have hp : (L.train.link n).phase.val q = Circle.exp (value33 L q n) := rfl
      rw [hm,hp]
      simp only [T,Mesh29.train,ripple25,crest26,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,
        Real.sin_pi_div_two,mul_one]
  have hf : L.train.top q = T.top (crest26 d) :=
    tendsto_nhds_unique (L.train.front_lim q)
      ((T.front_lim _).congr' (Eventually.of_forall fun n => (he n).symm))
  refine ⟨hf,ContinuousLinearMap.ext fun x => ?_⟩
  calc
    _ = T.bottom (crest26 d) (T.top (crest26 d) (L.train.bottom q x)) :=
      (T.bottom_top _ _).symm
    _ = _ := by rw [← hf,L.train.top_bottom]

variable (a : ℕ → ℝ) (Ω : Frequency d) {C : ℕ → Ang25 d → Op26}
  (hc : ∀ n, Defect27 (L.train.link n) a Ω (C n)) (c : Fin d)
include hc c

theorem frozen_diff {D : ℕ → Ang25 d → Op26}
    (hd : ∀ n, Defect27 ((S.train c (value33 L q) (value33_sum L q)).link n) a 0 (D n))
    (n : ℕ) : ‖C n q - D n (crest26 d)‖ ≤ L.b n * ‖Ω‖ / ρ := by
  let M := L.mask n
  let T := S.train c (value33 L q) (value33_sum L q)
  have hm : (T.link n).mask = M := (h.mask n).symm
  have hg : Gap27 M a (gap34 S a n) := by
    unfold M
    rw [h.mask]
    exact le_rfl
  let A := diagOp23 (fun i => a i - a (M.peer27 i)) (hg.diff (abs_nonneg _))
  have hA : Diag23 A (fun i => a i - a (M.peer27 i)) := diagOp23_diag _ _
  have hA' : Diag23 A (fun i => a i - a ((T.link n).mask.peer27 i)) := by
    rw [hm]
    exact hA
  have he : C n = fun p => M.drift27 A (Circle.exp (value33 L p n))
      ((L.signal n).rate Ω p) :=
    (hc n).unique fun p => M.drift27_identity a A hA _ _
  have hf : D n = fun p => (T.link n).mask.drift27 A ((T.link n).phase.val p)
      ((T.link n).phase.rate 0 p) :=
    (hd n).unique fun p => (T.link n).mask.drift27_identity a A hA' _ _
  have hv : (T.link n).phase.val (crest26 d) = Circle.exp (value33 L q n) := by
    simp [T,Mesh29.train,ripple25,crest26,Circle.coe_exp]
  have hz : (T.link n).phase.rate 0 (crest26 d) = 0 := by
    simp [T,Mesh29.train,ripple25]
  have hp : ‖1-M.clm 0‖ ≤ 1 := by
    rw [norm_sub_rev]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [sub_apply,one_apply_eq_self,Mask25.clm_apply]
    simpa using M.close 0 x
  simp only [he,hf,hv,hz,hm]
  rw [Mask25.drift27,Mask25.drift27,add_sub_add_left_eq_sub]
  simp only [symbol,Complex.ofReal_zero,mul_zero,zero_mul,zero_smul,sub_zero,norm_smul,
    norm_mul,Complex.norm_I,Circle.norm_coe,one_mul,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hp).trans ((L.good n).rate_le L.pos Ω q)

theorem observation :
    CauchySeq (fun n => partial28 C n q) ↔ S.Ordered a (value33 L q) := by
  obtain ⟨D,_,hd⟩ := S.defects a c (value33 L q) (value33_sum L q) 0
  have he : Summable fun n => C n q - D n (crest26 d) :=
    ((L.summable.mul_right ‖Ω‖).div_const ρ).of_norm_bounded (h.frozen_diff q a Ω hc c hd)
  have hm : (crest26 d c : ℂ).im ≠ 0 := by simp [crest26,Circle.coe_exp]
  have hh := S.observation_iff a c (value33 L q) (value33_sum L q) 0 D hd (crest26 d)
  rw [or_iff_right hm] at hh
  rw [← hh]
  have ht := he.hasSum.tendsto_sum_nat
  simp only [Finset.sum_sub_distrib] at ht
  constructor
  · intro H
    have hd' := H.tendsto_limUnder.sub ht
    simp only [partial28,sub_sub_cancel] at hd'
    exact hd'.cauchySeq
  intro H
  have hd' := ht.add H.tendsto_limUnder
  simp only [partial28,sub_add_cancel] at hd'
  exact hd'.cauchySeq

theorem prefix_iff (B : Op26) :
    (∃ R, Tendsto (fun n => prefixRem28 L.train C n q B) atTop (𝓝 R)) ↔
      S.Ordered a (value33 L q) :=
  (L.train.prefix_iff29 C q B).trans (h.observation q a Ω hc c)

end KAMDrift.MatrixNF.Mesh34

end
end

/- KAMShared.Shift -/
section

/-! Bounds on complex bare sums of the true one-step defects. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {ρ σ : ℝ} {L : Layers32 d ρ} {S : Mesh29} {a : ℕ → ℝ}

namespace Mesh34
variable (h : Mesh34 L S)
include h

theorem gap (a : ℕ → ℝ) (n : ℕ) :
    Gap27 (L.mask n) a (gap34 S a n) := by
  rw [h.mask]
  exact le_rfl

def diag (a : ℕ → ℝ) (n : ℕ) : Op26 :=
  diagOp23 (fun k => a k - a ((L.mask n).peer27 k)) ((h.gap a n).diff (abs_nonneg _))

theorem diag_spec (a : ℕ → ℝ) (n : ℕ) :
    Diag23 (h.diag a n) (fun k => a k - a ((L.mask n).peer27 k)) :=
  diagOp23_diag _ _

def correction (a : ℕ → ℝ) (Ω : Frequency d) (n : ℕ) (z : Point d) : Op26 :=
  (L.mask n).drift32 (h.diag a n) (L.F n z) ((L.signal n).vel Ω z)

def coeff (a : ℕ → ℝ) (n : ℕ) (z : ℂ) := (z-1)/2 * symbol (a (S.hub n) - a (S.leaf n))

omit h in
theorem coeff_norm (S : Mesh29) (a : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    ‖coeff (S := S) a n z‖ = ‖z - 1‖ / 2 * gap34 S a n := by
  rw [coeff,norm_mul,norm_div,Complex.norm_ofNat,norm_symbol,gap34]


theorem swing (a : ℕ → ℝ) (n : ℕ) (z : ℂ) :
    (L.mask n).swing33 (h.diag a n) z =
      coeff (S := S) a n z • edge29 (S.hub n) (S.leaf n) := by
  let D := h.diag a n
  have hd := h.diag_spec a n
  change Diag23 D (fun k => a k - a ((L.mask n).peer27 k)) at hd
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  change ((z-1)/2 * Complex.I) * D (parPerm25 (L.mask n).peer27 (L.mask n).peer27_inv x) k =
    coeff (S := S) a n z * (x (S.leaf n) * atom25 (S.hub n) k -
      x (S.hub n) * atom25 (S.leaf n) k)
  rw [hd,parPerm25_apply,h.mask]
  simp only [Mask25.peer27,coeff,atom25,symbol,Complex.ofReal_sub]
  by_cases hk : k = S.hub n
  · rw [hk,Equiv.swap_apply_left,lp.single_apply_self,lp.single_apply_ne _ _ _ (S.sep n)]
    ring
  by_cases hj : k = S.leaf n
  · rw [hj,Equiv.swap_apply_right,lp.single_apply_self,lp.single_apply_ne _ _ _ (S.sep n).symm]
    ring
  rw [Equiv.swap_apply_of_ne_of_ne hk hj,lp.single_apply_ne _ _ _ hk,
    lp.single_apply_ne _ _ _ hj]
  ring


theorem defects (a : ℕ → ℝ) (Ω : Frequency d) :
    ∃ C : ℕ → Ang25 d → Op26, ∀ n, Defect27 (L.train.link n) a Ω (C n) := by
  exact ⟨fun n p => (L.mask n).drift27 (h.diag a n)
    (Circle.exp ((L.signal n).val p)) ((L.signal n).rate Ω p),
    fun n _ => (L.mask n).drift27_identity a _ (h.diag_spec a n) _ _⟩

end Mesh34
end KAMDrift.MatrixNF

end
end

/- KAMShared.Edge -/
section

/-! A multiplicity-weighted estimate for complex skew edge sums.
The supports of hubs and leaves need not be disjoint or finite. -/
noncomputable section
namespace KAMDrift.MatrixNF.Mesh29
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped InnerProductSpace ComplexConjugate
variable (M : Mesh29) {m : ℕ}

/-- Counts both orientations together. -/
def PairBound34 (m : ℕ) : Prop :=
  ∀ (s : Finset ℕ) (h k : ℕ),
    (s.filter (fun i => M.hub i = h ∧ M.leaf i = k)).card +
    (s.filter (fun i => M.hub i = k ∧ M.leaf i = h)).card ≤ m

theorem pairBound34_of_directed (hm : M.Multiplicity m) : M.PairBound34 (2*m) := by
  intro s h k
  rw [two_mul]
  exact Nat.add_le_add (hm s h k) (hm s k h)

theorem pairBound34_of_centres {H : Finset ℕ} (hc : M.Centres H) (hm : M.Multiplicity m) :
    M.PairBound34 m := by
  intro s h k
  by_cases hh : h ∈ H
  · have he : s.filter (fun i => M.hub i = k ∧ M.leaf i = h) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun i _ hi => hc.2 i ?_
      rwa [hi.2]
    rw [he,Finset.card_empty,add_zero]
    exact hm s h k
  have he : s.filter (fun i => M.hub i = h ∧ M.leaf i = k) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun i _ hi => hh ?_
    rw [← hi.1]
    exact hc.1 i
  rw [he,Finset.card_empty,zero_add]
  exact hm s k h

private theorem edge34_inner (x y : Space25) (h k : ℕ) :
    ⟪edge29 h k x,y⟫_ℂ = conj (x k) * y h - conj (x h) * y k := by
  rw [edge29_apply,inner_sub_left,inner_smul_left,inner_smul_left,atom25,atom25,
    lp.inner_single_left,lp.inner_single_left]
  change conj (x k) * (y h * star (1:ℂ)) - conj (x h) * (y k * star (1:ℂ)) = _
  rw [star_one,mul_one,mul_one]

private theorem edge34_cross (x y : Space25) (h k : ℕ) :
    ‖⟪edge29 h k x,y⟫_ℂ‖^2 =
    ‖x k‖^2 * ‖y h‖^2 + ‖x h‖^2 * ‖y k‖^2 -
      2 * ((x k * y k).re * (x h * y h).re + (x k * y k).im * (x h * y h).im) := by
  rw [edge34_inner]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

private theorem edge34_prod (t : Finset ℕ) (a b : ℕ → ℝ) :
    (∑ h ∈ t, ∑ k ∈ t, a k * b h) = (∑ k ∈ t, a k) * ∑ h ∈ t, b h := by
  simp only [← Finset.sum_mul,← Finset.mul_sum]

theorem edge34_area (t : Finset ℕ) (x y : Space25) :
    (∑ h ∈ t, ∑ k ∈ t, ‖⟪edge29 h k x,y⟫_ℂ‖^2) ≤ 2 * (‖x‖^2 * ‖y‖^2) := by
  have hX := lp.sum_rpow_le_norm_rpow (by norm_num) x t
  have hY := lp.sum_rpow_le_norm_rpow (by norm_num) y t
  norm_num at hX hY
  have hb := mul_le_mul hX hY (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  let r (i : ℕ) := (x i * y i).re
  let v (i : ℕ) := (x i * y i).im
  have he (h k : ℕ) : ‖⟪edge29 h k x,y⟫_ℂ‖^2 =
      ‖x k‖^2 * ‖y h‖^2 + ‖y k‖^2 * ‖x h‖^2 -
        2 * (r k * r h + v k * v h) := by
    rw [edge34_cross,mul_comm (‖x h‖^2)]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [edge34_prod t (fun k => ‖x k‖^2) (fun h => ‖y h‖^2),
    edge34_prod t (fun k => ‖y k‖^2) (fun h => ‖x h‖^2),edge34_prod t r r,
    edge34_prod t v v]
  nlinarith only [hb,sq_nonneg (∑ i ∈ t, r i),sq_nonneg (∑ i ∈ t, v i)]

private theorem edge34_group (s t : Finset ℕ) (ha : ∀ i ∈ s, M.hub i ∈ t)
    (hb : ∀ i ∈ s, M.leaf i ∈ t) (f : ℕ → ℕ → ℝ) :
    (∑ h ∈ t, ∑ k ∈ t,
      ((s.filter (fun i => M.hub i = h ∧ M.leaf i = k)).card:ℝ) * f h k) =
    ∑ i ∈ s, f (M.hub i) (M.leaf i) := by
  let g i := f (M.hub i) (M.leaf i)
  have hh (h k : ℕ) :
      ((s.filter (fun i => M.hub i = h ∧ M.leaf i = k)).card:ℝ) * f h k =
      ∑ i ∈ (s.filter (fun i => M.hub i = h)).filter (fun i => M.leaf i = k), g i := by
    rw [Finset.filter_filter,← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨_,hu,hv⟩ := Finset.mem_filter.mp hi
    rw [← hu,← hv]
  have hk (h : ℕ) :
      (∑ k ∈ t, ∑ i ∈ (s.filter (fun i => M.hub i = h)).filter (fun i => M.leaf i = k), g i)
      = ∑ i ∈ s.filter (fun i => M.hub i = h), g i :=
    Finset.sum_fiberwise_of_maps_to (g := M.leaf)
      (fun i hi => hb i (Finset.mem_filter.mp hi).1) g
  simp only [hh,hk]
  exact Finset.sum_fiberwise_of_maps_to (g := M.hub) ha g

theorem edge34_pairing (hm : M.PairBound34 m) (s : Finset ℕ) (x y : Space25) :
    (∑ i ∈ s, ‖⟪edge29 (M.hub i) (M.leaf i) x,y⟫_ℂ‖^2) ≤
      m * (‖x‖^2 * ‖y‖^2) := by
  let t := s.image M.hub ∪ s.image M.leaf
  let f (h k : ℕ) := ‖⟪edge29 h k x,y⟫_ℂ‖^2
  let b (h k : ℕ) := (s.filter fun i => M.hub i = h ∧ M.leaf i = k).card
  have hs (h k : ℕ) : f h k = f k h := by
    unfold f
    rw [edge34_inner,edge34_inner,norm_sub_rev]
  have hg : (∑ h ∈ t, ∑ k ∈ t, (b h k:ℝ) * f h k) =
      ∑ i ∈ s, f (M.hub i) (M.leaf i) :=
    M.edge34_group s t (fun _ hi => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
      (fun _ hi => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)) f
  have hg' : (∑ h ∈ t, ∑ k ∈ t, (b k h:ℝ) * f h k) =
      ∑ i ∈ s, f (M.hub i) (M.leaf i) := by
    rw [Finset.sum_comm,← hg]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun h _ => by rw [hs]
  have hb : (∑ h ∈ t, ∑ k ∈ t, ((b h k:ℝ) + b k h) * f h k) ≤
      m * (2 * (‖x‖^2 * ‖y‖^2)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (edge34_area t x y) (Nat.cast_nonneg m))
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast hm s h k
  simp only [add_mul,Finset.sum_add_distrib,hg,hg'] at hb
  change (∑ i ∈ s, f (M.hub i) (M.leaf i)) ≤ _
  linarith only [hb]

theorem edge34_unordered (hm : M.PairBound34 m) (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖∑ i ∈ s, c i • edge29 (M.hub i) (M.leaf i)‖ ≤
      Real.sqrt ((m:ℝ) * ∑ i ∈ s, ‖c i‖^2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  let y : Space25 := (∑ i ∈ s, c i • edge29 (M.hub i) (M.leaf i)) x
  let f (i : ℕ) := ⟪edge29 (M.hub i) (M.leaf i) x,y⟫_ℂ
  have he : ⟪y,y⟫_ℂ = ∑ i ∈ s, conj (c i) * f i := by
    conv_lhs =>
      arg 2
      unfold y
      rw [sum_apply]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ => inner_smul_left _ _ _
  have hu : ‖y‖^2 ≤ ∑ i ∈ s, ‖c i‖ * ‖f i‖ := by
    have hi : ‖⟪y,y⟫_ℂ‖ = ‖y‖^2 := by
      rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
    rw [← hi,he]
    simpa only [norm_mul,Complex.norm_conj] using norm_sum_le s (fun i => conj (c i) * f i)
  have hv := ((pow_le_pow_left₀ (by positivity) hu 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)).trans
    (mul_le_mul_of_nonneg_left (M.edge34_pairing hm s x y)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  change ‖y‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  by_cases hy : ‖y‖ = 0
  · rw [hy,zero_pow (by decide : 2 ≠ 0)]
    positivity
  apply le_of_mul_le_mul_right _ (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)) 2)
  rw [← sq]
  exact hv.trans_eq (by ring)

theorem edge34_le (hm : M.Multiplicity m) (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖∑ i ∈ s, c i • edge29 (M.hub i) (M.leaf i)‖ ≤
      2 * Real.sqrt ((m:ℝ) * ∑ i ∈ s, ‖c i‖^2) := by
  apply (M.edge34_unordered (M.pairBound34_of_directed hm) s c).trans
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity),Nat.cast_mul,
    Nat.cast_ofNat]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end KAMDrift.MatrixNF.Mesh29

end
end

/- KAMShared.Control -/
section

/-! The endpoint count concerns unordered pairs. A vertex can participate
in infinitely many edges, and there is no bipartition assumption. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d t : ℕ} {ρ σ : ℝ} {L : Layers32 d ρ} {S : Mesh29} {a : ℕ → ℝ}

namespace Mesh34
variable (h : Mesh34 L S) (ht : S.PairBound34 t)
include h ht

theorem swing_bound (he : Summable (energy34 L S a)) {n m : ℕ} (hm : n ≤ m)
    {z : Point d} (hz : z ∈ strip d ρ) :
    ‖∑ i ∈ Finset.Ico n m, (L.mask i).swing33 (h.diag a i) (L.F i z)‖ ≤
      Real.exp L.A * (Real.sqrt ((t:ℝ) * tail28 (energy34 L S a) n) / 2) := by
  simp_rw [h.swing]
  refine (S.edge34_unordered ht _ _).trans ?_
  have ht' := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (ico28_le he (fun i => sq_nonneg _) hm) (Nat.cast_nonneg t : (0:ℝ) ≤ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht' zero_le_two)
    (Real.exp_pos L.A).le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_pow,div_pow,
    Real.sq_sqrt (by unfold energy34; positivity),← mul_div_assoc,
    mul_left_comm (Real.exp L.A ^ 2) (t:ℝ),mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t)
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hb : ‖L.F i z - 1‖ ≤ L.b i * Real.exp L.A :=
    ((L.good i).front_sub hz).trans ((exp32_sub _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (L.le_A i)) (L.nn i)))
  rw [coeff_norm]
  refine (pow_le_pow_left₀ (mul_nonneg (div_nonneg (norm_nonneg _) zero_le_two)
    (abs_nonneg _)) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hb zero_le_two) (show 0 ≤ gap34 S a i from abs_nonneg _)) 2).trans_eq ?_
  unfold energy34 gap34
  ring

theorem bare (he : Summable (energy34 L S a)) (Ω : Frequency d) (hs : σ < ρ) :
    BareStrip33 (h.correction a Ω) σ (bareCost34 L S a t Ω σ) := by
  intro n m hm z hz
  have hb := norm_add_le_of_le (h.swing_bound ht he hm (mem_larger hz hs.le))
    (Star33.motion_bound (L := L) hs Ω hm hz)
  rw [← Finset.sum_add_distrib,← mul_add] at hb
  exact hb

theorem control (he : Summable (energy34 L S a)) (Ω : Frequency d)
    (hp : 0 < σ) (hs : σ < ρ) :
    ∃ (H : Control28 L.train a Ω) (C : ℕ → Point d → Op26),
      (∀ n, ContDiffOn ℂ ∞ (C n) (strip d σ)) ∧
      (∀ n b, C n (lift b) = H.C n (base25 b)) ∧
      BareStrip33 C σ (bareCost34 L S a t Ω σ) := by
  let D (n : ℕ) (p : Ang25 d) := (L.mask n).drift27 (h.diag a n)
    (Circle.exp ((L.signal n).val p)) ((L.signal n).rate Ω p)
  have htD (n : ℕ) : Continuous (D n) :=
    (L.mask n).drift27_cont (h.diag a n) ((L.good n).phase L.pos) Ω
      ((L.good n).rate_cont L.pos Ω)
  have hd (n : ℕ) : Defect27 (L.train.link n) a Ω (D n) :=
    fun _ => (L.mask n).drift27_identity a _ (h.diag_spec a n) _ _
  have heq (n : ℕ) (b : Frequency d) : h.correction a Ω n (lift b) = D n (base25 b) := by
    rw [correction,Layers32.F,Signal32.front_lift,Signal32.vel_lift]
    rfl
  have hc : BareStrip33 (h.correction a Ω) σ (bareCost34 L S a t Ω σ) := h.bare ht he Ω hs
  have hb : Bare28 D := by
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((bareCost34_zero L S a t Ω σ he).eventually
      (gt_mem_nhds hε))
    refine ⟨N,fun n hn m hm p => ?_⟩
    obtain ⟨b,rfl⟩ := (show Function.Surjective (@base25 d) from baseCircle19_surj d) p
    simp only [← heq]
    exact (hc hm ((real_lift b).mem hp)).trans (hN n hn).le
  refine ⟨⟨D,htD,hd,hb⟩,h.correction a Ω,fun n => ?_,heq,hc⟩
  exact (L.mask n).drift32_smooth _ ((L.good n).front_smooth.mono
    (fun _ hz j => (hz j).trans hs)) ((L.good n).vel_smooth hs Ω)

end Mesh34
end KAMDrift.MatrixNF

end
end

/- KAMShared.Dynamics -/
section

/-! Keep the original KAM data for every graph with bounded pair counts and finite gap energy. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d t : ℕ} {ρ σ r : ℝ}

namespace Mesh34
variable {L : Layers32 d ρ} {S : Mesh29} {a : ℕ → ℝ}

theorem regular (h : Mesh34 L S) (hcoun : S.PairBound34 t) (he : Summable (energy34 L S a)) (Ω : Frequency d) :
    Regular28 L.train a Ω := by
  have hp := half_pos L.pos
  have hs := half_lt_self L.pos
  obtain ⟨H,_⟩ := h.control hcoun he Ω hp hs
  exact ⟨⟨H⟩, L.zeroControl33 Ω⟩

theorem wiener (h : Mesh34 L S) (hcoun : S.PairBound34 t) (he : Summable (energy34 L S a)) (Ω : Frequency d)
    (hp : 0 < σ) (hs : σ < ρ) (hr : σ ≤ r)
    {f : MatrixData d} (hf : Wiener r f) {M : ℝ} (hm : size r f ≤ M)
    {u l : ℝ} (hw : Window24 (u,l)) :
    Generator33 L.train a Ω (synth (twin23 ∘ f)) u l σ L.b
      (bareCost34 L S a t Ω σ) (2*M + 1/32) := by
  obtain ⟨H,C,hc,ht,hb⟩ := h.control hcoun he Ω hp hs
  have D : Routing33 L.train σ L.F L.G C L.b (bareCost34 L S a t Ω σ) :=
    ⟨L.frame.narrow hp hs.le,hc,bareCost34_zero L S a t Ω σ he,hb⟩
  exact D.wiener H ht hr hf hm hw

theorem compact (h : Mesh34 L S) (hcoun : S.PairBound34 t) (he : Summable (energy34 L S a)) (Ω : Frequency d) :
    ∃ H : Control28 L.train a Ω, ∀ (p : Ang25 d) (B : Op26),
      IsCompactOperator (H.remainder p B - B : Op26) := by
  let H := (h.regular hcoun he Ω).1.some
  have hm : L.train.Singles := fun n => ⟨_,_,_,h.mask n⟩
  exact ⟨H,H.rem_sub_compact hm⟩

end Mesh34

namespace TwoAngles
variable {Ω ν : Frequency 2} {K : Set (Frequency 2 × ℝ)}

def Result34 (L : Layers32 2 ρ) (S : Mesh29) (t : ℕ) (Ω ν : Frequency 2)
    (Ψ : Flows24 2) (Z : Chart24 2) (v : ℝ) : Prop :=
  Outcome31 L.train Ω ν Ψ Z v ρ ∧
  (∀ N, Extends25 (L.train.steps N) ρ) ∧
  Jets31 ρ L.b (L.train.complexFront L.F) (L.train.complexTop L.F) ∧
  Jets31 ρ L.b (L.train.complexBack L.G) (L.train.complexBottom L.G) ∧
  ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ h l, Window24 (h,l) →
    Generator33 L.train levels25 Ω drive23 h l σ L.b (bareCost34 L S levels25 t Ω σ)
      (2 * mass 1 amplitude20 + 1/32)

def Family34 (Ω ν : Frequency 2) (Ψ : Flows24 2) (Z : Chart24 2) (v : ℝ) : Prop :=
  ∀ ρ : ℝ, ρ ≤ 1/2 → ∀ (L : Layers32 2 ρ) (S : Mesh29) (t : ℕ),
    Mesh34 L S → S.PairBound34 t → Summable (energy34 L S levels25) → Result34 L S t Ω ν Ψ Z v

def Shared34 (Ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) : Prop :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ v : ℝ) (Z : Chart24 2),
    Dynamics24 Ω levels25 drive23 Ψ ∧ (Ω,v) ∈ K ∧ 0 < δ ∧ Free18 (Fin.append ν Ω) δ 6 ∧
    Family34 Ω ν Ψ Z v

theorem Witness24.shared34 (H : Witness24 Ω K) : Shared34 Ω K := by
  obtain ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,ht⟩ := H
  refine ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,fun ρ hle L S t hg htM he => ?_⟩
  let T := L.train
  have hh := L.frame.hol
  have ha := hg.regular htM he Ω
  have hb : Train26.SameBase Ψ Ω := fun p => (hΨ.flow p).base
  refine ⟨⟨hh.1,hh.2,ha.domain,domain28_inv ha.1.some ha.2.some,
    hΨ.ordered28 drive_cont27 ha.1.some,T.time_uniform hΨ,
    fun h hx => ?_⟩,L.finite,L.frame.jets.1,L.frame.jets.2,?_⟩
  · obtain ⟨hc,hA,hy⟩ := ht h hx
    have hc' : Torus21 (Ψ h) Ω ν ρ (Z (same21 v,h)) := by
      obtain ⟨F,hF,he⟩ := hc.analytic
      exact ⟨hc.embedding,⟨F,hF.mono (fun _ hz =>
        ⟨fun j => (hz.1 j).trans_le hle,hz.2⟩),he⟩,hc.rotate⟩
    refine ⟨T.torus hh.1 hc',?_,?_⟩
    · intro t p q
      rw [Train26.family,Train26.atlas,← Train26.graph,Train26.intertwine]
      exact T.active _ (hA t p q)
    intro t p q
    dsimp only [Train26.atlas]
    rw [Train26.track _ hb]
    exact hy t p q
  intro σ hp hs h l hw
  exact hg.wiener htM he Ω hp hs (r := 1) (by linarith)
    (small 1 cross_example24.1).1 (small 1 cross_example24.1).2.2 hw

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMShared.Tests -/
section

/-! Measurement at finitely many angles, with one set chosen for all layers. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ R : ℝ} {L : Layers32 2 ρ} {α : ℕ → ℝ} {δ : ℕ → ℕ → ℝ}
  {S : Mesh29} {a : ℕ → ℝ}

theorem packet34_energy (hr : ρ < R) (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) :
    Summable (energy34 L S a) ↔ square34 S a α := by
  have hm : energy34 L S a = (fun n => (gap34 S a n * |α n|)^2 * (factor32 ρ R)^2) := by
    funext n
    rw [energy34,Layers32.b,he,packet32_cost _ hr,← mul_assoc,mul_pow]
  rw [hm,summable_mul_right_iff (pow_ne_zero 2 (factor32_pos hr).ne')]
  rfl

theorem angle34_of_energy (hs : Summable (energy34 L S a)) (q : Ang25 2) :
    square34 S a (value33 L q) := by
  apply hs.of_nonneg_of_le (fun n => sq_nonneg _)
  intro n
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((L.good n).val_le L.pos q) (abs_nonneg _)) 2

theorem Tests33.mesh_square {T : Finset (Frequency 2)} (ht : Tests33 R T)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n))
    (hs : ∀ b ∈ T, square34 S a (value33 L (base25 b))) : square34 S a α := by
  obtain ⟨c,hc,H⟩ := ht
  have hsum : Summable (fun n => ∑ b ∈ T, (gap34 S a n * |value33 L (base25 b) n|)^2) :=
    summable_sum (s := T) (fun b hb => hs b hb)
  unfold square34
  apply (summable_mul_right_iff (pow_ne_zero 2 hc.ne')).mp
  refine hsum.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  intro n
  obtain ⟨b,hb,hv⟩ := H (δ n)
  refine le_trans ?_ (Finset.single_le_sum (f := fun y =>
    (gap34 S a n * |value33 L (base25 y) n|)^2) (fun _ _ => sq_nonneg _) hb)
  rw [← mul_pow,value33,he,packet33_scale,abs_mul,← mul_assoc]
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hc.le)
    (mul_le_mul_of_nonneg_left hv (mul_nonneg (abs_nonneg _) (abs_nonneg _))) 2

theorem Tests33.mesh_detect {T : Finset (Frequency 2)} (ht : Tests33 R T) (hr : ρ < R)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) :
    (∀ b ∈ T, square34 S a (value33 L (base25 b))) ↔ Summable (energy34 L S a) :=
  ⟨fun hs => (packet34_energy hr he).mpr (ht.mesh_square he hs),
    fun hs b _ => angle34_of_energy hs (base25 b)⟩


theorem square34_weight (S : Mesh29) (a α : ℕ → ℝ) :
    square34 S a α ↔ Summable (fun n => (S.weight a α n)^2) := by
  have he : (fun n => (gap34 S a n * |α n|)^2) =
      (fun n => (S.weight a α n)^2) := by
    funext n
    rw [Mesh29.weight,gap34,← abs_mul,sq_abs]
  rw [square34,he]

theorem square34_simple {H : Finset ℕ} (hH : S.Centres H)
    (hi : Function.Injective (fun i => (S.hub i,S.leaf i))) (a α : ℕ → ℝ) :
    S.Ordered a α ↔ square34 S a α :=
  (S.ordered_iff_square a α hH hi).trans (square34_weight S a α).symm

theorem Tests33.mesh_bad {T : Finset (Frequency 2)} (ht : Tests33 R T)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) (hn : ¬square34 S a α) :
    ∃ b ∈ T, ¬square34 S a (value33 L (base25 b)) := by
  by_contra! hh
  exact hn (ht.mesh_square he hh)

variable {Ω : Frequency 2} {C : ℕ → Ang25 2 → Op26}
  {H : Finset ℕ} {T : Finset (Frequency 2)}

theorem Tests33.prefix_mesh (ht : Tests33 R T) (hr : ρ < R) (h : Mesh34 L S)
    (hH : S.Centres H) (hi : Function.Injective (fun i => (S.hub i,S.leaf i)))
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n))
    (hc : ∀ n, Defect27 (L.train.link n) a Ω (C n)) (B : Frequency 2 → Op26) :
    (∀ b ∈ T, ∃ R', Tendsto (fun n => prefixRem28 L.train C n (base25 b) (B b)) atTop (𝓝 R')) ↔
      square34 S a α := by
  rw [← packet34_energy (L := L) hr he,← ht.mesh_detect hr he]
  exact forall_congr' fun b => forall_congr' fun _ =>
    (h.prefix_iff _ a Ω hc 0 (B b)).trans (square34_simple hH hi a _)

theorem compact34_iff (hr : ρ < R) (h : Mesh34 L S) (hH : S.Centres H)
    (hi : Function.Injective (fun i => (S.hub i,S.leaf i)))
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n))
    (hc : ∀ n, Defect27 (L.train.link n) a Ω (C n)) (B : Op26) :
    (∃ Q, TendstoUniformly (fun n p => prefixRem28 L.train C n p B) Q atTop ∧
      ∀ q, IsCompactOperator (Q q - B : Op26)) ↔ square34 S a α := by
  constructor
  · rintro ⟨Q,hQ,_⟩
    obtain ⟨T,ht⟩ := tests33_exist (L.pos.trans hr)
    exact (ht.prefix_mesh hr h hH hi he hc (fun _ => B)).mp
      fun b _ => ⟨_,hQ.tendsto_at (base25 b)⟩
  intro hs
  obtain ⟨D,ht⟩ := h.compact (S.pairBound34_of_centres hH (S.multiplicity_one hi))
    ((packet34_energy hr he).mpr hs) Ω
  rw [show C = D.C from funext fun i => (hc i).unique (D.defect i)]
  exact ⟨_,D.prefix_uniform B,fun q => ht q B⟩

theorem regular34_iff (hr : ρ < R) (h : Mesh34 L S) (hH : S.Centres H)
    (hi : Function.Injective (fun i => (S.hub i,S.leaf i)))
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) (a : ℕ → ℝ) (Ω : Frequency 2) :
    Regular28 L.train a Ω ↔ square34 S a α := by
  constructor
  · rintro ⟨⟨D⟩,_⟩
    obtain ⟨T,ht⟩ := tests33_exist (L.pos.trans hr)
    exact (ht.prefix_mesh hr h hH hi he D.defect (fun _ => 0)).mp
      fun b _ => ⟨_,(D.prefix_uniform 0).tendsto_at (base25 b)⟩
  exact fun hs => h.regular (S.pairBound34_of_centres hH (S.multiplicity_one hi))
    ((packet34_energy hr he).mpr hs) Ω

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMShared.Generator -/
section

/-! Conversely the actual prefix identities and order-zero convergence
force the square condition on simple finite-centre meshes. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

theorem GenJets32.point34 {d : ℕ} {σ M : ℝ} {e : ℕ → ℝ}
    {Q : Point d → Op26} {W : ℕ → Point d → Op26}
    (hg : GenJets32 σ M e Q W) (hp : 0 < σ) (b : Frequency d) :
    Tendsto (fun n => W n (lift b)) atTop (𝓝 (Q (lift b))) := by
  have t := (hg.uniform _ (half_lt_self hp) 0).tendsto_at ((real_lift b).mem (half_pos hp))
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply] at t
  simpa only [Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
    (continuousMultilinearCurryFin0 ℂ (Point d) Op26).continuous.continuousAt.tendsto.comp t

theorem Generator33.prefix34 {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {Ω : Frequency d}
    {P : Point d → HS} {u l σ M : ℝ} {v w : ℕ → ℝ} {C : ℕ → Ang25 d → Op26}
    (h : Generator33 T a Ω P u l σ v w M) (hp : 0 < σ)
    (hc : ∀ n, Defect27 (T.link n) a Ω (C n)) (b : Frequency d) (j : Fin 2) :
    ∃ R, Tendsto (fun n => prefixRem28 T C n (base25 b)
      (boundedPart25 P (blocks25 u l) b j)) atTop (𝓝 R) := by
  obtain ⟨Q,W,hg,_,hw⟩ := h j
  refine ⟨_,(hg.point34 hp b).congr' (Eventually.of_forall fun n => ?_)⟩
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  have H := hw n b x k
  rw [generator25,prefix_split28 C hc] at H
  exact (add_left_cancel H).symm

namespace TwoAngles
variable {ρ R : ℝ} {L : Layers32 2 ρ} {α : ℕ → ℝ} {δ : ℕ → ℕ → ℝ}
  {S : Mesh29} {H : Finset ℕ} {a : ℕ → ℝ}
  {Ω ν : Frequency 2} {Ψ : Flows24 2} {Z : Chart24 2} {v : ℝ}

theorem generator34_needs (hR : ρ < R) (h : Mesh34 L S) (hH : S.Centres H)
    (hi : Function.Injective (fun i => (S.hub i,S.leaf i)))
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n))
    {P : Point 2 → HS} {u l σ M : ℝ} {v w : ℕ → ℝ} (hp : 0 < σ)
    (g : Generator33 L.train a Ω P u l σ v w M) : square34 S a α := by
  obtain ⟨T,ht⟩ := tests33_exist (L.pos.trans hR)
  obtain ⟨C,hc⟩ := h.defects a Ω
  exact (ht.prefix_mesh hR h hH hi he hc
    (fun b => boundedPart25 P (blocks25 u l) b 0)).mp fun b _ => g.prefix34 hp hc b 0

theorem generator34_iff (hR : ρ < R) (h : Mesh34 L S) (hH : S.Centres H)
    (hi : Function.Injective (fun i => (S.hub i,S.leaf i)))
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) (Ω : Frequency 2)
    {σ r : ℝ} (hp : 0 < σ) (hs : σ < ρ) (hr : σ ≤ r)
    {f : MatrixData 2} (hf : Wiener r f) {M : ℝ} (hm : size r f ≤ M)
    {u l : ℝ} (hw : Window24 (u,l)) :
    Generator33 L.train a Ω (synth (twin23 ∘ f)) u l σ L.b
      (bareCost34 L S a 1 Ω σ) (2*M + 1/32) ↔ square34 S a α :=
  ⟨generator34_needs hR h hH hi he hp,fun hx => h.wiener
    (S.pairBound34_of_centres hH (S.multiplicity_one hi))
    ((packet34_energy hR he).mpr hx) Ω hp hs hr hf hm hw⟩

theorem Family34.packet_iff (f : Family34 Ω ν Ψ Z v) (hle : ρ ≤ 1/2)
    (hR : ρ < R) (h : Mesh34 L S) (hH : S.Centres H)
    (hi : Function.Injective (fun i => (S.hub i,S.leaf i)))
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) :
    Result34 L S 1 Ω ν Ψ Z v ↔ square34 S levels25 α := by
  refine ⟨fun G => ?_, fun hs => f ρ hle L S 1 h
    (S.pairBound34_of_centres hH (S.multiplicity_one hi)) ((packet34_energy hR he).mpr hs)⟩
  exact generator34_needs hR h hH hi he (half_pos L.pos)
    (G.2.2.2.2 _ (half_pos L.pos) (half_lt_self L.pos) 0 0 window24_zero)

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMShared.Maximal -/
section

/-! At arbitrarily late cuts, only a fixed finite set of vertices can be
used on both sides. A residual having zero final output vanishes at these
cuts outside that set on all previously visited vertices. This yields a
uniform estimate for the sum of the increments without a spectral bound. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

namespace Mesh29
variable (M : Mesh29)

def Boundary34 (H : Finset ℕ) (m : ℕ) : Prop :=
  ∀ i < m, ∀ k, k = M.hub i ∨ k = M.leaf i →
    k ∈ H ∨ ∀ j ≥ m, k ≠ M.hub j ∧ k ≠ M.leaf j

def Blocks34 (H : Finset ℕ) : Prop := ∀ n, ∃ m ≥ n, M.Boundary34 H m

def Cuts34 : Prop := ∀ n, ∃ m ≥ n, ∀ i < m, ∀ j ≥ m, M.leaf i ≠ M.leaf j

theorem blocks34_of_cuts {H : Finset ℕ} (hc : M.Centres H) (hk : M.Cuts34) :
    M.Blocks34 H := by
  intro n
  obtain ⟨m,hm,ht⟩ := hk n
  refine ⟨m,hm,fun i hi k h => ?_⟩
  rcases h with rfl|rfl
  · exact .inl (hc.1 i)
  exact .inr fun j hj => ⟨fun e => hc.2 i (e.symm ▸ hc.1 j),ht i hi j hj⟩

theorem beam34_le (i k : ℕ) : ‖beam25 (M.hub i) (M.leaf i) k‖ ≤ 1 := by
  by_cases hx : k = M.hub i
  · rw [hx,beam25_left (M.sep i),norm_one]
  by_cases hy : k = M.leaf i
  · rw [hy,beam25_right (M.sep i),norm_one]
  rw [beam25_off hx hy,norm_zero]
  exact zero_le_one

theorem jumps34 {H : Finset ℕ} (hk : M.Blocks34 H)
    {b : ℕ → ℝ} (hb : Summable b) (hn : ∀ i, 0 ≤ b i)
    {e : ℕ → ℂ} {r : ℕ → ℕ → ℂ}
    (hs : ∀ i k, r (i+1) k = r i k + e i * beam25 (M.hub i) (M.leaf i) k)
    (he : ∀ i, ‖e i‖ ≤ b i * ((‖r i (M.hub i)‖ + ‖r i (M.leaf i)‖)/2))
    (hz : ∀ m k, (∀ j ≥ m, k ≠ M.hub j ∧ k ≠ M.leaf j) → r m k = 0) :
    Summable fun i => ‖e i‖ := by
  let t (m : ℕ) := ∑ i ∈ Finset.range m, ‖e i‖
  let A := ∑ k ∈ H, ‖r 0 k‖
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have ht (m : ℕ) : 0 ≤ t m := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hd {i m : ℕ} (him : i ≤ m) (k : ℕ) :
      ‖r m k - r i k‖ ≤ t m - t i := by
    induction m,him using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [hs,add_sub_right_comm,show t (m+1) = t m + ‖e m‖ from Finset.sum_range_succ _ _,
        add_sub_right_comm (t m)]
      refine norm_add_le_of_le ih ?_
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (M.beam34_le m k)
  have hm : Monotone t := by
    intro i j hij
    exact sub_nonneg.mp ((norm_nonneg _).trans (hd hij 0))
  obtain ⟨N,hN⟩ := ((tail28_zero hb).eventually
    (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))).exists
  refine summable_of_sum_range_le (c := A + 2*t N) (fun _ => norm_nonneg _) fun n => ?_
  obtain ⟨m,hmn,hmB⟩ := hk (max N n)
  have hNm := (le_max_left N n).trans hmn
  apply le_trans (hm ((le_max_right N n).trans hmn))
  have hbound (i : ℕ) (hi : i < m) (k : ℕ) (hki : k = M.hub i ∨ k = M.leaf i) :
      ‖r i k‖ ≤ A + t m := by
    rcases hmB i hi k hki with h|h
    · have h₁ : ‖r 0 k‖ ≤ A := Finset.single_le_sum (f := fun l => ‖r 0 l‖)
        (fun _ _ => norm_nonneg _) h
      have h₂ := hd (Nat.zero_le i) k
      linarith only [h₁,h₂,ht 0,hm hi.le,norm_sub_norm_le (r i k) (r 0 k)]
    have h₁ := hd hi.le k
    rw [hz m k h,zero_sub,norm_neg] at h₁
    linarith only [h₁,ht i,ha]
  have hu : t m - t N ≤ 1/2 * (A + t m) := by
    unfold t
    rw [← Finset.sum_Ico_eq_sub _ hNm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((ico28_le hb hn hNm).trans hN)
      (add_nonneg ha (ht m)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => (he i).trans (mul_le_mul_of_nonneg_left ?_ (hn i))
    have hi' := (Finset.mem_Ico.mp hi).2
    linarith only [hbound i hi' _ (.inl rfl),hbound i hi' _ (.inr rfl)]
  linarith only [hu]

end Mesh29

theorem TwoAngles.duo29_cuts34 : TwoAngles.duo29.Cuts34 := by
  intro n
  refine ⟨2*n,by omega,fun i hi j hj => ?_⟩
  exact highSpokes27.inj.ne (show i / 2 ≠ j / 2 by omega)

namespace Mesh34
variable {d : ℕ} {ρ : ℝ} {L : Layers32 d ρ} {M : Mesh29} {H : Finset ℕ}
  (h : Mesh34 L M) (hk : M.Blocks34 H) (Ω : Frequency d) (q : Ang25 d) (x : Space25)
include h

theorem final_at_cut (v : ℕ → ℂ) (m k : ℕ)
    (hkm : ∀ j ≥ m, k ≠ M.hub j ∧ k ≠ M.leaf j) :
    L.train.velocity Ω q x v k = L.train.jet Ω q x v m k := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop m] with n hn
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hm' : (L.train.link n).mask = Mask25.pair (M.hub n) (M.leaf n) (M.sep n) :=
      h.mask n
    conv_rhs => rw [Train26.jet,hm']
    simp only [Mask25.push,push25,beam25_off (hkm n hn).1 (hkm n hn).2,mul_zero,add_zero,ih]

include hk
theorem residual (v w : ℕ → ℂ) (he : L.train.velocity Ω q x v = L.train.velocity Ω q x w) :
    ∃ D : ℕ → Space25, Summable D ∧ ∀ n k,
      L.train.jet Ω q x v n k - L.train.jet Ω q x w n k =
        v k - w k + (∑ i ∈ Finset.range n, D i : Space25) k := by
  let r (n k : ℕ) := L.train.jet Ω q x v n k - L.train.jet Ω q x w n k
  let z (n : ℕ) : ℂ := (L.train.link n).phase.val q
  let e (n : ℕ) := (z n - 1) * ((r n (M.hub n) + r n (M.leaf n))/2)
  have step (n k : ℕ) :
      r (n+1) k = r n k + e n * beam25 (M.hub n) (M.leaf n) k := by
    have hm : (L.train.link n).mask = Mask25.pair (M.hub n) (M.leaf n) (M.sep n) := h.mask n
    simp only [r,Train26.jet,hm,Mask25.push,push25,avg25,e,z]
    ring
  have hd : Summable (fun n => ‖e n‖) := by
    refine M.jumps34 hk L.train.summable L.train.cost_nn step (fun n => ?_) (fun m k hkm => ?_)
    · change ‖(z n - 1) * ((r n (M.hub n) + r n (M.leaf n))/2)‖ ≤ _
      rw [norm_mul,norm_div,Complex.norm_ofNat]
      exact mul_le_mul (L.train.bound n q)
        (div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two)
        (by positivity) (L.train.cost_nn n)
    unfold r
    rw [← h.final_at_cut Ω q x v m k hkm,← h.final_at_cut Ω q x w m k hkm,he,sub_self]
  refine ⟨fun i => e i • beam25 (M.hub i) (M.leaf i),?_,fun n k => ?_⟩
  · apply (hd.mul_right 2).of_norm_bounded
    intro n
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (by rw [atom25_norm,atom25_norm]; norm_num)) (norm_nonneg _)
  change r n k = _
  induction n with
  | zero => simp [r,Train26.jet]
  | succ n ih =>
    rw [step,ih,Finset.sum_range_succ,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,
      Pi.smul_apply,smul_eq_mul,add_assoc]

theorem velocity_input (v : ℕ → ℂ) (Y : Space25)
    (hY : ∀ k, Y k = L.train.velocity Ω q x v k) : ∃ V : Space25, ∀ k, V k = v k := by
  let Z := (L.zeroControl33 Ω).some
  let w := L.train.bottom q Y - Z.total q x
  have hw : w + Z.total q x = L.train.bottom q Y := sub_add_cancel ..
  have he : L.train.velocity Ω q x v = L.train.velocity Ω q x w := by
    funext k
    have hz := Z.velocity q x w k
    simp only [zero_free27,zero_add,hw,L.train.top_bottom] at hz
    exact (hY k).symm.trans hz.symm
  obtain ⟨D,hD,hR⟩ := h.residual hk Ω q x v w he
  refine ⟨w - ∑' i,D i,fun k => ?_⟩
  have ev := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).continuous
  have ht : Tendsto (fun n => L.train.jet Ω q x w n k) atTop (𝓝 (Y k)) := by
    have hj (n : ℕ) := Z.jet_eq n q x w
    simp only [zero_free27,zero_add] at hj
    simp only [hj]
    have hcon : Tendsto (fun n => L.train.front q n (w + Z.drift n q x) k)
        atTop (𝓝 (L.train.top q (w + Z.total q x) k)) :=
      ev.continuousAt.tendsto.comp (op26_tendsto (L.train.front_lim q)
        ((tendsto_const_nhds (x := w)).add
          (op26_tendsto (Z.drift_uniform.tendsto_at q) (tendsto_const_nhds (x := x)))))
    rwa [hw,L.train.top_bottom] at hcon
  have hs : Tendsto (fun n => (∑ i ∈ Finset.range n,D i : Space25) k) atTop
      (𝓝 ((∑' i,D i : Space25) k)) := ev.continuousAt.tendsto.comp hD.hasSum.tendsto_sum_nat
  have ha : L.train.velocity Ω q x v k = v k - w k + (∑' i,D i : Space25) k + Y k := by
    apply Tendsto.limUnder_eq
    apply (((tendsto_const_nhds (x := v k - w k)).add hs).add ht).congr'
    exact Eventually.of_forall fun n => (eq_sub_iff_add_eq.mp (hR n k).symm)
  rw [← hY] at ha
  rw [lp.coeFn_sub,Pi.sub_apply]
  linear_combination ha

/-- Exact maximal domain at every amplitude, including the regime of
non-summable spectral gap energy. -/
theorem maxDomain_of_blocks (a : ℕ → ℝ) (P : Point d → HS) (u l : ℝ) (b : Frequency d)
    (j : Fin 2) (y : Space25) :
    MaxDom32 (L.train.generator Ω a P u l b j) y ↔ InDom27 a (L.train.bottom (base25 b) y) := by
  let q := base25 b
  let x := L.train.bottom q y
  let B := boundedPart25 P (blocks25 u l) b j
  change (∃ Y : Space25, ∀ k, Y k = L.train.velocity Ω q x
    (source25 a P (blocks25 u l) b j x) k) ↔ InDom27 a x
  rw [source27]
  constructor
  · rintro ⟨Y,hY⟩
    obtain ⟨w,hw⟩ := h.velocity_input hk Ω q x _ Y hY
    refine ⟨w-B x,fun k => ?_⟩
    rw [lp.coeFn_sub,Pi.sub_apply,hw]
    exact add_sub_cancel_right ..
  · rintro ⟨w,hw⟩
    let Z := (L.zeroControl33 Ω).some
    refine ⟨L.train.top q ((w+B x) + Z.total q x),fun k => ?_⟩
    have hv := Z.velocity q x (w+B x) k
    simp only [zero_free27,zero_add,lp.coeFn_add,Pi.add_apply,hw] at hv
    exact hv.symm

omit hk in
theorem maxDomain_of_cuts (hc : M.Centres H) (hcut : M.Cuts34) (a : ℕ → ℝ) (P : Point d → HS)
    (u l : ℝ) (b : Frequency d) (j : Fin 2) (y : Space25) :
    MaxDom32 (L.train.generator Ω a P u l b j) y ↔ InDom27 a (L.train.bottom (base25 b) y) :=
  h.maxDomain_of_blocks (M.blocks34_of_cuts hc hcut) Ω a P u l b j y

end Mesh34

open TwoAngles

theorem Mesh34.maxDomain {d : ℕ} {ρ : ℝ} {L : Layers32 d ρ} (h : Mesh34 L duo29)
    (Ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS) (u l : ℝ) (b : Frequency d)
    (j : Fin 2) (y : Space25) :
    MaxDom32 (L.train.generator Ω a P u l b j) y ↔ InDom27 a (L.train.bottom (base25 b) y) :=
  h.maxDomain_of_blocks (duo29.blocks34_of_cuts duo29_centres duo29_cuts34) Ω a P u l b j y

end KAMDrift.MatrixNF

end
end

/- KAMShared.Closed -/
section

/-! The maximal graph is closed even when a fixed domain is lost. -/
noncomputable section
namespace KAMDrift.MatrixNF.Mesh34
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ρ : ℝ} {L : Layers32 d ρ} {M : Mesh29} {H : Finset ℕ}
  (h : Mesh34 L M) (hk : M.Blocks34 H) (Ω : Frequency d)
include h hk

theorem velocity_graph (q : Ang25 d) (x : Space25) (Z : Control28 L.train (fun _ => 0) Ω)
    (v : ℕ → ℂ) (Y : Space25) :
    (∀ k, Y k = L.train.velocity Ω q x v k) ↔
    (∀ k, L.train.bottom q Y k = v k + Z.total q x k) := by
  constructor
  · intro hy k
    obtain ⟨w,hw⟩ := h.velocity_input hk Ω q x v Y hy
    have he : Y = L.train.top q (w + Z.total q x) := by
      ext i
      have hd := Z.velocity q x w i
      simp only [zero_free27,zero_add,hw] at hd
      exact (hy i).trans hd
    rw [he,L.train.bottom_top,lp.coeFn_add,Pi.add_apply,hw]
  intro hy k
  have hw (i : ℕ) : (L.train.bottom q Y - Z.total q x : Space25) i = v i := by
    rw [lp.coeFn_sub,Pi.sub_apply,hy,add_sub_cancel_right]
  have hd := Z.velocity q x (L.train.bottom q Y - Z.total q x) k
  simp only [zero_free27,zero_add,sub_add_cancel,L.train.top_bottom,hw] at hd
  exact hd.symm

theorem closed_of_blocks (a : ℕ → ℝ) (P : Point d → HS) (u l : ℝ) (b : Frequency d) (j : Fin 2) :
    ClosedGen32 (L.train.generator Ω a P u l b j) := by
  let Z := (L.zeroControl33 Ω).some
  let q := base25 b
  let Q := boundedPart25 P (blocks25 u l) b j + Z.total q
  let D (x : Space25) (k : ℕ) := free27 a x k + Q x k
  have hD : ClosedGen32 D := closedGen32_of_split (Q := Q) (a := a) (fun _ _ => rfl)
  let Φ (p : Space25 × Space25) := (L.train.bottom q p.1,L.train.bottom q p.2)
  have hΦ : Continuous Φ := ((L.train.bottom q).continuous.comp continuous_fst).prodMk
      ((L.train.bottom q).continuous.comp continuous_snd)
  unfold ClosedGen32 at hD ⊢
  convert hD.preimage hΦ using 1
  ext p
  change (∀ k, p.2 k = L.train.velocity Ω q (L.train.bottom q p.1)
    (source25 a P (blocks25 u l) b j (L.train.bottom q p.1)) k) ↔
    (∀ k, L.train.bottom q p.2 k = D (L.train.bottom q p.1) k)
  rw [h.velocity_graph hk Ω q _ Z,source27]
  simp only [D,Q,add_apply,lp.coeFn_add,Pi.add_apply,add_assoc]

omit hk in
theorem closed_of_cuts (hc : M.Centres H) (hcut : M.Cuts34) (a : ℕ → ℝ) (P : Point d → HS)
    (u l : ℝ) (b : Frequency d) (j : Fin 2) :
    ClosedGen32 (L.train.generator Ω a P u l b j) :=
  h.closed_of_blocks (M.blocks34_of_cuts hc hcut) Ω a P u l b j

end KAMDrift.MatrixNF.Mesh34

namespace KAMDrift.MatrixNF
open TwoAngles KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

theorem Mesh34.closed {d : ℕ} {ρ : ℝ} {L : Layers32 d ρ} (h : Mesh34 L duo29)
    (Ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS) (u l : ℝ) (b : Frequency d)
    (j : Fin 2) :
    ClosedGen32 (L.train.generator Ω a P u l b j) :=
  h.closed_of_blocks (duo29.blocks34_of_cuts duo29_centres duo29_cuts34) Ω a P u l b j

end KAMDrift.MatrixNF

end
end

/- KAMShared.Failure -/
section

/-! One angle and one of two hub vectors suffice to exhibit failure,
simultaneously over all sources, frequencies and channels. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ R : ℝ} {L : Layers32 2 ρ} {α : ℕ → ℝ} {δ : ℕ → ℕ → ℝ}
  {T : Finset (Frequency 2)} {b : Frequency 2} {j : ℕ}

theorem duo34_domain (h : Mesh34 L duo29) (q : Ang25 2) :
    ((∀ x, InDom27 levels25 x → InDom27 levels25 (L.train.top q x)) ↔
      square34 duo29 levels25 (value33 L q)) ∧
    ((∀ i : ℕ, i < 2 → InDom27 levels25 (L.train.bottom q (atom25 (start25 i)))) ↔
      square34 duo29 levels25 (value33 L q)) := by
  have hm : (crest26 2 0 : ℂ).im ≠ 0 := by simp [crest26,Circle.coe_exp]
  rw [(h.freeze q 0).1,(h.freeze q 0).2,duo29_domain_iff _ _ _ _ hm,
    duo29_inverse_iff _ _ _ _ hm,square34_simple duo29_centres duo29_inj]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem duo34_escape (h : Mesh34 L duo29)
    (hi : ¬InDom27 levels25 (L.train.bottom (base25 b) (atom25 (start25 j))))
    (Ω : Frequency 2) (P : Point 2 → HS) (u l : ℝ) (m : Fin 2) :
    ∃ Y : ℕ → Space25,
      (∀ n k, Y n k = generator25 (L.train.steps n) Ω levels25 P u l b m
        (atom25 (start25 j)) k) ∧ Tendsto (fun n => ‖Y n‖) atTop atTop := by
  obtain ⟨C,hc⟩ := h.defects levels25 Ω
  obtain ⟨v,hv⟩ := atom29_inDom levels25 (start25 j)
  let B := boundedPart25 P (blocks25 u l) b m
  let Z (n : ℕ) := prefixRem28 L.train C n (base25 b) B (atom25 (start25 j))
  have hz : Tendsto (fun n => ‖Z n‖) atTop atTop :=
    vector28_escape C hc (L.zeroControl33 Ω).some _ B _ (atom29_inDom _ _) hi
  refine ⟨fun n => v + Z n,fun n k => ?_,?_⟩
  · rw [lp.coeFn_add,Pi.add_apply,hv,generator25,prefix_split28 C hc]
  rw [tendsto_atTop]
  intro t
  filter_upwards [hz.eventually (eventually_ge_atTop (t + ‖v‖))] with n hn
  have hb := norm_sub_le (v + Z n) v
  rw [add_sub_cancel_left] at hb
  exact le_of_add_le_add_right (hn.trans hb)

def Fails34 (L : Layers32 2 ρ) (b : Frequency 2) (j : ℕ) : Prop :=
  (¬InDom27 levels25 (L.train.bottom (base25 b) (atom25 (start25 j)))) ∧
  (∃ x, InDom27 levels25 x ∧ ¬InDom27 levels25 (L.train.top (base25 b) x)) ∧
  ∀ (Ω : Frequency 2) (P : Point 2 → HS) (u l : ℝ) (m : Fin 2),
    ClosedGen32 (L.train.generator Ω levels25 P u l b m) ∧
    (¬MaxDom32 (L.train.generator Ω levels25 P u l b m) (atom25 (start25 j))) ∧
    ∃ Y : ℕ → Space25,
      (∀ n k, Y n k = generator25 (L.train.steps n) Ω levels25 P u l b m
        (atom25 (start25 j)) k) ∧ Tendsto (fun n => ‖Y n‖) atTop atTop

theorem duo34_fail (h : Mesh34 L duo29)
    (hb : ¬square34 duo29 levels25 (value33 L (base25 b))) :
    ∃ j < 2, Fails34 L b j := by
  have hi := mt (duo34_domain h _).2.mp hb
  have hf := mt (duo34_domain h _).1.mp hb
  push Not at hi hf
  obtain ⟨i,hi,he⟩ := hi
  exact ⟨i,hi,he,hf,fun Ω P u l m => ⟨h.closed Ω levels25 P u l b m,
    mt (h.maxDomain Ω levels25 P u l b m _).mp he,duo34_escape h he Ω P u l m⟩⟩

theorem Tests33.duo_failure (ht : Tests33 R T) (hR : ρ < R) (h : Mesh34 L duo29)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) :
    (∃ b ∈ T, ∃ j < 2, Fails34 L b j) ↔ ¬square34 duo29 levels25 α := by
  constructor
  · rintro ⟨b,_,i,hi,H⟩ hs
    exact H.1 ((duo34_domain h _).2.mpr
      (angle34_of_energy ((packet34_energy hR he).mpr hs) _) i hi)
  intro hs
  obtain ⟨b,hb,H⟩ := ht.mesh_bad he hs
  exact ⟨b,hb,duo34_fail h H⟩

theorem Tests33.duo_hubs (ht : Tests33 R T) (hR : ρ < R) (h : Mesh34 L duo29)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) (Ω : Frequency 2)
    (P : Point 2 → HS) (u l : ℝ) (m : Fin 2) :
    (∀ b ∈ T, ∀ j < 2, MaxDom32 (L.train.generator Ω levels25 P u l b m) (atom25 (start25 j))) ↔
      square34 duo29 levels25 α := by
  rw [← packet34_energy (L := L) hR he,← ht.mesh_detect hR he]
  refine forall_congr' fun b => forall_congr' fun _ => ?_
  rw [← (duo34_domain h _).2]
  exact forall_congr' fun i => forall_congr' fun _ => h.maxDomain Ω levels25 P u l b m _

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMShared.Duo -/
section

/-! A shared leaf creates a nonzero matrix element of the commutator
between the two hubs. We can read the element at any real angle. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ R r p : ℝ} {L : Layers32 2 ρ} (h : Mesh34 L duo29)
include h

theorem duo34_step (q : Ang25 2) (i : ℕ) :
    L.train.stepOp q i =
      (duo29.train 0 (value33 L q) (value33_sum L q)).stepOp (crest26 2) i := by
  apply ContinuousLinearMap.ext
  intro x
  rw [duo29_step,Train26.stepOp,Mask25.clm_apply]
  have hm : (L.train.link i).mask = Mask25.pair (duo29.hub i) (duo29.leaf i) (duo29.sep i) :=
    h.mask i
  rw [hm]
  rfl

theorem duo34_commutator (q : Ang25 2) (k : ℕ) :
    let A := L.train.stepOp q (2*k)
    let B := L.train.stepOp q (2*k+1)
    ((A * B - B * A : Op26) (atom25 (start25 1))) (start25 0) =
      (((Circle.exp (value33 L q (2*k)) : ℂ) - 1) / 2) *
      (((Circle.exp (value33 L q (2*k+1)) : ℂ) - 1) / 2) := by
  dsimp only
  rw [duo34_step h,duo34_step h]
  exact duo29_commutator 0 _ _ k

theorem duo34_eventually (q : Ang25 2) (hn : ∀ n, value33 L q n ≠ 0) :
    ∀ᶠ k in atTop, ¬Commute (L.train.stepOp q (2*k)) (L.train.stepOp q (2*k+1)) := by
  simp_rw [duo34_step h q]
  exact duo29_eventually_noncommute 0 _ _ hn

variable (he : ∀ n, L.signal n = packet32 (pairAmp29 r p n) R 0)
include he

omit h in
theorem duo34_crest (hR : 0 < R) (n : ℕ) :
    value33 L crest31 n = pairAmp29 r p n * factor32 0 R := by
  rw [value33,he,packet33_scale,crest31,packet32_crest zero_le_one hR,one_mul]

theorem duo34_eventually_noncommute (hr : r ≠ 0) (hR : 0 < R) :
    ∀ᶠ k in atTop, ¬Commute (L.train.stepOp crest31 (2*k))
      (L.train.stepOp crest31 (2*k+1)) := by
  apply duo34_eventually h
  intro n
  rw [duo34_crest he hR]
  exact mul_ne_zero (div_ne_zero hr (by positivity : ((↑(n/2 : ℕ) : ℝ)+1)^p ≠ 0))
    (factor32_pos hR).ne'

theorem duo34_noncommute (hr : 0 < r) (hp : 1 < p) (hR : 0 < R)
    (hs : r * factor32 0 R < Real.pi) (k : ℕ) :
    ¬Commute (L.train.stepOp crest31 (2*k)) (L.train.stepOp crest31 (2*k+1)) := by
  have hh (n : ℕ) : 0 < value33 L crest31 n ∧ value33 L crest31 n < Real.pi := by
    rw [duo34_crest he hR]
    have hF := factor32_pos hR
    unfold pairAmp29 plainAmp28
    refine ⟨by positivity,lt_of_le_of_lt ?_ hs⟩
    exact mul_le_mul_of_nonneg_right (div_le_self hr.le
      (Real.one_le_rpow (by simp) (zero_le_one.trans hp.le))) hF.le
  rw [duo34_step h,duo34_step h]
  exact duo29_noncommute 0 _ _ k (hh _) (hh _)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMShared.Entries -/
section

/-! The value of the product is the identity at the origin. Its velocity,
however, writes into every shared leaf from both hub columns. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ : ℝ} {L : Layers32 2 ρ} (h : Mesh34 L duo29)
  {b : Frequency 2}
  (hz : ∀ n, (L.train.link n).phase.val (base25 b) = 1)
include h hz

theorem duo34_front_zero (x : Space25) (n : ℕ) :
    L.train.front (base25 b) n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply,ih,hz]
    have hm : (L.train.link n).mask = Mask25.pair (duo29.hub n) (duo29.leaf n) (duo29.sep n) :=
      h.mask n
    rw [hm]
    exact turn25_one _ _ x

theorem duo34_bottom_zero (x : Space25) : L.train.bottom (base25 b) x = x := by
  have ht : L.train.top (base25 b) x = x :=
    tendsto_nhds_unique (L.train.front_apply_lim (base25 b) x)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (duo34_front_zero h hz x n).symm))
  have hb := L.train.bottom_top (base25 b) x
  rwa [ht] at hb

variable (ω : Frequency 2)

theorem duo34_next (x : Space25) (v : ℕ → ℂ) (n k : ℕ) :
    L.train.jet ω (base25 b) x v (n+1) k =
    L.train.jet ω (base25 b) x v n k +
      symbol ((L.train.link n).phase.rate ω (base25 b)) *
        avg25 (duo29.hub n) (duo29.leaf n) x * beam25 (duo29.hub n) (duo29.leaf n) k := by
  have hm : (L.train.link n).mask = Mask25.pair (duo29.hub n) (duo29.leaf n) (duo29.sep n) :=
    h.mask n
  rw [Train26.jet,duo34_front_zero h hz,hm,hz]
  simp [Mask25.push,push25,Link25.coeff]

theorem duo34_jet (v : ℕ → ℂ) (j k : ℕ) (hj : j < 2) (n : ℕ) :
    L.train.jet ω (base25 b) (atom25 (start25 j)) v n (highSpokes27.leaf k) =
    v (highSpokes27.leaf k) + if 2*k+j < n then symbol ((L.train.link (2*k+j)).phase.rate ω (base25 b)) / 2 else 0 := by
  induction n with
  | zero => simp [Train26.jet]
  | succ n ih =>
    rw [duo34_next h hz,ih]
    by_cases he : n = 2*k+j
    · subst n
      rw [duo29_hub j k hj,duo29_leaf j k hj,beam25_right (duo29_sep j k),
        avg25,atom25,lp.single_apply_self,lp.single_apply_ne _ _ _ (duo29_sep j k).symm,
        if_neg (lt_irrefl _),if_pos (Nat.lt_succ_self _)]
      ring
    simp only [show 2*k+j < n+1 ↔ 2*k+j < n by omega]
    by_cases hq : n/2 = k
    · have h₁ : start25 (n%2) ≠ start25 j := duo29_start_inj.ne (by omega)
      have h₂ : avg25 (duo29.hub n) (duo29.leaf n) (atom25 (start25 j)) = 0 := by
        change avg25 (start25 (n%2)) (highSpokes27.leaf (n/2)) _ = 0
        rw [avg25,atom25,lp.single_apply_ne _ _ _ h₁,lp.single_apply_ne _ _ _
          (duo29_sep j (n/2)).symm,add_zero,zero_div]
      rw [h₂,mul_zero,zero_mul,add_zero]
    have h₃ : highSpokes27.leaf k ≠ duo29.hub n := (duo29_sep (n%2) k).symm
    have h₄ : highSpokes27.leaf k ≠ duo29.leaf n := highSpokes27.inj.ne (Ne.symm hq)
    rw [beam25_off h₃ h₄,mul_zero,add_zero]

theorem duo34_velocity (v : ℕ → ℂ) (j k : ℕ) (hj : j < 2) :
    L.train.velocity ω (base25 b) (atom25 (start25 j)) v (highSpokes27.leaf k) =
    v (highSpokes27.leaf k) + symbol ((L.train.link (2*k+j)).phase.rate ω (base25 b)) / 2 := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (2*k+j)] with n hn
  rw [duo34_jet h hz ω v j k hj,if_pos hn]

theorem duo34_column (G : Lin25 2) (m : Fin 2) (j k : ℕ) (hj : j < 2) :
    L.train.change ω G b m (atom25 (start25 j)) (highSpokes27.leaf k) =
      G b m (atom25 (start25 j)) (highSpokes27.leaf k) + symbol ((L.train.link (2*k+j)).phase.rate ω (base25 b)) / 2 := by
  rw [Train26.change,duo34_bottom_zero h hz,duo34_velocity h hz ω _ j k hj]

omit hz
variable {α : ℕ → ℝ} {R : ℝ} (he : ∀ n, L.signal n = packet32 (α n) R 0)
  (u l : ℝ) (m : Fin 2)
include he

theorem duo34_entry_probe (hb : ∀ i, Real.sin (mode (tower31 i) b) = 0)
    (j k : ℕ) (hj : j < 2) :
    L.train.generator ω levels25 drive23 u l b m (atom25 (start25 j))
      (highSpokes27.leaf k) = symbol ((packet32 (α (2*k+j)) R 0).rate ω (base25 b)) / 2 := by
  have hz (n : ℕ) : (L.train.link n).phase.val (base25 b) = 1 := by
    change Circle.exp ((L.signal n).val (base25 b)) = 1
    simp [he,Signal32.val,Signal32.wave_base,packet32,hb]
  have e := duo34_column h hz ω (source25 levels25 drive23 (blocks25 u l)) m j k hj
  have ht (n : ℕ) : (L.train.link n).phase.rate ω (base25 b) =
      (packet32 (α n) R 0).rate ω (base25 b) := by
    change (L.signal n).rate ω (base25 b) = _
    rw [he]
  rw [show highSpokes27.leaf k = slot23 1 (Nat.pair (k+1) k) from rfl,
    duo29_raw_zero,zero_add,ht] at e
  exact e

theorem duo34_entry_rate (j k : ℕ) (hj : j < 2) :
    L.train.generator ω levels25 drive23 u l 0 m (atom25 (start25 j))
      (highSpokes27.leaf k) = symbol ((packet32 (α (2*k+j)) R 0).rate ω (base25 0)) / 2 :=
  duo34_entry_probe h ω he u l m (by simp [mode]) j k hj

omit he
variable {r p δ : ℝ} {ν : Frequency 2}
  (he₂ : ∀ n, L.signal n = packet32 (pairAmp29 r p n) (Real.log 2) 0)
include he₂

theorem duo34_entry (j k : ℕ) (hj : j < 2) :
    L.train.generator ω levels25 drive23 u l 0 m (atom25 (start25 j))
      (highSpokes27.leaf k) =
        symbol (4 * amp31 (plainAmp28 r p k) (Real.log 2) 1 * mode (tower31 1) ω) / 2 := by
  rw [duo34_entry_rate h ω he₂ u l m j k hj,packet32_rate,pairAmp29,
    show (2*k+j)/2 = k by omega]

theorem duo34_visible (hr : r ≠ 0) (hd : 0 < δ) (hf : Free18 (Fin.append ν ω) δ 6)
    (j k : ℕ) (hj : j < 2) :
    L.train.generator ω levels25 drive23 u l 0 m (atom25 (start25 j))
      (highSpokes27.leaf k) ≠ 0 := by
  have hn : plainAmp28 r p k ≠ 0 := div_ne_zero hr (by positivity)
  rw [duo34_entry h ω u l m he₂ j k hj]
  exact div_ne_zero (symbol_ne_zero
    (abs_pos.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (amp31_ne hn _ 1))
      (tower31_nonzero hd hf 1))) le_rfl) (by norm_num)

end KAMDrift.MatrixNF.TwoAngles
end

noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ R : ℝ} {L : Layers32 2 ρ} (ω : Frequency 2)

/-- For arbitrary geometric ratio, one linear expression controls
the velocity at the two test angles. Its vanishing is an exact cancellation. -/
theorem packet34_rate (r : ℝ) (hR : 0 < R) {b : Frequency 2} {s : ℝ}
    (hc : ∀ i, Real.cos (mode (tower31 i) b) = s ^ i)
    (hd : 0 < 1 - Real.exp (-R) * s) :
    (packet32 r R 0).rate ω (base25 b) =
      amp31 r R 0 * (ω 0 - (1 - Real.exp (-R) * s) * ω 1) / (1 - Real.exp (-R) * s)^2 := by
  let q := Real.exp (-R) * s
  let d := 1-q
  let a (i : ℕ) := amp31 r R i * s^i
  let f (i : ℕ) := (packet32 r R 0).speed i ω (base25 b)
  let g (i : ℕ) := -(d*f i + q*a i*ω 0)
  have hf (i : ℕ) : f i = a i * ((i + 1 : ℝ) * ω 0 - ω 1) := by
    unfold f
    rw [Signal32.speed_base]
    simp only [packet32,Pi.zero_apply,add_zero,hc,a]
    rw [tower31_mode]
    ring
  have ha (i : ℕ) : a (i+1) = a i * q := by
    simp only [a,amp31,q,pow_succ]
    push_cast
    rw [show -R * ((i:ℝ) + 1 + 2) = -R * ((i:ℝ) + 2) + -R by ring,
      Real.exp_add]
    ring
  have he (i : ℕ) : f i * d^2 = g (i+1) - g i := by
    dsimp only [g,d]
    rw [hf,hf,ha]
    push_cast
    ring
  have hs : Summable f :=
    (packet32_good r (half_lt_self hR) 0).speed_sum (half_pos hR) ω _
  have ht : Tendsto a atTop (𝓝 0) :=
    (summable_abs_iff.mp ((amp31_sum r hR).of_nonneg_of_le (fun i => abs_nonneg (a i))
      (fun i => by
        rw [show a i = amp31 r R i * s ^ i from rfl,abs_mul,← hc]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))).tendsto_atTop_zero
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [g,mul_zero,zero_mul,zero_add,neg_zero] using
      ((hs.tendsto_atTop_zero.const_mul d).add ((ht.const_mul q).mul_const (ω 0))).neg
  have hsum (n : ℕ) : ∑ i ∈ Finset.range n, f i * d^2 = g n - g 0 := by
    refine (Finset.sum_congr rfl (fun i _ => he i)).trans ?_
    exact Finset.sum_range_sub g n
  have H := tendsto_nhds_unique (hs.mul_right (d^2)).hasSum.tendsto_sum_nat
    ((hg.sub_const (g 0)).congr' (Eventually.of_forall fun n => (hsum n).symm))
  rw [tsum_mul_right] at H
  rw [show amp31 r R 0 = a 0 by simp [a]]
  change (∑' i, f i) = a 0 * (ω 0 - d * ω 1) / d^2
  rw [eq_div_iff (pow_ne_zero 2 hd.ne'),H]
  unfold g
  rw [hf]
  unfold d
  push_cast
  ring

variable (h : Mesh34 L duo29) {α : ℕ → ℝ}
  (he : ∀ n, L.signal n = packet32 (α n) R 0)
  (u l : ℝ) (m : Fin 2)
include h he

theorem duo34_visible_iff (hR : 0 < R) {b : Frequency 2} {s : ℝ}
    (hb : ∀ i, Real.sin (mode (tower31 i) b) = 0)
    (hc : ∀ i, Real.cos (mode (tower31 i) b) = s ^ i)
    (hd : 0 < 1 - Real.exp (-R) * s)
    (j k : ℕ) (hj : j < 2) :
    L.train.generator ω levels25 drive23 u l b m (atom25 (start25 j))
      (highSpokes27.leaf k) ≠ 0 ↔
      α (2*k+j) ≠ 0 ∧ ω 0 ≠ (1-Real.exp (-R) * s) * ω 1 := by
  rw [duo34_entry_probe h ω he u l m hb j k hj,packet34_rate ω _ hR hc hd]
  constructor
  · intro hne
    constructor
    · intro ha
      exact hne (by simp [ha,amp31,symbol])
    · intro hw
      exact hne (by simp [hw,symbol])
  rintro ⟨ha,hw⟩
  exact div_ne_zero (symbol_ne_zero (abs_pos.mpr (div_ne_zero
    (mul_ne_zero (amp31_ne ha _ 0) (sub_ne_zero.mpr hw)) (pow_ne_zero _ hd.ne'))) le_rfl)
    (by norm_num)

/-- The same one of two fixed angles reads all nonzero links, both
centres, channels and every value of the external parameters. -/
theorem duo34_two_tests (hR : 0 < R) (hw : ω ≠ 0) :
    ∃ b ∈ ({0, fun _ => Real.pi} : Finset (Frequency 2)),
      ∀ (u l : ℝ) (m : Fin 2) (j k : ℕ), j < 2 → α (2*k+j) ≠ 0 →
        L.train.generator ω levels25 drive23 u l b m (atom25 (start25 j))
          (highSpokes27.leaf k) ≠ 0 := by
  let q := Real.exp (-R)
  have hq : 0 < q := Real.exp_pos _
  by_cases hh : ω 0 = (1-q) * ω 1
  · have hn : ω 0 ≠ (1-q*(-1)) * ω 1 := by
      intro he
      have h₁ : ω 1 = 0 := by
        exact (mul_eq_zero.mp (show q*ω 1 = 0 by linarith only [he,hh])).resolve_left hq.ne'
      have h₀ : ω 0 = 0 := by rw [hh,h₁,mul_zero]
      apply hw
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
    let b : Frequency 2 := fun _ => Real.pi
    have hv (i : ℕ) : mode (tower31 i) b = (i:ℝ)*Real.pi := by
      rw [tower31_mode]
      unfold b
      ring
    have hs (i : ℕ) : Real.sin (mode (tower31 i) b) = 0 := by rw [hv,Real.sin_nat_mul_pi]
    have hc (i : ℕ) : Real.cos (mode (tower31 i) b) = (-1:ℝ)^i := by rw [hv,Real.cos_nat_mul_pi]
    refine ⟨b,by simp [b],fun u l m j k hj ha => ?_⟩
    exact (duo34_visible_iff ω h he u l m hR hs hc
      (show 0 < 1-q*(-1) by linarith) j k hj).mpr ⟨ha,hn⟩
  have hs (i : ℕ) : Real.sin (mode (tower31 i) 0) = 0 := by simp [mode]
  have hc (i : ℕ) : Real.cos (mode (tower31 i) 0) = (1:ℝ)^i := by simp [mode]
  have hd : 0 < 1 - q * 1 := by
    rw [mul_one]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hR))
  refine ⟨0,by simp,fun u l m j k hj ha => ?_⟩
  exact (duo34_visible_iff ω h he u l m hR hs hc hd j k hj).mpr
    ⟨ha,by simpa only [mul_one] using hh⟩

theorem duo34_not_sparse (hR : 0 < R) (j : ℕ) (hj : j < 2)
    (ha : ∀ k, α (2*k+j) ≠ 0) (hw : ω ≠ 0) :
    ¬Column27 (L.train.generator ω levels25 drive23 u l) := by
  intro hf
  obtain ⟨b,_,hb⟩ := duo34_two_tests ω h he hR hw
  obtain ⟨n,hn⟩ := ((hf b 0 _ (atom27_sparse (start25 j))).off highSpokes27).exists
  exact hb u l 0 j n hj (ha n) hn

theorem duo34_not_local (hR : 0 < R) (j : ℕ) (hj : j < 2)
    (ha : ∀ k, α (2*k+j) ≠ 0) (hw : ω ≠ 0)
    (A : ℕ → ℝ) (H J : ℝ) (Ω : Frequency 2) {T : Train26 2} (hT : T.Local) :
    L.train.generator ω levels25 drive23 u l ≠ T.generator Ω A drive23 H J := by
  intro e
  apply duo34_not_sparse ω h he u l hR j hj ha hw
  rw [e]
  exact hT.column27 Ω (source27_sparse A H J)

theorem duo34_not_finite (hR : 0 < R) (j : ℕ) (hj : j < 2)
    (ha : ∀ k, α (2*k+j) ≠ 0) (hw : ω ≠ 0)
    (A : ℕ → ℝ) (H J : ℝ) (Ω : Frequency 2) (ls : List (Link25 2)) :
    L.train.generator ω levels25 drive23 u l ≠ generator25 ls Ω A drive23 H J := by
  intro e
  apply duo34_not_sparse ω h he u l hR j hj ha hw
  rw [e]
  exact generator27_sparse A H J Ω ls

omit he
theorem duo34_power_visible {r p : ℝ}
    (hp : ∀ n, L.signal n = packet32 (pairAmp29 r p n) R 0)
    (hr : r ≠ 0) (hR : 0 < R) (hw : ω ≠ 0) :
    ∃ b ∈ ({0, fun _ => Real.pi} : Finset (Frequency 2)),
      ∀ (u l : ℝ) (m : Fin 2) (j k : ℕ), j < 2 →
        L.train.generator ω levels25 drive23 u l b m (atom25 (start25 j))
          (highSpokes27.leaf k) ≠ 0 := by
  obtain ⟨b,hb,H⟩ := duo34_two_tests ω h hp hR hw
  exact ⟨b,hb,fun u l m j k hj => H u l m j k hj (div_ne_zero hr (by positivity))⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMShared.Optimum -/
section

/-! The best constant in the complex edge bound is the square root
of the maximal total number of visits to an unordered pair. -/
noncomputable section
namespace KAMDrift.MatrixNF.Mesh29
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable (M : Mesh29)

/-- Uniform test for arbitrary finite supports and complex edge coefficients. -/
def FiniteEstimate34 (C : ℝ) : Prop :=
  ∀ (s : Finset ℕ) (c : ℕ → ℂ),
    ‖∑ i ∈ s, c i • edge29 (M.hub i) (M.leaf i)‖ ≤ C * Real.sqrt (∑ i ∈ s, ‖c i‖^2)

theorem pairTest34 {C : ℝ} (hC : M.FiniteEstimate34 C) (s : Finset ℕ) (h k : ℕ) :
    (((s.filter (fun i => M.hub i = h ∧ M.leaf i = k)).card +
      (s.filter (fun i => M.hub i = k ∧ M.leaf i = h)).card : ℕ) : ℝ) ≤ C^2 := by
  let t := s.filter (fun i => M.hub i = h ∧ M.leaf i = k)
  let u := s.filter (fun i => M.hub i = k ∧ M.leaf i = h)
  have ht (i : ℕ) (hi : i ∈ t) : M.hub i = h ∧ M.leaf i = k :=
    (Finset.mem_filter.mp hi).2
  have hu (i : ℕ) (hi : i ∈ u) : M.hub i = k ∧ M.leaf i = h :=
    (Finset.mem_filter.mp hi).2
  change ((t.card + u.card : ℕ):ℝ) ≤ C^2
  by_cases he : h = k
  · have t0 : t = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      M.sep i ((ht i hi).1.trans (he.trans (ht i hi).2.symm))
    have u0 : u = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      M.sep i ((hu i hi).1.trans (he.symm.trans (hu i hi).2.symm))
    rw [t0,u0,Finset.card_empty,add_zero,Nat.cast_zero]
    exact sq_nonneg _
  have hd : Disjoint t u := Finset.disjoint_left.mpr fun i hi hj =>
    he ((ht i hi).1.symm.trans (hu i hj).1)
  rw [← Finset.card_union_of_disjoint hd]
  let c (i : ℕ) : ℂ := if M.hub i = h then 1 else -1
  have hb : ∀ i ∈ t ∪ u, (c i • edge29 (M.hub i) (M.leaf i)) (atom25 k) = atom25 h := by
    have hk : atom25 k h = 0 := lp.single_apply_ne _ _ _ he
    have hk' : atom25 k k = 1 := lp.single_apply_self _ _ _
    intro i hi
    rcases Finset.mem_union.mp hi with hi|hi
    · simp only [c,(ht i hi).1,(ht i hi).2,if_true,one_smul,edge29_apply,hk,hk',
      zero_smul,sub_zero]
    simp only [c,(hu i hi).1,(hu i hi).2,if_neg (Ne.symm he),neg_smul,one_smul,
      neg_apply,edge29_apply,hk,hk',zero_smul,zero_sub,neg_neg]
  let A := ∑ i ∈ t ∪ u, c i • edge29 (M.hub i) (M.leaf i)
  have hz : ‖A (atom25 k)‖ = ((t ∪ u).card:ℝ) := by
    unfold A
    rw [sum_apply,Finset.sum_congr rfl hb,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℂ,
      norm_smul,atom25_norm,mul_one,Complex.norm_natCast]
  have hz' : ((t ∪ u).card:ℝ) ≤ ‖A‖ := (le_of_eq hz.symm).trans
    ((A.le_opNorm (atom25 k)).trans_eq (by rw [atom25_norm,mul_one]))
  have hf : ∀ i, ‖c i‖ = 1 := fun i => by unfold c; split <;> simp
  have hh := hz'.trans (hC (t ∪ u) c)
  simp only [hf,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  rcases eq_or_ne (t ∪ u).card 0 with h0|h0
  · rw [h0,Nat.cast_zero]
    exact sq_nonneg _
  have hs := pow_le_pow_left₀ (Nat.cast_nonneg _) hh 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),sq] at hs
  exact le_of_mul_le_mul_right hs (by exact_mod_cast Nat.pos_of_ne_zero h0)

theorem estimate34_iff {C : ℝ} (hc : 0 ≤ C) :
    M.FiniteEstimate34 C ↔ M.PairBound34 ⌊C^2⌋₊ := by
  refine ⟨fun hf s h k => Nat.le_floor (M.pairTest34 hf s h k),fun hm s c => ?_⟩
  refine (M.edge34_unordered hm s c).trans ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_iff.mpr ⟨hc,Nat.floor_le (sq_nonneg C)⟩)

theorem estimate34_root (m : ℕ) :
    M.FiniteEstimate34 (Real.sqrt m) ↔ M.PairBound34 m := by
  rw [M.estimate34_iff (Real.sqrt_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),Nat.floor_natCast]

/-- Square-summable coefficients give unconditional operator norm convergence. -/
theorem edge34_summable {m : ℕ} (hm : M.PairBound34 m) (c : Space25) :
    Summable (fun i => c i • edge29 (M.hub i) (M.leaf i)) := by
  have hc : Summable (fun i => ‖c i‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      Memℓp.summable (by norm_num : 0 < (2:ENNReal).toReal) c.property
  refine summable_iff_vanishing_norm.mpr fun ε he => ?_
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp (hc.mul_left (m:ℝ)) (ε^2) (pow_pos he 2)
  refine ⟨s,fun t ht => (M.edge34_unordered hm t c).trans_lt ?_⟩
  have hb := hs t ht
  rw [← Finset.mul_sum,Real.norm_eq_abs] at hb
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  rw [Real.sq_sqrt (by positivity)]
  exact (le_abs_self _).trans_lt hb

private theorem edge34_finite_input (s : Finset ℕ) (c : ℕ → ℂ) :
    ∃ x : Space25, (∀ i, x i = if i ∈ s then c i else 0) ∧
      ‖x‖ = Real.sqrt (∑ i ∈ s, ‖c i‖^2) := by
  let x : Space25 := ∑ i ∈ s, c i • atom25 i
  have he (i : ℕ) : x i = if i ∈ s then c i else 0 := by
    have hh : x i = ∑ k ∈ s, (c k • atom25 k : Space25) i :=
      map_sum (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i) _ _
    rw [hh]
    by_cases hi : i ∈ s
    · rw [if_pos hi,Finset.sum_eq_single_of_mem i hi]
      · rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,atom25,lp.single_apply_self,mul_one]
      intro k _ hk
      rw [lp.coeFn_smul,Pi.smul_apply,atom25,lp.single_apply_ne _ _ _ (Ne.symm hk),smul_zero]
    rw [if_neg hi]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [lp.coeFn_smul,Pi.smul_apply,atom25,lp.single_apply_ne _ _ _
      (show i ≠ k from fun h => hi (h.symm ▸ hk)),smul_zero]
  refine ⟨x,he,?_⟩
  have hn : ‖x‖^2 = ∑' i, ‖x i‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ENNReal).toReal) x
  rw [← Real.sqrt_sq (norm_nonneg x),hn,tsum_eq_sum (s := s) (fun i hi => by
    rw [he,if_neg hi,norm_zero,zero_pow (by decide : 2 ≠ 0)])]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [he,if_pos hi])

/-- Even pointwise boundedness of the ordered prefixes for every ℓ² input
forces bounded multiplicity. The endpoint sets may both be infinite. -/
theorem pairBound34_of_bounded
    (hb : ∀ c : Space25, ∃ K : ℝ, ∀ n : ℕ,
      ‖∑ i ∈ Finset.range n, c i • edge29 (M.hub i) (M.leaf i)‖ ≤ K) :
    ∃ m, M.PairBound34 m := by
  let T (n : ℕ) : Space25 →L[ℂ] Op26 :=
    ∑ i ∈ Finset.range n, (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i).smulRight
      (edge29 (M.hub i) (M.leaf i))
  have he (n : ℕ) (x : Space25) : T n x =
      ∑ i ∈ Finset.range n, x i • edge29 (M.hub i) (M.leaf i) := by
    unfold T
    rw [sum_apply]
    rfl
  have hu : ∀ x, ∃ K : ℝ, ∀ n, ‖T n x‖ ≤ K := by
    simpa only [he] using hb
  obtain ⟨C,hC⟩ := banach_steinhaus (g := T) hu
  refine ⟨⌊C^2⌋₊,(M.estimate34_iff ((norm_nonneg _).trans (hC 0))).mp ?_⟩
  intro s c
  obtain ⟨x,hx,hx'⟩ := edge34_finite_input s c
  obtain ⟨n,hn⟩ := s.exists_nat_subset_range
  have hh : T n x = ∑ i ∈ s, c i • edge29 (M.hub i) (M.leaf i) := by
    rw [he,← Finset.sum_subset hn (f := fun i => x i • edge29 (M.hub i) (M.leaf i))
      (fun i _ hi => by rw [hx,if_neg hi,zero_smul])]
    exact Finset.sum_congr rfl fun i hi => by rw [hx,if_pos hi]
  rw [← hh,← hx']
  exact ((T n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))

theorem edge34_summable_iff :
    (∀ c : Space25, Summable (fun i => c i • edge29 (M.hub i) (M.leaf i))) ↔
      ∃ m, M.PairBound34 m := by
  refine ⟨fun hc => M.pairBound34_of_bounded fun x => ?_,fun ⟨_,hm⟩ => M.edge34_summable hm⟩
  obtain ⟨C,hC⟩ := (hc x).hasSum.tendsto_sum_nat.cauchySeq.isBounded_range.exists_norm_le
  exact ⟨C,fun n => hC _ (Set.mem_range_self n)⟩

theorem edge34_unbounded (hm : ¬∃ m, M.PairBound34 m) :
    ∃ c : Space25, ∀ K : ℝ, ∃ n : ℕ,
      K < ‖∑ i ∈ Finset.range n, c i • edge29 (M.hub i) (M.leaf i)‖ := by
  by_contra! h
  exact hm (M.pairBound34_of_bounded h)

end KAMDrift.MatrixNF.Mesh29

end
end

/- KAMShared.Power -/
section

/-! Both steps in block k have amplitude r/(k+1)^p. The shifts are
independent in both the layer and Fourier indices. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

theorem duo34_pairs : duo29.PairBound34 1 :=
  duo29.pairBound34_of_centres duo29_centres (duo29.multiplicity_one duo29_inj)

theorem duo34_square {r : ℝ} (hr : r ≠ 0) (p : ℝ) :
    square34 duo29 levels25 (pairAmp29 r p) ↔ 7/2 < p :=
  (square34_simple duo29_centres duo29_inj _ _).symm.trans (duo29_ordered_iff hr p)

theorem duo34_gap (n : ℕ) : gap34 duo29 levels25 n = highGap27 (n/2) := by
  rw [gap34,duo29_gap,abs_neg,abs_of_pos (highGap27_pos _)]

variable {ρ R r p : ℝ} (hr : r ≠ 0) (hρ : 0 < ρ) (hR : ρ < R) (hp : 1 < p)
  (δ : ℕ → ℕ → ℝ)

def powerLayers34 : Layers32 2 ρ where
  mask n := .pair (duo29.hub n) (duo29.leaf n) (duo29.sep n)
  signal n := packet32 (pairAmp29 r p n) R (δ n)
  pos := hρ
  good _ := packet32_good _ hR _
  summable := by
    simp only [packet32_cost _ hR]
    exact (pairAmp29_sum hr hp).mul_right _

theorem powerMesh34 : Mesh34 (powerLayers34 hr hρ hR hp δ) duo29 := ⟨fun _ => rfl⟩

theorem powerPacket34 (n : ℕ) :
    (powerLayers34 hr hρ hR hp δ).signal n = packet32 (pairAmp29 r p n) R (δ n) := rfl

theorem powerEnergy34 :
    Summable (energy34 (powerLayers34 hr hρ hR hp δ) duo29 levels25) ↔ 7/2 < p :=
  (packet34_energy hR (powerPacket34 hr hρ hR hp δ)).trans (duo34_square hr p)

theorem powerAbsolute34 :
    (∃ g, (powerLayers34 hr hρ hR hp δ).Gaps levels25 g) ↔ 4 < p := by
  let L := powerLayers34 hr hρ hR hp δ
  have hh : (Summable fun n => gap34 duo29 levels25 n * L.b n) ↔ 4 < p := by
    have he : (fun n => gap34 duo29 levels25 n * L.b n) =
        (fun n => (highGap27 (n/2) * |plainAmp28 r p (n/2)|) * factor32 ρ R) := by
      funext n
      rw [duo34_gap,Layers32.b,show L.signal n = _ from powerPacket34 hr hρ hR hp δ n,
        packet32_cost _ hR,← mul_assoc]
      rfl
    rw [he,summable_mul_right_iff (factor32_pos hR).ne',← plainAmp28_abs_iff hr p]
    exact repeat29_iff (fun k => highGap27 k * |plainAmp28 r p k|)
  constructor
  · rintro ⟨g,hg⟩
    exact hh.mp (hg.finite.of_nonneg_of_le (fun n =>
      mul_nonneg (abs_nonneg _) (L.nn n)) (fun n =>
        mul_le_mul_of_nonneg_right (hg.gap n) (L.nn n)))
  exact fun hs => ⟨_,fun _ => abs_nonneg _,fun _ => le_rfl,hh.mpr hs⟩

theorem powerRegular34 (Ω : Frequency 2) :
    Regular28 (powerLayers34 hr hρ hR hp δ).train levels25 Ω ↔ 7/2 < p :=
  (regular34_iff hR (powerMesh34 hr hρ hR hp δ) duo29_centres duo29_inj
    (powerPacket34 hr hρ hR hp δ) levels25 Ω).trans (duo34_square hr p)

variable {Ω ν : Frequency 2} {Ψ : Flows24 2} {Z : Chart24 2} {v : ℝ}

theorem Family34.power (f : Family34 Ω ν Ψ Z v) (hle : ρ ≤ 1/2) :
    Result34 (powerLayers34 hr hρ hR hp δ) duo29 1 Ω ν Ψ Z v ↔ 7/2 < p :=
  (f.packet_iff hle hR (powerMesh34 hr hρ hR hp δ) duo29_centres duo29_inj
    (powerPacket34 hr hρ hR hp δ)).trans (duo34_square hr p)

theorem Family34.strict (f : Family34 Ω ν Ψ Z v) (hle : ρ ≤ 1/2) :
    (Result34 (powerLayers34 hr hρ hR hp δ) duo29 1 Ω ν Ψ Z v ∧
      ¬∃ g, (powerLayers34 hr hρ hR hp δ).Gaps levels25 g) ↔
      7/2 < p ∧ p ≤ 4 := by
  rw [f.power hr hρ hR hp δ hle,powerAbsolute34,not_lt]

theorem Family34.threeQuarters (f : Family34 Ω ν Ψ Z v) :
    let L := powerLayers34 hr (show (0:ℝ) < 1/2 by norm_num)
      packet32_log_half (show (1:ℝ) < 15/4 by norm_num) δ
    Result34 L duo29 1 Ω ν Ψ Z v ∧ ¬∃ g, L.Gaps levels25 g :=
  (f.strict hr (show (0:ℝ) < 1/2 by norm_num)
    packet32_log_half (show (1:ℝ) < 15/4 by norm_num) δ le_rfl).mpr (by norm_num)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMShared.Dense -/
section

/-! Simultaneous noncommutation without fixing any shifts or excluding any
nonzero amplitude. We need a dense set of witnesses, not a common point
for all possible choices of the shift array. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ R : ℝ}

theorem dense34_trace {F : Point 2 → ℂ} (hp : 0 < ρ)
    (hf : DifferentiableOn ℂ F (strip 2 ρ)) {b : Frequency 2} (hb : F (lift b) ≠ 1) :
    Dense {x : Frequency 2 | F (lift x) ≠ 1} := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨x,hx⟩
  by_contra hn
  let y := b - x
  let L : ℂ → Point 2 := fun t => lift x + t • lift y
  let s := L ⁻¹' strip 2 ρ
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  have hs : IsOpen s := (strip_open 2 ρ).preimage hL.continuous
  have hc : Convex ℝ s := by
    intro t ht u hu a c ha hc hac
    have hlin : L (a • t + c • u) = a • L t + c • L u := by
      simp only [L,add_smul,smul_assoc,smul_add]
      rw [add_add_add_comm,← add_smul,hac,one_smul]
    change L (a • t + c • u) ∈ strip 2 ρ
    rw [hlin]
    exact strip_convex 2 ρ ht hu ha hc hac
  have hreal (t : ℝ) : L t = lift (x + t • y) := by
    funext j
    simp only [L,lift,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Complex.ofReal_add,Complex.ofReal_mul]
  have hR (t : ℝ) : (t : ℂ) ∈ s := by
    change L t ∈ strip 2 ρ
    rw [hreal]
    exact (real_lift _).mem hp
  have hm : Set.MapsTo L s (strip 2 ρ) := fun _ ht => ht
  have hV : ∀ᶠ t : ℝ in 𝓝 0, x + t • y ∈ U :=
    (show Continuous (fun t : ℝ => x + t • y) by fun_prop).continuousAt.preimage_mem_nhds
      (ho.mem_nhds (by simpa using hx))
  have hz : (0:ℂ) ∈ s := by simpa using hR 0
  have hg : DifferentiableOn ℂ (fun _ : ℂ => (1:ℂ)) s := differentiableOn_const _
  have hfg : Set.EqOn (F ∘ L) (fun _ => 1) s := by
    refine ((hf.comp hL.differentiableOn hm).analyticOnNhd hs).eqOn_of_preconnected_of_mem_closure
      (hg.analyticOnNhd hs) hc.isPreconnected hz (Metric.mem_closure_iff.mpr ?_)
    intro ε hε
    obtain ⟨t,ht,ht₀,ht₁⟩ := ((hV.filter_mono nhdsWithin_le_nhds).and
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < ε from
        (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (eventually_nhdsWithin_of_eventually_nhds
          (gt_mem_nhds hε)))).exists
    refine ⟨(t:ℂ),⟨?_,Complex.ofReal_ne_zero.mpr ht₀.ne'⟩,?_⟩
    · rw [Set.mem_ofPred_eq,Function.comp_apply,hreal]
      exact Classical.byContradiction fun he => hn ⟨_,ht,he⟩
    rw [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht₀]
    exact ht₁
  apply hb
  have hi := hfg (hR 1)
  rw [Function.comp_apply,hreal,one_smul,show x + y = b from add_sub_cancel _ _] at hi
  exact hi

theorem lift34_cont : Continuous (@lift 2) := by
  unfold lift
  exact continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

theorem packet34_flip (α R : ℝ) (δ : ℕ → ℝ) (b : Frequency 2) :
    let f := fun x => (packet32 α R δ).val (base25 x)
    f ![b 0,b 1 - Real.pi] = -f b := by
  dsimp only [Signal32.val]
  rw [← tsum_neg]
  refine tsum_congr fun i => ?_
  rw [Signal32.wave_base,Signal32.wave_base]
  simp only [packet32,tower31_mode,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [show ((i:ℝ)+1) * b 0 - (b 1 - Real.pi) + δ i =
    ((i:ℝ)+1) * b 0 - b 1 + δ i + Real.pi by ring,Real.sin_add_pi,mul_neg]

theorem packet34_some {α : ℝ} (hα : α ≠ 0) (hρ : 0 < ρ) (hR : ρ < R)
    (δ : ℕ → ℝ) : ∃ b, (packet32 α R δ).front (lift b) ≠ 1 := by
  let F := packet32 α R δ
  let f := fun b => F.val (base25 b)
  obtain ⟨_,c,hc,ht⟩ := packet33_test (hρ.trans hR)
  obtain ⟨b,_,hb⟩ := ht δ
  have hne : f b ≠ 0 := by
    rw [show f b = _ from packet33_scale α R δ (base25 b)]
    exact mul_ne_zero hα (abs_pos.mp (hc.trans_le hb))
  have hflip : f ![b 0,b 1 - Real.pi] = -f b := packet34_flip α R δ b
  obtain ⟨u,hu⟩ : ∃ u, 0 < f u := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨_,hflip.symm ▸ neg_pos.mpr h⟩
    exact ⟨_,h⟩
  let w : Frequency 2 := ![u 0,u 1 - Real.pi]
  have hw : f w < 0 := (packet34_flip α R δ u).trans_lt (neg_neg_of_pos hu)
  have hcont : Continuous f := by
    have hd : Continuous (F.ext ∘ lift) :=
      (packet32_good α hR δ).ext_diff.continuousOn.comp_continuous lift34_cont
        (fun b => (real_lift b).mem hρ)
    simpa only [Function.comp_def,Signal32.ext_lift,Complex.ofReal_re,f] using Complex.continuous_re.comp hd
  let z := min (f u) (Real.pi/2)
  have hz : 0 < z := lt_min hu (half_pos Real.pi_pos)
  obtain ⟨a,ha⟩ := intermediate_value_univ w u hcont (show z ∈ Set.Icc (f w) (f u)
    from ⟨(hw.trans hz).le,min_le_left _ _⟩)
  refine ⟨a,?_⟩
  rw [Signal32.front_lift,← sub_ne_zero,← norm_pos_iff]
  change 0 < ‖(Circle.exp (f a) : ℂ) - 1‖
  rw [ha]
  exact lt_of_lt_of_le (by positivity : 0 < 2 / Real.pi * |z|)
    (phase28_lower (by rw [abs_of_pos hz]; exact min_le_right _ _))

theorem dense34_noncommute {L : Layers32 2 ρ} {α : ℕ → ℝ} {δ : ℕ → ℕ → ℝ}
    (h : Mesh34 L duo29) (hR : ρ < R) (ha : ∀ i, α i ≠ 0)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) :
    Dense {b : Frequency 2 | ∀ k, ¬Commute (L.train.stepOp (base25 b) (2*k))
      (L.train.stepOp (base25 b) (2*k+1))} := by
  let V (i : ℕ) := {b : Frequency 2 | (L.signal i).front (lift b) ≠ 1}
  have ho (i : ℕ) : IsOpen (V i) := by
    have hc : Continuous ((L.signal i).front ∘ lift) :=
      (L.good i).front_smooth.continuousOn.comp_continuous lift34_cont
        (fun b => (real_lift b).mem L.pos)
    exact isOpen_ne_fun hc continuous_const
  have hd (i : ℕ) : Dense (V i) := by
    obtain ⟨b,hb⟩ := packet34_some (ha i) L.pos hR (δ i)
    rw [← he] at hb
    exact dense34_trace L.pos ((L.good i).front_smooth.differentiableOn (by simp)) hb
  refine (dense_iInter_of_isOpen ho hd).mono fun b hb k hk => ?_
  have hn (i : ℕ) : (Circle.exp (value33 L (base25 b) i) : ℂ) ≠ 1 := by
    rw [value33,← Signal32.front_lift]
    exact Set.mem_iInter.mp hb i
  have hm := duo34_commutator h (base25 b) k
  dsimp only at hm
  rw [hk.eq,sub_self,zero_apply,lp.coeFn_zero,Pi.zero_apply] at hm
  exact (mul_ne_zero (div_ne_zero (sub_ne_zero.mpr (hn _)) (by norm_num))
    (div_ne_zero (sub_ne_zero.mpr (hn _)) (by norm_num))) hm.symm

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMShared.Main -/
section

/-! The external-frequency selection is common to all admissible meshes.
The two-hub model includes sharp thresholds and simultaneous witnesses. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

def Complete34 (Ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) : Prop :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (γ v : ℝ) (Z : Chart24 2),
    Dynamics24 Ω levels25 drive23 Ψ ∧ (Ω,v) ∈ K ∧ 0 < γ ∧ Free18 (Fin.append ν Ω) γ 6 ∧
    Family34 Ω ν Ψ Z v ∧
    ∀ R : ℝ, 0 < R → ∃ T, Tests33 R T ∧
      ∀ (ρ r p : ℝ) (hr : r ≠ 0) (hρ : 0 < ρ) (hR : ρ < R) (hp : 1 < p)
        (δ : ℕ → ℕ → ℝ), ρ ≤ 1/2 →
        let L := powerLayers34 hr hρ hR hp δ
        (Result34 L duo29 1 Ω ν Ψ Z v ↔ 7/2 < p) ∧
        ((∃ g, L.Gaps levels25 g) ↔ 4 < p) ∧
        ((∃ b ∈ T, ∃ j < 2, Fails34 L b j) ↔ p ≤ 7/2) ∧
        (∀ (P : Point 2 → HS) (u l : ℝ) (m : Fin 2),
          (∀ b ∈ T, ∀ j < 2, MaxDom32 (L.train.generator Ω levels25 P u l b m)
            (atom25 (start25 j))) ↔ 7/2 < p) ∧
        Dense {b : Frequency 2 | ∀ k, ¬Commute (L.train.stepOp (base25 b) (2*k))
          (L.train.stepOp (base25 b) (2*k+1))} ∧
        (δ = 0 → ∃ b ∈ ({0, fun _ => Real.pi} : Finset (Frequency 2)),
          ∀ (u l : ℝ) (m : Fin 2) (j k : ℕ), j < 2 →
            L.train.generator Ω levels25 drive23 u l b m (atom25 (start25 j))
              (highSpokes27.leaf k) ≠ 0)

theorem Shared34.complete {Ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}
    (H : Shared34 Ω K) : Complete34 Ω K := by
  obtain ⟨Ψ,ν,γ,v,Z,hΨ,hu,hd,hf,f⟩ := H
  have hw : Ω ≠ 0 := by
    intro he
    exact (diagonal30_freq hd hf).1 (by rw [he]; simp)
  refine ⟨Ψ,ν,γ,v,Z,hΨ,hu,hd,hf,f,fun R h => ?_⟩
  obtain ⟨T,ht⟩ := tests33_exist h
  refine ⟨T,ht,fun ρ r p hr hρ hR hp δ hle => ?_⟩
  have hS := powerMesh34 hr hρ hR hp δ
  have he := powerPacket34 hr hρ hR hp δ
  refine ⟨f.power hr hρ hR hp δ hle,powerAbsolute34 hr hρ hR hp δ,?_,
    fun P u l m => ?_,dense34_noncommute hS hR (fun i => ?_) he,?_⟩
  · rw [ht.duo_failure hR hS he,duo34_square hr,not_lt]
  · exact (ht.duo_hubs hR hS he Ω P u l m).trans (duo34_square hr p)
  · unfold pairAmp29 plainAmp28
    exact div_ne_zero hr (by positivity)
  intro hh
  subst δ
  exact duo34_power_visible Ω hS he hr h hw

theorem shared_example34 :
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss26 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ Ω ∈ S, Ordered28 Ω sizes20 (forcing amplitude20) repeats18 (G Ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Complete31 Ω K ∧ Complete32 Ω K ∧ Complete33 Ω K ∧ Complete34 Ω K := by
  obtain ⟨_,_,_,_,_,S,hS,_,G,J,K,hR,hL,h⟩ := cross_example24
  refine ⟨S,hS,G,J,K,hR,hL.wave.limit,fun Ω hw => ?_⟩
  obtain ⟨hb,ht⟩ := h Ω hw
  exact ⟨hb.ordered28 (by norm_num) drive_cont27,ht.shared31.complete,ht.shared32.complete,ht.shared33.complete,
    ht.shared34.complete⟩

end KAMDrift.MatrixNF.TwoAngles

end
end
