import Wave32.Part03

/- KAMLimit.Stability -/
section

/-! Operator-norm stability of both limiting maps. The factors in the two
products may involve different projections. For the same masks and ripple
directions the error is at most the ℓ¹ distance of the amplitudes. -/

noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology

theorem Mask25.clm_lipschitz (M : Mask25) (z w : ℂ) :
    ‖M.clm z - M.clm w‖ ≤ ‖z - w‖ := by
  have hb : ‖1 - M.clm 0‖ ≤ 1 := by
    rw [norm_sub_rev]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [sub_apply,one_apply_eq_self,Mask25.clm_apply]
    simpa using M.close 0 x
  rw [M.clm_affine z,M.clm_affine w,add_sub_add_left_eq_sub,← sub_smul,
    sub_sub_sub_cancel_right,norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) hb

namespace Train26
variable {d : ℕ} (T U : Train26 d) (p q : Ang25 d)

def stepOp (n : ℕ) : Op26 := (T.link n).mask.clm ((T.link n).phase.val p)

theorem stepOp_norm (n : ℕ) (x : Space25) : ‖T.stepOp p n x‖ = ‖x‖ := by
  rw [stepOp,Mask25.clm_apply,Mask25.isometry]

theorem front_compare {δ : ℕ → ℝ}
    (h : ∀ n, ‖T.stepOp p n - U.stepOp q n‖ ≤ δ n) (n : ℕ) (x : Space25) :
    ‖T.front p n x - U.front q n x‖ ≤ (∑ i ∈ Finset.range n, δ i)*‖x‖ := by
  induction n with
  | zero => simp [front]
  | succ n ih =>
    change ‖T.stepOp p n (T.front p n x) - U.stepOp q n (U.front q n x)‖ ≤ _
    rw [Finset.sum_range_succ,add_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (T.stepOp p n (U.front q n x)) _).trans
      (add_le_add ?_ ?_)
    · rw [← map_sub,T.stepOp_norm]
      exact ih
    rw [← sub_apply]
    refine ((T.stepOp p n - U.stepOp q n).le_opNorm _).trans ?_
    rw [U.front_norm]
    exact mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)

theorem top_compare {δ : ℕ → ℝ} (hs : Summable δ)
    (h : ∀ n, ‖T.stepOp p n - U.stepOp q n‖ ≤ δ n) :
    ‖T.top p - U.top q‖ ≤ ∑' i, δ i := by
  have hn (i : ℕ) := (norm_nonneg _).trans (h i)
  apply ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg hn)
  intro x
  rw [sub_apply]
  refine le_of_tendsto ((T.front_apply_lim p x).sub (U.front_apply_lim q x)).norm
    (Eventually.of_forall fun n => ?_)
  exact (T.front_compare U p q h n x).trans
    (mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun i _ => hn i)) (norm_nonneg _))

theorem bottom_compare :
    ‖T.bottom p - U.bottom q‖ ≤ ‖T.top p - U.top q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [sub_apply,← T.top_norm p,map_sub,T.top_bottom,norm_sub_rev]
  have he : T.top p (U.bottom q x) - x = (T.top p - U.top q) (U.bottom q x) := by
    rw [sub_apply,U.top_bottom]
  rw [he]
  simpa only [U.bottom_norm] using (T.top p - U.top q).le_opNorm (U.bottom q x)

theorem act_compare (x : Pair25) :
    ‖T.act p x - U.act q x‖ ≤ ‖T.top p - U.top q‖ * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  rw [Pi.sub_apply,T.act_apply,U.act_apply,← sub_apply]
  exact ((T.top p - U.top q).le_opNorm (x m)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm x m) (norm_nonneg _))

theorem undo_compare (x : Pair25) :
    ‖T.undo p x - U.undo q x‖ ≤ ‖T.top p - U.top q‖ * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  rw [Pi.sub_apply,T.undo_apply,U.undo_apply,← sub_apply]
  exact ((T.bottom p - U.bottom q).le_opNorm (x m)).trans
    (mul_le_mul (T.bottom_compare U p q) (norm_le_pi_norm x m) (norm_nonneg _) (norm_nonneg _))

theorem ripple_compare (c : ℕ → Fin d) (a b : ℕ → ℝ)
    (ha : Summable fun n => |a n|) (hb : Summable fun n => |b n|)
    (hm : ∀ n, (T.link n).mask = (U.link n).mask)
    (ht : ∀ n, (T.link n).phase = ripple25 (c n) (a n))
    (hu : ∀ n, (U.link n).phase = ripple25 (c n) (b n)) :
    ‖T.top p - U.top p‖ ≤ ∑' n, |a n - b n| := by
  have hs : Summable fun n => |a n - b n| :=
    (ha.add hb).of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => abs_sub _ _)
  refine T.top_compare U p p hs fun n => ?_
  rw [stepOp,stepOp,hm n,ht n,hu n]
  exact (Mask25.clm_lipschitz _ _ _).trans (ripple25_lip _ _ _ _)

end Train26
end KAMDrift.MatrixNF

end
end

/- KAMLimit.Rate -/
section

/-! For the disjoint ladder the operator norm has an exact formula.
The upper bound uses the symmetric projection of the entire matching.
For the converse each single symmetric beam is an eigenvector. -/

noncomputable section
namespace KAMDrift.MatrixNF
variable {d : ℕ}

def LaneMap26 (A : Op26) (u : ℕ → ℂ) : Prop :=
  ∀ (x : Space25) (k : ℕ), let n := lane26 k
    A x k = turn25 (start25 n) (stop25 n) (u n) x k

namespace LaneMap26
variable {A B : Op26} {u v : ℕ → ℂ}

theorem eigen (h : LaneMap26 A u) (n : ℕ) :
    A (probe25 n) = u n • probe25 n := by
  apply lp.ext
  funext k
  rw [h,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases he : lane26 k = n
  · simp only [he,probe25,turn25_apply,avg25,beam25_left (separate26 n),
      beam25_right (separate26 n)]
    ring
  have hf : probe25 n k = 0 := beam25_off
    (fun e => he ((congrArg lane26 e).trans (lane26_start n)))
    (fun e => he ((congrArg lane26 e).trans (lane26_stop n)))
  have hi : probe25 n (start25 (lane26 k)) = 0 := beam25_off
    (fun e => he (((lane26_start _).symm.trans (congrArg lane26 e)).trans (lane26_start n)))
    (fun e => he (((lane26_start _).symm.trans (congrArg lane26 e)).trans (lane26_stop n)))
  have hj : probe25 n (stop25 (lane26 k)) = 0 := beam25_off
    (fun e => he (((lane26_stop _).symm.trans (congrArg lane26 e)).trans (lane26_start n)))
    (fun e => he (((lane26_stop _).symm.trans (congrArg lane26 e)).trans (lane26_stop n)))
  simp only [turn25_apply,avg25,hf,hi,hj,add_zero,zero_div,mul_zero,zero_mul]

theorem lower (ha : LaneMap26 A u) (hb : LaneMap26 B v) (n : ℕ) :
    ‖u n - v n‖ ≤ ‖A-B‖ := by
  have hn : 0 < ‖probe25 n‖ := by
    apply lt_of_lt_of_le zero_lt_one
    have h := KAMInfinite.small_coord (probe25 n) (start25 n)
    rwa [probe25,beam25_left (separate26 n),norm_one] at h
  have h := (A-B).le_opNorm (probe25 n)
  rw [sub_apply,ha.eigen,hb.eigen,← sub_smul,norm_smul] at h
  exact le_of_mul_le_mul_right h hn

theorem upper {r : ℝ} (ha : LaneMap26 A u) (hb : LaneMap26 B v)
    (hr : ∀ n, ‖u n - v n‖ ≤ r) : ‖A-B‖ ≤ r := by
  have hn := (norm_nonneg _).trans (hr 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hn fun x => ?_
  have hproj : ‖symProj25 x‖ ≤ ‖x‖ := by
    have e : ‖x‖^2 = ‖symProj25 x‖^2 + ‖x-symProj25 x‖^2 :=
      parProj25_pythagoras _ (mate25_inv liftSwap25) x
    nlinarith only [e,norm_nonneg x,sq_nonneg (‖x-symProj25 x‖)]
  refine le_trans (b:=‖(r:ℂ) • symProj25 x‖) ?_ ?_
  · refine lp.norm_mono (by norm_num) fun k => ?_
    rw [sub_apply,lp.coeFn_sub,Pi.sub_apply,ha,hb,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
    let n := lane26 k
    change ‖turn25 (start25 n) (stop25 n) (u n) x k -
      turn25 (start25 n) (stop25 n) (v n) x k‖ ≤ _
    have hs : mate25 liftSwap25 (start25 n) = stop25 n := by
      rw [start25,stop25,mate25_left,liftSwap25_hit]
    have ht : mate25 liftSwap25 (stop25 n) = start25 n := by
      rw [← hs]; exact mate25_inv _ _
    by_cases hi : k = start25 n
    · rw [hi,turn25_apply,turn25_apply,beam25_left (separate26 n),mul_one,mul_one,
        add_sub_add_left_eq_sub,← sub_mul,sub_sub_sub_cancel_right,norm_mul,
        symProj25,parProj25_apply,hs]
      exact mul_le_mul_of_nonneg_right (hr n) (norm_nonneg _)
    by_cases hj : k = stop25 n
    · rw [hj,turn25_apply,turn25_apply,beam25_right (separate26 n),mul_one,mul_one,
        add_sub_add_left_eq_sub,← sub_mul,sub_sub_sub_cancel_right,norm_mul,
        symProj25,parProj25_apply,ht,avg25,avg25,add_comm (x (stop25 n))]
      exact mul_le_mul_of_nonneg_right (hr n) (norm_nonneg _)
    rw [turn25_off hi hj,turn25_off hi hj,sub_self,norm_zero]
    exact mul_nonneg hn (norm_nonneg _)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left hproj hn

end LaneMap26

def lanePhase26 (c : Fin d) (a : ℕ → ℝ) (p : Ang25 d) (n : ℕ) : ℂ :=
  (ripple25 c (a n)).val p

theorem ladder26_top_rows (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)
    (p : Ang25 d) : LaneMap26 ((ladder26 c a ha).top p) (lanePhase26 c a p) :=
  fun x _ => ladder26_row c a ha p x _ _ (ladder26 c a ha).front_lim rfl

theorem ladder26_front_rows (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)
    (p : Ang25 d) (m : ℕ) : LaneMap26 ((ladder26 c a ha).front p m)
      (fun n => if n < m then lanePhase26 c a p n else 1) := by
  intro x k
  dsimp only
  split
  · exact ladder26_after c a ha p x _ m (by assumption) rfl
  rw [turn25_one]
  exact ladder26_before c a ha p x _ m (by omega) rfl

theorem exact_ripple26 (c : Fin d) (p : Ang25 d) {a b : ℝ}
    (h : |a-b| ≤ Real.pi) :
    ‖((ripple25 c a).val p : ℂ) - (ripple25 c b).val p‖ =
      2 * Real.sin (|a-b| * |(p c : ℂ).im| / 2) := by
  have he : (ripple25 c a).val p =
      (ripple25 c (a-b)).val p * (ripple25 c b).val p := by
    simp only [ripple25,← Circle.exp_add,sub_mul,sub_add_cancel]
  have hp := (Complex.abs_im_le_norm (p c : ℂ)).trans (Circle.norm_coe _).le
  have ht : |(a-b)*(p c : ℂ).im/2| ≤ Real.pi := by
    rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [mul_le_of_le_one_right (abs_nonneg (a-b)) hp,Real.pi_pos]
  rw [he,Circle.coe_mul,← sub_one_mul,norm_mul,Circle.norm_coe,mul_one]
  change ‖(Circle.exp ((a-b) * (p c : ℂ).im) : ℂ) - 1‖ = _
  rw [Circle.coe_exp,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,Real.abs_sin_eq_sin_abs_of_abs_le_pi ht,abs_div,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]

theorem chord26_mono {x y t : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi)
    (ht : |t| ≤ 1) :
    2 * Real.sin (x*|t|/2) ≤ 2 * Real.sin (y*|t|/2) := by
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
  · exact le_trans (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ 0) (by positivity)
  · exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right (hx.trans hxy) ht).trans hy) zero_le_two
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxy (abs_nonneg _)) zero_le_two

theorem ladder26_exact (c : Fin d) (p : Ang25 d) {a b : ℕ → ℝ}
    (ha : Summable fun n => |a n|) (hb : Summable fun n => |b n|)
    (m : ℕ) (hm : ∀ n, |a n-b n| ≤ |a m-b m|) (hp : |a m-b m| ≤ Real.pi) :
    ‖(ladder26 c a ha).top p - (ladder26 c b hb).top p‖ =
      2 * Real.sin (|a m-b m| * |(p c : ℂ).im| / 2) := by
  have h := ladder26_top_rows c a ha p
  have g := ladder26_top_rows c b hb p
  refine le_antisymm (h.upper g fun i => ?_) ?_
  · rw [lanePhase26,lanePhase26,exact_ripple26 c p ((hm i).trans hp)]
    exact chord26_mono (abs_nonneg _) (hm i) hp
      ((Complex.abs_im_le_norm _).trans (Circle.norm_coe _).le)
  rw [← exact_ripple26 c p hp]
  exact h.lower g m

theorem ladder26_exact_tail (c : Fin d) (p : Ang25 d) {a : ℕ → ℝ}
    (ha : Summable fun n => |a n|) (m : ℕ)
    (hm : ∀ n, m ≤ n → |a n| ≤ |a m|) (hp : |a m| ≤ Real.pi) :
    ‖(ladder26 c a ha).front p m - (ladder26 c a ha).top p‖ =
      2 * Real.sin (|a m| * |(p c : ℂ).im| / 2) := by
  have h := ladder26_front_rows c a ha p m
  have g := ladder26_top_rows c a ha p
  have ht := (Complex.abs_im_le_norm (p c : ℂ)).trans (Circle.norm_coe _).le
  have e (i : ℕ) (hi : m ≤ i) : ‖1 - lanePhase26 c a p i‖ =
      2 * Real.sin (|a i| * |(p c : ℂ).im| / 2) := by
    simpa only [lanePhase26,ripple25_zero,Circle.coe_one,zero_sub,abs_neg]
      using exact_ripple26 c p (a:=0) (b:=a i) (by rw [zero_sub,abs_neg]; exact (hm i hi).trans hp)
  refine le_antisymm (h.upper g fun i => ?_) ?_
  · split
    · rw [sub_self,norm_zero,← e m le_rfl]
      exact norm_nonneg _
    next hi =>
      rw [e i (le_of_not_gt hi)]
      exact chord26_mono (abs_nonneg _) (hm i (le_of_not_gt hi)) hp ht
  simpa only [lt_self_iff_false,if_false,e m le_rfl] using h.lower g m

def dyadic26 (c : Fin d) (r : ℝ) := ladder26 c (geometric26 r) (geometric26_sum r)

theorem dyadic26_exact (c : Fin d) (p : Ang25 d) {r s : ℝ} (h : |r-s| ≤ Real.pi) :
    ‖(dyadic26 c r).top p - (dyadic26 c s).top p‖ =
      2 * Real.sin (|r-s| * |(p c : ℂ).im| / 2) := by
  have hm (n : ℕ) : |geometric26 r n - geometric26 s n| ≤ |geometric26 r 0 - geometric26 s 0| := by
    simp only [geometric26,pow_zero,mul_one,← sub_mul,abs_mul,abs_pow,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  simpa only [dyadic26,geometric26,pow_zero,mul_one] using ladder26_exact c p
    (geometric26_sum r) (geometric26_sum s) 0 hm (by simpa [geometric26] using h)

theorem dyadic26_exact_tail (c : Fin d) (p : Ang25 d) {r : ℝ} (h : |r| ≤ Real.pi) (m : ℕ) :
    ‖(dyadic26 c r).front p m - (dyadic26 c r).top p‖ =
      2 * Real.sin (|r| * (1/2:ℝ)^m * |(p c : ℂ).im| / 2) := by
  have hm (n : ℕ) (hn : m ≤ n) : |geometric26 r n| ≤ |geometric26 r m| := by
    simp only [geometric26,abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) (abs_nonneg _)
  have hp : |geometric26 r m| ≤ Real.pi := by
    rw [geometric26,abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans h
  simpa only [dyadic26,geometric26,abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    using ladder26_exact_tail c p (geometric26_sum r) m hm hp

end KAMDrift.MatrixNF

end
end

/- KAMLimit.Sharp -/
section

/-! The worst real angle is attained at a crest. A cubic remainder
estimate quantifies the leading truncation constant. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology
variable {d : ℕ}

theorem chord26_peak (c : Fin d) {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ Real.pi)
    (F : Ang25 d → ℝ) (hf : ∀ p, F p = 2 * Real.sin (a * |(p c : ℂ).im| / 2)) :
    IsGreatest (Set.range F) (2 * Real.sin (a/2)) := by
  refine ⟨⟨crest26 d,?_⟩,?_⟩
  · simp only [hf,crest26,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_two,
      abs_one,mul_one]
  rintro _ ⟨p,rfl⟩
  rw [hf]
  have he := (Complex.abs_im_le_norm (p c : ℂ)).trans (Circle.norm_coe _).le
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  exact Real.sin_le_sin_of_le_of_le_pi_div_two
    (le_trans (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ 0) (by positivity))
    (div_le_div_of_nonneg_right hu zero_le_two)
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right ha he) zero_le_two)

theorem dyadic26_peak (c : Fin d) {r s : ℝ} (h : |r-s| ≤ Real.pi) :
    IsGreatest (Set.range fun p => ‖(dyadic26 c r).top p - (dyadic26 c s).top p‖)
      (2 * Real.sin (|r-s|/2)) :=
  chord26_peak c (abs_nonneg _) h _ (fun p => dyadic26_exact c p h)

def peakError26 (c : Fin d) (r : ℝ) (m : ℕ) :=
  ⨆ p, ‖(dyadic26 c r).front p m - (dyadic26 c r).top p‖

theorem dyadic26_peak_tail (c : Fin d) {r : ℝ} (h : |r| ≤ Real.pi) (m : ℕ) :
    IsGreatest (Set.range fun p => ‖(dyadic26 c r).front p m - (dyadic26 c r).top p‖)
      (2 * Real.sin (|r| * (1/2:ℝ)^m / 2)) :=
  chord26_peak c (by positivity)
    ((mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans h)
    _ (fun p => dyadic26_exact_tail c p h m)

theorem peakError26_eq (c : Fin d) {r : ℝ} (h : |r| ≤ Real.pi) (m : ℕ) :
    peakError26 c r m = 2 * Real.sin (|r| * (1/2:ℝ)^m / 2) :=
  (dyadic26_peak_tail c h m).csSup_eq

theorem peakError26_cubic (c : Fin d) {r : ℝ} (h : |r| ≤ Real.pi) (m : ℕ) :
    let a := |r| * (1/2:ℝ)^m
    0 ≤ a - peakError26 c r m ∧ a - peakError26 c r m ≤ a^3/24 := by
  rw [peakError26_eq c h]
  intro a
  have ha : 0 ≤ a/2 := by unfold a; positivity
  constructor
  · change 0 ≤ a - 2 * Real.sin (a / 2)
    linarith only [Real.sin_le ha]
  change a - 2 * Real.sin (a / 2) ≤ a^3/24
  linarith only [Real.sin_ge_sub_cube ha]

theorem peakError26_leading (c : Fin d) {r : ℝ} (h : |r| ≤ Real.pi) :
    Tendsto (fun m => peakError26 c r m / (1/2:ℝ)^m) atTop (𝓝 |r|) := by
  have hp : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have he : Tendsto (fun m : ℕ => |r|^3 * ((1/2:ℝ)^m)^2 / 24) atTop (𝓝 0) := by
    simpa only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_div] using
      ((hp.pow 2).const_mul (|r|^3)).div_const 24
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun m : ℕ => |r| - |r|^3 * ((1/2:ℝ)^m)^2 / 24) atTop (𝓝 |r|) by
      simpa only [sub_zero] using he.const_sub |r|) tendsto_const_nhds ?_ ?_
  · intro m
    apply (le_div_iff₀ (by positivity : (0:ℝ) < (1/2:ℝ)^m)).mpr
    linarith only [(peakError26_cubic c h m).2]
  intro m
  apply (div_le_iff₀ (by positivity : (0:ℝ) < (1/2:ℝ)^m)).mpr
  linarith only [(peakError26_cubic c h m).1]

end KAMDrift.MatrixNF

end
end

/- KAMLimit.Optimal -/
section

/-! On the geometric ladder the finite products are optimal in operator
norm among all perturbations of identity of the prescribed rank.
Competitors can depend on the angle and need not be unitary. -/
noncomputable section
namespace KAMDrift.MatrixNF
variable {d m : ℕ} {F : Op26}

/-- The range lies in a complex subspace of dimension at most m. -/
def RankBound26 (F : Op26) (m : ℕ) : Prop :=
  ∃ W : Submodule ℂ Space25, FiniteDimensional ℂ W ∧ Module.finrank ℂ W ≤ m ∧
    ∀ x, F x ∈ W

theorem ladder26_rank (c : Fin d) (p : Ang25 d) {a : ℕ → ℝ}
    (ha : Summable fun n => |a n|) (m : ℕ) :
    RankBound26 ((ladder26 c a ha).front p m - 1) m := by
  let V := fun j : Fin m => probe25 j.val
  let W := Submodule.span ℂ (Set.range V)
  refine ⟨W,FiniteDimensional.span_of_finite ℂ (Set.finite_range V),?_,fun x => ?_⟩
  · exact (finrank_range_le_card (R:=ℂ) V).trans (Fintype.card_fin m).le
  rw [sub_apply,one_apply_eq_self]
  suffices ∀ n, n ≤ m → (ladder26 c a ha).front p n x - x ∈ W from this m le_rfl
  intro n hn
  induction n with
  | zero => simp [Train26.front]
  | succ n ih =>
    rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
    let y := (ladder26 c a ha).front p n x
    change (y + _ • probe25 n) - x ∈ W
    rw [add_sub_right_comm]
    exact W.add_mem (ih (by omega)) (W.smul_mem _
      (Submodule.subset_span ⟨⟨n,hn⟩,rfl⟩))

theorem probe26_off {k i : ℕ} (h : lane26 k ≠ i) : probe25 i k = 0 :=
  beam25_off (fun e => h ((congrArg lane26 e).trans (lane26_start i)))
    (fun e => h ((congrArg lane26 e).trans (lane26_stop i)))

theorem RankBound26.kill (h : RankBound26 F m) :
    ∃ x : Space25, x ≠ 0 ∧ F x = 0 ∧
      (∀ k, m < lane26 k → x k = 0) ∧
      ∀ (A : Op26) (u : ℕ → ℂ), LaneMap26 A u → ∀ k, A x k = u (lane26 k) * x k := by
  obtain ⟨W,hf,hw,he⟩ := h
  let B : Fin (m+1) → W := fun i => ⟨F (probe25 i),he _⟩
  have hd : ¬LinearIndependent ℂ B := by
    intro hi
    have hc := hi.fintype_card_le_finrank
    rw [Fintype.card_fin] at hc
    omega
  obtain ⟨g,hg,j,hj⟩ := Fintype.not_linearIndependent_iff.mp hd
  let x := ∑ i : Fin (m+1), g i • probe25 i
  refine ⟨x,?_,?_,?_,?_⟩
  · intro hz
    have hz' := congrArg (fun z : Space25 => z (start25 j)) hz
    simp only [x,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      lp.coeFn_zero,Pi.zero_apply] at hz'
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),probe25,beam25_left (separate26 _),
      mul_one] at hz'
    · exact hj hz'
    intro i _ hi
    rw [probe26_off (by rw [lane26_start]; exact fun e => hi (Fin.ext e.symm)),mul_zero]
  · have h := congrArg (fun y : W => (y : Space25)) hg
    simp only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,B] at h
    simpa only [x,map_sum,map_smul] using h
  · intro k hk
    simp only [x,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (probe26_off (by omega))
  intro A u ha k
  simp only [x,map_sum,map_smul,ha.eigen,lp.coeFn_sum,Finset.sum_apply,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases e : lane26 k = i.val
  · rw [e]; ring
  rw [probe26_off e,mul_zero,mul_zero,mul_zero]

theorem RankBound26.lower (h : RankBound26 F m) {A : Op26} {u : ℕ → ℂ}
    (ha : LaneMap26 A u) {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ i, i ≤ m → r ≤ ‖u i - 1‖) :
    r ≤ ‖A - (1 + F)‖ := by
  obtain ⟨x,hx,hF,hoff,he⟩ := h.kill
  have h1 : ‖(r:ℂ) • x‖ ≤ ‖(A - (1 + F)) x‖ := by
    refine lp.norm_mono (by norm_num) fun k => ?_
    rw [sub_apply,add_apply,one_apply_eq_self,hF,add_zero,lp.coeFn_sub,Pi.sub_apply,
      lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,he A u ha,← sub_one_mul,norm_mul,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    by_cases hk : lane26 k ≤ m
    · exact mul_le_mul_of_nonneg_right (hu _ hk) (norm_nonneg _)
    rw [hoff k (lt_of_not_ge hk),norm_zero,mul_zero,mul_zero]
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at h1
  exact le_of_mul_le_mul_right (h1.trans ((A-(1+F)).le_opNorm x)) (norm_pos_iff.mpr hx)

/-- The finite product attains the minimum for every fixed angle. -/
theorem ladder26_best (c : Fin d) (p : Ang25 d) {a : ℕ → ℝ}
    (ha : Summable fun n => |a n|) (ht : Antitone fun n => |a n|)
    (hu : |a 0| ≤ Real.pi) (m : ℕ) :
    let T := ladder26 c a ha
    IsLeast {e : ℝ | ∃ F : Op26, RankBound26 F m ∧ ‖T.top p - (1 + F)‖ = e}
      (2 * Real.sin (|a m| * |(p c : ℂ).im| / 2)) := by
  intro T
  have hb (i : ℕ) : |a i| ≤ Real.pi := (ht (Nat.zero_le i)).trans hu
  have he (i : ℕ) : ‖lanePhase26 c a p i - 1‖ =
      2 * Real.sin (|a i| * |(p c : ℂ).im| / 2) := by
    simpa only [lanePhase26,ripple25_zero,Circle.coe_one,sub_zero]
      using exact_ripple26 c p (a:=a i) (b:=0) (by rw [sub_zero]; exact hb i)
  refine ⟨⟨T.front p m - 1,ladder26_rank c p ha m,?_⟩,?_⟩
  · rw [add_sub_cancel, norm_sub_rev]
    exact ladder26_exact_tail c p ha m (fun _ hi => ht hi) (hb m)
  rintro _ ⟨F,hF,rfl⟩
  refine hF.lower (ladder26_top_rows c a ha p) ((norm_nonneg _).trans (he m).le)
    (fun i hi => ?_)
  rw [he i]
  exact chord26_mono (abs_nonneg _) (ht hi) (hb i)
    ((Complex.abs_im_le_norm _).trans (Circle.norm_coe _).le)

theorem geometric26_antitone (r : ℝ) : Antitone fun n => |geometric26 r n| := by
  intro m n h
  simp only [geometric26,abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (abs_nonneg _)

theorem dyadic26_best (c : Fin d) (p : Ang25 d) {r : ℝ} (h : |r| ≤ Real.pi) (m : ℕ) :
    let T := dyadic26 c r
    IsLeast {e : ℝ | ∃ F : Op26, RankBound26 F m ∧ ‖T.top p - (1 + F)‖ = e}
      (2 * Real.sin (|r| * (1/2:ℝ)^m * |(p c : ℂ).im| / 2)) := by
  simpa only [dyadic26,geometric26,abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    using ladder26_best c p (geometric26_sum r) (geometric26_antitone r)
      (by simpa [geometric26] using h) m

/-- Uniform minimization is over all angle-dependent finite-rank corrections,
with no regularity assumptions. A single continuous family attains the bound. -/
theorem dyadic26_best_uniform (c : Fin d) {r : ℝ} (h : |r| ≤ Real.pi) (m : ℕ) :
    let T := dyadic26 c r
    IsLeast {e : ℝ | ∃ F : Ang25 d → Op26, ∀ p, RankBound26 (F p) m ∧
      ‖T.top p - (1 + F p)‖ ≤ e} (2 * Real.sin (|r| * (1/2:ℝ)^m / 2)) := by
  intro T
  refine ⟨⟨fun p => T.front p m - 1,fun p => ⟨ladder26_rank c p _ m,?_⟩⟩,?_⟩
  · rw [add_sub_cancel,norm_sub_rev]
    exact (dyadic26_peak_tail c h m).2 ⟨p,rfl⟩
  rintro e ⟨F,hF⟩
  let p := crest26 d
  have hb := (dyadic26_best c p h m).2
    (show ‖T.top p - (1 + F p)‖ ∈ _ from ⟨F p,(hF p).1,rfl⟩)
  simpa only [p,crest26,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_two,
    abs_one,mul_one] using hb.trans (hF p).2

end KAMDrift.MatrixNF

end
end

/- KAMLimit.Main -/
section

/-! A non-vacuous four-angle model. One base torus works for every
absolutely summable amplitude sequence at once. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory Filter Topology

theorem ladder26_hol {d : ℕ} {ρ : ℝ} (hr : 0 < ρ) (c : Fin d)
    (a : ℕ → ℝ) (ha : Summable fun i => |a i|) :
    Train26.Hol ρ (ladder26 c a ha).top :=
  (ladder26 c a ha).hol_of_strip hr
    ((ladder26 c a ha).onStrip_ripple ρ (fun _ => c) a ha (fun _ => rfl))
    _ (ladder26 c a ha).front_lim

theorem dyadic26_analytic {d : ℕ} (c : Fin d) (p : Ang25 d) (r : ℝ) :
    AnalyticAt ℝ (fun t => (dyadic26 c t).top p) r ∧
    AnalyticAt ℝ (fun t => (dyadic26 c t).bottom p) r :=
  Train26.scaling_analytic (dyadic26 c) (fun _ => c) (geometric26 1)
    (geometric26_sum 1) (fun _ _ => rfl) (fun t n => by
      change ripple25 c (geometric26 t n) = ripple25 c (t * geometric26 1 n)
      simp only [geometric26,one_mul]) p r

namespace TwoAngles
variable {ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}

def Witness26 (ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ u : ℝ) (Z : Chart24 2),
    (ω,u) ∈ K ∧ 0 < δ ∧ Free18 (Fin.append ν ω) δ 6 ∧
    ∀ (c : Fin 2) (a : ℕ → ℝ) (ha : Summable fun n => |a n|),
      let T := ladder26 c a ha
      Dynamics26 T ω levels25 drive23 (T.family Ψ) ∧
      (∀ x : State25 2, TendstoUniformly (fun n (w : (ℝ × ℝ) × ℝ) =>
        (family25 (T.steps n) Ψ w.1 w.2 (net25 (T.steps n) x)).2)
        (fun w => (T.family Ψ w.1 w.2 (T.homeo x)).2) atTop) ∧
      ∀ h : ℝ × ℝ, Window24 h →
      Torus21 (T.family Ψ h) ω ν (1/2) (T.atlas Z (same21 u,h)) ∧
      (∀ t p q, Active24 h.1 h.2 (T.family Ψ h t (p,T.atlas Z (same21 u,h) p q)).2) ∧
      ∀ t p q,
        let e := ‖(T.family Ψ h t (p,T.atlas Z (same21 u,h) p q)).2 -
          (T.family Ψ 0 t (p,T.atlas Z (same21 u,0) p q)).2‖
        ‖h‖/40 ≤ e ∧ e ≤ 14*|h.1| + |h.2|

theorem Witness24.limit (H : Witness24 ω K) : Witness26 ω K ∧ Timed26 ω := by
  obtain ⟨Ψ,ν,δ,u,Z,hΨ,hu,hd,hf,ht⟩ := H
  refine ⟨⟨Ψ,ν,δ,u,Z,hu,hd,hf,fun c a ha => ?_⟩,timed26 (timed25 hd hf)⟩
  let T := ladder26 c a ha
  have hb : Train26.SameBase Ψ ω := fun p => (hΨ.flow p).base
  refine ⟨hΨ.limit T (ladder26_local c a ha),T.time_uniform hΨ,fun h hh => ?_⟩
  obtain ⟨hc,hx,hy⟩ := ht h hh
  refine ⟨T.torus (ladder26_hol (by norm_num) c a ha) hc,?_,?_⟩
  · intro t p q
    rw [Train26.family,Train26.atlas,← Train26.graph,Train26.intertwine]
    exact T.active _ (hx t p q)
  intro t p q
  dsimp only [Train26.atlas]
  rw [Train26.track _ hb]
  exact hy t p q

theorem limit_example26 :
    (∀ n, levels25 (start25 n) = 1 ∧ levels25 (stop25 n) = 8) ∧
    (∀ (c : Fin 2) (a : ℕ → ℝ) (ha : Summable fun n => |a n|) (ω : Frequency 2)
      (h l : ℝ), h ≠ 0 →
      ((∃ ls : List (Link25 2), driven26 c a ha ω h l = generator25 ls ω levels25 drive23 h l)
        ↔ ∀ᶠ n in atTop, a n = 0)) ∧
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss26 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ ω ∈ S, Limit26 ω sizes20 (forcing amplitude20) repeats18 (G ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Witness26 ω K ∧ Timed26 ω := by
  obtain ⟨_,_,_,_,_,S,hS,_,G,J,K,hR,hL,h⟩ := cross_example24
  exact ⟨slots25,driven26_finite_iff,S,hS,G,J,K,hR,hL.wave.limit,fun ω hw =>
    ⟨(h ω hw).1.limit (by norm_num),(h ω hw).2.limit⟩⟩

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMLimit.PairCompact -/
section

/-! Single-pair trains perturb identity compactly. Inserting a parallel
phase bank before or after such a train preserves its distance, modulo
the compact operators, to identity. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {T : Train26 d}

theorem RankBound26.compact {F : Op26} {m : ℕ} (h : RankBound26 F m) :
    IsCompactOperator F := by
  obtain ⟨W,hf,_,he⟩ := h
  let _ : ProperSpace W := FiniteDimensional.proper ℂ W
  let g : Space25 →L[ℂ] W := F.codRestrict W he
  exact ((isCompactOperator_id (E:=W)).comp_clm g).clm_comp W.subtypeL

def Train26.Singles (T : Train26 d) : Prop :=
  ∀ n, ∃ (i j : ℕ) (h : i ≠ j), (T.link n).mask = Mask25.pair i j h

theorem Train26.Local.singles (h : T.Local) : T.Singles := by
  obtain ⟨_,_,_,hh⟩ := h 0
  intro n
  obtain ⟨i,j,hn,e,_⟩ := hh n
  exact ⟨i,j,hn,e⟩

theorem Train26.Singles.rank (h : T.Singles) (p : Ang25 d) (m : ℕ) :
    RankBound26 (T.front p m - 1) m := by
  choose i j hn he using h
  let V := fun k : Fin m => beam25 (i k) (j k)
  let W := Submodule.span ℂ (Set.range V)
  refine ⟨W,FiniteDimensional.span_of_finite ℂ (Set.finite_range V),?_,fun x => ?_⟩
  · exact (finrank_range_le_card (R:=ℂ) V).trans (Fintype.card_fin m).le
  rw [sub_apply,one_apply_eq_self]
  suffices ∀ n, n ≤ m → T.front p n x - x ∈ W from this m le_rfl
  intro n hm
  induction n with
  | zero => simp [Train26.front]
  | succ n ih =>
    rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply,he n,
      Mask25.turn,turn25,add_sub_right_comm]
    exact W.add_mem (ih (by omega)) (W.smul_mem _
      (Submodule.subset_span ⟨⟨n,hm⟩,rfl⟩))

theorem Train26.Singles.top_compact (h : T.Singles) (p : Ang25 d) :
    IsCompactOperator (T.top p - 1 : Op26) :=
  isCompactOperator_of_tendsto ((T.front_lim p).sub_const 1)
    (Eventually.of_forall fun n => (h.rank p n).compact)

theorem Train26.Singles.bottom_compact (h : T.Singles) (p : Ang25 d) :
    IsCompactOperator (T.bottom p - 1 : Op26) := by
  have e : T.bottom p - 1 = -((T.top p - 1).comp (T.bottom p)) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sub_apply,neg_apply,ContinuousLinearMap.comp_apply,sub_apply,T.top_bottom,
      one_apply_eq_self,one_apply_eq_self,neg_sub]
  rw [e]
  exact ((h.top_compact p).comp_clm (T.bottom p)).neg

theorem symProj26_lower (z : ℂ) (K : Op26) (hK : IsCompactOperator K) :
    ‖z‖ ≤ ‖z • symProj25 - K‖ := by
  by_cases hz : z = 0
  · rw [hz,norm_zero]; exact norm_nonneg _
  let w := symbol 1 / z
  have he : w*z = symbol 1 := div_mul_cancel₀ _ hz
  have hw : ‖w‖ = 1 / ‖z‖ := by simp [w,symbol]
  have h := delta25_mod_compact 1 (w • K) (hK.smul w)
  rw [abs_one,delta25,← he,← smul_smul,← smul_sub,norm_smul,hw,div_mul_eq_mul_div,
    one_mul] at h
  simpa only [one_mul] using (le_div_iff₀ (norm_pos_iff.mpr hz)).mp h

def bank26 (z : ℂ) : Op26 := (Mask25.bank _ (mate25_inv liftSwap25)).clm z

theorem bank26_delta (z : ℂ) : bank26 z - 1 = (z-1) • symProj25 := by
  change (1 : Op26) + (z-1) • symProj25 - 1 = _
  rw [add_sub_cancel_left]

theorem bank26_exact {U : Op26} (z : ℂ) (hu : IsCompactOperator (U - bank26 z)) :
    IsLeast {e : ℝ | ∃ K : Op26, IsCompactOperator K ∧ ‖U - 1 - K‖ = e} ‖z-1‖ := by
  have hl (K : Op26) (hK : IsCompactOperator K) : ‖z-1‖ ≤ ‖U - 1 - K‖ := by
    have h := symProj26_lower (z-1) (K - (U - bank26 z)) (hK.sub hu)
    rw [← bank26_delta,show bank26 z - 1 - (K - (U - bank26 z)) = U - 1 - K by abel] at h
    exact h
  refine ⟨⟨U - bank26 z,hu,le_antisymm ?_ (hl _ hu)⟩,?_⟩
  · rw [show U - 1 - (U - bank26 z) = bank26 z - 1 by abel]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    rw [sub_apply,one_apply_eq_self,bank26,Mask25.clm_apply]
    exact Mask25.close _ _ _
  rintro _ ⟨K,hK,rfl⟩
  exact hl K hK

theorem Train26.Singles.bank_essential (h : T.Singles) (p : Ang25 d) (z : ℂ) :
    let A := T.top p
    let B := bank26 z
    ∀ U : Op26, U = A.comp B ∨ U = B.comp A →
    IsLeast {e : ℝ | ∃ K : Op26, IsCompactOperator K ∧ ‖U - 1 - K‖ = e} ‖z-1‖ := by
  intro A B U hu
  apply bank26_exact
  rcases hu with rfl | rfl
  · exact (h.top_compact p).comp_clm B
  have e : B.comp A - bank26 z = B.comp (A - 1) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      sub_apply,one_apply_eq_self,map_sub]
  rw [e]
  exact (h.top_compact p).clm_comp B

end KAMDrift.MatrixNF

end
end

/- KAMLive.Basic -/
section

/-! Off-diagonal regularity measured by weighted spectral gaps.
The diagonal can be unbounded. No bound on the number of visits to a site. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ}

def free27 (a : ℕ → ℝ) (x : Space25) (k : ℕ) : ℂ := -symbol (a k)*x k

def Gap27 (M : Mask25) (a : ℕ → ℝ) (g : ℝ) : Prop :=
  match M with
  | .pair i j _ => |a i - a j| ≤ g
  | .bank f _ => ∀ i, |a i - a (f i)| ≤ g

def Defect27 (L : Link25 d) (a : ℕ → ℝ) (ω : Frequency d)
    (C : Ang25 d → Op26) : Prop :=
  ∀ (p : Ang25 d) (x : Space25) (k : ℕ),
    L.mask.push (L.phase.val p) (L.coeff ω p * (L.phase.val p : ℂ)) x (free27 a x) k =
      free27 a (L.act p x) k + C p x k

def Tame27 (T : Train26 d) (a : ℕ → ℝ) (ω : Frequency d) : Prop :=
  ∃ g r : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧ (∀ n, Gap27 (T.link n).mask a (g n)) ∧
    (∀ n, Continuous ((T.link n).phase.rate ω)) ∧
    (∀ n p, |(T.link n).phase.rate ω p| ≤ r n) ∧
    Summable (fun n => g n / 2 * T.cost n + r n)

structure Control27 (T : Train26 d) (a : ℕ → ℝ) (ω : Frequency d) where
  C : ℕ → Ang25 d → Op26
  cost : ℕ → ℝ
  summable : Summable cost
  bound : ∀ n p, ‖C n p‖ ≤ cost n
  cont : ∀ n, Continuous (C n)
  defect : ∀ n, Defect27 (T.link n) a ω (C n)

end KAMDrift.MatrixNF

end
end

/- KAMLive.Series -/
section

/-! Pull each bounded single-layer error back to the initial frame.
The resulting series has no products of large diagonal entries. -/
noncomputable section
namespace KAMDrift.MatrixNF.Control27
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d} (H : Control27 T a ω)

def increment (n : ℕ) (p : Ang25 d) : Op26 :=
  (T.back p (n+1)).comp ((H.C n p).comp (T.front p n))

def drift (n : ℕ) (p : Ang25 d) : Op26 := ∑ j ∈ Finset.range n, H.increment j p

def total (p : Ang25 d) : Op26 := ∑' j, H.increment j p

theorem cost_nn (n : ℕ) : 0 ≤ H.cost n := (norm_nonneg _).trans (H.bound n 1)

theorem increment_le (n : ℕ) (p : Ang25 d) : ‖H.increment n p‖ ≤ H.cost n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (H.cost_nn n) fun x => ?_
  simp only [increment,ContinuousLinearMap.comp_apply,T.back_norm]
  exact ((H.C n p).le_opNorm _).trans (by
    rw [T.front_norm]
    exact mul_le_mul_of_nonneg_right (H.bound n p) (norm_nonneg _))

theorem increment_cont (n : ℕ) : Continuous (H.increment n) :=
  (T.back_cont (n+1)).clm_comp ((H.cont n).clm_comp (T.front_cont n))

theorem drift_zero (p : Ang25 d) : H.drift 0 p = 0 := by simp [drift]

theorem drift_step (n : ℕ) (p : Ang25 d) :
    H.drift (n+1) p = H.drift n p + H.increment n p :=
  Finset.sum_range_succ _ n

theorem drift_cont (n : ℕ) : Continuous (H.drift n) := by
  unfold drift
  exact continuous_finsetSum _ fun i _ => H.increment_cont i

theorem norm_total (p : Ang25 d) : ‖H.total p‖ ≤ ∑' i, H.cost i :=
  tsum_of_norm_bounded H.summable.hasSum (fun n => H.increment_le n p)

theorem drift_uniform : TendstoUniformly H.drift H.total atTop :=
  tendstoUniformly_tsum_nat H.summable H.increment_le

theorem total_cont : Continuous H.total :=
  H.drift_uniform.continuous (Eventually.of_forall H.drift_cont).frequently

theorem drift_tail (n : ℕ) (p : Ang25 d) :
    ‖H.drift n p - H.total p‖ ≤ ∑' j, H.cost (n+j) := by
  have he (i : ℕ) : dist (H.drift i p) (H.drift i.succ p) ≤ H.cost i := by
    rw [H.drift_step,dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact H.increment_le i p
  rw [← dist_eq_norm]
  exact dist_le_tsum_of_dist_le_of_tendsto H.cost he H.summable
    (H.drift_uniform.tendsto_at p) n

/-- The correction to the unbounded diagonal, in physical coordinates. -/
def remainder (p : Ang25 d) (S : Op26) : Op26 :=
  (T.top p).comp ((S + H.total p).comp (T.bottom p))

def truncation (n : ℕ) (p : Ang25 d) (S : Op26) : Op26 :=
  (T.front p n).comp ((S + H.drift n p).comp (T.back p n))

theorem rem_norm (p : Ang25 d) (S : Op26) :
    ‖H.remainder p S‖ ≤ ‖S‖ + ∑' i, H.cost i := by
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _)
    (tsum_nonneg H.cost_nn)) fun x => ?_
  simp only [remainder,ContinuousLinearMap.comp_apply,T.top_norm]
  exact ((S + H.total p).le_opNorm _).trans (by
    rw [T.bottom_norm]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
      (add_le_add le_rfl (H.norm_total p))) (norm_nonneg _))

end KAMDrift.MatrixNF.Control27

end
end

/- KAMLive.Jet -/
section

/-! Transport of coordinate velocities. The finite jet is injective on
all sequences, regardless of the size of the diagonal. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}

theorem Mask25.inject27 (M : Mask25) (z : Circle) (r : ℂ) (x : Space25) :
    Function.Injective (M.push (z:ℂ) (r*(z:ℂ)) x) := by
  let w : ℂ := (z⁻¹ : Circle)
  have hw : w * (z:ℂ) = 1 := by unfold w; rw [← Circle.coe_mul,inv_mul_cancel,Circle.coe_one]
  have hd : -r*w*(z:ℂ)+w*(r*(z:ℂ)) = 0 := by ring
  intro v u e
  have h := congrArg (M.push w (-r*w) (M.turn z x)) e
  rwa [M.push_mul,M.push_mul,hd,hw,M.push_id,M.push_id] at h

theorem Train26.jet_injective27 (T : Train26 d) (ω : Frequency d) (p : Ang25 d)
    (x : Space25) (n : ℕ) :
    Function.Injective (fun v => T.jet ω p x v n) := by
  induction n with
  | zero => exact fun _ _ he => he
  | succ n ih =>
    intro v w e
    apply ih
    exact (T.link n).mask.inject27 ((T.link n).phase.val p) ((T.link n).coeff ω p)
      (T.front p n x) e

namespace Control27
variable (H : Control27 T a ω)

theorem advance (n : ℕ) (p : Ang25 d) (x v : Space25) :
    T.front p (n+1) (v + H.drift (n+1) p x) =
    (T.link n).act p (T.front p n (v + H.drift n p x)) + H.C n p (T.front p n x) := by
  rw [H.drift_step,add_apply,← add_assoc,map_add]
  have he : T.front p (n+1) (H.increment n p x) = H.C n p (T.front p n x) := by
    simp only [increment,ContinuousLinearMap.comp_apply,T.front_back]
  rw [he,Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
  rfl

theorem jet_eq (n : ℕ) (p : Ang25 d) (x v : Space25) :
    T.jet ω p x (fun k => free27 a x k + v k) n =
      fun k => free27 a (T.front p n x) k + T.front p n (v + H.drift n p x) k := by
  induction n with
  | zero =>
    rw [H.drift_zero,zero_apply,add_zero]
    rfl
  | succ n ih =>
    funext k
    let L := T.link n
    let z : ℂ := L.phase.val p
    let y := T.front p n x
    let w := T.front p n (v + H.drift n p x)
    rw [Train26.jet,ih,H.advance]
    change L.mask.push z (L.coeff ω p * z) y (fun i => free27 a y i + w i) k =
      free27 a (T.front p (n+1) x) k + (L.act p w + H.C n p y : Space25) k
    rw [← L.mask.push_add z (L.coeff ω p*z) y w (free27 a y) k]
    have he : T.front p (n+1) x = L.act p y := by
      rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
      rfl
    rw [he,lp.coeFn_add,Pi.add_apply]
    have h := H.defect n p y k
    change L.mask.push z (L.coeff ω p*z) y (free27 a y) k = free27 a (L.act p y) k + H.C n p y k at h
    rw [h,add_assoc,add_comm (H.C n p y k)]
    rfl

theorem jet_inv (n : ℕ) (p : Ang25 d) (y w : Space25) :
    let x := T.back p n y
    let v := T.back p n w - H.drift n p x
    T.jet ω p x (fun k => free27 a x k + v k) n = fun k => free27 a y k + w k := by
  dsimp only
  rw [H.jet_eq,sub_add_cancel,T.front_back,T.front_back]

theorem finite_forward (n : ℕ) (b : Frequency d) (t : ℝ) (x : ℝ → Space25)
    (v : Space25) (h : ∀ k, HasDerivAt (fun s => x s k) (free27 a (x t) k + v k) t) (k : ℕ) :
    let p := base25 (b+t • ω)
    HasDerivAt (fun s => T.front (base25 (b+s • ω)) n (x s) k)
      (free27 a (T.front p n (x t)) k + T.front p n (v + H.drift n p (x t)) k) t := by
  dsimp only
  have e := T.jet_deriv ω b t x (fun j => free27 a (x t) j + v j) h n k
  rw [H.jet_eq] at e
  exact e

theorem finite_reverse (n : ℕ) (b : Frequency d) (t : ℝ) (y : ℝ → Space25)
    (w : Space25) (h : ∀ k, HasDerivAt (fun s => y s k) (free27 a (y t) k + w k) t) (k : ℕ) :
    let p := base25 (b+t • ω)
    HasDerivAt (fun s => T.back (base25 (b+s • ω)) n (y s) k)
      (free27 a (T.back p n (y t)) k +
        (T.back p n w - H.drift n p (T.back p n (y t)) : Space25) k) t := by
  let p := base25 (b+t • ω)
  let x (s : ℝ) := T.back (base25 (b+s • ω)) n (y s)
  let v (i : ℕ) := deriv (fun s => x s i) t
  have he (i) : HasDerivAt (fun s => x s i) (v i) t :=
    (T.back_diff ω b t y (fun j => (h j).differentiableAt) n i).hasDerivAt
  have e : v = fun i => free27 a (x t) i + (T.back p n w - H.drift n p (x t) : Space25) i := by
    apply T.jet_injective27 ω p (x t) n
    change T.jet ω p (x t) v n = T.jet ω p (T.back p n (y t)) _ n
    rw [H.jet_inv n p (y t) w]
    funext i
    have hf := T.jet_deriv ω b t x v he n i
    simp only [x,T.front_back] at hf
    exact hf.unique (h i)
  rw [e] at he
  exact he k

end Control27
end KAMDrift.MatrixNF

end
end

/- KAMLive.Pass -/
section

/-! Uniform convergence of the bounded operators is used on moving vectors,
but the diagonal is only evaluated one coordinate at a time. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

theorem live_zero27 {X Y : Type} [NormedAddCommGroup Y] {F : ℕ → X → Y} {f : X → Y}
    {l : Filter X} :
    TendstoUniformlyOnFilter F f atTop l ↔
    Tendsto (fun z : ℕ × X => F z.1 z.2 - f z.2) (atTop ×ˢ l) (𝓝 0) := by
  rw [tendstoUniformlyOnFilter_iff_tendsto,uniformity_eq_comap_add_neg_nhds_zero,
    tendsto_comap_iff]
  simp only [Function.comp_def,sub_eq_add_neg]

theorem live_joint27 {X Y : Type} [TopologicalSpace X] [NormedAddCommGroup Y]
    {F : ℕ → X → Y} {f : X → Y} (h : TendstoUniformly F f atTop) (hf : Continuous f)
    (x : X) : Tendsto (fun z : ℕ × X => F z.1 z.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
  have hg : Tendsto (fun z : ℕ × X => f z.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) :=
    hf.continuousAt.tendsto.comp tendsto_snd
  have he := live_zero27.mp (h.tendstoUniformlyOnFilter.mono_right
    (show 𝓝 x ≤ ⊤ from le_top))
  simpa only [sub_add_cancel,zero_add] using he.add hg

theorem uniform_map27 {X Y Z W : Type} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup Y] [NormedAddCommGroup Z] [NormedAddCommGroup W]
    {A : ℕ → X → Y} {B : ℕ → X → Z} {U : X → Y} {V : X → Z}
    (ha : TendstoUniformly A U atTop) (hb : TendstoUniformly B V atTop)
    (hu : Continuous U) (hv : Continuous V) (f : Y × Z → W) (hf : Continuous f) :
    TendstoUniformly (fun n p => f (A n p,B n p)) (fun p => f (U p,V p)) atTop := by
  apply tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp
  apply tendstoLocallyUniformly_iff_filter.mpr
  intro p
  have h₁ := hf.continuousAt.tendsto.comp
    ((live_joint27 ha hu p).prodMk_nhds (live_joint27 hb hv p))
  have h₂ : Tendsto (fun z : ℕ × X => f (U z.2,V z.2))
      (atTop ×ˢ 𝓝 p) (𝓝 (f (U p,V p))) :=
    (hf.comp (hu.prodMk hv)).continuousAt.tendsto.comp tendsto_snd
  apply live_zero27.mpr
  simpa only [Function.comp_def, sub_self] using h₁.sub h₂

variable {d : ℕ}

theorem uniform_comp27 {A B : ℕ → Ang25 d → Op26} {U V : Ang25 d → Op26}
    (ha : TendstoUniformly A U atTop) (hb : TendstoUniformly B V atTop)
    (hu : Continuous U) (hv : Continuous V) :
    TendstoUniformly (fun n p => (A n p).comp (B n p)) (fun p => (U p).comp (V p)) atTop :=
  uniform_map27 ha hb hu hv (fun q => q.1.comp q.2) (continuous_fst.clm_comp continuous_snd)

theorem time_row27 {A : ℕ → Ang25 d → Op26} {U : Ang25 d → Op26}
    (ha : TendstoUniformly A U atTop) (p : ℝ → Ang25 d) (x : ℝ → Space25)
    (hx : Continuous x) (t : ℝ) (k : ℕ) :
    Tendsto (fun z : ℕ × ℝ => A z.1 (p z.2) (x z.2) k - U (p z.2) (x z.2) k)
      (atTop ×ˢ 𝓝 t) (𝓝 0) := by
  have he := live_zero27.mp ((ha.comp p).tendstoUniformlyOnFilter.mono_right
    (show 𝓝 t ≤ ⊤ from le_top))
  have hx' : Tendsto (fun z : ℕ × ℝ => x z.2) (atTop ×ˢ 𝓝 t) (𝓝 (x t)) :=
    hx.continuousAt.tendsto.comp tendsto_snd
  let f : Op26 × Space25 → ℂ := fun u => u.1 u.2 k
  have hf : Continuous f :=
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).continuous.comp
      (continuous_fst.clm_apply continuous_snd)
  have H := hf.continuousAt.tendsto.comp (he.prodMk_nhds hx')
  simpa only [f,Function.comp_def,sub_apply,lp.coeFn_sub,Pi.sub_apply,
    zero_apply,lp.coeFn_zero,Pi.zero_apply] using H

theorem pass27 (a : ℕ → ℝ) (p : ℝ → Ang25 d) (x v : ℝ → Space25)
    (hx : Continuous x) (hv : Continuous v) (A B : ℕ → Ang25 d → Op26)
    (U V : Ang25 d → Op26) (ha : TendstoUniformly A U atTop) (hb : TendstoUniformly B V atTop)
    (h : ∀ n t k, HasDerivAt (fun s => A n (p s) (x s) k)
      (free27 a (A n (p t) (x t)) k + (A n (p t) (v t) + B n (p t) (x t) : Space25) k) t)
    (t : ℝ) (k : ℕ) :
    HasDerivAt (fun s => U (p s) (x s) k)
      (free27 a (U (p t) (x t)) k + (U (p t) (v t) + V (p t) (x t) : Space25) k) t := by
  let f := fun n s => A n (p s) (x s) k
  let g := fun s => U (p s) (x s) k
  let f' := fun n s => free27 a (A n (p s) (x s)) k +
    (A n (p s) (v s) + B n (p s) (x s) : Space25) k
  let g' := fun s => free27 a (U (p s) (x s)) k +
    (U (p s) (v s) + V (p s) (x s) : Space25) k
  refine hasDerivAt_of_tendstoUniformlyOnFilter (l := atTop) (x := t) (f:=f) (f':=f') (g:=g) (g':=g') ?_
    (Eventually.of_forall fun z => h z.1 z.2 k) (Eventually.of_forall fun s => ?_)
  · apply live_zero27.mpr
    have ht := ((time_row27 ha p x hx t k).const_mul (-symbol (a k))).add
      ((time_row27 ha p v hv t k).add (time_row27 hb p x hx t k))
    simp only [mul_zero,add_zero] at ht
    refine ht.congr' (Eventually.of_forall fun z => ?_)
    simp only [f',g',free27,lp.coeFn_add,Pi.add_apply]
    ring
  exact (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).continuous.continuousAt.tendsto.comp
    (op26_tendsto (ha.tendsto_at (p s)) tendsto_const_nhds)

end KAMDrift.MatrixNF

end
end

/- KAMLive.Transport -/
section

/-! Both directions of the time-dependent change, at a fixed unbounded diagonal. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}
namespace Control27
variable (H : Control27 T a ω)

theorem forward_coord (b : Frequency d) (x v : ℝ → Space25) (hx : Continuous x)
    (hv : Continuous v) (h : ∀ t k, HasDerivAt (fun s => x s k)
      (free27 a (x t) k + v t k) t) (t : ℝ) (k : ℕ) :
    let p := base25 (b+t • ω)
    HasDerivAt (fun s => T.top (base25 (b+s • ω)) (x s) k)
      (free27 a (T.top p (x t)) k + T.top p (v t + H.total p (x t)) k) t := by
  have hu := uniform_comp27 T.front_uniform H.drift_uniform T.top_cont H.total_cont
  have he := pass27 a (fun s => base25 (b+s • ω)) x v hx hv _ _ _ _ T.front_uniform hu
    (fun n u i => by
      simpa only [ContinuousLinearMap.comp_apply,map_add] using H.finite_forward n b u x (v u) (h u) i) t k
  simpa only [ContinuousLinearMap.comp_apply,map_add] using he

theorem reverse_coord (b : Frequency d) (y w : ℝ → Space25) (hy : Continuous y)
    (hw : Continuous w) (h : ∀ t k, HasDerivAt (fun s => y s k)
      (free27 a (y t) k + w t k) t) (t : ℝ) (k : ℕ) :
    let p := base25 (b+t • ω)
    HasDerivAt (fun s => T.bottom (base25 (b+s • ω)) (y s) k)
      (free27 a (T.bottom p (y t)) k +
        (T.bottom p (w t) - H.total p (T.bottom p (y t)) : Space25) k) t := by
  have hu := uniform_map27 H.drift_uniform T.back_uniform H.total_cont T.bottom_cont
    (fun q => -(q.1.comp q.2)) (continuous_fst.clm_comp continuous_snd).neg
  have he := pass27 a (fun s => base25 (b+s • ω)) y w hy hw _ _ _ _ T.back_uniform hu
    (fun n u i => by
      simpa only [neg_apply,ContinuousLinearMap.comp_apply,sub_eq_add_neg] using
        H.finite_reverse n b u y (w u) (h u) i) t k
  simpa only [neg_apply,ContinuousLinearMap.comp_apply,sub_eq_add_neg] using he

theorem velocity (p : Ang25 d) (x v : Space25) (k : ℕ) :
    T.velocity ω p x (fun i => free27 a x i + v i) k =
      free27 a (T.top p x) k + T.top p (v + H.total p x) k := by
  apply Tendsto.limUnder_eq
  simp only [H.jet_eq _ p x v]
  unfold free27
  have ev := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).continuous
  exact ((ev.continuousAt.tendsto.comp (op26_tendsto (T.front_lim p)
    (tendsto_const_nhds (x := x)))).const_mul (-symbol (a k))).add (ev.continuousAt.tendsto.comp
    (op26_tendsto (T.front_lim p) ((tendsto_const_nhds (x := v)).add
      (op26_tendsto (H.drift_uniform.tendsto_at p) (tendsto_const_nhds (x := x))))) )

end Control27
end KAMDrift.MatrixNF

end
end

/- KAMLive.Tail -/
section

/-! Quantitative truncation on bounded sets of operators, with independent
tails for the product and for the transported defects. -/
noncomputable section
namespace KAMDrift.MatrixNF.Control27
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d} (H : Control27 T a ω)

private theorem contract27 {A : Op26} (h : ∀ x, ‖A x‖ = ‖x‖) : ‖A‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [h,one_mul]

private theorem sandwich27 {A B U V D E : Op26} {r s m : ℝ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    (hL : ‖A - U‖ ≤ r) (hR : ‖B - V‖ ≤ r)
    (hE : ‖E‖ ≤ m) (hD : ‖D - E‖ ≤ s) :
    ‖A * (D * B) - U * (E * V)‖ ≤ 2 * m * r + s := by
  have he : A * (D * B) - U * (E * V) =
      (A - U) * (E * B) + U * (E * (B - V)) + A * ((D - E) * B) := by
    simp only [mul_sub, sub_mul]
    abel
  rw [he]
  refine (norm_add_le_of_le (norm_add_le_of_le
    (norm_mul_le_of_le hL (norm_mul_le_of_le hE hB))
    (norm_mul_le_of_le hU (norm_mul_le_of_le hE hR)))
    (norm_mul_le_of_le hA (norm_mul_le_of_le hD hB))).trans_eq ?_
  ring

theorem truncation_tail (n : ℕ) (p : Ang25 d) (S : Op26) :
    ‖H.truncation n p S - H.remainder p S‖ ≤
      2 * (‖S‖ + ∑' i, H.cost i) * (∑' j, T.cost (n+j)) + ∑' j, H.cost (n+j) := by
  refine sandwich27 (D := S + H.drift n p)
    (contract27 (T.front_norm p n)) (contract27 (T.back_norm p n)) (contract27 (T.top_norm p))
    (T.front_tail p n) (T.back_tail p n)
    ((norm_add_le S (H.total p)).trans (add_le_add le_rfl (H.norm_total p))) ?_
  rw [add_sub_add_left_eq_sub]
  exact H.drift_tail n p

theorem rem_close (p : Ang25 d) (S : Op26) :
    ‖H.remainder p S - S‖ ≤ 2 * ‖S‖ * (∑' i, T.cost i) + ∑' i, H.cost i := by
  have h := sandwich27 (D := S + H.total p) (E := S)
    (contract27 (T.top_norm p)) (contract27 (T.bottom_norm p))
    (contract27 (A := 1) (fun _ => rfl)) (T.top_close p) (T.bottom_close p)
    le_rfl (show ‖S + H.total p - S‖ ≤ ∑' i, H.cost i by
      rw [add_sub_cancel_left]
      exact H.norm_total p)
  rw [mul_one,one_mul] at h
  exact h

theorem tail_zero : Tendsto (fun n => ∑' j, H.cost (n+j)) atTop (𝓝 0) := by
  simpa only [Nat.add_comm] using tendsto_sum_nat_add H.cost

/-- Uniform even if both the angle and the bounded input depend on a parameter. -/
theorem truncation_uniform {X : Type*} (p : X → Ang25 d) (S : X → Op26)
    {M : ℝ} (hS : ∀ x, ‖S x‖ ≤ M) :
    TendstoUniformly (fun n x => H.truncation n (p x) (S x))
      (fun x => H.remainder (p x) (S x)) atTop := by
  have h := (T.tail_zero.const_mul (2 * (M + ∑' i, H.cost i))).add H.tail_zero
  simp only [mul_zero,add_zero] at h
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn x
  rw [dist_comm,dist_eq_norm]
  exact (H.truncation_tail n (p x) (S x)).trans_lt
    (lt_of_le_of_lt (add_le_add
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add (hS x) le_rfl) (by norm_num))
        (tsum_nonneg fun j => T.cost_nn (n+j))) le_rfl) hn)

end KAMDrift.MatrixNF.Control27

end
end

/- KAMLive.Generator -/
section

/-! Identification of the old coordinate generator and its actual finite
systems on a fixed physical input, before any restriction to orbits. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}

theorem source27 (a : ℕ → ℝ) (P : Point d → HS) (B : Fin 2 → Op26)
    (b : Frequency d) (m : Fin 2) (x : Space25) :
    source25 a P B b m x = fun k => free27 a x k + boundedPart25 P B b m x k := by
  funext k
  change _ - _ + _ = -symbol (a k)*x k +
    (mv (P (lift b)) x k + (Complex.I • B m x : Space25) k)
  ring

theorem cont_nonlinear27 : Continuous (coupled21 root21) := by
  have hc : Continuous (spin21 root21) := by
    refine continuous_pi fun j => ?_
    have ht := (continuous_apply j).comp (root21_twist.continuous.comp (mass21_continuous 2))
    exact (continuous_const.mul (Complex.continuous_ofReal.comp ht)).smul (continuous_apply j)
  exact continuous_split21.comp (hc.comp continuous_merge21)

namespace Control27
variable (H : Control27 T a ω) (P : Point d → HS) (B : Fin 2 → Op26)

theorem split (b : Frequency d) (m : Fin 2) (y : Space25) (k : ℕ) :
    T.change ω (source25 a P B) b m y k =
    free27 a y k + H.remainder (base25 b) (boundedPart25 P B b m) y k := by
  simp only [Train26.change,source27,H.velocity,T.top_bottom,remainder,
    ContinuousLinearMap.comp_apply,add_apply]

theorem split_prefix (n : ℕ) (b : Frequency d) (m : Fin 2) (y : Space25) (k : ℕ) :
    system25 ω (source25 a P B) (T.steps n) b m y k =
    free27 a y k + H.truncation n (base25 b) (boundedPart25 P B b m) y k := by
  have he := T.jet_system ω b (source25 a P B) m (T.back (base25 b) n y) n
  rw [T.front_back,source27,H.jet_eq,T.front_back] at he
  rw [he]
  rfl

include H in
theorem linear : Linear25 (T.change ω (source25 a P B)) := by
  intro b m x y c k
  simp only [H.split,free27,map_add,map_smul,lp.coeFn_add,lp.coeFn_smul,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem fixed_error (n : ℕ) (b : Frequency d) (m : Fin 2) (y : Space25) (k : ℕ) :
    let G := source25 a P B
    let S := boundedPart25 P B b m
    ‖system25 ω G (T.steps n) b m y k - T.change ω G b m y k‖ ≤
      (2 * (‖S‖ + ∑' i,H.cost i) * (∑' j,T.cost (n+j)) + (∑' j,H.cost (n+j))) * ‖y‖ := by
  dsimp only
  rw [H.split_prefix,H.split,add_sub_add_left_eq_sub]
  let D := H.truncation n (base25 b) (boundedPart25 P B b m) -
    H.remainder (base25 b) (boundedPart25 P B b m)
  exact (lp.norm_apply_le_norm (by norm_num) (D y) k).trans ((D.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (H.truncation_tail n _ _) (norm_nonneg _)))

theorem along_cont (hp : Continuous (fun b => P (lift b))) (b : Frequency d) (m : Fin 2) :
    Continuous (fun t : ℝ => boundedPart25 P B (b+t • ω) m) :=
  (mv.continuous.comp (hp.comp (continuous_const.add
    (continuous_id.smul continuous_const)))).add continuous_const

theorem rem_cont (hp : Continuous (fun b => P (lift b))) (b : Frequency d) (m : Fin 2) :
    Continuous (fun t : ℝ => H.remainder (base25 (b+t • ω)) (boundedPart25 P B (b+t • ω) m)) :=
  (T.top_cont.comp (cont25_base ω b)).clm_comp (((along_cont (ω := ω) P B hp b m).add
    (H.total_cont.comp (cont25_base ω b))).clm_comp (T.bottom_cont.comp (cont25_base ω b)))

end Control27
end KAMDrift.MatrixNF

end
end

/- KAMLive.DefectCore -/
section

/-! The gap term uses the permutation swapping the endpoints of
each active edge. In the one-pair case it fixes all other sites. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ}

def Mask25.peer27 : Mask25 → ℕ → ℕ
  | .pair i j _ => Equiv.swap i j
  | .bank f _ => f

theorem Mask25.peer27_inv (M : Mask25) : Function.Involutive M.peer27 := by
  cases M with
  | pair i j _ => exact fun x => Equiv.swap_apply_self i j x
  | bank f h => exact h

def Mask25.drift27 (M : Mask25) (D : Op26) (z : Circle) (r : ℝ) : Op26 :=
  (((z:ℂ)-1)/2 * Complex.I) •
    D.comp (parPerm25 M.peer27 M.peer27_inv).toContinuousLinearMap +
    (symbol r * (z:ℂ)) • (1-M.clm 0)

theorem Mask25.drift27_cont (M : Mask25) (D : Op26) (φ : Phase25 d) (ω : Frequency d)
    (hc : Continuous (φ.rate ω)) :
    Continuous (fun p => M.drift27 D (φ.val p) (φ.rate ω p)) := by
  have hz : Continuous (fun p => (φ.val p : ℂ)) := continuous_subtype_val.comp φ.cont
  unfold drift27 symbol
  fun_prop

theorem Mask25.drift27_bound (M : Mask25) (D : Op26) {g : ℝ} (hg : ‖D‖ ≤ g)
    (z : Circle) (r : ℝ) :
    ‖M.drift27 D z r‖ ≤ g/2 * ‖(z:ℂ)-1‖ + |r| := by
  have hp : ‖1-M.clm 0‖ ≤ 1 := by
    rw [norm_sub_rev]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [sub_apply,one_apply_eq_self,Mask25.clm_apply]
    simpa using M.close 0 x
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,norm_mul,norm_div,Complex.norm_I,mul_one,Complex.norm_ofNat]
    have hd : ‖D.comp (parPerm25 M.peer27 M.peer27_inv).toContinuousLinearMap‖ ≤ g := by
      refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hg) ?_
      intro x
      exact (D.le_of_opNorm_le hg (parPerm25 M.peer27 M.peer27_inv x)).trans_eq
        (by rw [LinearIsometry.norm_map])
    exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ ‖(z:ℂ)-1‖ / 2)).trans_eq
      (by ring)
  rw [norm_smul,symbol,norm_mul,norm_mul,Complex.norm_I,Circle.norm_coe,one_mul,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hp

theorem Mask25.drift27_apply (M : Mask25) (a : ℕ → ℝ) (D : Op26)
    (hd : Diag23 D (fun k => a k - a (M.peer27 k))) (z : Circle) (r : ℝ)
    (x : Space25) (k : ℕ) :
    M.drift27 D z r x k =
      (((z:ℂ)-1)/2 * Complex.I) * (((a k-a (M.peer27 k) : ℝ):ℂ) * x (M.peer27 k)) +
      (symbol r * (z:ℂ)) * (x k - M.turn 0 x k) := by
  change (((z:ℂ)-1)/2 * Complex.I) * D (parPerm25 M.peer27 M.peer27_inv x) k +
    (symbol r * (z:ℂ)) * (x k - M.clm 0 x k) = _
  rw [hd,parPerm25_apply,M.clm_apply]

end KAMDrift.MatrixNF

end
end

/- KAMLive.Defect -/
section

/-! A one-step jet with an unbounded diagonal separates as the same
diagonal on the rotated position plus a bounded, continuous defect. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {M : Mask25} {a : ℕ → ℝ} {g : ℝ}

theorem Gap27.diff (h : Gap27 M a g) (hg : 0 ≤ g) (k : ℕ) :
    |a k - a (M.peer27 k)| ≤ g := by
  cases M with
  | bank f hf => exact h k
  | pair i j hij =>
    change |a k - a (Equiv.swap i j k)| ≤ g
    by_cases hi : k = i
    · rw [hi,Equiv.swap_apply_left]
      exact h
    by_cases hj : k = j
    · rw [hj,Equiv.swap_apply_right,abs_sub_comm]
      exact h
    rw [Equiv.swap_apply_of_ne_of_ne hi hj,sub_self,abs_zero]
    exact hg

theorem Mask25.drift27_identity (M : Mask25) (a : ℕ → ℝ) (D : Op26)
    (hd : Diag23 D (fun k => a k - a (M.peer27 k))) (z : Circle) (r : ℝ)
    (x : Space25) (k : ℕ) :
    M.push z (symbol r * (z : ℂ)) x (free27 a x) k =
    free27 a (M.turn z x) k + M.drift27 D z r x k := by
  rw [M.drift27_apply a D hd]
  cases M with
  | bank f hf =>
    simp only [Mask25.push,Mask25.turn,parPush25,par25_apply,avg25,free27,symbol,
      Mask25.peer27,Complex.ofReal_sub]
    ring
  | pair i j hij =>
    simp only [Mask25.push,Mask25.turn,push25,turn25_apply,avg25,free27,symbol,
      Mask25.peer27,Complex.ofReal_sub]
    by_cases hi : k = i
    · rw [hi,beam25_left hij,Equiv.swap_apply_left]
      ring
    by_cases hj : k = j
    · rw [hj,beam25_right hij,Equiv.swap_apply_right]
      ring
    rw [beam25_off hi hj,Equiv.swap_apply_of_ne_of_ne hi hj]
    ring

theorem defect27_exists (L : Link25 d) (a : ℕ → ℝ) (ω : Frequency d) (gap : ℝ)
    (hg : 0 ≤ gap) (ha : Gap27 L.mask a gap) (hc : Continuous (L.phase.rate ω)) :
    ∃ C, Defect27 L a ω C ∧ Continuous C ∧
      ∀ p, ‖C p‖ ≤ gap/2 * ‖(L.phase.val p : ℂ)-1‖ + |L.phase.rate ω p| := by
  let D := diagOp23 (fun k => a k-a (L.mask.peer27 k)) (ha.diff hg)
  have hd : Diag23 D (fun k => a k-a (L.mask.peer27 k)) := diagOp23_diag _ _
  exact ⟨_,fun p => L.mask.drift27_identity a D hd (L.phase.val p) (L.phase.rate ω p),
    L.mask.drift27_cont D L.phase ω hc,
    fun p => L.mask.drift27_bound D ((hd.norm_le_iff gap).mpr (ha.diff hg))
      (L.phase.val p) (L.phase.rate ω p)⟩

theorem Tame27.control {T : Train26 d} {ω : Frequency d} (ht : Tame27 T a ω) :
    Nonempty (Control27 T a ω) := by
  obtain ⟨g,r,hg,ha,hc,hr,hs⟩ := ht
  choose C h₀ h₁ h₂ using fun n =>
    defect27_exists (T.link n) a ω (g n) (hg n) (ha n) (hc n)
  exact ⟨⟨C,_,hs,fun n p => (h₂ n p).trans (add_le_add
    (mul_le_mul_of_nonneg_left (T.bound n p) (div_nonneg (hg n) zero_le_two))
    (hr n p)),h₁,h₀⟩⟩

end KAMDrift.MatrixNF

end
end

/- KAMLive.Motion -/
section

/-! Transfer *all* continuous coordinate solutions. The forcing only needs
continuity along the real slice. The nonlinear term is not truncated. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}
namespace Control27
variable (H : Control27 T a ω)

variable {P : Point d → HS} {B : Fin 2 → Op26} {b : Frequency d}
  {x y : ℝ → Pair25} {Φ : Time25 d}

include H

theorem forward (hp : Continuous (fun b => P (lift b)))
    (hx : Motion25 ω b (source25 a P B) (coupled21 root21) x) :
    Motion25 ω b (T.change ω (source25 a P B)) (coupled21 root21) (T.along ω b x) := by
  refine ⟨T.act_cont.comp (f:=fun s => (base25 (b+s • ω),x s))
    ((cont25_base ω b).prodMk hx.1),fun t m k => ?_⟩
  let u (s : ℝ) := x s m
  let v (s : ℝ) := boundedPart25 P B (b+s • ω) m (u s) + coupled21 root21 (x s) m
  have hu : Continuous u := (continuous_apply m).comp hx.1
  have hv : Continuous v := ((along_cont (ω := ω) P B hp b m).clm_apply hu).add
    ((continuous_apply m).comp (cont_nonlinear27.comp hx.1))
  have hd (s : ℝ) (i : ℕ) : HasDerivAt (fun z => u z i) (free27 a (u s) i + v s i) s := by
    simpa only [source27,u,v,lp.coeFn_add,Pi.add_apply,add_assoc] using hx.2 s m i
  have he := H.forward_coord b u v hu hv hd t k
  simp only [Train26.along,H.split,T.nonlinear,Train26.act_apply,remainder,
    ContinuousLinearMap.comp_apply,T.bottom_top,add_apply,map_add,lp.coeFn_add,Pi.add_apply]
  simp only [u,v,map_add,lp.coeFn_add,Pi.add_apply] at he
  convert he using 1
  abel

theorem backward (hp : Continuous (fun b => P (lift b)))
    (hy : Motion25 ω b (T.change ω (source25 a P B)) (coupled21 root21) y) :
    Motion25 ω b (source25 a P B) (coupled21 root21) (T.against ω b y) := by
  refine ⟨T.undo_cont.comp (f:=fun s => (base25 (b+s • ω),y s))
    ((cont25_base ω b).prodMk hy.1),fun t m k => ?_⟩
  let u (s : ℝ) := y s m
  let w (s : ℝ) := H.remainder (base25 (b+s • ω)) (boundedPart25 P B (b+s • ω) m) (u s) +
    coupled21 root21 (y s) m
  have hu : Continuous u := (continuous_apply m).comp hy.1
  have hw : Continuous w := ((H.rem_cont P B hp b m).clm_apply hu).add
    ((continuous_apply m).comp (cont_nonlinear27.comp hy.1))
  have hd (s : ℝ) (i : ℕ) : HasDerivAt (fun z => u z i) (free27 a (u s) i + w s i) s := by
    simpa only [H.split,u,w,lp.coeFn_add,Pi.add_apply,add_assoc] using hy.2 s m i
  have he := H.reverse_coord b u w hu hw hd t k
  have hn (p : Ang25 d) (z : Pair25) :
      coupled21 root21 (T.undo p z) = T.undo p (coupled21 root21 z) := by
    have hz := congrArg (T.undo p) (T.nonlinear p (T.undo p z))
    rwa [T.act_undo,T.undo_act,eq_comm] at hz
  simp only [Train26.against,source27,hn,Train26.undo_apply]
  simp only [u,w,remainder,ContinuousLinearMap.comp_apply,map_add,T.bottom_top,add_apply,
    lp.coeFn_sub,lp.coeFn_add,Pi.add_apply,Pi.sub_apply] at he
  convert he using 1
  abel

theorem flow (hp : Continuous (fun b => P (lift b))) (h : Flow25 ω (source25 a P B) (coupled21 root21) Φ) :
    Flow25 ω (T.change ω (source25 a P B)) (coupled21 root21) (T.orbit Φ) := by
  constructor
  · exact T.homeo.continuous.comp (h.joint.comp
      (continuous_fst.prodMk (T.homeo.symm.continuous.comp continuous_snd)))
  · intro p
    rw [Train26.orbit_apply,h.zero,T.homeo.apply_symm_apply]
  · intro s t p
    rw [Train26.orbit_apply,Train26.orbit_apply,Train26.orbit_apply,T.homeo.symm_apply_apply,h.add]
  · intro t
    apply Homeomorph.ext
    intro p
    change T.homeo ((Φ t).symm (T.homeo.symm p)) = T.homeo (Φ (-t) (T.homeo.symm p))
    rw [h.inverse]
  · intro t p
    exact h.base t (T.homeo.symm p)
  · intro b x
    rw [T.solution h]
    exact H.forward hp (h.solves b _)
  intro b x y hy hy0
  have hb := H.backward hp hy
  have hz : T.against ω b y 0 = T.undo (base25 b) x := by
    rw [Train26.against,zero_smul,add_zero,hy0]
  rw [T.solution h,← h.unique b _ _ hb hz,T.along_against]

end Control27

theorem Dynamics24.live {Ψ : Flows24 d} {P : Point d → HS} (H : Dynamics24 ω a P Ψ)
    (hp : Continuous (fun b => P (lift b))) (h : Tame27 T a ω) :
    Dynamics26 T ω a P (T.family Ψ) := by
  obtain ⟨C⟩ := h.control
  refine ⟨fun _ => C.linear _ _,fun p =>
    C.flow hp (H.flow p).toWave,?_,?_⟩
  · have he : Continuous (fun u : (ℝ × ℝ) × ℝ × State25 d =>
        (u.1,u.2.1,T.homeo.symm u.2.2)) := by fun_prop
    exact T.homeo.continuous.comp (H.joint.comp he)
  intro p t x
  obtain ⟨y,rfl⟩ := T.homeo.surjective x
  have hm (u : State25 d) : mass21 (T.homeo u).2 = mass21 u.2 := T.mass _ _
  simp only [Train26.family,T.intertwine,Train26.integral,Homeomorph.symm_apply_apply,hm]
  exact H.conserved p t y

end KAMDrift.MatrixNF


end
end

/- KAMLive.DomainBasic -/
section

/-! Maximal Hilbert space domain of the reference diagonal. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}

def InDom27 (a : ℕ → ℝ) (x : Space25) : Prop :=
  ∃ y : Space25, ∀ k, y k = free27 a x k

end KAMDrift.MatrixNF

end
end

/- KAMLive.Domain -/
section

/-! Equality of maximal domains. Subtract the zero-spectrum jet on the
same train. All unbounded multiplications below are scalar operations. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}

theorem Tame27.flat (h : Tame27 T a ω) : Tame27 T (fun _ => 0) ω := by
  obtain ⟨g,r,hg,_,hc,hr,hs⟩ := h
  refine ⟨g,r,hg,fun n => ?_,hc,hr,hs⟩
  unfold Gap27
  cases (T.link n).mask <;> simp [hg n]

theorem zero_free27 (x : Space25) (k : ℕ) : free27 (fun _ => 0) x k = 0 := by
  simp [free27,symbol]

namespace Control27
variable (H : Control27 T a ω) (Z : Control27 T (fun _ => 0) ω)

theorem diagonal_top (p : Ang25 d) (x v : Space25) (hv : ∀ k, v k = free27 a x k) (k : ℕ) :
    free27 a (T.top p x) k = T.top p (v + Z.total p x - H.total p x) k := by
  have he := H.velocity p x 0 k
  have hz := Z.velocity p x v k
  simp only [zero_free27,zero_add,hv] at hz
  simp only [lp.coeFn_zero,Pi.zero_apply,add_zero,zero_add] at he
  rw [hz] at he
  rw [map_sub,lp.coeFn_sub,Pi.sub_apply,he,add_sub_cancel_right]

theorem diagonal_back (n : ℕ) (p : Ang25 d) (y w : Space25)
    (hw : ∀ k, w k = free27 a y k) (k : ℕ) :
    let x := T.back p n y
    free27 a x k = (T.back p n w - Z.drift n p x + H.drift n p x : Space25) k := by
  have he := H.jet_inv n p y 0
  have hz := Z.jet_inv n p y w
  simp only [zero_free27,zero_add,hw] at hz
  simp only [lp.coeFn_zero,Pi.zero_apply,add_zero,map_zero,zero_sub,lp.coeFn_neg,Pi.neg_apply] at he
  have eq := congrFun (T.jet_injective27 ω p (T.back p n y) n (he.trans hz.symm)) k
  dsimp only at eq ⊢
  rw [lp.coeFn_add,Pi.add_apply,← eq]
  abel

theorem diagonal_bottom (p : Ang25 d) (y w : Space25) (hw : ∀ k, w k = free27 a y k) (k : ℕ) :
    let x := T.bottom p y
    free27 a x k = (T.bottom p w - Z.total p x + H.total p x : Space25) k := by
  have hb := op26_tendsto (T.back_lim p) (tendsto_const_nhds (x := y))
  have hw' := op26_tendsto (T.back_lim p) (tendsto_const_nhds (x := w))
  have ev := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).continuous
  have hr := ev.continuousAt.tendsto.comp
    ((hw'.sub (op26_tendsto (Z.drift_uniform.tendsto_at p) hb)).add
      (op26_tendsto (H.drift_uniform.tendsto_at p) hb))
  apply tendsto_nhds_unique ((ev.continuousAt.tendsto.comp hb).const_mul (-symbol (a k)))
  exact hr.congr' (Eventually.of_forall fun n => (H.diagonal_back Z n p y w hw k).symm)

end Control27

theorem Tame27.domain (h : Tame27 T a ω) (p : Ang25 d) (x : Space25) :
    InDom27 a (T.top p x) ↔ InDom27 a x := by
  obtain ⟨H⟩ := h.control
  obtain ⟨Z⟩ := h.flat.control
  constructor
  · rintro ⟨w,hw⟩
    have he := H.diagonal_bottom Z p (T.top p x) w hw
    simp only [T.bottom_top] at he
    exact ⟨_,fun k => (he k).symm⟩
  rintro ⟨v,hv⟩
  exact ⟨_,fun k => (H.diagonal_top Z p x v hv k).symm⟩

theorem Tame27.domain_inv (h : Tame27 T a ω) (p : Ang25 d) (y : Space25) :
    InDom27 a (T.bottom p y) ↔ InDom27 a y := by
  simpa only [T.top_bottom] using (h.domain p (T.bottom p y)).symm

end KAMDrift.MatrixNF

end
end

/- KAMLive.Seed -/
section

/-! Real-angle continuity, size on the full parameter window, and frequency
variation of the bounded input before applying the infinite train. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ρ M r : ℝ} {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ}
  {F : Frequency d → MatrixData d} {f : MatrixData d}

theorem synth_cont27 (hf : Wiener ρ f) (hr : 0 < ρ) :
    Continuous (fun b => synth f (lift b)) := by
  have hl : Continuous (@lift d) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  apply continuous_iff_continuousAt.mpr
  intro b
  exact (hf.derivative (half_pos hr)
    ((real_lift b).mem (sub_pos.mpr (half_lt_self hr)))).continuousAt.comp hl.continuousAt

theorem Seed19.cont27 (h : Seed19 Ω A F ρ M r) (hr : 0 < ρ) (ω : Frequency d) (hw : ω ∈ Ω) :
    Continuous (fun b => synth (twin23 ∘ F ω) (lift b)) :=
  synth_cont27 (twin_wiener23 (h.input ω hw).1) hr

theorem blocks_bound27 {u l : ℝ} (hw : Window24 (u,l)) (m : Fin 2) :
    ‖blocks25 u l m‖ ≤ 1/32 := by
  have hx : |if m = 0 then u else -u| ≤ 1/64 := by
    split
    · exact hw.1
    · rw [abs_neg]
      exact hw.1
  have hy : |l| ≤ 1/64 := hw.2
  have hs : Real.sqrt ((if m = 0 then u else -u)^2 + l^2) ≤ 1/32 := by
    apply Real.sqrt_le_iff.mpr
    have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [sq_abs] at hx' hy'
    exact ⟨by norm_num,by linarith only [hx',hy']⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  exact (block24_norm _ _ x).trans_le (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

theorem boundedPart_bound27 (hf : Wiener ρ f) (hr : 0 < ρ) (hm : size ρ f ≤ M)
    {u l : ℝ} (hw : Window24 (u,l)) (b : Frequency d) (m : Fin 2) :
    ‖boundedPart25 (synth (twin23 ∘ f)) (blocks25 u l) b m‖ ≤ 2*M + 1/32 := by
  have hz := (real_lift b).mem hr
  unfold boundedPart25
  rw [twin_synth23 hf hz]
  refine norm_add_le_of_le ((mv_norm_le _).trans ((twin_bound23 _).trans
    (mul_le_mul_of_nonneg_left ((hf.norm_synth hz).trans hm) (by norm_num)))) ?_
  rw [norm_smul,Complex.norm_I,one_mul]
  exact blocks_bound27 hw m

theorem Seed19.bound27 (h : Seed19 Ω A F ρ M r) (hr : 0 < ρ) (ω : Frequency d) (hw : ω ∈ Ω)
    {u l : ℝ} (hu : Window24 (u,l)) (b : Frequency d) (m : Fin 2) :
    ‖boundedPart25 (synth (twin23 ∘ F ω)) (blocks25 u l) b m‖ ≤ 2*M + 1/32 :=
  boundedPart_bound27 (h.input ω hw).1 hr (h.input ω hw).2.2 hu b m

theorem Seed19.variation27 (h : Seed19 Ω A F ρ M r) (hr : 0 < ρ)
    {ω ν : Frequency d} (hw : ω ∈ Ω) (hv : ν ∈ Ω) (B : Fin 2 → Op26)
    (b : Frequency d) (m : Fin 2) :
    ‖boundedPart25 (synth (twin23 ∘ F ω)) B b m -
      boundedPart25 (synth (twin23 ∘ F ν)) B b m‖ ≤ 2 * (r * ‖ω - ν‖) := by
  have hf := (h.input ω hw).1
  have hg := (h.input ν hv).1
  have hz := (real_lift b).mem hr
  unfold boundedPart25
  rw [add_sub_add_right_eq_sub,twin_synth23 hf hz,twin_synth23 hg hz,
    ← map_sub,← map_sub,← hf.synth_sub hg hz]
  exact (mv_norm_le _).trans ((twin_bound23 _).trans
    (mul_le_mul_of_nonneg_left (((hf.sub hg).norm_synth hz).trans
      (h.variation ω hw ν hv)) (by norm_num)))

namespace TwoAngles

theorem drive_cont27 : Continuous (fun b => drive23 (lift b)) :=
  synth_cont27 (twin_wiener23 (small 1 cross_example24.1).1) zero_lt_one

theorem drive_bound27 {u l : ℝ} (hu : Window24 (u,l)) (b : Frequency 2) (m : Fin 2) :
    ‖boundedPart25 drive23 (blocks25 u l) b m‖ ≤ 2 * mass 1 amplitude20 + 1/32 :=
  boundedPart_bound27 (small 1 cross_example24.1).1 zero_lt_one
    (small 1 cross_example24.1).2.2 hu b m

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMLive.Bundle -/
section

/-! One KAM selection, with a common set of parameters for every
admissible countably layered change of variables. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory Filter Topology
variable {d : ℕ} {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
  {F : Frequency d → MatrixData d} {G : Frequency d → Point d → V →L[ℂ] V}
  {ρ γ τ M s t ε : ℝ} {J : Set (Frequency d × Frequency 2)}

def Live27 (ω : Frequency d) (a : ℕ → ℝ) (f : MatrixData d) (φ : ℕ → ℕ)
    (B : Point d → V →L[ℂ] V) (ρ M γ t : ℝ) (J : Set (Frequency d × Frequency 2)) :=
  ∃ (Ψ : Flows24 d) (ξ : Site22 → Frequency 2),
    Dynamics24 ω (a ∘ key23) (synth (twin23 ∘ f)) Ψ ∧
    (∀ T : Train26 d, Tame27 T (a ∘ key23) ω →
      Dynamics26 T ω (a ∘ key23) (synth (twin23 ∘ f)) (T.family Ψ) ∧
      (∀ p x, InDom27 (a ∘ key23) (T.top p x) ↔ InDom27 (a ∘ key23) x) ∧
      ∀ x : State25 d, TendstoUniformly (fun n (w : (ℝ × ℝ) × ℝ) =>
        (family25 (T.steps n) Ψ w.1 w.2 (net25 (T.steps n) x)).2)
        (fun w => (T.family Ψ w.1 w.2 (T.homeo x)).2) atTop) ∧
    Simul22 ω ξ γ t ∧ ∀ i : Site22, Function.Injective (φ ∘ i) →
      ∃ (v : Fin 2 → V) (δ : ℝ), Selected20 ω a (synth f) B i ρ M v (ξ i) ∧
        0 < δ ∧ δ ≤ γ ∧ (∀ I, (ω,I) ∈ J →
          Free18 (Fin.append (ξ i + root21 I) ω) δ (t+1)) ∧
        ∀ T : Train26 d, T.OnStrip ρ →
          Tori25 (T.family Ψ) ω (ξ i) ρ (T.atlas (shell24 B v))

theorem Cross24.live {ω : Frequency d} {a : ℕ → ℝ} {f : MatrixData d}
    {B : Point d → V →L[ℂ] V} (H : Cross24 ω a f φ B ρ M γ t J) (hr : 0 < ρ)
    (hp : Continuous (fun b => synth (twin23 ∘ f) (lift b))) :
    Live27 ω a f φ B ρ M γ t J := by
  obtain ⟨Ψ,ξ,hΨ,hs,h⟩ := H
  refine ⟨Ψ,ξ,hΨ,fun T hg => ⟨hΨ.live hp hg,hg.domain,T.time_uniform hΨ⟩,hs,fun i hi => ?_⟩
  obtain ⟨v,δ,hv,hc,hg,hb,ha,ht,hd,hγ,hf⟩ := h i hi
  have Ht : Tori25 Ψ ω (ξ i) ρ (shell24 B v) := ⟨hc,hg,hb,ha,ht⟩
  exact ⟨v,δ,hv,hd,hγ,hf,fun T ht' => T.tori
    (T.hol_of_strip hr ht' _ T.front_lim) (fun p => (hΨ.flow p).base) Ht⟩

def Bundle27 (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ) (φ : ℕ → ℕ)
    (F : Frequency d → MatrixData d) (G : Frequency d → Point d → V →L[ℂ] V)
    (ρ M γ t ε : ℝ) :=
  ∃ J K, Region21 S ε J K ∧ (∀ Ω C, Large Ω S C → Loss26 Ω S C ε J K) ∧
    ∀ ω ∈ S, Live27 ω (A ω ∘ φ) (F ω) φ (G ω) (ρ/2) M γ t J

theorem Bundle24.live (H : Bundle24 S A φ F G ρ M γ t ε) (hr : 0 < ρ)
    (hp : ∀ ω ∈ S, Continuous (fun b => synth (twin23 ∘ F ω) (lift b))) :
    Bundle27 S A φ F G ρ M γ t ε := by
  obtain ⟨J,K,hJ,hL,h⟩ := H
  exact ⟨J,K,hJ,fun Ω C hS => (hL Ω C hS).wave.limit,fun ω hw => (h ω hw).live (by positivity) (hp ω hw)⟩

variable {R₀ : ℝ} {Ω : Set (Frequency (d+1))} {A₀ : Frequency (d+1) → ℕ → ℝ}
  {F₀ : Frequency (d+1) → MatrixData (d+1)}

theorem live_kam27 (hD : 0 ≤ R₀) (ht : (d:ℝ)+2 < s) (hτ : 13*s ≤ τ)
    (hg : 0 < γ) (hγ : γ ≤ 1/5)
    (hc : IsCompact Ω) (hb : ∀ x ∈ Ω, ∀ j, |x j| ≤ R₀)
    (hv : ENNReal.ofReal (80*pairCost d R₀ s * γ) < volume Ω)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ τ * γ^2)
    (h : Seed19 Ω A₀ F₀ ρ M (γ^2/1024)) (φ : ℕ → ℕ) :
    ∃ S, Large Ω S (80*pairCost d R₀ s * γ) ∧
      ∃ G, ∀ ε : ℝ, 0 < ε → ε < 1 → Bundle27 S A₀ φ F₀ G ρ M γ (s+1) ε := by
  obtain ⟨S,hS,B,hB⟩ := cross_kam24 hD ht hτ hg hγ hc hb hv hr hm hs h φ
  exact ⟨S,hS,B,fun ε he he' => (hB ε he he').live hr
    (fun ω hw => h.cont27 hr ω (hS.sub hw))⟩

end KAMDrift.MatrixNF


end
end
