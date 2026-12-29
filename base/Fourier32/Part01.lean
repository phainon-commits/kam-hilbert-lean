import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Wave32

/- KAMSquare.Basic -/
section

/-! Square summability of weighted spokes and uniform operator tails.
Bare defects are measured before conjugating by the partial products. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}

def Square28 (S : Spokes27) (a u : ℕ → ℝ) : Prop :=
  Summable (fun n => (|a (start25 0) - a (S.leaf n)| * |u n|)^2)

def Bare28 (C : ℕ → Ang25 d → Op26) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n, ∀ p, ‖∑ i ∈ Finset.Ico n m, C i p‖ ≤ ε

structure Control28 (T : Train26 d) (a : ℕ → ℝ) (ω : Frequency d) where
  C : ℕ → Ang25 d → Op26
  cont : ∀ n, Continuous (C n)
  defect : ∀ n, Defect27 (T.link n) a ω (C n)
  bare : Bare28 C

end KAMDrift.MatrixNF

end
end

/- KAMSquare.Drift -/
section

/-! Operator-valued summation by parts. Order is essential: each bare
error is between two moving factors, both with bounded variation. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}

namespace Train26
variable (T : Train26 d)

def wrap28 (p : Ang25 d) (n : ℕ) (X : Op26) : Op26 :=
  T.back p (n+1) * (X * T.front p n)

def variation28 (n : ℕ) := T.cost (n+1) + T.cost n

theorem var28_sum : Summable T.variation28 :=
  ((summable_nat_add_iff 1).mpr T.summable).add T.summable

theorem var28_nn (n : ℕ) : 0 ≤ T.variation28 n := add_nonneg (T.cost_nn _) (T.cost_nn _)

theorem front28_le (p : Ang25 d) (n : ℕ) : ‖T.front p n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [T.front_norm,one_mul]

theorem back28_le (p : Ang25 d) (n : ℕ) : ‖T.back p n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [T.back_norm,one_mul]

theorem wrap28_le (p : Ang25 d) (n : ℕ) (X : Op26) : ‖T.wrap28 p n X‖ ≤ ‖X‖ :=
  (norm_mul_le_of_le (T.back28_le p _) (norm_mul_le_of_le
    (le_refl ‖X‖) (T.front28_le p n))).trans_eq (by rw [one_mul,mul_one])

theorem wrap28_step (p : Ang25 d) (n : ℕ) (X : Op26) :
    ‖T.wrap28 p n X - T.wrap28 p (n+1) X‖ ≤ T.variation28 n * ‖X‖ := by
  have hb := T.back_step p (n+1)
  have hf := T.front_step p n
  rw [dist_eq_norm] at hb hf
  have he : T.wrap28 p n X - T.wrap28 p (n+1) X =
      (T.back p (n+1) - T.back p (n+2)) * (X * T.front p n) +
      T.back p (n+2) * (X * (T.front p n - T.front p (n+1))) := by
    simp only [wrap28,sub_mul,mul_sub]
    abel
  rw [he]
  refine (norm_add_le_of_le (norm_mul_le_of_le hb (norm_mul_le_of_le
    (le_refl ‖X‖) (T.front28_le p n))) (norm_mul_le_of_le (T.back28_le p (n+2))
    (norm_mul_le_of_le (le_refl ‖X‖) hf))).trans_eq ?_
  unfold variation28
  ring

theorem abel28_residual (p : Ang25 d) (D : ℕ → Op26) {n m : ℕ} (hm : n ≤ m) {b : ℝ}
    (h : ∀ j, n ≤ j → j ≤ m → ‖∑ i ∈ Finset.Ico n j, D i‖ ≤ b) :
    ‖(∑ i ∈ Finset.Ico n m, T.wrap28 p i (D i)) -
      T.wrap28 p m (∑ i ∈ Finset.Ico n m, D i)‖ ≤
      (∑ i ∈ Finset.Ico n m, T.variation28 i) * b := by
  induction m,hm using Nat.le_induction with
  | base => simp [wrap28]
  | succ m hm ih =>
    have ha := ih (fun j hj hj' => h j hj (Nat.le_succ_of_le hj'))
    have hb := (T.wrap28_step p m (∑ i ∈ Finset.Ico n (m+1), D i)).trans
      (mul_le_mul_of_nonneg_left (h (m+1) (Nat.le_succ_of_le hm) le_rfl) (T.var28_nn m))
    have hc := norm_add_le_of_le ha hb
    rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm,add_mul]
    rw [Finset.sum_Ico_succ_top hm] at hc
    refine le_trans (le_of_eq ?_) hc
    congr 1
    simp only [wrap28,add_mul,mul_add]
    abel

theorem abel28 (p : Ang25 d) (D : ℕ → Op26) {n m : ℕ} (hm : n ≤ m) {b : ℝ}
    (h : ∀ j, n ≤ j → j ≤ m → ‖∑ i ∈ Finset.Ico n j, D i‖ ≤ b) :
    ‖∑ i ∈ Finset.Ico n m, T.wrap28 p i (D i)‖ ≤
      (1 + ∑ i ∈ Finset.Ico n m, T.variation28 i) * b := by
  have ha := T.abel28_residual p D hm h
  have hb := (T.wrap28_le p m _).trans (h m hm le_rfl)
  rw [add_mul,one_mul,add_comm b]
  simpa only [sub_add_cancel] using norm_add_le_of_le ha hb

theorem wrap28_bare {C : ℕ → Ang25 d → Op26} (hc : Bare28 C) :
    Bare28 (fun n p => T.wrap28 p n (C n p)) := by
  intro ε hε
  let M := 1 + ∑' j, T.variation28 j
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg T.var28_nn)
  obtain ⟨N,hN⟩ := hc (ε/M) (div_pos hε hM)
  refine ⟨N,fun n hn m hm p => ?_⟩
  apply (T.abel28 p (fun i => C i p) hm (fun j hj _ => hN n hn j hj p)).trans
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ))
    (T.var28_sum.sum_le_tsum _ (fun i _ => T.var28_nn i))) (div_pos hε hM).le)
  exact (mul_div_cancel₀ ε hM.ne').le

end Train26
end KAMDrift.MatrixNF
end

/-! For uniformly Cauchy ordered sums the limit exists even when
the norms of the summands are not summable. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}

variable {C : ℕ → Ang25 d → Op26}

def partial28 (C : ℕ → Ang25 d → Op26) (n : ℕ) (p : Ang25 d) : Op26 :=
  ∑ i ∈ Finset.range n, C i p

def sum28 (C : ℕ → Ang25 d → Op26) (p : Ang25 d) : Op26 :=
  limUnder atTop (fun n => partial28 C n p)

theorem Bare28.tendsto (h : Bare28 C) (p : Ang25 d) :
    Tendsto (fun n => partial28 C n p) atTop (𝓝 (sum28 C p)) := by
  apply CauchySeq.tendsto_limUnder
  refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos he)
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_eq_norm,partial28,partial28,← Finset.sum_Ico_eq_sub _ hn]
  exact (hN N le_rfl n hn p).trans_lt (half_lt_self he)

theorem Bare28.tail (h : Bare28 C) (n : ℕ) (p : Ang25 d) {b : ℝ}
    (hb : ∀ m ≥ n, ‖∑ i ∈ Finset.Ico n m, C i p‖ ≤ b) :
    ‖sum28 C p - partial28 C n p‖ ≤ b := by
  apply le_of_tendsto ((h.tendsto p).sub (tendsto_const_nhds (x := partial28 C n p))).norm
  filter_upwards [eventually_ge_atTop n] with m hm
  simpa only [partial28,Finset.sum_Ico_eq_sub _ hm] using hb m hm

theorem Bare28.uniform (h : Bare28 C) :
    TendstoUniformly (partial28 C) (sum28 C) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with n hn p
  rw [dist_eq_norm]
  exact (h.tail n p (fun m hm => hN n hn m hm p)).trans_lt (half_lt_self he)

theorem Bare28.of_abs {b : ℕ → ℝ} (hs : Summable b) (hb : ∀ n p, ‖C n p‖ ≤ b n) :
    Bare28 C := by
  intro ε he
  obtain ⟨N,hN⟩ := (Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq) ε he
  refine ⟨N,fun n hn m hm p => ?_⟩
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s := Finset.Ico n m) (fun i _ => hb i p)).trans
  rw [Finset.sum_Ico_eq_sub _ hm]
  exact (le_abs_self _).trans (by simpa only [Real.dist_eq] using
    (hN m (hn.trans hm) n hn).le)

def Control27.relax (H : Control27 T a ω) : Control28 T a ω :=
  ⟨H.C,H.cont,H.defect,Bare28.of_abs H.summable H.bound⟩

end KAMDrift.MatrixNF
end

/-! Ordered drift of a uniformly Cauchy family. It need not be the
unconditional sum over all finite sets. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}

def routed28 (T : Train26 d) (C : ℕ → Ang25 d → Op26) (n : ℕ) (p : Ang25 d) : Op26 :=
  T.wrap28 p n (C n p)

namespace Control28
variable (H : Control28 T a ω)

def increment (n : ℕ) (p : Ang25 d) : Op26 :=
  (T.back p (n+1)).comp ((H.C n p).comp (T.front p n))

def drift (n : ℕ) (p : Ang25 d) : Op26 := ∑ j ∈ Finset.range n, H.increment j p

def total (p : Ang25 d) : Op26 := sum28 (routed28 T H.C) p

theorem increment_cont (n : ℕ) : Continuous (H.increment n) :=
  (T.back_cont (n+1)).clm_comp ((H.cont n).clm_comp (T.front_cont n))

theorem drift_zero (p : Ang25 d) : H.drift 0 p = 0 := by simp [drift]

theorem drift_step (n : ℕ) (p : Ang25 d) :
    H.drift (n+1) p = H.drift n p + H.increment n p :=
  Finset.sum_range_succ _ n

theorem drift_cont (n : ℕ) : Continuous (H.drift n) := by
  unfold drift
  exact continuous_finsetSum _ fun i _ => H.increment_cont i

theorem increment_bare : Bare28 H.increment :=
  T.wrap28_bare H.bare

theorem drift_uniform : TendstoUniformly H.drift H.total atTop :=
  H.increment_bare.uniform

theorem total_cont : Continuous H.total :=
  H.drift_uniform.continuous (Eventually.of_forall H.drift_cont).frequently

theorem drift_tail (p : Ang25 d) (n : ℕ) {b : ℝ}
    (hb : ∀ j ≥ n, ‖∑ i ∈ Finset.Ico n j, H.C i p‖ ≤ b) :
    ‖H.total p - H.drift n p‖ ≤ (1 + ∑' i, T.variation28 i) * b := by
  apply H.increment_bare.tail n p
  intro m hm
  apply (T.abel28 p (fun i => H.C i p) hm (fun j hj _ => hb j hj)).trans
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (T.var28_sum.sum_le_tsum _ (fun i _ => T.var28_nn i))) ((norm_nonneg _).trans (hb m hm))

/-- The correction to the unbounded diagonal, in physical coordinates. -/
def remainder (p : Ang25 d) (S : Op26) : Op26 :=
  (T.top p).comp ((S + H.total p).comp (T.bottom p))

def truncation (n : ℕ) (p : Ang25 d) (S : Op26) : Op26 :=
  (T.front p n).comp ((S + H.drift n p).comp (T.back p n))


end Control28
end KAMDrift.MatrixNF
end

end

/- KAMSquare.Flow -/
section

/-! The finite transport algebra is the same as in v27. Its proof only
uses the defect identity and the exact recurrence, with no growth bound. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}

theorem advance28 (T : Train26 d) (C : ℕ → Ang25 d → Op26) (n : ℕ) (p : Ang25 d) (x v : Space25) :
    T.front p (n+1) (v + partial28 (routed28 T C) (n+1) p x) =
    (T.link n).act p (T.front p n (v + partial28 (routed28 T C) n p x)) + C n p (T.front p n x) := by
  rw [show partial28 (routed28 T C) (n+1) p = partial28 (routed28 T C) n p + routed28 T C n p from Finset.sum_range_succ _ n,add_apply,← add_assoc,map_add]
  have he : T.front p (n+1) (routed28 T C n p x) = C n p (T.front p n x) := by
    exact T.front_back p (n+1) _
  rw [he,Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
  rfl

theorem jet_raw28 (C : ℕ → Ang25 d → Op26)
    (hc : ∀ n, Defect27 (T.link n) a ω (C n)) (n : ℕ) (p : Ang25 d) (x v : Space25) :
    T.jet ω p x (fun k => free27 a x k + v k) n =
      fun k => free27 a (T.front p n x) k + T.front p n (v + partial28 (routed28 T C) n p x) k := by
  induction n with
  | zero =>
    rw [show partial28 (routed28 T C) 0 p = 0 by simp [partial28],zero_apply,add_zero]
    rfl
  | succ n ih =>
    funext k
    let L := T.link n
    let z : ℂ := L.phase.val p
    let y := T.front p n x
    let w := T.front p n (v + partial28 (routed28 T C) n p x)
    rw [Train26.jet,ih,advance28]
    change L.mask.push z (L.coeff ω p * z) y (fun i => free27 a y i + w i) k =
      free27 a (T.front p (n+1) x) k + (L.act p w + C n p y : Space25) k
    rw [← L.mask.push_add z (L.coeff ω p*z) y w (free27 a y) k]
    have he : T.front p (n+1) x = L.act p y := by
      rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
      rfl
    rw [he,lp.coeFn_add,Pi.add_apply]
    have h := hc n p y k
    change L.mask.push z (L.coeff ω p*z) y (free27 a y) k = free27 a (L.act p y) k + C n p y k at h
    rw [h,add_assoc,add_comm (C n p y k)]
    rfl

def prefixRem28 (T : Train26 d) (C : ℕ → Ang25 d → Op26) (n : ℕ) (p : Ang25 d) (S : Op26) : Op26 :=
  (T.front p n).comp ((S + partial28 (routed28 T C) n p).comp (T.back p n))

theorem prefix_split28 (C : ℕ → Ang25 d → Op26)
    (hc : ∀ n, Defect27 (T.link n) a ω (C n))
    (P : Point d → HS) (B : Fin 2 → Op26)
    (n : ℕ) (b : Frequency d) (m : Fin 2) (y : Space25) (k : ℕ) :
    system25 ω (source25 a P B) (T.steps n) b m y k =
    free27 a y k + prefixRem28 T C n (base25 b) (boundedPart25 P B b m) y k := by
  have he := T.jet_system ω b (source25 a P B) m (T.back (base25 b) n y) n
  rw [T.front_back,source27,jet_raw28 C hc,T.front_back] at he
  rw [he]
  rfl

namespace Control28
variable (H : Control28 T a ω)

theorem jet_eq (n : ℕ) (p : Ang25 d) (x v : Space25) :
    T.jet ω p x (fun k => free27 a x k + v k) n =
      fun k => free27 a (T.front p n x) k + T.front p n (v + H.drift n p x) k :=
  jet_raw28 H.C H.defect n p x v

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

end Control28
end KAMDrift.MatrixNF
end

/-! Maximal-domain identities with ordered drift in place of absolute sums. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}
namespace Control28
variable (H : Control28 T a ω) (Z : Control28 T (fun _ => 0) ω)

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

end Control28

theorem domain28 (H : Control28 T a ω) (Z : Control28 T (fun _ => 0) ω)
    (p : Ang25 d) (x : Space25) :
    InDom27 a (T.top p x) ↔ InDom27 a x := by
  constructor
  · rintro ⟨w,hw⟩
    have he := H.diagonal_bottom Z p (T.top p x) w hw
    simp only [T.bottom_top] at he
    exact ⟨_,fun k => (he k).symm⟩
  rintro ⟨v,hv⟩
  exact ⟨_,fun k => (H.diagonal_top Z p x v hv k).symm⟩

theorem domain28_inv (H : Control28 T a ω) (Z : Control28 T (fun _ => 0) ω)
    (p : Ang25 d) (x : Space25) :
    InDom27 a (T.bottom p x) ↔ InDom27 a x := by
  simpa only [T.top_bottom] using (domain28 H Z p (T.bottom p x)).symm

end KAMDrift.MatrixNF
end

/-! Reinterpret the same physical generators and solutions using the
ordered series. No local cutoff or sum of defect norms is needed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}
namespace Control28
variable (H : Control28 T a ω) (P : Point d → HS) (B : Fin 2 → Op26)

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

theorem rem_cont (hp : Continuous (fun b => P (lift b))) (b : Frequency d) (m : Fin 2) :
    Continuous (fun t : ℝ => H.remainder (base25 (b+t • ω)) (boundedPart25 P B (b+t • ω) m)) :=
  (T.top_cont.comp (cont25_base ω b)).clm_comp (((Control27.along_cont (ω := ω) P B hp b m).add
    (H.total_cont.comp (cont25_base ω b))).clm_comp (T.bottom_cont.comp (cont25_base ω b)))

end Control28

namespace Control28
variable (H : Control28 T a ω)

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
  have hv : Continuous v := ((Control27.along_cont (ω := ω) P B hp b m).clm_apply hu).add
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

end Control28

theorem Dynamics24.ordered28 {Ψ : Flows24 d} {P : Point d → HS} (H : Dynamics24 ω a P Ψ)
    (hp : Continuous (fun b => P (lift b))) (C : Control28 T a ω) :
    Dynamics26 T ω a P (T.family Ψ) := by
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

/- KAMSquare.Bundle -/
section

/-! One KAM selection, with a common set of parameters for every
admissible countably layered change of variables. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory Filter Topology
variable {d : ℕ} {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
  {F : Frequency d → MatrixData d} {G : Frequency d → Point d → V →L[ℂ] V}
  {ρ γ τ M s t ε : ℝ} {J : Set (Frequency d × Frequency 2)}

def Regular28 (T : Train26 d) (a : ℕ → ℝ) (ω : Frequency d) : Prop :=
  Nonempty (Control28 T a ω) ∧ Nonempty (Control28 T (fun _ => 0) ω)

theorem Regular28.domain {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}
    (h : Regular28 T a ω) (p : Ang25 d) (x : Space25) :
    InDom27 a (T.top p x) ↔ InDom27 a x :=
  domain28 h.1.some h.2.some p x

theorem Tame27.regular28 {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}
    (h : Tame27 T a ω) : Regular28 T a ω :=
  ⟨⟨h.control.some.relax⟩,⟨h.flat.control.some.relax⟩⟩

def Ordered28 (ω : Frequency d) (a : ℕ → ℝ) (f : MatrixData d) (φ : ℕ → ℕ)
    (B : Point d → V →L[ℂ] V) (ρ M γ t : ℝ) (J : Set (Frequency d × Frequency 2)) :=
  ∃ (Ψ : Flows24 d) (ξ : Site22 → Frequency 2),
    Dynamics24 ω (a ∘ key23) (synth (twin23 ∘ f)) Ψ ∧
    (∀ T : Train26 d, Regular28 T (a ∘ key23) ω →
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

theorem Cross24.ordered28 {ω : Frequency d} {a : ℕ → ℝ} {f : MatrixData d}
    {B : Point d → V →L[ℂ] V} (H : Cross24 ω a f φ B ρ M γ t J) (hr : 0 < ρ)
    (hp : Continuous (fun b => synth (twin23 ∘ f) (lift b))) :
    Ordered28 ω a f φ B ρ M γ t J := by
  obtain ⟨Ψ,ξ,hΨ,hs,h⟩ := H
  refine ⟨Ψ,ξ,hΨ,fun T hg => ⟨hΨ.ordered28 hp hg.1.some,hg.domain,T.time_uniform hΨ⟩,hs,fun i hi => ?_⟩
  obtain ⟨v,δ,hv,hc,hg,hb,ha,ht,hd,hγ,hf⟩ := h i hi
  have Ht : Tori25 Ψ ω (ξ i) ρ (shell24 B v) := ⟨hc,hg,hb,ha,ht⟩
  exact ⟨v,δ,hv,hd,hγ,hf,fun T ht' => T.tori
    (T.hol_of_strip hr ht' _ T.front_lim) (fun p => (hΨ.flow p).base) Ht⟩

def Bundle28 (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ) (φ : ℕ → ℕ)
    (F : Frequency d → MatrixData d) (G : Frequency d → Point d → V →L[ℂ] V)
    (ρ M γ t ε : ℝ) :=
  ∃ J K, Region21 S ε J K ∧ (∀ Ω C, Large Ω S C → Loss26 Ω S C ε J K) ∧
    ∀ ω ∈ S, Ordered28 ω (A ω ∘ φ) (F ω) φ (G ω) (ρ/2) M γ t J

theorem Bundle24.ordered28 (H : Bundle24 S A φ F G ρ M γ t ε) (hr : 0 < ρ)
    (hp : ∀ ω ∈ S, Continuous (fun b => synth (twin23 ∘ F ω) (lift b))) :
    Bundle28 S A φ F G ρ M γ t ε := by
  obtain ⟨J,K,hJ,hL,h⟩ := H
  exact ⟨J,K,hJ,fun Ω C hS => (hL Ω C hS).wave.limit,fun ω hw => (h ω hw).ordered28 (by positivity) (hp ω hw)⟩

variable {R₀ : ℝ} {Ω : Set (Frequency (d+1))} {A₀ : Frequency (d+1) → ℕ → ℝ}
  {F₀ : Frequency (d+1) → MatrixData (d+1)}

theorem square_kam28 (hD : 0 ≤ R₀) (ht : (d:ℝ)+2 < s) (hτ : 13*s ≤ τ)
    (hg : 0 < γ) (hγ : γ ≤ 1/5)
    (hc : IsCompact Ω) (hb : ∀ x ∈ Ω, ∀ j, |x j| ≤ R₀)
    (hv : ENNReal.ofReal (80*pairCost d R₀ s * γ) < volume Ω)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ τ * γ^2)
    (h : Seed19 Ω A₀ F₀ ρ M (γ^2/1024)) (φ : ℕ → ℕ) :
    ∃ S, Large Ω S (80*pairCost d R₀ s * γ) ∧
      ∃ G, ∀ ε : ℝ, 0 < ε → ε < 1 → Bundle28 S A₀ φ F₀ G ρ M γ (s+1) ε := by
  obtain ⟨S,hS,B,hB⟩ := cross_kam24 hD ht hτ hg hγ hc hb hv hr hm hs h φ
  exact ⟨S,hS,B,fun ε he he' => (hB ε he he').ordered28 hr
    (fun ω hw => h.cont27 hr ω (hS.sub hw))⟩

end KAMDrift.MatrixNF

end
end

/- KAMSquare.Bounds -/
section

/-! A converse to the Abel estimate on any family with a Pythagorean
norm identity. It detects divergence of the *actual* bounded remainder
of the finite physical systems after removing the common diagonal. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}

def tail28 (f : ℕ → ℝ) (n : ℕ) : ℝ := (∑' i, f i) - ∑ i ∈ Finset.range n, f i

theorem tail28_zero {f : ℕ → ℝ} (h : Summable f) :
    Tendsto (tail28 f) atTop (𝓝 0) := by
  unfold tail28
  simpa only [sub_self] using
    (tendsto_const_nhds (x := ∑' i, f i)).sub h.hasSum.tendsto_sum_nat

theorem ico28_le {f : ℕ → ℝ} (h : Summable f) (hn : ∀ n, 0 ≤ f n)
    {n m : ℕ} (hm : n ≤ m) : (∑ i ∈ Finset.Ico n m, f i) ≤ tail28 f n := by
  rw [Finset.sum_Ico_eq_sub _ hm,tail28]
  exact sub_le_sub (h.sum_le_tsum _ (fun i _ => hn i)) le_rfl

namespace Train26
variable (T : Train26 d)

theorem wrap28_norm (p : Ang25 d) (n : ℕ) (X : Op26) : ‖T.wrap28 p n X‖ = ‖X‖ := by
  refine le_antisymm (T.wrap28_le _ _ _) (ContinuousLinearMap.opNorm_le_bound _
    (norm_nonneg _) fun x => ?_)
  have h := (T.wrap28 p n X).le_opNorm (T.back p n x)
  change ‖T.back p (n+1) (X (T.front p n (T.back p n x)))‖ ≤ _ at h
  rwa [T.back_norm,T.front_back,T.back_norm] at h

theorem abel28_two_sided (p : Ang25 d) (D : ℕ → Op26) {n m : ℕ} (hm : n ≤ m)
    (ho : ∀ s : Finset ℕ, ‖∑ i ∈ s, D i‖ ^ 2 = ∑ i ∈ s, ‖D i‖ ^ 2) :
    |‖∑ i ∈ Finset.Ico n m, T.wrap28 p i (D i)‖ - ‖∑ i ∈ Finset.Ico n m, D i‖| ≤
      tail28 T.variation28 n * ‖∑ i ∈ Finset.Ico n m, D i‖ := by
  have h (j : ℕ) (_ : n ≤ j) (hj : j ≤ m) :
      ‖∑ i ∈ Finset.Ico n j, D i‖ ≤ ‖∑ i ∈ Finset.Ico n m, D i‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [ho,ho]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hj)
      (fun _ _ _ => sq_nonneg _)
  have hr := T.abel28_residual p D hm h
  have hi := (abs_norm_sub_norm_le _ _).trans hr
  rw [T.wrap28_norm] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right (ico28_le T.var28_sum T.var28_nn hm)
    (norm_nonneg _))

theorem prefix28_norm (C : ℕ → Ang25 d → Op26) (n : ℕ) (p : Ang25 d) (B : Op26) :
    ‖prefixRem28 T C n p B‖ = ‖B + partial28 (routed28 T C) n p‖ := by
  let X := B + partial28 (routed28 T C) n p
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    change ‖T.front p n (X (T.back p n x))‖ ≤ ‖X‖ * ‖x‖
    rw [T.front_norm,← T.back_norm p n x]
    exact X.le_opNorm _
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  have h := (prefixRem28 T C n p B).le_opNorm (T.front p n x)
  change ‖T.front p n (X (T.back p n (T.front p n x)))‖ ≤ _ at h
  rwa [T.front_norm,T.back_front,T.front_norm] at h

theorem escape28 (C : ℕ → Ang25 d → Op26) (p : Ang25 d)
    (ho : ∀ s : Finset ℕ, ‖∑ i ∈ s, C i p‖ ^ 2 = ∑ i ∈ s, ‖C i p‖ ^ 2)
    (hs : ¬ Summable (fun i => ‖C i p‖ ^ 2)) (B : Op26) :
    Tendsto (fun m => ‖prefixRem28 T C m p B‖) atTop atTop := by
  have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => sq_nonneg ‖C i p‖)).mp hs
  obtain ⟨n,hn⟩ := ((tail28_zero T.var28_sum).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))).exists
  let V (m : ℕ) := partial28 (routed28 T C) m p
  rw [tendsto_atTop]
  intro b
  let R := 2 * (b + ‖B‖ + ‖V n‖)
  filter_upwards [eventually_ge_atTop n,
    hd.eventually (eventually_ge_atTop (R^2 + ∑ i ∈ Finset.range n, ‖C i p‖^2))] with m hm he
  have hb : R ≤ ‖∑ i ∈ Finset.Ico n m, C i p‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [ho,Finset.sum_Ico_eq_sub _ hm]
    exact le_sub_iff_add_le.mpr he
  have ha := (abs_le.mp (T.abel28_two_sided p (fun i => C i p) hm ho)).1
  have heq : (∑ i ∈ Finset.Ico n m, T.wrap28 p i (C i p)) = V m - V n := by
    rw [Finset.sum_Ico_eq_sub _ hm]
    rfl
  rw [heq] at ha
  have hv : ‖V m‖ ≤ ‖B + V m‖ + ‖B‖ := by simpa using norm_sub_le (B + V m) B
  rw [T.prefix28_norm]
  change b ≤ ‖B + V m‖
  unfold R at hb
  linarith only [hb,ha,mul_le_mul_of_nonneg_right hn.le
    (norm_nonneg (∑ i ∈ Finset.Ico n m, C i p)),norm_sub_le (V m) (V n),hv]

end Train26

theorem Control28.prefix_uniform (H : Control28 T a ω) (B : Op26) :
    TendstoUniformly (fun n p => prefixRem28 T H.C n p B) (fun p => H.remainder p B) atTop := by
  have hu := uniform_map27 H.drift_uniform T.back_uniform H.total_cont T.bottom_cont
    (fun q => (B + q.1).comp q.2) ((continuous_const.add continuous_fst).clm_comp continuous_snd)
  exact uniform_comp27 T.front_uniform hu T.top_cont
    ((continuous_const.add H.total_cont).clm_comp T.bottom_cont)

end KAMDrift.MatrixNF

end
end

/- KAMSquare.Bare -/
section

/-! A weighted star is one row and one column. The hub is orthogonal
to the leaf span, and testing at the hub gives the exact norm. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped InnerProductSpace
variable {d : ℕ}

namespace Spokes27
variable (S : Spokes27) (s : Finset ℕ) (b : ℕ → ℂ)

theorem leafON28 : Orthonormal ℂ (fun n => atom25 (S.leaf n)) := by
  refine ⟨fun _ => atom25_norm _,fun i j hij => ?_⟩
  change ⟪atom25 (S.leaf i),atom25 (S.leaf j)⟫_ℂ = 0
  rw [atom25,atom25,lp.inner_single_left,lp.single_apply_ne _ _ _ (S.inj.ne hij),
    inner_zero_right]

theorem leafCol28 :
    ‖∑ i ∈ s, b i • atom25 (S.leaf i)‖ ^ 2 = ∑ i ∈ s, ‖b i‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ,S.leafON28.inner_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re]

theorem leafBessel28 (x : Space25) :
    ‖x (start25 0)‖ ^ 2 + ∑ i ∈ s, ‖x (S.leaf i)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hn : start25 0 ∉ s.image S.leaf := by
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact S.sep i hi.symm
  have hx := lp.sum_rpow_le_norm_rpow (by norm_num) x (insert (start25 0) (s.image S.leaf))
  rw [Finset.sum_insert hn,Finset.sum_image S.inj.injOn] at hx
  norm_num at hx
  exact hx

def edge28 (i : ℕ) (q : ℂ) (x : Space25) : Space25 :=
  (q*x (S.leaf i)) • atom25 (start25 0) - (q*x (start25 0)) • atom25 (S.leaf i)

theorem edge_sum_sq28 (x : Space25) :
    ‖∑ i ∈ s, S.edge28 i (b i) x‖ ^ 2 =
      ‖∑ i ∈ s, b i * x (S.leaf i)‖ ^ 2 +
        (∑ i ∈ s, ‖b i‖ ^ 2) * ‖x (start25 0)‖ ^ 2 := by
  let y := (∑ i ∈ s, b i * x (S.leaf i)) • atom25 (start25 0)
  let z := ∑ i ∈ s, (b i*x (start25 0)) • atom25 (S.leaf i)
  have ho : ⟪y,-z⟫_ℂ = 0 := by
    unfold y z
    rw [inner_neg_right,neg_eq_zero,inner_smul_left,inner_sum]
    have hz : ∀ i, ⟪atom25 (start25 0),(b i*x (start25 0)) • atom25 (S.leaf i)⟫_ℂ = 0 := by
      intro i
      rw [inner_smul_right,atom25,atom25,lp.inner_single_left,lp.single_apply_ne _ _ _ (S.sep i),
        inner_zero_right,mul_zero]
    simp only [hz,Finset.sum_const_zero,mul_zero]
  simp only [edge28,Finset.sum_sub_distrib,← Finset.sum_smul]
  change ‖y - z‖ ^ 2 = _
  rw [sub_eq_add_neg,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,
    norm_neg,← sq,← sq]
  unfold y z
  rw [norm_smul,atom25_norm,mul_one,S.leafCol28]
  simp only [norm_mul,mul_pow,Finset.sum_mul]

theorem edge_sum_bound28 (x : Space25) :
    ‖∑ i ∈ s, S.edge28 i (b i) x‖ ≤ Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [S.edge_sum_sq28,mul_pow,Real.sq_sqrt (by positivity)]
  have h : ‖∑ i ∈ s, b i * x (S.leaf i)‖ ≤ ∑ i ∈ s, ‖b i‖ * ‖x (S.leaf i)‖ := by
    simpa only [norm_mul] using norm_sum_le s (fun i => b i * x (S.leaf i))
  refine (add_le_add ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)) le_rfl).trans ?_
  rw [← mul_add,add_comm _ (‖x (start25 0)‖ ^ 2)]
  exact mul_le_mul_of_nonneg_left (S.leafBessel28 s x) (by positivity)

variable (a : ℕ → ℝ) (c : Fin d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|)

def weight28 (p : Ang25 d) (n : ℕ) : ℂ :=
  (((ripple25 c (u n)).val p : ℂ)-1)/2 * symbol (a (start25 0) - a (S.leaf n))

theorem weight28_le (p : Ang25 d) (n : ℕ) :
    ‖S.weight28 a c u p n‖ ≤ |a (start25 0) - a (S.leaf n)| * |u n| / 2 := by
  rw [weight28,norm_mul,norm_div,Complex.norm_ofNat,norm_symbol]
  apply le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (ripple25_small c (u n) p) zero_le_two) (abs_nonneg _))
  exact le_of_eq (by ring)

theorem flat_edge28 {ω : Frequency d} (n : ℕ) {D : Ang25 d → Op26}
    (hD : Defect27 ((star27 S c u hu).link n) a ω D) (p : Ang25 d)
    (h0 : ((star27 S c u hu).link n).coeff ω p = 0) (x : Space25) :
    D p x = S.edge28 n (S.weight28 a c u p n) x := by
  apply lp.ext
  funext k
  let z : ℂ := (ripple25 c (u n)).val p
  apply add_left_cancel (a := free27 a (turn25 (start25 0) (S.leaf n) z x) k)
  have h := hD p x k
  rw [h0,zero_mul] at h
  change push25 (start25 0) (S.leaf n) z 0 x (free27 a x) k =
    free27 a (turn25 (start25 0) (S.leaf n) z x) k + D p x k at h
  rw [← h]
  simp only [push25,free27,turn25_apply,edge28,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul,weight28,avg25,symbol,Complex.ofReal_sub]
  by_cases hk : k = start25 0
  · rw [hk,beam25_left (S.sep n),atom25,atom25,lp.single_apply_self,
      lp.single_apply_ne _ _ _ (S.sep n)]
    unfold z
    ring
  by_cases hk' : k = S.leaf n
  · rw [hk',beam25_right (S.sep n),atom25,atom25,lp.single_apply_self,
      lp.single_apply_ne _ _ _ (S.sep n).symm]
    unfold z
    ring
  rw [beam25_off hk hk',atom25,atom25,lp.single_apply_ne _ _ _ hk,lp.single_apply_ne _ _ _ hk']
  ring

theorem flat_norm28 {ω : Frequency d} (s : Finset ℕ) {D : ℕ → Ang25 d → Op26}
    (hD : ∀ n, Defect27 ((star27 S c u hu).link n) a ω (D n)) (p : Ang25 d)
    (h0 : ∀ n, ((star27 S c u hu).link n).coeff ω p = 0) :
    ‖∑ i ∈ s, D i p‖ = Real.sqrt (∑ i ∈ s, ‖S.weight28 a c u p i‖ ^ 2) := by
  have he (x : Space25) : (∑ i ∈ s, D i p) x =
      ∑ i ∈ s, S.edge28 i (S.weight28 a c u p i) x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,add_apply,ih,S.flat_edge28 a c u hu i (hD i) p (h0 i) x]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [he]
    exact S.edge_sum_bound28 s _ x
  have hb := (∑ i ∈ s, D i p).le_opNorm (atom25 (start25 0))
  rw [he,atom25_norm,mul_one] at hb
  refine le_trans (le_of_eq ?_) hb
  rw [← Real.sqrt_sq (norm_nonneg (∑ i ∈ s,
    S.edge28 i (S.weight28 a c u p i) (atom25 (start25 0)))),S.edge_sum_sq28]
  have hf (i : ℕ) : atom25 (start25 0) (S.leaf i) = 0 :=
    lp.single_apply_ne _ _ _ (S.sep i).symm
  have hg : atom25 (start25 0) (start25 0) = 1 := lp.single_apply_self _ _ _
  simp only [hf,mul_zero,Finset.sum_const_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
    hg,norm_one,one_pow,mul_one,zero_add]

end Spokes27

theorem star28_sum_crest_norm (S : Spokes27) (a : ℕ → ℝ) (c : Fin d)
    (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (ω : Frequency d)
    (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((star27 S c u hu).link n) a ω (C n))
    (s : Finset ℕ) : ‖∑ i ∈ s, C i (crest26 d)‖^2 = ∑ i ∈ s, ‖C i (crest26 d)‖^2 := by
  have h0 (n : ℕ) : ((star27 S c u hu).link n).coeff ω (crest26 d) = 0 := by
    simp [Link25.coeff,star27,ripple25,crest26,Circle.coe_exp,symbol]
  have hf (t : Finset ℕ) : ‖∑ i ∈ t, C i (crest26 d)‖^2 =
      ∑ i ∈ t, ‖S.weight28 a c u (crest26 d) i‖ ^ 2 := by
    rw [S.flat_norm28 a c u hu t hc (crest26 d) h0,Real.sq_sqrt (by positivity)]
  rw [hf s]
  exact Finset.sum_congr rfl fun i _ => by simpa only [Finset.sum_singleton] using (hf {i}).symm

theorem star28_sum_le (S : Spokes27) (a : ℕ → ℝ) (c : Fin d)
    (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (ω : Frequency d)
    (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((star27 S c u hu).link n) a ω (C n))
    (s : Finset ℕ) (p : Ang25 d) :
    ‖∑ i ∈ s, C i p‖ ≤
      Real.sqrt (∑ i ∈ s, (|a (start25 0)-a (S.leaf i)| * |u i|)^2) / 2 +
        (∑ i ∈ s, |u i|)*‖ω‖ := by
  let T := star27 S c u hu
  let g (i) := |a (start25 0)-a (S.leaf i)|
  choose D hd _ _ using fun i => defect27_exists (T.link i) a 0 (g i) (abs_nonneg _)
    (show Gap27 (T.link i).mask a (g i) from le_rfl) (ripple27_rate c (u i) 0).1
  have hb (i) : ‖C i p - D i p‖ ≤ |u i| * ‖ω‖ := by
    have ha : Gap27 (T.link i).mask (a-a) 0 := by
      change |(a-a) (start25 0)-(a-a) (S.leaf i)| ≤ 0
      simp
    simpa only [zero_div,zero_mul,zero_add,sub_zero] using
      (hc i).diff_bound (hd i) (c := c) (u := u i) rfl le_rfl ha p
  have h0 (i) : (T.link i).coeff 0 p = 0 := by
    simp [T,Link25.coeff,star27,ripple25,symbol]
  have hr : ‖∑ i ∈ s, D i p‖ ≤ Real.sqrt (∑ i ∈ s, (g i * |u i|)^2) / 2 := by
    rw [S.flat_norm28 a c u hu s hd p h0]
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (by positivity),
      Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (S.weight28_le a c u p i) 2
  have ht : ‖∑ i ∈ s, (C i p-D i p)‖ ≤ (∑ i ∈ s, |u i|)*‖ω‖ := by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i)
  have he := norm_add_le_of_le hr ht
  rw [Finset.sum_sub_distrib,add_sub_cancel] at he
  exact he

private theorem tail28_small {f : ℕ → ℝ} (hf : Summable f) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ n, (∑ i ∈ Finset.Ico n m, f i) ≤ ε := by
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf.hasSum.tendsto_sum_nat.cauchySeq ε he
  refine ⟨N,fun n hn m hm => ?_⟩
  have h := hN m (hn.trans hm) n hn
  rw [Real.dist_eq,← Finset.sum_Ico_eq_sub _ hm] at h
  exact (le_abs_self _).trans h.le

theorem star28_bare (S : Spokes27) (a : ℕ → ℝ) (c : Fin d)
    (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (ω : Frequency d)
    (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((star27 S c u hu).link n) a ω (C n))
    (hs : Square28 S a u) : Bare28 C := by
  intro ε he
  obtain ⟨N,hN⟩ := tail28_small hs (pow_pos he 2)
  obtain ⟨M,hM⟩ := tail28_small (hu.mul_right ‖ω‖) (half_pos he)
  refine ⟨max N M,fun n hn m hm p => ?_⟩
  apply (star28_sum_le S a c u hu ω C hc _ p).trans
  have h := hM n ((le_max_right _ _).trans hn) m hm
  rw [← Finset.sum_mul] at h
  have h' := Real.sqrt_le_sqrt (hN n ((le_max_left _ _).trans hn) m hm)
  rw [Real.sqrt_sq he.le] at h'
  exact (add_le_add (div_le_div_of_nonneg_right h' zero_le_two) h).trans_eq (add_halves ε)

theorem bare28_exists (S : Spokes27) (a : ℕ → ℝ) (c : Fin d)
    (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (ω : Frequency d)
    (hs : Square28 S a u) : ∃ C : ℕ → Ang25 d → Op26,
      (∀ n, Defect27 ((star27 S c u hu).link n) a ω (C n)) ∧
      (∀ n, Continuous (C n)) ∧ Bare28 C := by
  choose C hc ht _ using fun i => defect27_exists ((star27 S c u hu).link i) a ω
    |a (start25 0)-a (S.leaf i)| (abs_nonneg _)
    (show Gap27 ((star27 S c u hu).link i).mask a |a (start25 0)-a (S.leaf i)| from le_rfl)
    (ripple27_rate c (u i) ω).1
  exact ⟨C,hc,ht,star28_bare S a c u hu ω C hc hs⟩

end KAMDrift.MatrixNF

end
end

/- KAMSquare.Necessary -/
section

/-! A sharp obstruction read from the image of one basis vector. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

theorem InDom27.gap_square {a : ℕ → ℝ} {x : Space25} (h : InDom27 a x) (i : ℕ) :
    Summable (fun k => (|a i - a k| * ‖x k‖)^2) := by
  obtain ⟨y,hy⟩ := h
  have hs : Summable (fun k => ‖(y + symbol (a i) • x : Space25) k‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.memℓp (y + symbol (a i) • x : Space25)).summable (by norm_num)
  apply hs.congr
  intro k
  rw [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hy,free27,
    ← norm_symbol,← norm_mul]
  congr 2
  simp only [symbol,Complex.ofReal_sub]
  ring

theorem phase28_lower {r : ℝ} (h : |r| ≤ Real.pi/2) :
    2 / Real.pi * |r| ≤ ‖(Circle.exp r : ℂ)-1‖ := by
  apply (Real.mul_le_sin (abs_nonneg _) h).trans
  apply le_trans _ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im,Complex.one_im,sub_zero,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  rcases abs_choice r with e | e
  · rw [e]
    exact le_abs_self _
  rw [e,Real.sin_neg]
  exact neg_le_abs _

variable (S : Spokes27) (a : ℕ → ℝ) (c : Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)

theorem square28_of_floor {b : ℝ} (hb : 0 < b)
    (hf : ∀ᶠ n in atTop, b ≤ ‖hub27 u n‖)
    (h : InDom27 a ((star27 S c u hu).top (crest26 d) (atom25 (start25 0)))) :
    Square28 S a u := by
  have hs := (h.gap_square (start25 0)).comp_injective S.inj
  apply (hs.mul_left ((Real.pi/b)^2)).of_norm_bounded_eventually_nat
  have hz : ∀ᶠ n in atTop, |u n| ≤ Real.pi/2 :=
    hu.tendsto_atTop_zero.eventually (ge_mem_nhds (half_pos Real.pi_pos))
  filter_upwards [hf,hz] with n hn hn'
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
  simp only [Function.comp_def,star27_read,
    norm_mul,norm_div,Complex.norm_ofNat]
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h1 := mul_le_mul (div_le_div_of_nonneg_right (phase28_lower hn') zero_le_two)
    hn hb.le (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
    (abs_nonneg (a (start25 0) - a (S.leaf n)))) (by positivity : 0 ≤ Real.pi/b))
  apply le_of_eq
  field_simp

theorem square28_of_hub (hs : ∀ n, 0 < u n ∧ u n ≤ Real.pi/2)
    (h : InDom27 a ((star27 S c u hu).top (crest26 d) (atom25 (start25 0)))) :
    Square28 S a u := by
  obtain ⟨b,hb,hf⟩ := hub27_floor u hu
    (fun n => ⟨(hs n).1,(hs n).2.trans_lt (half_lt_self Real.pi_pos)⟩)
  exact square28_of_floor S a c u hu hb hf h

include hu in
theorem hub28_small (hs : (∑' n, |u n|) ≤ 1) (n : ℕ) : 1/2 ≤ ‖hub27 u n‖ := by
  let t (m : ℕ) := ∑ i ∈ Finset.range m, |u i|
  have hn (m : ℕ) : 0 ≤ t m := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hl (m : ℕ) : t m ≤ 1 := (hu.sum_le_tsum _ (fun _ _ => abs_nonneg _)).trans hs
  have he (m : ℕ) : 1 - t m / 2 ≤ ‖hub27 u m‖ := by
    induction m with
    | zero => simp [t,hub27]
    | succ m ih =>
      rw [show hub27 u m.succ = hub27 u m * (((Circle.exp (u m):ℂ)+1)/2) by
        rw [hub27,hub27,Finset.prod_range_succ],norm_mul,mul_comm ‖hub27 u m‖]
      apply le_trans _ (mul_le_mul (hub27_factor_lower _) ih
        (by linarith only [hl m]) (norm_nonneg _))
      rw [show t (m+1) = t m + |u m| by unfold t; rw [Finset.sum_range_succ]]
      linarith only [mul_nonneg (hn m) (abs_nonneg (u m))]
  exact le_trans (by linarith only [hl n]) (he n)

end KAMDrift.MatrixNF


end
end

/- KAMSquare.NecessaryInverse -/
section

/-! For arbitrary signed amplitudes, a single phase chosen from the
total absolute amplitude detects the square condition at the hub. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}


variable (S : Spokes27) (a : ℕ → ℝ) (c : Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)

def probe28 (d : ℕ) (u : ℕ → ℝ) : Ang25 d :=
  fun _ => Circle.exp (Real.arcsin (1 / (1 + ∑' n, |u n|)))

theorem star27_rescale28 (p : Ang25 d) (t : ℝ) (hp : (p c : ℂ).im = t)
    (hv : Summable fun n => |u n * t|) :
    (star27 S c u hu).top p =
    (star27 S c (fun n => u n * t) hv).top (crest26 d) := by
  have he (n : ℕ) : (star27 S c u hu).front p n =
      (star27 S c (fun n => u n * t) hv).front (crest26 d) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Train26.front,Train26.front,ih]
      simp only [star27,ripple25,crest26,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,
        hp,Real.sin_pi_div_two,mul_one]
  exact tendsto_nhds_unique ((star27 S c u hu).front_lim _)
    (((star27 S c (fun n => u n * t) hv).front_lim _).congr'
      (Eventually.of_forall fun n => (he n).symm))

theorem square28_unscale {t : ℝ} (ht : t ≠ 0)
    (hs : Square28 S a (fun n => u n * t)) : Square28 S a u := by
  unfold Square28 at hs ⊢
  apply (hs.mul_right (1/|t|^2)).congr
  intro n
  rw [abs_mul]
  have ht' := abs_ne_zero.mpr ht
  field_simp

theorem square28_of_probe (h : InDom27 a
    ((star27 S c u hu).top (probe28 d u) (atom25 (start25 0)))) : Square28 S a u := by
  let M : ℝ := ∑' n, |u n|
  let t := 1 / (1+M)
  have hm : 0 ≤ M := tsum_nonneg fun _ => abs_nonneg _
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := div_le_self zero_le_one (le_add_of_nonneg_right hm)
  have e : (fun n => |u n * t|) = (fun n => |u n| * t) := by
    ext n
    rw [abs_mul,abs_of_pos ht]
  have hv : Summable fun n => |u n * t| := by
    rw [e]
    exact hu.mul_right t
  have hv' : (∑' n, |u n * t|) ≤ 1 := by
    rw [e,tsum_mul_right]
    change M * (1 / (1+M)) ≤ 1
    rw [mul_one_div]
    exact (div_le_one (by positivity : 0 < 1+M)).mpr (le_add_of_nonneg_left zero_le_one)
  have hp : ((probe28 d u c):ℂ).im = t := by
    change (Circle.exp (Real.arcsin t) : ℂ).im = t
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Real.sin_arcsin (by linarith only [ht]) ht']
  rw [star27_rescale28 S c u hu (probe28 d u) t hp hv] at h
  have hs := square28_of_floor S a c (fun n => u n*t) hv (by norm_num : (0:ℝ) < 1/2)
    (Eventually.of_forall (hub28_small _ hv hv')) h
  exact square28_unscale S a u ht.ne' hs

theorem square28_of_all_hubs (h : ∀ p, InDom27 a
    ((star27 S c u hu).top p (atom25 (start25 0)))) : Square28 S a u :=
  square28_of_probe S a c u hu (h (probe28 d u))

/-! To test a fixed crest, pull back the central atom across a finite
prefix. This handles vanishing factors, including exact swaps. -/
theorem Sparse27.inDom28 {x : Space25} (hx : Sparse27 x) (a : ℕ → ℝ) : InDom27 a x := by
  classical
  refine ⟨⟨free27 a x,memℓp_gen ?_⟩,fun _ => rfl⟩
  obtain ⟨C,hC,h⟩ := hx
  apply summable_of_ne_finset_zero (s := hC.toFinset)
  intro k hk
  simp only [Set.Finite.mem_toFinset] at hk
  simp [free27,h k hk]

theorem Train26.back_sparse28 (T : Train26 d) (p : Ang25 d) (n : ℕ)
    {x : Space25} (hx : Sparse27 x) : Sparse27 (T.back p n x) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [Train26.back,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
    exact ih (hx.turn _ _)

def Spokes27.drop28 (S : Spokes27) (N : ℕ) : Spokes27 where
  leaf n := S.leaf (n+N)
  inj := fun _ _ he => Nat.add_right_cancel (S.inj he)
  sep n := S.sep (n+N)

theorem star27_tail28 (N : ℕ) (hv : Summable fun n => |u (n+N)|)
    (p : Ang25 d) (x : Space25) :
    let T := star27 S c u hu
    T.top p (T.back p N x) = (star27 (S.drop28 N) c (fun n => u (n+N)) hv).top p x := by
  let T := star27 S c u hu
  let V := star27 (S.drop28 N) c (fun n => u (n+N)) hv
  have he (m : ℕ) : T.front p (m+N) (T.back p N x) = V.front p m x := by
    induction m with
    | zero =>
      rw [zero_add,T.front_back]
      rfl
    | succ m ih =>
      rw [Nat.succ_add,Train26.front,Train26.front,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply,ih]
      rfl
  have ht : Tendsto (fun n : ℕ => n+N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id
  exact tendsto_nhds_unique ((T.front_apply_lim p (T.back p N x)).comp ht)
    ((V.front_apply_lim p x).congr' (Eventually.of_forall fun n => (he n).symm))

theorem square28_of_crest_sparse (h : ∀ x : Space25, Sparse27 x →
    InDom27 a ((star27 S c u hu).top (crest26 d) x)) : Square28 S a u := by
  obtain ⟨N,hN⟩ := ((tendsto_sum_nat_add (fun n => |u n|)).eventually
    (ge_mem_nhds zero_lt_one)).exists
  have hv : Summable fun n => |u (n+N)| := (summable_nat_add_iff N).mpr hu
  let T := star27 S c u hu
  have he := h _ (T.back_sparse28 (crest26 d) N (atom27_sparse (start25 0)))
  have hf := star27_tail28 S c u hu N hv (crest26 d) (atom25 (start25 0))
  dsimp only at hf
  rw [hf] at he
  unfold Square28
  apply (summable_nat_add_iff N).mp
  exact square28_of_floor (S.drop28 N) a c _ hv (by norm_num : (0:ℝ) < 1/2)
    (Eventually.of_forall (hub28_small _ hv hN)) he

theorem square28_of_crest (h : ∀ x, InDom27 a x →
    InDom27 a ((star27 S c u hu).top (crest26 d) x)) : Square28 S a u :=
  square28_of_crest_sparse S a c u hu (fun x hx => h x (hx.inDom28 a))

theorem square28_of_phase_sparse (p : Ang25 d) (hp : (p c : ℂ).im ≠ 0)
    (h : ∀ x : Space25, Sparse27 x → InDom27 a ((star27 S c u hu).top p x)) :
    Square28 S a u := by
  let t : ℝ := (p c : ℂ).im
  have hv : Summable fun n => |u n * t| := by
    simpa only [abs_mul] using hu.mul_right |t|
  apply square28_unscale S a u hp
  apply square28_of_crest_sparse S a c (fun n => u n * t) hv
  rw [← star27_rescale28 S c u hu p t rfl hv]
  exact h

theorem square28_of_phase (p : Ang25 d) (hp : (p c : ℂ).im ≠ 0)
    (h : ∀ x, InDom27 a x → InDom27 a ((star27 S c u hu).top p x)) :
    Square28 S a u :=
  square28_of_phase_sparse S a c u hu p hp (fun x hx => h x (hx.inDom28 a))

theorem star27_flat28 (p : Ang25 d) (hp : (p c : ℂ).im = 0) :
    (star27 S c u hu).top p = 1 := by
  have he (m : ℕ) (x : Space25) : (star27 S c u hu).front p m x = x := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Train26.front,ContinuousLinearMap.comp_apply,ih,Mask25.clm_apply]
      simp [star27,ripple25,hp,Mask25.turn,turn25_one]
  apply ContinuousLinearMap.ext
  intro x
  exact tendsto_nhds_unique ((star27 S c u hu).front_apply_lim p x)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he n x).symm))

end KAMDrift.MatrixNF
end

/-! One inverse column suffices at every nonflat angle. At step n the
new leaf has not been touched, and after step n its value is final.
If the output is the center, the hub tends to one instead of zero. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

variable (S : Spokes27) (a : ℕ → ℝ) (c : Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)

theorem star27_before28 (x : Space25) (n m : ℕ) (hm : m ≤ n) :
    (star27 S c u hu).front (crest26 d) m x (S.leaf n) = x (S.leaf n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [star27_front_step,turn25_off (S.sep n).symm (S.inj.ne (Nat.ne_of_lt hm).symm)]
    exact ih (Nat.le_of_succ_le hm)

theorem star27_stable28 (x : Space25) (n : ℕ) :
    let T := star27 S c u hu
    T.top (crest26 d) x (S.leaf n) = T.front (crest26 d) (n+1) x (S.leaf n) := by
  let T := star27 S c u hu
  have ev : Continuous (fun v : Space25 => v (S.leaf n)) :=
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 (S.leaf n)).continuous
  refine tendsto_nhds_unique (ev.continuousAt.tendsto.comp (T.front_apply_lim (crest26 d) x))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  change T.front (crest26 d) (n+1) x (S.leaf n) = T.front (crest26 d) m x (S.leaf n)
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    unfold T at *
    rw [star27_front_step S c u hu m,turn25_off (S.sep n).symm (S.inj.ne (Nat.ne_of_lt h))]
    exact ih

theorem star27_inverse_edge28 (n : ℕ) :
    let T := star27 S c u hu
    let x := T.bottom (crest26 d) (atom25 (start25 0))
    x (S.leaf n) = -(((Circle.exp (u n):ℂ)-1) *
      ((T.front (crest26 d) n x (start25 0) + x (S.leaf n))/2)) := by
  let T := star27 S c u hu
  let x := T.bottom (crest26 d) (atom25 (start25 0))
  have he := star27_stable28 S c u hu x n
  have hx : T.top (crest26 d) x = atom25 (start25 0) := T.top_bottom _ _
  change T.top (crest26 d) x (S.leaf n) = T.front (crest26 d) (n+1) x (S.leaf n) at he
  rw [hx,atom25,lp.single_apply_ne _ _ _ (S.sep n).symm] at he
  unfold T at he
  rw [star27_front_step,turn25_apply,beam25_right (S.sep n),mul_one,
    avg25,star27_before28 S c u hu x n n le_rfl] at he
  exact eq_neg_of_add_eq_zero_left he.symm

theorem star27_inverse_floor28 :
    let T := star27 S c u hu
    let x := T.bottom (crest26 d) (atom25 (start25 0))
    ∀ᶠ n in atTop, |u n| ≤ 2 * Real.pi * ‖x (S.leaf n)‖ := by
  let T := star27 S c u hu
  let x := T.bottom (crest26 d) (atom25 (start25 0))
  have ht : Tendsto (fun n => T.front (crest26 d) n x) atTop (𝓝 (atom25 (start25 0))) := by
    simpa only [x,T.top_bottom] using T.front_apply_lim (crest26 d) x
  have ev : Continuous (fun v : Space25 => v (start25 0)) :=
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 (start25 0)).continuous
  have h1 : Tendsto (fun n => T.front (crest26 d) n x (start25 0)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,atom25,lp.single_apply_self] using
      (ev.continuousAt.tendsto.comp ht)
  have h2 : Tendsto (fun n => x (S.leaf n)) atTop (𝓝 0) := by
    have hs : Tendsto (fun n => ‖x (S.leaf n)‖^2) atTop (𝓝 0) := by
      simpa only [Function.comp_def,ENNReal.toReal_ofNat,Real.rpow_two] using
        (((lp.memℓp x).summable (by norm_num : 0 < (2:ENNReal).toReal)).comp_injective S.inj).tendsto_atTop_zero
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt
  have h3 := ((h1.add h2).div_const (2:ℂ)).norm
  rw [add_zero,norm_div,norm_one,Complex.norm_ofNat] at h3
  filter_upwards [h3.eventually (le_mem_nhds (by norm_num : (1:ℝ)/4 < 1/2)),
    hu.tendsto_atTop_zero.eventually (ge_mem_nhds (half_pos Real.pi_pos))] with n hn hn'
  change |u n| ≤ 2 * Real.pi * ‖x (S.leaf n)‖
  have he : x (S.leaf n) = -(((Circle.exp (u n):ℂ)-1) *
      ((T.front (crest26 d) n x (start25 0) + x (S.leaf n))/2)) :=
    star27_inverse_edge28 S c u hu n
  rw [he,norm_neg,norm_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul (phase28_lower hn') hn (by norm_num) (norm_nonneg _)) (by positivity))
  apply le_of_eq
  field_simp
  norm_num

theorem square28_of_inverse_crest (h : InDom27 a
    ((star27 S c u hu).bottom (crest26 d) (atom25 (start25 0)))) : Square28 S a u := by
  have hs := (h.gap_square (start25 0)).comp_injective S.inj
  apply (hs.mul_left ((2*Real.pi)^2)).of_norm_bounded_eventually_nat
  filter_upwards [star27_inverse_floor28 S c u hu] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
  simp only [Function.comp_def]
  rw [← mul_pow,mul_left_comm (2*Real.pi)]
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

theorem square28_of_inverse_hub (p : Ang25 d) (hp : (p c : ℂ).im ≠ 0)
    (h : InDom27 a ((star27 S c u hu).bottom p (atom25 (start25 0)))) : Square28 S a u := by
  let t := (p c : ℂ).im
  have hv : Summable fun n => |u n * t| := by
    simpa only [abs_mul] using hu.mul_right |t|
  let T := star27 S c u hu
  let V := star27 S c (fun n => u n * t) hv
  have e : T.top p = V.top (crest26 d) := star27_rescale28 S c u hu p t rfl hv
  have he (x : Space25) : T.bottom p x = V.bottom (crest26 d) x := by
    calc
      _ = V.bottom (crest26 d) (V.top (crest26 d) (T.bottom p x)) := (V.bottom_top _ _).symm
      _ = _ := by rw [← e,T.top_bottom]
  apply square28_unscale S a u hp
  apply square28_of_inverse_crest S a c (fun n => u n*t) hv
  rw [← he]
  exact h

end KAMDrift.MatrixNF


end
end

/- KAMSquare.ExampleCrest -/
section

/-! At a common stationary angle the complete defect norm is exactly
the spectral gap times the half chord. Signs and arbitrary initial
amplitudes are permitted. Absolute and square summability of these
defects have separate sharp criteria. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} (S : Spokes27) (a : ℕ → ℝ) (c : Fin d) (u : ℕ → ℝ)
    (hu : Summable fun n => |u n|) (ω : Frequency d)
    {C : ℕ → Ang25 d → Op26}
    (hd : ∀ n, Defect27 ((star27 S c u hu).link n) a ω (C n))

include hd in
theorem star28_crest_norm (n : ℕ) :
    ‖C n (crest26 d)‖ =
    |a (start25 0) - a (S.leaf n)| / 2 * ‖(Circle.exp (u n) : ℂ) - 1‖ := by
  let L := (star27 S c u hu).link n
  let g := |a (start25 0) - a (S.leaf n)|
  have he : L.mask.Edge (start25 0) (S.leaf n) := .localPair (S.sep n)
  have hr : L.phase.rate ω (crest26 d) = 0 := by
    simp [L,star27,ripple25,crest26,Circle.coe_exp]
  have hp : L.phase.val (crest26 d) = Circle.exp (u n) := by
    simp [L,star27,ripple25,crest26,Circle.coe_exp]
  obtain ⟨D,hD,_,hb⟩ := defect27_exists L a ω g (abs_nonneg _)
    (show Gap27 L.mask a g from le_rfl) (ripple27_rate c (u n) ω).1
  have h := hb (crest26 d)
  rw [hD.unique (hd n),hr,abs_zero,add_zero,hp] at h
  refine le_antisymm h ?_
  rw [← hp]
  exact (hd n).edge_lower he (crest26 d) hr

private theorem chord28_lower {x : ℝ} (h : |x| ≤ Real.pi / 2) :
    2 / Real.pi * |x| ≤ ‖(Circle.exp x : ℂ) - 1‖ := by
  apply (Real.mul_le_sin (abs_nonneg _) h).trans
  apply le_trans _ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im,Complex.one_im,sub_zero,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_abs_self _
  rw [abs_of_nonpos hx,Real.sin_neg]
  exact neg_le_abs _

include hd in
theorem star28_crest_pow_iff (k : ℕ) :
    (Summable fun n => ‖C n (crest26 d)‖ ^ k) ↔
      Summable fun n => (|a (start25 0) - a (S.leaf n)| * |u n|) ^ k := by
  constructor
  · intro hf
    apply Summable.of_norm_bounded_eventually_nat (hf.mul_left (Real.pi ^ k))
    have hsmall := hu.tendsto_atTop_zero.eventually (gt_mem_nhds (half_pos Real.pi_pos))
    filter_upwards [hsmall] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤
      (|a (start25 0) - a (S.leaf n)| * |u n|) ^ k),← mul_pow,star28_crest_norm S a c u hu ω hd]
    apply pow_le_pow_left₀ (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (chord28_lower hn.le)
        (show 0 ≤ |a (start25 0) - a (S.leaf n)| / 2 by positivity)) Real.pi_pos.le)
    apply le_of_eq
    field_simp
  intro hf
  refine hf.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [star28_crest_norm S a c u hu ω hd]
  have hb := ripple25_small c (u n) (crest26 d)
  have hp : (ripple25 c (u n)).val (crest26 d) = Circle.exp (u n) := by
    simp [ripple25,crest26,Circle.coe_exp]
  rw [hp] at hb
  exact mul_le_mul (half_le_self (abs_nonneg _)) hb (norm_nonneg _) (abs_nonneg _)

include hd in
theorem star28_crest_summable_iff :
    (Summable fun n => ‖C n (crest26 d)‖) ↔
      Summable fun n => |a (start25 0) - a (S.leaf n)| * |u n| := by
  simpa only [pow_one] using star28_crest_pow_iff S a c u hu ω hd 1

include hd in
theorem star28_crest_square_iff :
    (Summable fun n => ‖C n (crest26 d)‖ ^ 2) ↔ Square28 S a u :=
  star28_crest_pow_iff S a c u hu ω hd 2

theorem star28_control27_iff :
    Nonempty (Control27 (star27 S c u hu) a ω) ↔
    Summable fun n => |a (start25 0) - a (S.leaf n)| * |u n| := by
  constructor
  · rintro ⟨H⟩
    exact (star28_crest_summable_iff S a c u hu ω H.defect).mp
      (H.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => H.bound n _))
  exact fun h => (star27_tame S c u hu ω a _ (fun _ => le_rfl) h).control

end KAMDrift.MatrixNF


end
end

/- KAMSquare.Criterion -/
section

/-! Exact square criterion, including signed sequences and arbitrary
finite leading rotations. The tests use the given spectral coordinates. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}

variable (S : Spokes27) (a : ℕ → ℝ) (c : Fin d) (u : ℕ → ℝ)
    (hu : Summable fun n => |u n|) (ω : Frequency d)

theorem star_control28 (h : Square28 S a u) :
    Nonempty (Control28 (star27 S c u hu) a ω) := by
  obtain ⟨C,hd,hc,hb⟩ := bare28_exists S a c u hu ω h
  exact ⟨⟨C,hc,hd,hb⟩⟩

theorem star_flat28 : Nonempty (Control28 (star27 S c u hu) (fun _ => 0) ω) :=
  star_control28 S _ c u hu ω (by simp [Square28])

theorem star28_forward (h : Square28 S a u) (p : Ang25 d) (x : Space25) :
    InDom27 a ((star27 S c u hu).top p x) ↔ InDom27 a x :=
  domain28 (star_control28 S a c u hu 0 h).some (star_flat28 S c u hu 0).some p x

theorem star28_backward (h : Square28 S a u) (p : Ang25 d) (x : Space25) :
    InDom27 a ((star27 S c u hu).bottom p x) ↔ InDom27 a x :=
  domain28_inv (star_control28 S a c u hu 0 h).some (star_flat28 S c u hu 0).some p x

theorem star28_domain_iff (p : Ang25 d) :
    (∀ x, InDom27 a x → InDom27 a ((star27 S c u hu).top p x)) ↔
      (p c : ℂ).im = 0 ∨ Square28 S a u := by
  constructor
  · intro h
    by_cases he : (p c : ℂ).im = 0
    · exact Or.inl he
    exact Or.inr (square28_of_phase S a c u hu p he h)
  rintro (he|hs) x hx
  · rw [star27_flat28 S c u hu p he]
    exact hx
  exact (star28_forward S a c u hu hs p x).mpr hx

theorem hub_atom28 : InDom27 a (atom25 (start25 0)) := by
  refine ⟨(-symbol (a (start25 0))) • atom25 (start25 0),fun k => ?_⟩
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,free27]
  by_cases he : k = start25 0
  · rw [he]
  rw [atom25,lp.single_apply_ne _ _ _ he,mul_zero,mul_zero]

theorem star28_inverse_test (p : Ang25 d) (hp : (p c : ℂ).im ≠ 0) :
    InDom27 a ((star27 S c u hu).bottom p (atom25 (start25 0))) ↔ Square28 S a u :=
  ⟨square28_of_inverse_hub S a c u hu p hp,fun h =>
    (star28_backward S a c u hu h p _).mpr (hub_atom28 a)⟩

theorem star28_control_iff :
    Nonempty (Control28 (star27 S c u hu) a ω) ↔ Square28 S a u := by
  refine ⟨?_,star_control28 S a c u hu ω⟩
  rintro ⟨H⟩
  exact square28_of_crest S a c u hu fun x hx =>
    (domain28 H (star_flat28 S c u hu ω).some _ _).mpr hx

theorem star28_error (H : Control28 (star27 S c u hu) a ω) (p : Ang25 d) (n : ℕ) :
    let T := star27 S c u hu
    ‖H.total p - H.drift n p‖ ≤ (1 + ∑' i, T.variation28 i) *
      (Real.sqrt (tail28 (fun i => (|a (start25 0)-a (S.leaf i)| * |u i|)^2) n)/2 +
        tail28 (fun i => |u i|) n * ‖ω‖) := by
  have hs := (star28_control_iff S a c u hu ω).mp ⟨H⟩
  apply H.drift_tail
  intro m hm
  apply (star28_sum_le S a c u hu ω H.C H.defect _ p).trans
  exact add_le_add (div_le_div_of_nonneg_right
    (Real.sqrt_le_sqrt (ico28_le hs (fun i => sq_nonneg _) hm)) zero_le_two)
    (mul_le_mul_of_nonneg_right (ico28_le hu (fun _ => abs_nonneg _) hm) (norm_nonneg _))

variable (C : ℕ → Ang25 d → Op26)
  (hc : ∀ n, Defect27 ((star27 S c u hu).link n) a ω (C n))

include hc

theorem star28_escape (hs : ¬ Square28 S a u) (B : Op26) :
    Tendsto (fun n => ‖prefixRem28 (star27 S c u hu) C n (crest26 d) B‖) atTop atTop :=
  (star27 S c u hu).escape28 C _ (star28_sum_crest_norm S a c u hu ω C hc)
    (mt (star28_crest_square_iff S a c u hu ω hc).mp hs) B

theorem star28_prefix_iff (B : Op26) :
    (∃ R, TendstoUniformly (fun n p => prefixRem28 (star27 S c u hu) C n p B) R atTop) ↔
    Square28 S a u := by
  constructor
  · rintro ⟨R,hR⟩
    by_contra hn
    have hh := (hR.tendsto_at (crest26 d)).norm
    let b := ‖R (crest26 d)‖ + 1
    obtain ⟨n,h₁,h₂⟩ := ((hh.eventually (gt_mem_nhds
      (show ‖R (crest26 d)‖ < b from lt_add_one _))).and
        ((star28_escape S a c u hu ω C hc hn B).eventually (eventually_ge_atTop b))).exists
    exact (not_le_of_gt h₁) h₂
  intro hs
  obtain ⟨H⟩ := star_control28 S a c u hu ω hs
  have he : C = H.C := funext fun i => (hc i).unique (H.defect i)
  rw [he]
  exact ⟨_, H.prefix_uniform B⟩

theorem star28_routed_abs_iff :
    Summable (fun n => ‖routed28 (star27 S c u hu) C n (crest26 d)‖) ↔
      Summable (fun n => |a (start25 0) - a (S.leaf n)| * |u n|) := by
  simp only [routed28,Train26.wrap28_norm]
  exact star28_crest_summable_iff S a c u hu ω hc

end KAMDrift.MatrixNF

end
end

/- KAMSquare.Example -/
section

/-! The spectrum has cubic gaps. For a nonzero scale, the three thresholds
are -2 for building the train, 1/2 for square control, and 1 for absolute
control of the defects. All endpoints are excluded. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {r s : ℝ}

def powerAmp28 (r s : ℝ) (n : ℕ) := r / ((n:ℝ)+1)^s / highGap27 n

theorem highGap28_cubic (n : ℕ) :
    ((n:ℝ)+1)^3 ≤ highGap27 n ∧ highGap27 n ≤ 8*((n:ℝ)+1)^3 := by
  unfold highGap27
  have h := Nat.cast_nonneg (α:=ℝ) n
  constructor
  · linarith only [h,sq_nonneg (n:ℝ)]
  linarith only [h,sq_nonneg (n:ℝ),pow_nonneg h 3]

private theorem pSeries28 {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    Summable (fun n : ℕ => R / ((n:ℝ)+1)^s) ↔ 1 < s := by
  have he : (fun n : ℕ => R / ((n:ℝ)+1)^s) =
      fun n : ℕ => R * (1 / |(n:ℝ)+1|^s) := by
    funext n
    rw [abs_of_pos (by positivity : 0 < (n:ℝ)+1), mul_one_div]
  rw [he,summable_mul_left_iff hR,Real.summable_one_div_nat_add_rpow]

theorem powerAmp28_bound (r s : ℝ) (n : ℕ) :
    (|r| / 8) / ((n:ℝ)+1)^(s+3) ≤ |powerAmp28 r s n| ∧
    |powerAmp28 r s n| ≤ |r| / ((n:ℝ)+1)^(s+3) := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hg := highGap27_pos n
  have hx : ((n:ℝ)+1)^(3:ℝ) = ((n:ℝ)+1)^3 := by norm_cast
  rw [powerAmp28,abs_div,abs_div,abs_of_pos hg,abs_of_pos (Real.rpow_pos_of_pos hp s),
    Real.rpow_add hp s 3,hx,div_div,div_div]
  constructor
  · apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left (highGap28_cubic n).2
      (by positivity : 0 ≤ ((n:ℝ)+1)^s))
    exact le_of_eq (by ring)
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (mul_le_mul_of_nonneg_left (highGap28_cubic n).1 (by positivity))

theorem powerAmp28_sum (r : ℝ) (hs : -2 < s) :
    Summable (fun n => |powerAmp28 r s n|) := by
  have h := ((pSeries28 (one_ne_zero : (1:ℝ) ≠ 0) (s+3)).mpr (by linarith)).mul_left |r|
  refine h.of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
  rw [mul_one_div]
  exact (powerAmp28_bound r s n).2

theorem powerAmp28_sum_iff (hr : r ≠ 0) (s : ℝ) :
    Summable (fun n => |powerAmp28 r s n|) ↔ -2 < s := by
  refine ⟨fun h => ?_, powerAmp28_sum r⟩
  have hs := (pSeries28 (show |r|/8 ≠ 0 from div_ne_zero (abs_ne_zero.mpr hr) (by norm_num))
    (s+3)).mp (h.of_nonneg_of_le (fun _ => by positivity) (fun n => (powerAmp28_bound r s n).1))
  linarith

theorem powerAmp28_cost (r s : ℝ) (n : ℕ) :
    highGap27 n * |powerAmp28 r s n| = |r| / ((n:ℝ)+1)^s := by
  rw [powerAmp28,abs_div,abs_of_pos (highGap27_pos n),mul_div_cancel₀ _ (highGap27_pos n).ne',
    abs_div,abs_of_pos (by positivity : 0 < ((n:ℝ)+1)^s)]

theorem powerAmp28_weighted_pow (hr : r ≠ 0) (s : ℝ) (k : ℕ) :
    Summable (fun n => (highGap27 n * |powerAmp28 r s n|)^k) ↔ 1 < s*(k:ℝ) := by
  have he : (fun n => (highGap27 n * |powerAmp28 r s n|)^k) =
      (fun n : ℕ => |r|^k / ((n:ℝ)+1)^(s*(k:ℝ))) := by
    funext n
    rw [powerAmp28_cost, div_pow, Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)+1)]
  rw [he,pSeries28 (pow_ne_zero _ (abs_ne_zero.mpr hr))]

theorem powerAmp28_abs_iff (hr : r ≠ 0) (s : ℝ) :
    Summable (fun n => highGap27 n * |powerAmp28 r s n|) ↔ 1 < s := by
  simpa only [pow_one,Nat.cast_one,mul_one] using powerAmp28_weighted_pow hr s 1

theorem powerAmp28_square_iff (hr : r ≠ 0) (s : ℝ) :
    Square28 highSpokes27 levels25 (powerAmp28 r s) ↔ 1/2 < s := by
  simp only [Square28,highGap27_exact]
  rw [powerAmp28_weighted_pow hr s 2]
  norm_num
  constructor <;> intro <;> linarith

def powerStar28 (c : Fin d) (r : ℝ) (hs : -2 < s) :=
  star27 highSpokes27 c (powerAmp28 r s) (powerAmp28_sum r hs)

theorem powerStar28_onStrip (c : Fin d) (r : ℝ) (hs : -2 < s) (ρ : ℝ) :
    (powerStar28 c r hs).OnStrip ρ := star27_onStrip _ _ _ _ _

theorem powerStar28_control_iff (c : Fin d) (ω : Frequency d) (hr : r ≠ 0) (hs : -2 < s) :
    Nonempty (Control27 (powerStar28 c r hs) levels25 ω) ↔ 1 < s := by
  rw [powerStar28,star28_control27_iff]
  simp only [highGap27_exact,powerAmp28_abs_iff hr]

/-- Pure powers, without dividing by the exact gap. -/
def plainAmp28 (r β : ℝ) (n : ℕ) := r / ((n:ℝ)+1)^β

theorem plainAmp28_sum_iff (hr : r ≠ 0) (β : ℝ) :
    (Summable fun n => |plainAmp28 r β n|) ↔ 1 < β := by
  have he : (fun n => |plainAmp28 r β n|) = fun n : ℕ => |r| / ((n:ℝ)+1)^β := by
    funext n
    rw [plainAmp28,abs_div,abs_of_pos (by positivity : 0 < ((n:ℝ)+1)^β)]
  rw [he,pSeries28 (abs_ne_zero.mpr hr)]

theorem plainAmp28_compare (r β : ℝ) (n : ℕ) :
    |powerAmp28 r (β-3) n| ≤ |plainAmp28 r β n| ∧
    |plainAmp28 r β n| ≤ 8 * |powerAmp28 r (β-3) n| := by
  have h := powerAmp28_bound r (β-3) n
  rw [sub_add_cancel] at h
  rw [plainAmp28,abs_div,abs_of_pos (by positivity : 0 < ((n:ℝ)+1)^β)]
  exact ⟨h.2,le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h.1
    (show (0:ℝ) ≤ 8 by norm_num))⟩

theorem plainAmp28_weighted_pow (hr : r ≠ 0) (β : ℝ) (k : ℕ) :
    (Summable fun n => (highGap27 n * |plainAmp28 r β n|)^k) ↔ 1 < (β-3)*(k:ℝ) := by
  rw [← powerAmp28_weighted_pow hr (β-3) k]
  constructor
  · intro h
    refine h.of_nonneg_of_le (fun n => pow_nonneg
      (mul_nonneg (highGap27_pos n).le (abs_nonneg _)) _) fun n => ?_
    exact pow_le_pow_left₀ (mul_nonneg (highGap27_pos n).le (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (plainAmp28_compare r β n).1 (highGap27_pos n).le) k
  intro h
  refine (h.mul_left ((8:ℝ)^k)).of_nonneg_of_le (fun n => pow_nonneg
    (mul_nonneg (highGap27_pos n).le (abs_nonneg _)) _) fun n => ?_
  rw [← mul_pow,mul_left_comm (8:ℝ)]
  exact pow_le_pow_left₀ (mul_nonneg (highGap27_pos n).le (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (plainAmp28_compare r β n).2 (highGap27_pos n).le) k

theorem plainAmp28_square_iff (hr : r ≠ 0) (β : ℝ) :
    Square28 highSpokes27 levels25 (plainAmp28 r β) ↔ 7/2 < β := by
  simp only [Square28,highGap27_exact]
  rw [plainAmp28_weighted_pow hr β 2,Nat.cast_ofNat]
  constructor <;> intro <;> linarith

theorem plainAmp28_abs_iff (hr : r ≠ 0) (β : ℝ) :
    (Summable fun n => highGap27 n * |plainAmp28 r β n|) ↔ 4 < β := by
  have h := plainAmp28_weighted_pow hr β 1
  simp only [pow_one,Nat.cast_one,mul_one] at h
  rw [h]
  constructor <;> intro <;> linarith

theorem plainStar28_control_iff (c : Fin d) (ω : Frequency d) (hr : r ≠ 0)
    {β : ℝ} (hβ : 1 < β) :
    Nonempty (Control27 (star27 highSpokes27 c (plainAmp28 r β)
      ((plainAmp28_sum_iff hr β).mpr hβ)) levels25 ω) ↔ 4 < β := by
  rw [star28_control27_iff]
  simp only [highGap27_exact,plainAmp28_abs_iff hr]

end KAMDrift.MatrixNF.TwoAngles
end

/-! A single train exactly at the absolute threshold. Its complete generator
has an infinite column, with gap-weighted entries equal in modulus to a
multiple of the harmonic sequence. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {r : ℝ}

def midAmp28 (r : ℝ) (n : ℕ) := r / ((n:ℝ)+1) / highGap27 n

theorem midAmp28_eq (r : ℝ) : midAmp28 r = powerAmp28 r 1 := by
  funext n
  rw [midAmp28,powerAmp28,Real.rpow_one]

theorem midAmp28_sum (r : ℝ) : Summable fun n => |midAmp28 r n| := by
  rw [midAmp28_eq]
  exact powerAmp28_sum r (by norm_num)

theorem midAmp28_cost (r : ℝ) (n : ℕ) :
    highGap27 n * |midAmp28 r n| = |r| / ((n:ℝ)+1) := by
  rw [midAmp28_eq,powerAmp28_cost,Real.rpow_one]

theorem midAmp28_not_abs (hr : r ≠ 0) :
    ¬ Summable (fun n => highGap27 n * |midAmp28 r n|) := by
  rw [midAmp28_eq,powerAmp28_abs_iff hr]
  exact lt_irrefl _

theorem midAmp28_square (r : ℝ) : Square28 highSpokes27 levels25 (midAmp28 r) := by
  by_cases h : r = 0
  · simp [h,Square28,midAmp28]
  rw [midAmp28_eq,powerAmp28_square_iff h]
  norm_num

theorem midAmp28_le (r : ℝ) (n : ℕ) : |midAmp28 r n| ≤ |r| / ((n:ℝ)+1)^4 := by
  rw [midAmp28_eq]
  apply (powerAmp28_bound r 1 n).2.trans_eq
  norm_num

theorem midAmp28_small (hr : 0 < r) (hs : r < Real.pi) (n : ℕ) :
    0 < midAmp28 r n ∧ midAmp28 r n < Real.pi := by
  refine ⟨div_pos (by positivity) (highGap27_pos n),?_⟩
  refine (le_abs_self _).trans_lt ((midAmp28_le r n).trans_lt ?_)
  rw [abs_of_pos hr]
  exact (div_le_self hr.le (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))).trans_lt hs

def midStar28 (c : Fin d) (r : ℝ) := star27 highSpokes27 c (midAmp28 r) (midAmp28_sum r)

theorem midStar28_onStrip (c : Fin d) (r ρ : ℝ) : (midStar28 c r).OnStrip ρ :=
  star27_onStrip _ _ _ _ _

theorem midStar28_no_control (c : Fin d) (ω : Frequency d) (hr : r ≠ 0) :
    ¬Nonempty (Control27 (midStar28 c r) levels25 ω) := by
  rw [midStar28,star28_control27_iff]
  simp only [highGap27_exact]
  exact midAmp28_not_abs hr

theorem midStar28_separation (c : Fin d) (ω : Frequency d) (hr : r ≠ 0)
    {C : ℕ → Ang25 d → Op26} (hd : ∀ n, Defect27 ((midStar28 c r).link n) levels25 ω (C n)) :
    (Summable fun n => ‖C n (crest26 d)‖ ^ 2) ∧ ¬Summable (fun n => ‖C n (crest26 d)‖) := by
  refine ⟨(star28_crest_square_iff _ _ _ _ (midAmp28_sum r) ω hd).mpr (midAmp28_square r),?_⟩
  rw [star28_crest_summable_iff highSpokes27 levels25 c _ (midAmp28_sum r) ω hd]
  simp only [highGap27_exact]
  exact midAmp28_not_abs hr

theorem midStar28_noncommute (c : Fin d) (hr : 0 < r) (hs : r < Real.pi)
    {i j : ℕ} (hij : i ≠ j) :
    ¬Commute ((midStar28 c r).stepOp (crest26 d) i)
             ((midStar28 c r).stepOp (crest26 d) j) :=
  star27_noncommute _ _ _ _ (midAmp28_small hr hs) hij

theorem midStar28_hub_moves (c : Fin d) (hr : 0 < r) (hs : r < Real.pi) (n : ℕ) :
    (midStar28 c r).front (crest26 d) n (atom25 (start25 0)) (start25 0) ≠
    (midStar28 c r).front (crest26 d) (n+1) (atom25 (start25 0)) (start25 0) :=
  star27_hub_moves _ _ _ _ (midAmp28_small hr hs) n

theorem midStar28_visible (c : Fin d) (hr : 0 < r) (hs : r < Real.pi) (n : ℕ) :
    (midStar28 c r).top (crest26 d) (atom25 (start25 0)) (highSpokes27.leaf n) ≠ 0 :=
  star27_visible _ _ _ _ (midAmp28_small hr hs) n

theorem midStar28_not_local (c : Fin d) (r : ℝ) : ¬(midStar28 c r).Local :=
  star27_not_local _ _ _ _

theorem midStar28_not_finite (c : Fin d) (hr : 0 < r) (hs : r < Real.pi)
    (ls : List (Link25 d)) : (midStar28 c r).homeo ≠ net25 ls :=
  star27_not_finite _ _ _ _ (midAmp28_small hr hs) ls

theorem midStar28_not_local_map (c : Fin d) (hr : 0 < r) (hs : r < Real.pi)
    {T : Train26 d} (hT : T.Local) : (midStar28 c r).homeo ≠ T.homeo :=
  star27_not_local_map _ _ _ _ (midAmp28_small hr hs) hT

variable (c : Fin 2) (ω : Frequency 2) (h l : ℝ)

theorem midStar28_entry (m : Fin 2) (r : ℝ) (n : ℕ) :
    (midStar28 c r).generator ω levels25 drive23 h l 0 m (atom25 (start25 0))
      (highSpokes27.leaf n) = symbol (midAmp28 r n * ω c) / 2 := by
  have e := star27_column highSpokes27 c (midAmp28 r) (midAmp28_sum r) ω
    (source25 levels25 drive23 (blocks25 h l)) m n
  rw [show highSpokes27.leaf n = slot23 1 (Nat.pair (n+1) n) from rfl,
    raw27_zero,zero_add] at e
  exact e

theorem midStar28_weighted (m : Fin 2) (r : ℝ) (n : ℕ) :
    highGap27 n * ‖(midStar28 c r).generator ω levels25 drive23 h l 0 m
      (atom25 (start25 0)) (highSpokes27.leaf n)‖ = |r| * |ω c| / (2*((n:ℝ)+1)) := by
  rw [midStar28_entry,norm_div,norm_symbol,abs_mul,Complex.norm_ofNat,← mul_div_assoc,
    ← mul_assoc,midAmp28_cost]
  field_simp

theorem midStar28_nonzero (m : Fin 2) (hr : r ≠ 0) (hw : ω c ≠ 0) (n : ℕ) :
    (midStar28 c r).generator ω levels25 drive23 h l 0 m
      (atom25 (start25 0)) (highSpokes27.leaf n) ≠ 0 := by
  have he := midStar28_weighted c ω h l m r n
  intro hn
  rw [hn,norm_zero,mul_zero] at he
  exact (ne_of_gt (by positivity : 0 < |r| * |ω c| / (2*((n:ℝ)+1)))) he.symm

theorem midStar28_not_sparse (hr : r ≠ 0) (hw : ω c ≠ 0) :
    ¬Column27 ((midStar28 c r).generator ω levels25 drive23 h l) := by
  intro hf
  obtain ⟨n,hn⟩ := ((hf 0 0 _ (atom27_sparse (start25 0))).off highSpokes27).exists
  exact midStar28_nonzero c ω h l 0 hr hw n hn

theorem midStar28_generator_not_finite (hr : r ≠ 0) (hw : ω c ≠ 0)
    (A : ℕ → ℝ) (H L : ℝ) (Ω : Frequency 2) (ls : List (Link25 2)) :
    (midStar28 c r).generator ω levels25 drive23 h l ≠ generator25 ls Ω A drive23 H L := by
  intro e
  apply midStar28_not_sparse c ω h l hr hw
  rw [e]
  exact generator27_sparse A H L Ω ls

theorem midStar28_generator_not_local (hr : r ≠ 0) (hw : ω c ≠ 0)
    (A : ℕ → ℝ) (H L : ℝ) (Ω : Frequency 2) {T : Train26 2} (hT : T.Local) :
    (midStar28 c r).generator ω levels25 drive23 h l ≠ T.generator Ω A drive23 H L := by
  intro e
  apply midStar28_not_sparse c ω h l hr hw
  rw [e]
  exact hT.column27 Ω (source27_sparse A H L)

end KAMDrift.MatrixNF.TwoAngles


end
end
