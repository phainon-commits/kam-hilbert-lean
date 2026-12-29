import Wave32.Part04

/- KAMLive.Example -/
section

/-! One moving hub and one fresh leaf at each step. The leaves may
lie in different spectral levels. This train violates Local already
at the hub, independently of the amplitudes. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ}

structure Spokes27 where
  leaf : ℕ → ℕ
  inj : Function.Injective leaf
  sep : ∀ n, start25 0 ≠ leaf n

def levelSpokes27 : Spokes27 where
  leaf := stop25
  inj := fun i j he => (lane26_stop i).symm.trans ((congrArg lane26 he).trans (lane26_stop j))
  sep := by
    intro n h
    have e := congrArg side23 h
    simp [start25,stop25] at e

def highSpokes27 : Spokes27 where
  leaf n := slot23 1 (Nat.pair (n+1) n)
  inj := by
    intro i j e
    exact (Nat.pair_eq_pair.mp (slot_inj23 _ e)).2
  sep := by
    intro n h
    have e := congrArg side23 h
    simp [start25] at e

variable (S : Spokes27) (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)

def star27 : Train26 d where
  link n := ⟨.pair (start25 0) (S.leaf n) (S.sep n),ripple25 c (a n)⟩
  cost n := |a n|
  summable := ha
  bound n := ripple25_small c (a n)

theorem star27_not_local : ¬(star27 S c a ha).Local := by
  intro h
  obtain ⟨C,N,hc,hn⟩ := h (start25 0)
  obtain ⟨i,j,hij,he,_,hu⟩ := hn N
  change Mask25.pair (start25 0) (S.leaf N) (S.sep N) = Mask25.pair i j hij at he
  cases he
  exact lt_irrefl _ (hu hc)

theorem star27_onStrip (ρ : ℝ) : (star27 S c a ha).OnStrip ρ :=
  (star27 S c a ha).onStrip_ripple ρ (fun _ => c) a ha (fun _ => rfl)

theorem star27_tame (ω : Frequency d) (b g : ℕ → ℝ)
    (hg : ∀ n, |b (start25 0) - b (S.leaf n)| ≤ g n)
    (hs : Summable fun n => g n * |a n|) : Tame27 (star27 S c a ha) b ω := by
  refine ⟨g,fun n => |a n| * |ω c|,fun n => (abs_nonneg _).trans (hg n),hg,?_,?_,?_⟩
  · intro n
    change Continuous (fun p : Ang25 d => a n * ω c * (p c : ℂ).re)
    fun_prop
  · intro n p
    change |a n * ω c * (p c : ℂ).re| ≤ _
    rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_right (by positivity)
      ((Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le)
  · apply ((hs.mul_right (1/2)).add (ha.mul_right |ω c|)).congr
    intro n
    change g n * |a n| * (1 / 2) + |a n| * |ω c| = g n / 2 * |a n| + |a n| * |ω c|
    ring

namespace TwoAngles

theorem levelStar27_tame (ω : Frequency d) :
    Tame27 (star27 levelSpokes27 c a ha) levels25 ω := by
  refine star27_tame _ _ _ _ ω levels25 (fun _ => 7) (fun n => ?_) (ha.mul_left 7)
  change |levels25 (start25 0) - levels25 (stop25 n)| ≤ 7
  rw [(slots25 0).1,(slots25 n).2]
  norm_num

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMLive.ExampleDrive -/
section

/-! At angle zero the product is the identity, but its velocity need not
vanish. Each newly visited leaf reads exactly its own angular rate, with
no contribution from the other infinitely many factors. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} (S : Spokes27) (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)

theorem star27_front_zero (x : Space25) (n : ℕ) :
    (star27 S c a ha).front (base25 0) n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply,ih]
    change turn25 (start25 0) (S.leaf n) ((ripple25 c (a n)).val (base25 0)) x = x
    simp [base25,ripple25,turn25_one]

theorem star27_top_zero (x : Space25) : (star27 S c a ha).top (base25 0) x = x := by
  refine tendsto_nhds_unique ((star27 S c a ha).front_apply_lim (base25 0) x)
    (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun n => (star27_front_zero S c a ha x n).symm

theorem star27_bottom_zero (x : Space25) : (star27 S c a ha).bottom (base25 0) x = x := by
  have h := (star27 S c a ha).bottom_top (base25 0) x
  rw [star27_top_zero] at h
  exact h

variable (ω : Frequency d) (x : Space25) (v : ℕ → ℂ)

theorem star27_next (n k : ℕ) :
    (star27 S c a ha).jet ω (base25 0) x v (n+1) k =
    (star27 S c a ha).jet ω (base25 0) x v n k +
      symbol (a n * ω c) * avg25 (start25 0) (S.leaf n) x * beam25 (start25 0) (S.leaf n) k := by
  rw [Train26.jet,star27_front_zero]
  simp [star27,Mask25.push,push25,Link25.coeff,ripple25,base25]

theorem star27_jet (n m : ℕ) :
    (star27 S c a ha).jet ω (base25 0) x v m (S.leaf n) =
    v (S.leaf n) + if n < m then symbol (a n * ω c) * avg25 (start25 0) (S.leaf n) x else 0 := by
  induction m with
  | zero => simp [Train26.jet]
  | succ m ih =>
    rw [star27_next,ih]
    by_cases e : n = m
    · subst m
      simp [beam25_right (S.sep n)]
    have he : n < m+1 ↔ n < m := by omega
    simp only [beam25_off (S.sep n).symm (S.inj.ne e),mul_zero,add_zero,he]

theorem star27_velocity (n : ℕ) :
    (star27 S c a ha).velocity ω (base25 0) x v (S.leaf n) =
    v (S.leaf n) + symbol (a n * ω c) * avg25 (start25 0) (S.leaf n) x := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop n] with m hm
  simp only [star27_jet,if_pos hm]

theorem star27_change (G : Lin25 d) (m : Fin 2) (n : ℕ) :
    (star27 S c a ha).change ω G 0 m x (S.leaf n) =
      G 0 m x (S.leaf n) + symbol (a n * ω c) * avg25 (start25 0) (S.leaf n) x := by
  simp only [Train26.change,star27_bottom_zero,star27_velocity]

theorem star27_column (G : Lin25 d) (m : Fin 2) (n : ℕ) :
    (star27 S c a ha).change ω G 0 m (atom25 (start25 0)) (S.leaf n) =
      G 0 m (atom25 (start25 0)) (S.leaf n) + symbol (a n * ω c) / 2 := by
  rw [star27_change,avg25,atom25,lp.single_apply_ne _ _ _ (S.sep n).symm,
    lp.single_apply_self]
  ring

end KAMDrift.MatrixNF

end
end

/- KAMLive.ExampleHigh -/
section

/-! The gaps grow cubically, with finite and exactly computable
weighted amplitude budget, while the hub moves at every step. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor Filter Topology
variable {d : ℕ}

def highGap27 (n : ℕ) := ((n:ℝ)+2)^3 - 1

theorem highGap27_lower (n : ℕ) : (n:ℝ) + 1 ≤ highGap27 n := by
  unfold highGap27
  have h := Nat.cast_nonneg (α:=ℝ) n
  linarith only [h,sq_nonneg (n:ℝ),pow_nonneg h 3]

theorem highGap27_pos (n : ℕ) : 0 < highGap27 n :=
  lt_of_lt_of_le (by positivity) (highGap27_lower n)

theorem highGap27_exact (n : ℕ) :
    |levels25 (start25 0) - levels25 (highSpokes27.leaf n)| = highGap27 n := by
  have h : levels25 (highSpokes27.leaf n) = highGap27 n + 1 := by
    simp only [highSpokes27,levels25,Function.comp_apply,key_slot23,sizes20,levels20,repeats18,
      Nat.unpair_pair,highGap27,Nat.cast_add,Nat.cast_one]
    ring
  rw [(slots25 0).1,h,show 1-(highGap27 n+1) = -highGap27 n by ring,abs_neg,
    abs_of_pos (highGap27_pos n)]

theorem highGap27_diverges :
    Tendsto (fun n => |levels25 (start25 0) - levels25 (highSpokes27.leaf n)|) atTop atTop := by
  refine tendsto_atTop_mono (f:=fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  rw [highGap27_exact]
  exact (le_add_of_nonneg_right zero_le_one).trans (highGap27_lower n)

def highAmp27 (r : ℝ) (n : ℕ) := geometric26 r n / highGap27 n

theorem highAmp27_le (r : ℝ) (n : ℕ) : |highAmp27 r n| ≤ |geometric26 r n| := by
  rw [highAmp27,abs_div,abs_of_pos (highGap27_pos n)]
  refine div_le_self (abs_nonneg _) ?_
  exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (highGap27_lower n)

theorem highAmp27_small {r : ℝ} (hr : 0 < r) (hs : r < Real.pi) (n : ℕ) :
    0 < highAmp27 r n ∧ highAmp27 r n < Real.pi := by
  have he := geometric26_small hr hs n
  refine ⟨div_pos he.1 (highGap27_pos n),?_⟩
  exact (le_abs_self _).trans_lt ((highAmp27_le r n).trans_lt ((abs_of_pos he.1).trans_lt he.2))

theorem highAmp27_sum (r : ℝ) : Summable fun n => |highAmp27 r n| :=
  (geometric26_sum r).of_nonneg_of_le (fun _ => abs_nonneg _) (highAmp27_le r)

theorem highAmp27_cost (r : ℝ) :
    (fun n => highGap27 n * |highAmp27 r n|) = (fun n => |geometric26 r n|) := by
  funext n
  rw [highAmp27,abs_div,abs_of_pos (highGap27_pos n),mul_div_cancel₀ _ (highGap27_pos n).ne']

theorem highAmp27_budget (r : ℝ) :
    (∑' n, highGap27 n * |highAmp27 r n|) = 2 * |r| := by
  rw [highAmp27_cost,geometric26_cost]

def highStar27 (c : Fin d) (r : ℝ) := star27 highSpokes27 c (highAmp27 r) (highAmp27_sum r)

theorem highStar27_tame (c : Fin d) (r : ℝ) (ω : Frequency d) :
    Tame27 (highStar27 c r) levels25 ω := by
  apply star27_tame _ _ _ _ ω _ highGap27 (fun i => (highGap27_exact i).le)
  rw [highAmp27_cost]
  exact geometric26_sum r

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMLive.ExampleEdge -/
section

/-! Exact off-diagonal entries of the complete generator, including
the original shift drive, detuning and exchange in both channels. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable (c : Fin 2) (a : ℕ → ℝ) (ha : Summable fun n => |a n|) (ω : Frequency 2)
  (h l : ℝ) (m : Fin 2)

theorem raw27_zero (b : Frequency 2) (k n : ℕ) :
    source25 levels25 drive23 (blocks25 h l) b m (atom25 (start25 0))
      (slot23 1 (Nat.pair (k+1) n)) = 0 := by
  let j := Nat.pair (k+1) n
  have hp : drive23 (lift b) (slot23 1 j,start25 0) = 0 := by
    have hw := (small 1 cross_example24.1).1
    have he : drive23 (lift b) = twin23 (drive20 (lift b)) :=
      twin_synth23 hw ((real_lift _).mem zero_lt_one)
    simp [he,start25,twin_slot23]
  have hx (u : Fin 2) : atom25 (start25 0) (slot23 u j) = 0 := by
    rw [atom25,lp.single_apply_ne]
    intro e
    have he : j = Nat.pair 0 0 := by simpa [start25] using congrArg key23 e
    exact (Nat.succ_ne_zero k) (Nat.pair_eq_pair.mp he).1
  have hb : blocks25 h l m (atom25 (start25 0)) (slot23 1 j) = 0 := by
    have hd (x : Space25) (t : ℕ) : det24 (signed25 h m) x t =
        ((![signed25 h m,-signed25 h m] (side23 t) : ℝ):ℂ)*x t :=
      laneDiag23_diag _ x t
    change block24 (signed25 h m) l _ _ = _
    rw [block24_apply,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
      hd,flip24_slot,hx,hx,mul_zero,smul_zero,zero_add]
  rw [source25,lp.coeFn_smul,Pi.smul_apply,hb,hx,atom25,mv_single,hp]
  simp

theorem levelStar27_entry (n : ℕ) :
    (star27 levelSpokes27 c a ha).generator ω levels25 drive23 h l 0 m
      (atom25 (start25 0)) (stop25 n) = symbol (a n * ω c) / 2 := by
  unfold Train26.generator
  have e := star27_column levelSpokes27 c a ha ω (source25 levels25 drive23 (blocks25 h l)) m n
  rw [show levelSpokes27.leaf n = slot23 1 (Nat.pair (0+1) n) from rfl,
    raw27_zero,zero_add,zero_add] at e
  exact e

theorem highStar27_entry (r : ℝ) (n : ℕ) :
    (highStar27 c r).generator ω levels25 drive23 h l 0 m
      (atom25 (start25 0)) (highSpokes27.leaf n) = symbol (highAmp27 r n * ω c) / 2 := by
  have e := star27_column highSpokes27 c (highAmp27 r) (highAmp27_sum r) ω
    (source25 levels25 drive23 (blocks25 h l)) m n
  rw [show highSpokes27.leaf n = slot23 1 (Nat.pair (n+1) n) from rfl,
    raw27_zero,zero_add] at e
  exact e

theorem highStar27_nonzero {r : ℝ} (hr : r ≠ 0) (hw : ω c ≠ 0) (n : ℕ) :
    (highStar27 c r).generator ω levels25 drive23 h l 0 m
      (atom25 (start25 0)) (highSpokes27.leaf n) ≠ 0 := by
  rw [highStar27_entry]
  have hx : highAmp27 r n ≠ 0 :=
    div_ne_zero (mul_ne_zero hr (pow_ne_zero _ (by norm_num : (1:ℝ)/2 ≠ 0))) (highGap27_pos n).ne'
  exact div_ne_zero (symbol_ne_zero (abs_pos.mpr (mul_ne_zero hx hw)) le_rfl) (by norm_num)

theorem highStar27_weighted (r : ℝ) :
    (∑' n, highGap27 n * ‖(highStar27 c r).generator ω levels25 drive23 h l 0 m
      (atom25 (start25 0)) (highSpokes27.leaf n)‖) = |r| * |ω c| := by
  simp only [highStar27_entry,norm_div,norm_symbol,abs_mul,Complex.norm_ofNat,← mul_div_assoc,
    ← mul_assoc,tsum_div_const,tsum_mul_right,highAmp27_budget]
  ring

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMLive.ExampleHub -/
section

/-! Reading a single column of the infinite product at a crest.
The change of the hub at step n survives as an entry of the limit. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor Filter Topology
variable {d : ℕ} (S : Spokes27) (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)

theorem star27_step (n : ℕ) (x : Space25) :
    (star27 S c a ha).stepOp (crest26 d) n x =
      turn25 (start25 0) (S.leaf n) (Circle.exp (a n)) x := by
  rw [Train26.stepOp,Mask25.clm_apply]
  change turn25 (start25 0) (S.leaf n) ((ripple25 c (a n)).val
    (fun _ => Circle.exp (Real.pi/2))) x = _
  rw [ripple25_quarter]

theorem star27_front_step (n : ℕ) (x : Space25) :
    (star27 S c a ha).front (crest26 d) (n+1) x =
      turn25 (start25 0) (S.leaf n) (Circle.exp (a n))
        ((star27 S c a ha).front (crest26 d) n x) := star27_step S c a ha _ _

theorem star27_before (n m : ℕ) (hm : m ≤ n) :
    (star27 S c a ha).front (crest26 d) m (atom25 (start25 0)) (S.leaf n) = 0 := by
  induction m with
  | zero => exact lp.single_apply_ne _ _ _ (S.sep n).symm
  | succ m ih =>
    rw [star27_front_step,turn25_off (S.sep n).symm (S.inj.ne (Nat.ne_of_lt hm).symm)]
    exact ih (Nat.le_of_succ_le hm)

def hub27 (a : ℕ → ℝ) (n : ℕ) := ∏ i ∈ Finset.range n, (((Circle.exp (a i):ℂ)+1)/2)

theorem star27_hub (n : ℕ) :
    (star27 S c a ha).front (crest26 d) n (atom25 (start25 0)) (start25 0) = hub27 a n := by
  induction n with
  | zero => simp [Train26.front,atom25,hub27]
  | succ n ih =>
    rw [star27_front_step,turn25_apply,beam25_left (S.sep n),avg25,
      star27_before S c a ha n n le_rfl,ih]
    unfold hub27
    rw [Finset.prod_range_succ]
    ring

theorem star27_after (n m : ℕ) (hm : n < m) :
    (star27 S c a ha).front (crest26 d) m (atom25 (start25 0)) (S.leaf n) =
        ((Circle.exp (a n) : ℂ)-1)/2 * hub27 a n := by
  induction m,hm using Nat.le_induction with
  | base =>
    rw [star27_front_step,turn25_apply,beam25_right (S.sep n),avg25,
      star27_before S c a ha n n le_rfl,star27_hub]
    ring
  | succ m h ih =>
    rw [star27_front_step,turn25_off (S.sep n).symm (S.inj.ne (Nat.ne_of_lt h))]
    exact ih

theorem star27_read (n : ℕ) :
    (star27 S c a ha).top (crest26 d) (atom25 (start25 0)) (S.leaf n) =
        ((Circle.exp (a n) : ℂ)-1)/2 * hub27 a n := by
  have ev : Continuous (fun x : Space25 => x (S.leaf n)) :=
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 (S.leaf n)).continuous
  refine tendsto_nhds_unique (ev.continuousAt.tendsto.comp
    ((star27 S c a ha).front_apply_lim (crest26 d) (atom25 (start25 0))))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop n] with m hm
  exact (star27_after S c a ha n m hm).symm

theorem phase27_nonzero {r : ℝ} (h : 0 < r ∧ r < Real.pi) :
    ((Circle.exp r : ℂ) - 1)/2 ≠ 0 ∧ ((Circle.exp r : ℂ) + 1)/2 ≠ 0 := by
  have hs : 0 < (Circle.exp r : ℂ).im := by
    rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi h.1 h.2
  constructor <;> apply div_ne_zero _ (by norm_num) <;> intro e <;>
    have he := congrArg Complex.im e <;> simp only [Complex.sub_im,Complex.add_im,Complex.one_im,Complex.zero_im,sub_zero,add_zero] at he <;> exact hs.ne' he

theorem star27_visible (hs : ∀ n, 0 < a n ∧ a n < Real.pi) (n : ℕ) :
    (star27 S c a ha).top (crest26 d) (atom25 (start25 0)) (S.leaf n) ≠ 0 := by
  rw [star27_read]
  exact mul_ne_zero (phase27_nonzero (hs n)).1
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (phase27_nonzero (hs i)).2))

theorem star27_hub_moves (hs : ∀ n, 0 < a n ∧ a n < Real.pi) (n : ℕ) :
    (star27 S c a ha).front (crest26 d) n (atom25 (start25 0)) (start25 0) ≠
    (star27 S c a ha).front (crest26 d) (n+1) (atom25 (start25 0)) (start25 0) := by
  intro h
  apply star27_visible S c a ha hs n
  rw [star27_hub,star27_hub] at h
  rw [star27_read]
  unfold hub27 at *
  rw [Finset.prod_range_succ] at h
  linear_combination -h

theorem star27_diff (hs : ∀ n, 0 < a n ∧ a n < Real.pi) (n : ℕ) :
    (star27 S c a ha).front (crest26 d) n ≠ (star27 S c a ha).top (crest26 d) := by
  intro h
  apply star27_visible S c a ha hs n
  rw [← h]
  exact star27_before S c a ha n n le_rfl

theorem star27_noncommute (hs : ∀ n, 0 < a n ∧ a n < Real.pi) {i j : ℕ} (hij : i ≠ j) :
    ¬Commute ((star27 S c a ha).stepOp (crest26 d) i)
             ((star27 S c a ha).stepOp (crest26 d) j) := by
  intro hc
  have he := congrArg (fun B : Op26 => B (atom25 (S.leaf j)) (S.leaf i)) hc.eq
  change (star27 S c a ha).stepOp (crest26 d) i
    ((star27 S c a ha).stepOp (crest26 d) j (atom25 (S.leaf j))) (S.leaf i) =
      (star27 S c a ha).stepOp (crest26 d) j
    ((star27 S c a ha).stepOp (crest26 d) i (atom25 (S.leaf j))) (S.leaf i) at he
  simp only [star27_step,turn25_off (S.sep i).symm (S.inj.ne hij)] at he
  simp only [turn25_apply,beam25_right (S.sep i),beam25_left (S.sep j),
    beam25_off (S.sep i).symm (S.inj.ne hij),avg25,atom25,
    lp.single_apply_ne _ _ _ (S.sep j),lp.single_apply_ne _ _ _ (S.inj.ne hij),
    lp.single_apply_self] at he
  apply mul_ne_zero (phase27_nonzero (hs i)).1 (phase27_nonzero (hs j)).1
  linear_combination he

end KAMDrift.MatrixNF

end
end

/- KAMLive.ExampleFinite -/
section

/-! A finite chain has finite column support even with full banks.
For the star every finite chain misses all but finitely many of the
nonzero entries in a single limiting column. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology
variable {d : ℕ}

theorem Mask25.column27 (M : Mask25) (z : ℂ) (x : Space25) {C : Set ℕ}
    (hc : C.Finite) (hx : ∀ k, k ∉ C → x k = 0) :
    ∃ D : Set ℕ, D.Finite ∧ ∀ k, k ∉ D → M.turn z x k = 0 := by
  cases M with
  | pair i j hij =>
    refine ⟨insert i (insert j C),(hc.insert j).insert i,fun k hk => ?_⟩
    simp only [Set.mem_insert_iff,not_or] at hk
    rw [Mask25.turn,turn25_off hk.1 hk.2.1]
    exact hx k hk.2.2
  | bank f h =>
    refine ⟨C ∪ f '' C,hc.union (hc.image f),fun k hk => ?_⟩
    have e : k ∉ C := fun h₁ => hk (Or.inl h₁)
    have e' : f k ∉ C := fun h₁ => hk (Or.inr ⟨f k,h₁,h k⟩)
    rw [Mask25.turn,par25_apply,avg25,hx k e,hx _ e']
    ring

theorem finite27_column (p : Ang25 d) (i : ℕ) (m : Fin 2) (ls : List (Link25 d)) :
    ∃ C : Set ℕ, C.Finite ∧ ∀ k, k ∉ C → (net25 ls (p,unit26 i)).2 m k = 0 := by
  induction ls with
  | nil =>
    refine ⟨{i},Set.finite_singleton i,fun k hk => ?_⟩
    exact lp.single_apply_ne _ _ _ (show k ≠ i from hk)
  | cons L ls ih =>
    obtain ⟨C,hc,h⟩ := ih
    rw [net25_cons]
    exact L.mask.column27 (L.phase.val p) _ hc h

variable (S : Spokes27) (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)

theorem star27_separate (hs : ∀ n, 0 < a n ∧ a n < Real.pi) (ls : List (Link25 d)) (m : Fin 2) :
    ∀ᶠ n in atTop, (net25 ls (crest26 d,unit26 (start25 0))).2 m (S.leaf n) ≠
      (star27 S c a ha).top (crest26 d) (atom25 (start25 0)) (S.leaf n) := by
  obtain ⟨C,hc,h⟩ := finite27_column (crest26 d) (start25 0) m ls
  obtain ⟨N,hN⟩ := (hc.preimage S.inj.injOn).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  rw [h _ (fun he => (not_le.mpr hn) (hN he))]
  exact (star27_visible S c a ha hs n).symm

theorem star27_not_finite (hs : ∀ n, 0 < a n ∧ a n < Real.pi) (ls : List (Link25 d)) :
    (star27 S c a ha).homeo ≠ net25 ls := by
  intro he
  obtain ⟨n,hn⟩ := (star27_separate S c a ha hs ls 0).exists
  apply hn
  rw [← he]
  rfl

end KAMDrift.MatrixNF

end
end

/- KAMLive.ExampleStars -/
section

/-! Specialization to the growing-gap train. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
variable {d : ℕ} (c : Fin d) {r : ℝ}

theorem highStar27_not_local : ¬(highStar27 c r).Local :=
  star27_not_local _ _ _ _

theorem highStar27_onStrip (ρ : ℝ) : (highStar27 c r).OnStrip ρ :=
  star27_onStrip _ _ _ _ _

variable (hr : 0 < r) (hs : r < Real.pi)
include hr hs

theorem highStar27_not_finite (ls : List (Link25 d)) :
    (highStar27 c r).homeo ≠ net25 ls :=
  star27_not_finite _ _ _ _ (highAmp27_small hr hs) ls

theorem highStar27_noncommute {i j : ℕ} (hij : i ≠ j) :
    ¬Commute ((highStar27 c r).stepOp (crest26 d) i)
             ((highStar27 c r).stepOp (crest26 d) j) :=
  star27_noncommute _ _ _ _ (highAmp27_small hr hs) hij

theorem highStar27_hub_moves (n : ℕ) :
    (highStar27 c r).front (crest26 d) n (atom25 (start25 0)) (start25 0) ≠
    (highStar27 c r).front (crest26 d) (n+1) (atom25 (start25 0)) (start25 0) :=
  star27_hub_moves _ _ _ _ (highAmp27_small hr hs) n

theorem highStar27_visible (n : ℕ) :
    (highStar27 c r).top (crest26 d) (atom25 (start25 0)) (highSpokes27.leaf n) ≠ 0 :=
  star27_visible _ _ _ _ (highAmp27_small hr hs) n

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMLive.Main -/
section

/-! Concrete joint selection on the original two-dimensional base.
Every admissible train has the very same internal frequencies. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory Filter Topology

namespace TwoAngles
variable {ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}

def Witness27 (ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ u : ℝ) (Z : Chart24 2),
    (ω,u) ∈ K ∧ 0 < δ ∧ Free18 (Fin.append ν ω) δ 6 ∧
    (∀ c : Fin 2, ω c ≠ 0) ∧
    ∀ T : Train26 2, Tame27 T levels25 ω → T.OnStrip (1/2) →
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

theorem Witness24.live (H : Witness24 ω K) : Witness27 ω K := by
  obtain ⟨Ψ,ν,δ,u,Z,hΨ,hu,hd,hf,ht⟩ := H
  refine ⟨Ψ,ν,δ,u,Z,hu,hd,hf,free25_coord hd hf,fun T hg hs => ?_⟩
  have hb : Train26.SameBase Ψ ω := fun p => (hΨ.flow p).base
  refine ⟨hΨ.live drive_cont27 hg,T.time_uniform hΨ,fun h hh => ?_⟩
  obtain ⟨hc,hx,hy⟩ := ht h hh
  refine ⟨T.torus (T.hol_of_strip (by norm_num) hs _ T.front_lim) hc,?_,?_⟩
  · intro t p q
    rw [Train26.family,Train26.atlas,← Train26.graph,Train26.intertwine]
    exact T.active _ (hx t p q)
  intro t p q
  dsimp only [Train26.atlas]
  rw [Train26.track _ hb]
  exact hy t p q


theorem Witness27.coord (H : Witness27 ω K) (c : Fin 2) : ω c ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,hc,_⟩ := H
  exact hc c

theorem live_example27 :
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss26 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ ω ∈ S, Live27 ω sizes20 (forcing amplitude20) repeats18 (G ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Witness27 ω K ∧
        ∀ (c : Fin 2) (r : ℝ), r ≠ 0 →
          let T := highStar27 c r
          Tame27 T levels25 ω ∧ T.OnStrip (1/2) ∧ ¬T.Local ∧
          ∀ (h l : ℝ) (m : Fin 2),
            (∀ n, T.generator ω levels25 drive23 h l 0 m
              (atom25 (start25 0)) (highSpokes27.leaf n) ≠ 0) ∧
            (∑' n, highGap27 n * ‖T.generator ω levels25 drive23 h l 0 m
              (atom25 (start25 0)) (highSpokes27.leaf n)‖) = |r| * |ω c| := by
  obtain ⟨_,_,_,_,_,S,hS,_,G,J,K,hR,hL,h⟩ := cross_example24
  refine ⟨S,hS,G,J,K,hR,hL.wave.limit,fun ω hw => ?_⟩
  obtain ⟨hb,ht⟩ := h ω hw
  refine ⟨hb.live (by norm_num) drive_cont27,ht.live,fun c r hr =>
    ⟨highStar27_tame c r ω,highStar27_onStrip _ _,highStar27_not_local _,fun u l m => ?_⟩⟩
  exact ⟨highStar27_nonzero c ω u l m hr (ht.live.coord c),highStar27_weighted c ω u l m r⟩

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMLive.DefectRipple -/
section

/-! Arbitrary directions and arbitrary masks at each step. The rate budget
depends on the amplitudes and the frequency in the sup norm. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ}

theorem ripple27_rate (c : Fin d) (u : ℝ) (ω : Frequency d) :
    Continuous ((ripple25 c u).rate ω) ∧
    ∀ p, |(ripple25 c u).rate ω p| ≤ |u| * ‖ω‖ := by
  constructor
  · change Continuous (fun p : Ang25 d => u * ω c * (p c : ℂ).re)
    fun_prop
  intro p
  apply le_trans _ (mul_le_mul_of_nonneg_left (norm_le_pi_norm ω c) (abs_nonneg u))
  change |u * ω c * (p c : ℂ).re| ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  exact mul_le_of_le_one_right (by positivity)
    ((Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le)

theorem tame27_ripple (T : Train26 d) (a : ℕ → ℝ) (ω : Frequency d)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (hgap : ∀ n, Gap27 (T.link n).mask a (g n))
    (hs : Summable fun n => g n * T.cost n)
    (c : ℕ → Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)
    (hp : ∀ n, (T.link n).phase = ripple25 (c n) (u n)) :
    Tame27 T a ω := by
  refine ⟨g,fun n => |u n| * ‖ω‖,hg,hgap,?_,?_,?_⟩
  · intro n
    rw [hp n]
    exact (ripple27_rate (c n) (u n) ω).1
  · intro n
    rw [hp n]
    exact (ripple27_rate (c n) (u n) ω).2
  apply ((hs.mul_right (1/2)).add (hu.mul_right ‖ω‖)).congr
  intro n
  change g n * T.cost n * (1 / 2) + |u n| * ‖ω‖ = g n / 2 * T.cost n + |u n| * ‖ω‖
  ring

end KAMDrift.MatrixNF

end
end

/- KAMLive.DefectSharp -/
section

/-! Test an arbitrary defect on a single basis vector, without assuming
the gaps are bounded. At stationary phase the gap coefficient is sharp. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {a : ℕ → ℝ} {ω : Frequency d} {L : Link25 d}
    {C : Ang25 d → Op26} {i j : ℕ}

theorem Defect27.edge_value (h : Defect27 L a ω C) (e : L.mask.Edge i j)
    (p : Ang25 d) (hr : L.phase.rate ω p = 0) :
    C p (atom25 i) j = ((L.phase.val p : ℂ)-1)/2 * symbol (a j-a i) := by
  apply add_left_cancel (a := free27 a (L.act p (atom25 i)) j)
  rw [← h,e.push_at,Link25.coeff,hr,Link25.act,e.atom]
  simp only [free27,turn25_apply,beam25_right e.ne,avg25,atom25,lp.single_apply_self,
    lp.single_apply_ne _ _ _ e.ne.symm,symbol,Complex.ofReal_sub,Complex.ofReal_zero]
  ring

theorem Defect27.edge_lower (h : Defect27 L a ω C) (e : L.mask.Edge i j)
    (p : Ang25 d) (hr : L.phase.rate ω p = 0) :
    |a i-a j|/2 * ‖(L.phase.val p : ℂ)-1‖ ≤ ‖C p‖ := by
  have hb := (small_coord (C p (atom25 i)) j).trans ((C p).le_opNorm (atom25 i))
  rw [atom25_norm,mul_one,h.edge_value e p hr,norm_mul,norm_div,norm_symbol,
    Complex.norm_ofNat,abs_sub_comm] at hb
  exact le_trans (le_of_eq (by ring)) hb

theorem Defect27.ripple_lower (h : Defect27 L a ω C) (e : L.mask.Edge i j)
    {c : Fin d} {u : ℝ} (hp : L.phase = ripple25 c u)
    (hu : 0 ≤ u) (hu' : u ≤ Real.pi / 2) :
    |a i-a j| * u ≤ Real.pi * ‖C (fun _ => Circle.exp (Real.pi/2))‖ := by
  let p : Ang25 d := fun _ => Circle.exp (Real.pi/2)
  have hr : L.phase.rate ω p = 0 := by
    rw [hp]
    simp only [ripple25,p,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_two,
      mul_zero]
  have him : 2 / Real.pi * u ≤ ‖(L.phase.val p : ℂ)-1‖ := by
    rw [hp]
    apply (ripple25_quarter_lower c hu hu').trans
    apply le_trans _ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im,Complex.one_im,sub_zero]
    exact le_abs_self _
  have hm := (mul_le_mul_of_nonneg_left him (show 0 ≤ |a i-a j| / 2 by positivity)).trans
    (h.edge_lower e p hr)
  apply le_trans _ (mul_le_mul_of_nonneg_left hm Real.pi_pos.le)
  apply le_of_eq
  field_simp

theorem Control27.edge_summable {T : Train26 d} (A : Control27 T a ω)
    (c : ℕ → Fin d) (u : ℕ → ℝ) (hp : ∀ n, (T.link n).phase = ripple25 (c n) (u n))
    (hu : ∀ n, 0 ≤ u n) (hs : ∀ n, u n ≤ Real.pi / 2)
    (i j : ℕ → ℕ) (he : ∀ n, (T.link n).mask.Edge (i n) (j n)) :
    Summable (fun n => |a (i n)-a (j n)| * u n) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (abs_nonneg _) (hu n)) _
    (A.summable.mul_left Real.pi)
  intro n
  exact ((A.defect n).ripple_lower (he n) (hp n) (hu n) (hs n)).trans
    (mul_le_mul_of_nonneg_left (A.bound n _) Real.pi_pos.le)

theorem gap27_of_edges (M : Mask25) {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ i j, M.Edge i j → |a i - a j| ≤ g) : Gap27 M a g := by
  cases M with
  | pair i j hne => exact h i j (.localPair hne)
  | bank f _ =>
    intro i
    by_cases he : i = f i
    · rw [← he,sub_self,abs_zero]
      exact hg
    exact h i (f i) (.parallel he rfl)

theorem summable_ripple27 (T : Train26 d) (c : ℕ → Fin d) (u : ℕ → ℝ)
    (hp : ∀ n, (T.link n).phase = ripple25 (c n) (u n))
    (hu : ∀ n, 0 ≤ u n) (hs : ∀ n, u n ≤ Real.pi / 2) :
    Summable (fun n => |u n|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (T.summable.mul_left (Real.pi/2))
  intro n
  rw [abs_of_nonneg (hu n)]
  let p : Ang25 d := fun _ => Circle.exp (Real.pi/2)
  have him : 2 / Real.pi * u n ≤ T.cost n := by
    apply le_trans _ (T.bound n p)
    rw [hp n]
    apply (ripple25_quarter_lower (c n) (hu n) (hs n)).trans
    apply le_trans _ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im,Complex.one_im,sub_zero]
    exact le_abs_self _
  apply le_trans _ (mul_le_mul_of_nonneg_left him (by positivity : 0 ≤ Real.pi/2))
  apply le_of_eq
  field_simp

/-- For positive, small ripples the weighted spectral gap criterion exactly
characterizes summable one-step defects. The train's advertised costs need
not be the amplitudes. -/
theorem control27_iff_gap_ripple (T : Train26 d) (a : ℕ → ℝ) (ω : Frequency d)
    (c : ℕ → Fin d) (u : ℕ → ℝ) (hp : ∀ n, (T.link n).phase = ripple25 (c n) (u n))
    (hu : ∀ n, 0 < u n) (hs : ∀ n, u n ≤ Real.pi / 2) :
    Nonempty (Control27 T a ω) ↔
      ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧ (∀ n, Gap27 (T.link n).mask a (g n)) ∧
        Summable (fun n => g n * u n) := by
  constructor
  · rintro ⟨A⟩
    have hn (n : ℕ) : 0 ≤ Real.pi * A.cost n / u n :=
      div_nonneg (mul_nonneg Real.pi_pos.le
        ((norm_nonneg _).trans (A.bound n (fun _ => 1)))) (hu n).le
    refine ⟨_,hn,?_,?_⟩
    · intro n
      apply gap27_of_edges _ (hn n)
      intro i j he
      rw [le_div_iff₀ (hu n)]
      exact ((A.defect n).ripple_lower he (hp n) (hu n).le (hs n)).trans
        (mul_le_mul_of_nonneg_left (A.bound n _) Real.pi_pos.le)
    apply (A.summable.mul_left Real.pi).congr
    intro n
    exact (div_mul_cancel₀ _ (hu n).ne').symm
  rintro ⟨g,hg,hgap,hgu⟩
  have hsum := summable_ripple27 T c u hp (fun n => (hu n).le) hs
  let S : Train26 d := ⟨T.link,fun n => |u n|,hsum,fun n p => by
    rw [hp n]
    exact ripple25_small (c n) (u n) p⟩
  have hgs : Summable fun n => g n * S.cost n := by
    apply hgu.congr
    intro n
    exact congrArg (fun b => g n * b) (abs_of_pos (hu n)).symm
  obtain ⟨A⟩ := (tame27_ripple S a ω g hg hgap hgs c u hsum hp).control
  exact ⟨⟨A.C,A.cost,A.summable,A.bound,A.cont,A.defect⟩⟩

end KAMDrift.MatrixNF

end
end

/- KAMLive.DefectObstacle -/
section

/-! On the same cubic spectrum and hub as in the positive example, replace
the rapidly decaying amplitudes by r/(n+1)². Each defect still exists,
but every family has norms diverging at a single fixed angle. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor Filter Topology
variable {d : ℕ}

def slowAmp27 (r : ℝ) (n : ℕ) := r / ((n:ℝ)+1)^2

theorem slowAmp27_sum (r : ℝ) : Summable fun n => |slowAmp27 r n| := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  apply (((summable_nat_add_iff 1).mpr h).mul_left |r|).congr
  intro n
  simp only [slowAmp27,Nat.cast_add,Nat.cast_one,abs_div,abs_of_nonneg (sq_nonneg ((n:ℝ)+1)),
    mul_one_div]

theorem slowAmp27_budget (r : ℝ) :
    (∑' n, |slowAmp27 r n|) = |r| * ∑' n, |slowAmp27 1 n| := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [slowAmp27,abs_div,abs_one,mul_one_div]

def slowStar27 (c : Fin d) (r : ℝ) :=
  star27 highSpokes27 c (slowAmp27 r) (slowAmp27_sum r)

theorem slowStar27_onStrip (c : Fin d) (r ρ : ℝ) : (slowStar27 c r).OnStrip ρ :=
  star27_onStrip _ _ _ _ ρ

theorem slowStar27_exists (c : Fin d) (r : ℝ) (ω : Frequency d) (n : ℕ) :
    ∃ D, Defect27 ((slowStar27 c r).link n) levels25 ω D ∧ Continuous D := by
  obtain ⟨D,hD,hc,_⟩ := defect27_exists ((slowStar27 c r).link n) levels25 ω
    (highGap27 n) (highGap27_pos n).le (highGap27_exact n).le
    (ripple27_rate c (slowAmp27 r n) ω).1
  exact ⟨D,hD,hc⟩

variable {r : ℝ}

theorem slowAmp27_lower (hr : 0 < r) (n : ℕ) :
    r * ((n:ℝ)+1) ≤ highGap27 n * slowAmp27 r n := by
  have h : ((n:ℝ)+1)^3 ≤ highGap27 n := by
    unfold highGap27
    linarith only [Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]
  unfold slowAmp27
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r / ((n:ℝ)+1)^2))
  apply le_of_eq
  field_simp

theorem slowStar27_diverges (c : Fin d) (ω : Frequency d) (hr : 0 < r)
    (hs : r ≤ Real.pi / 2) (D : ℕ → Ang25 d → Op26)
    (hd : ∀ n, Defect27 ((slowStar27 c r).link n) levels25 ω (D n)) :
    Tendsto (fun n => ‖D n (fun _ => Circle.exp (Real.pi/2))‖) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.pi * b / r)
  filter_upwards [eventually_ge_atTop N] with n hn
  have he : ((slowStar27 c r).link n).mask.Edge (start25 0) (highSpokes27.leaf n) :=
    .localPair (highSpokes27.sep n)
  have hl : 0 < slowAmp27 r n := by unfold slowAmp27; positivity
  have hu : slowAmp27 r n ≤ Real.pi / 2 := by
    apply le_trans _ hs
    exact div_le_self hr.le (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have hb := (hd n).ripple_lower he (c := c) rfl hl.le hu
  rw [highGap27_exact] at hb
  apply le_of_mul_le_mul_left _ Real.pi_pos
  apply le_trans _ ((slowAmp27_lower hr n).trans hb)
  rw [mul_comm r]
  apply (div_le_iff₀ hr).mp
  exact hN.le.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one))

theorem slowStar27_no_control (c : Fin d) (ω : Frequency d) (hr : 0 < r)
    (hs : r ≤ Real.pi / 2) : ¬ Nonempty (Control27 (slowStar27 c r) levels25 ω) := by
  rintro ⟨A⟩
  have h := slowStar27_diverges c ω hr hs A.C A.defect
  obtain ⟨n,hn,hb⟩ := ((h.eventually (eventually_ge_atTop 1)).and
    (A.summable.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))).exists
  exact (not_le_of_gt hb) (hn.trans (A.bound n _))

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMLive.DefectDomain -/
section

/-! The slow star loses the domain of the free generator at a single
crest, even though the infinite change of variables exists there.
The hub amplitude stays away from zero by a tail product estimate. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

theorem hub27_factor_lower (u : ℝ) :
    1 - |u| / 2 ≤ ‖((Circle.exp u : ℂ)+1)/2‖ := by
  have hs : ‖(Circle.exp u : ℂ)-1‖ ≤ |u| := by
    simpa only [ripple25_quarter] using ripple25_small (0 : Fin 1) u
      (fun _ => Circle.exp (Real.pi/2))
  have h := norm_sub_norm_le (1:ℂ) (((Circle.exp u : ℂ)+1)/2)
  rw [norm_one,show (1:ℂ) - ((Circle.exp u : ℂ)+1)/2 = -((Circle.exp u : ℂ)-1)/2 by ring,
    norm_div,norm_div,norm_neg,Complex.norm_ofNat] at h
  rw [norm_div,Complex.norm_ofNat]
  linarith only [h,hs]

theorem hub27_floor (a : ℕ → ℝ) (ha : Summable fun n => |a n|)
    (hs : ∀ n, 0 < a n ∧ a n < Real.pi) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b ≤ ‖hub27 a n‖ := by
  obtain ⟨N,hN⟩ := ((tendsto_sum_nat_add (fun n => |a n|)).eventually
    (gt_mem_nhds zero_lt_one)).exists
  have hp : 0 < ‖hub27 a N‖ := norm_pos_iff.mpr
    (Finset.prod_ne_zero_iff.mpr (fun i _ => (phase27_nonzero (hs i)).2))
  let S (m : ℕ) := ∑ i ∈ Finset.range m, |a (i+N)|
  have hn (m : ℕ) : 0 ≤ S m := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hl (m : ℕ) : S m ≤ 1 := (((summable_nat_add_iff N).mpr ha).sum_le_tsum _
    (fun _ _ => abs_nonneg _)).trans (le_of_lt hN)
  have hm (m : ℕ) : ‖hub27 a N‖ * (1 - S m / 2) ≤ ‖hub27 a (m+N)‖ := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      rw [Nat.succ_add,show hub27 a (m+N).succ =
        hub27 a (m+N) * (((Circle.exp (a (m+N)):ℂ)+1)/2) by
          rw [hub27,hub27,Finset.prod_range_succ],norm_mul,mul_comm ‖hub27 a (m+N)‖]
      have hnn : 0 ≤ ‖hub27 a N‖ * (1 - S m / 2) :=
        mul_nonneg hp.le (by linarith only [hl m])
      apply le_trans _ (mul_le_mul (hub27_factor_lower (a (m+N))) ih hnn (norm_nonneg _))
      rw [show S (m+1) = S m + |a (m+N)| by unfold S; rw [Finset.sum_range_succ]]
      linarith only [mul_nonneg (mul_nonneg hp.le (hn m)) (abs_nonneg (a (m+N)))]
  refine ⟨‖hub27 a N‖ / 2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn'
  rw [Nat.add_comm]
  refine le_trans ?_ (hm m)
  linarith only [mul_le_mul_of_nonneg_left (hl m) hp.le]

theorem InDom27.gap_bound {a : ℕ → ℝ} {x : Space25} (h : InDom27 a x) (i : ℕ) :
    ∃ B : ℝ, ∀ k, |a i - a k| * ‖x k‖ ≤ B := by
  obtain ⟨y,hy⟩ := h
  refine ⟨‖y + symbol (a i) • x‖,fun k => ?_⟩
  apply le_trans _ (small_coord _ k)
  rw [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hy,free27,
    ← norm_symbol,← norm_mul]
  apply le_of_eq
  congr 1
  simp only [symbol,Complex.ofReal_sub]
  ring

namespace TwoAngles
variable {r : ℝ}

theorem slowStar27_gap_diverges (c : Fin d) (hr : 0 < r) (hs : r ≤ Real.pi / 2) :
    Tendsto (fun n => |levels25 (start25 0) - levels25 (highSpokes27.leaf n)| *
      ‖(slowStar27 c r).top (crest26 d) (atom25 (start25 0)) (highSpokes27.leaf n)‖)
      atTop atTop := by
  have hl (n : ℕ) : 0 < slowAmp27 r n := by unfold slowAmp27; positivity
  have hu (n : ℕ) : slowAmp27 r n ≤ Real.pi / 2 :=
    (div_le_self hr.le (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)))).trans hs
  obtain ⟨b,hb,hc⟩ := hub27_floor _ (slowAmp27_sum r)
    (fun n => ⟨hl n,(hu n).trans_lt (half_lt_self Real.pi_pos)⟩)
  rw [tendsto_atTop]
  intro B
  obtain ⟨N,hN⟩ := exists_nat_gt (B * Real.pi / (r*b))
  filter_upwards [hc,eventually_ge_atTop N] with n hf hn
  have him : 2 / Real.pi * slowAmp27 r n ≤ ‖(Circle.exp (slowAmp27 r n):ℂ) - 1‖ := by
    apply (Real.mul_le_sin (hl n).le (hu n)).trans
    apply le_trans _ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im,Complex.one_im,sub_zero,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
    exact le_abs_self _
  have h1 : B * Real.pi ≤ ((n:ℝ)+1) * (r*b) :=
    (div_le_iff₀ (by positivity : 0 < r*b)).mp
      (hN.le.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))
  rw [highGap27_exact,slowStar27,star27_read,norm_mul,norm_div,Complex.norm_ofNat]
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul (div_le_div_of_nonneg_right him (by norm_num : (0:ℝ) ≤ 2)) hf hb.le
      (by positivity)) (highGap27_pos n).le
  refine le_trans ?_ h2
  apply le_of_mul_le_mul_right _ Real.pi_pos
  apply le_trans h1
  have h3 := mul_le_mul_of_nonneg_right (slowAmp27_lower hr n) hb.le
  calc
    _ = r * ((n:ℝ)+1) * b := by ring
    _ ≤ highGap27 n * slowAmp27 r n * b := h3
    _ = _ := by field_simp

theorem slowStar27_not_inDom (c : Fin d) (hr : 0 < r) (hs : r ≤ Real.pi / 2) :
    ¬ InDom27 levels25 ((slowStar27 c r).top (crest26 d) (atom25 (start25 0))) := by
  intro h
  obtain ⟨B,hB⟩ := h.gap_bound (start25 0)
  obtain ⟨n,hn⟩ := ((slowStar27_gap_diverges c hr hs).eventually (eventually_gt_atTop B)).exists
  exact (not_le_of_gt hn) (hB (highSpokes27.leaf n))

theorem slowStar27_domain_loss (c : Fin d) (hr : 0 < r) (hs : r ≤ Real.pi / 2) :
    InDom27 levels25 (atom25 (start25 0)) ∧
    ¬ InDom27 levels25 ((slowStar27 c r).top (crest26 d) (atom25 (start25 0))) := by
  refine ⟨⟨(-symbol (levels25 (start25 0))) • atom25 (start25 0),?_⟩,
    slowStar27_not_inDom c hr hs⟩
  intro k
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,free27]
  by_cases he : k = start25 0
  · rw [he]
  rw [atom25,lp.single_apply_ne _ _ _ he,mul_zero,mul_zero]

theorem slowStar27_arbitrarily_close (c : Fin d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ Real.pi / 2 ∧
      (∀ ρ, (slowStar27 c r).OnStrip ρ) ∧
      (∀ p, ‖(slowStar27 c r).top p - 1‖ ≤ δ) ∧
      InDom27 levels25 (atom25 (start25 0)) ∧
      ¬ InDom27 levels25 ((slowStar27 c r).top (crest26 d) (atom25 (start25 0))) := by
  let S := ∑' n, |slowAmp27 1 n|
  have hn : 0 ≤ S := tsum_nonneg fun _ => abs_nonneg _
  let t := min (Real.pi / 2) (δ / (1+S))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have hs : t ≤ Real.pi / 2 := min_le_left _ _
  refine ⟨t,ht,hs,slowStar27_onStrip c t,?_,slowStar27_domain_loss c ht hs⟩
  intro p
  apply le_trans ((slowStar27 c t).top_close p)
  change (∑' n, |slowAmp27 t n|) ≤ δ
  rw [slowAmp27_budget,abs_of_pos ht]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ht.le).trans
    ((le_div_iff₀ (by positivity : 0 < 1+S)).mp (min_le_right _ _))

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMLive.Scale -/
section

/-! A two-sided linear law for the size of the physical correction.
The lower bound detects one matrix entry at the flat angle. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} (c : Fin d) (r : ℝ) (ω : Frequency d)

theorem highStar27_cost :
    (∑' n, (highStar27 c r).cost n) ≤ 2 * |r| := by
  rw [← geometric26_cost r]
  exact (highAmp27_sum r).tsum_le_tsum (highAmp27_le r) (geometric26_sum r)

theorem highStar27_control :
    ∃ H : Control27 (highStar27 c r) levels25 ω,
      (∑' n, H.cost n) = (1 + 2*‖ω‖)*|r| := by
  let T := highStar27 c r
  choose C hd hc hb using fun n => defect27_exists (T.link n) levels25 ω
    (highGap27 n) (highGap27_pos n).le (highGap27_exact n).le
    (ripple27_rate c (highAmp27 r n) ω).1
  have he (n : ℕ) (p : Ang25 d) : ‖C n p‖ ≤ |geometric26 r n| * (1/2 + ‖ω‖) := by
    refine (hb n p).trans ?_
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (T.bound n p)
      (div_nonneg (highGap27_pos n).le zero_le_two)) ((ripple27_rate c (highAmp27 r n) ω).2 p))
    rw [mul_add,div_mul_eq_mul_div]
    exact add_le_add (by
      change highGap27 n * |highAmp27 r n| / 2 ≤ _
      rw [show highGap27 n * |highAmp27 r n| = |geometric26 r n| from
        congrFun (highAmp27_cost r) n,mul_one_div])
      (mul_le_mul_of_nonneg_right (highAmp27_le r n) (norm_nonneg _))
  refine ⟨⟨C,_,(geometric26_sum r).mul_right (1/2 + ‖ω‖),he,hc,hd⟩,?_⟩
  change (∑' n, |geometric26 r n| * (1/2 + ‖ω‖)) = _
  rw [tsum_mul_right,geometric26_cost]
  ring

theorem highStar27_lower (H : Control27 (highStar27 c r) levels25 ω)
    (P : Point d → HS) (B : Fin 2 → Op26) (m : Fin 2) :
    let S := boundedPart25 P B 0 m
    |r| * |ω c| / 14 ≤ ‖H.remainder (base25 0) S - S‖ := by
  let x := atom25 (start25 0)
  let k := highSpokes27.leaf 0
  let S := boundedPart25 P B 0 m
  let D := H.remainder (base25 0) S - S
  have hf := star27_column highSpokes27 c (highAmp27 r) (highAmp27_sum r) ω
    (source25 levels25 P B) m 0
  change (highStar27 c r).change ω (source25 levels25 P B) 0 m x k =
    source25 levels25 P B 0 m x k + symbol (highAmp27 r 0 * ω c) / 2 at hf
  rw [H.split,source27,add_assoc] at hf
  have he : D x k = symbol (highAmp27 r 0 * ω c) / 2 := by
    rw [show D = H.remainder (base25 0) S - S from rfl,sub_apply,lp.coeFn_sub,Pi.sub_apply]
    rw [show H.remainder (base25 0) S x k = S x k + symbol (highAmp27 r 0 * ω c) / 2 from
      add_left_cancel hf,add_sub_cancel_left]
  have hn := (lp.norm_apply_le_norm (by norm_num) (D x) k).trans (D.le_opNorm x)
  rw [he,show ‖x‖ = 1 from atom25_norm _,mul_one,norm_div,Complex.norm_ofNat,norm_symbol,
    abs_mul,show highAmp27 r 0 = r / 7 by norm_num [highAmp27,highGap27,geometric26],
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 7)] at hn
  exact le_trans (le_of_eq (by ring)) hn

theorem highStar27_scale :
    ∃ H : Control27 (highStar27 c r) levels25 ω,
      (∀ p S, ‖H.remainder p S - S‖ ≤ (4 * ‖S‖ + 1 + 2*‖ω‖) * |r|) ∧
      ∀ (P : Point d → HS) (B : Fin 2 → Op26) (m : Fin 2),
        let S := boundedPart25 P B 0 m
        |r| * |ω c| / 14 ≤ ‖H.remainder (base25 0) S - S‖ := by
  obtain ⟨H,hH⟩ := highStar27_control c r ω
  refine ⟨H,fun p S => ?_,highStar27_lower c r ω H⟩
  apply (H.rem_close p S).trans
  rw [hH]
  exact (add_le_add (mul_le_mul_of_nonneg_left (highStar27_cost c r)
    (by positivity : 0 ≤ 2 * ‖S‖)) le_rfl).trans_eq (by ring)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMLive.ExampleSparse -/
section

/-! An arbitrary finite chain preserves finite column support of
generators. This includes the angular velocity term of each link. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def Sparse27 (x : ℕ → ℂ) : Prop :=
  ∃ C : Set ℕ, C.Finite ∧ ∀ k, k ∉ C → x k = 0

theorem atom27_sparse (i : ℕ) : Sparse27 (atom25 i) :=
  ⟨{i},Set.finite_singleton i,fun k hk => lp.single_apply_ne _ _ _ (show k ≠ i from hk)⟩

theorem Sparse27.off {x : ℕ → ℂ} (hx : Sparse27 x) (S : Spokes27) :
    ∀ᶠ n in Filter.atTop, x (S.leaf n) = 0 := by
  obtain ⟨C,hc,h⟩ := hx
  obtain ⟨N,hN⟩ := (hc.preimage S.inj.injOn).bddAbove
  filter_upwards [Filter.eventually_gt_atTop N] with n hn
  exact h _ (fun he => (not_le.mpr hn) (hN he))

theorem Sparse27.turn {x : Space25} (hx : Sparse27 x) (M : Mask25) (z : ℂ) :
    Sparse27 (M.turn z x) := by
  obtain ⟨C,hc,h⟩ := hx
  exact M.column27 z x hc h

theorem Sparse27.push {x v : ℕ → ℂ} (hx : Sparse27 x) (hv : Sparse27 v)
    (M : Mask25) (z dz : ℂ) :
    Sparse27 (M.push z dz x v) := by
  obtain ⟨C,hc,h⟩ := hx
  obtain ⟨D,hd,h'⟩ := hv
  cases M with
  | pair i j hij =>
    refine ⟨insert i (insert j D),(hd.insert j).insert i,fun k hk => ?_⟩
    simp only [Set.mem_insert_iff,not_or] at hk
    rw [Mask25.push,push25,beam25_off hk.1 hk.2.1,mul_zero,add_zero]
    exact h' k hk.2.2
  | bank f hf =>
    refine ⟨(C ∪ D) ∪ f '' (C ∪ D),(hc.union hd).union ((hc.union hd).image f),fun k hk => ?_⟩
    have e : k ∉ C ∪ D := fun h₁ => hk (Or.inl h₁)
    have e' : f k ∉ C ∪ D := fun h₁ => hk (Or.inr ⟨f k,h₁,hf k⟩)
    simp only [Set.mem_union,not_or] at e e'
    simp [Mask25.push,parPush25,avg25,h k e.1,h _ e'.1,h' k e.2,h' _ e'.2]

variable {d : ℕ}
def Column27 (G : Lin25 d) : Prop :=
  ∀ b m (x : Space25), Sparse27 x → Sparse27 (G b m x)

theorem Column27.change {G : Lin25 d} (hg : Column27 G) (L : Link25 d) (ω : Frequency d) :
    Column27 (L.change ω G) := by
  intro b m y hy
  have hx : Sparse27 (L.undo (base25 b) y) := hy.turn L.mask _
  exact hx.push (hg b m _ hx) L.mask _ _

theorem Column27.chain {G : Lin25 d} (hg : Column27 G) (ls : List (Link25 d))
    (ω : Frequency d) : Column27 (system25 ω G ls) := by
  induction ls with
  | nil => exact hg
  | cons L ls ih => exact ih.change L ω

end KAMDrift.MatrixNF

end
end

/- KAMLive.ExampleSource -/
section

/-! Finite column support for the original drive with arbitrary
unbounded diagonal, exchange strength and detuning. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

theorem drive20_above27 (b : Frequency 2) {i j : ℕ} (h : j+1 < i) :
    drive20 (lift b) (i,j) = 0 := by
  have he : drive20 (lift b) =
      synth (shiftPair (axis 0) amplitude20) (lift b) -
      synth (shiftPair (axis 1) (amplitude20/2)) (lift b) :=
    (shiftPair_wiener _ _ 1).synth_sub (shiftPair_wiener _ _ 1)
      ((real_lift b).mem zero_lt_one)
  rw [he,shiftPair,shiftPair,adjointPair_synth,adjointPair_synth]
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    lp.star_apply,transHS_apply,shiftHS_zero (show i ≠ j+1 by omega),
    shiftHS_zero (show j ≠ i+1 by omega),mul_zero,star_zero,sub_zero]

theorem drive23_above27 (b : Frequency 2) {i j : ℕ} (h : j+2 < i) :
    drive23 (lift b) (i,j) = 0 := by
  have hw := (small 1 cross_example24.1).1
  have he : drive23 (lift b) = twin23 (drive20 (lift b)) :=
    twin_synth23 hw ((real_lift _).mem zero_lt_one)
  rw [he,← slot_key23 i,← slot_key23 j,twin_slot23]
  split
  · rename_i hs
    have e := congrArg Fin.val hs
    simp only [side23] at e
    apply drive20_above27
    unfold key23
    omega
  rfl

theorem source27_sparse (A : ℕ → ℝ) (h l : ℝ) :
    Column27 (source25 A drive23 (blocks25 h l)) := by
  intro b m x hx
  obtain ⟨C,hc,hx⟩ := hx
  obtain ⟨N,hN⟩ := hc.bddAbove
  refine ⟨Set.Iic (N+2),Set.finite_Iic _,fun k hk => ?_⟩
  have hk' : N + 2 < k := not_le.mp hk
  have ex (i : ℕ) (hi : N < i) : x i = 0 := hx i (fun e => (not_le.mpr hi) (hN e))
  have em : mv (drive23 (lift b)) x k = 0 := by
    rw [mv_apply]
    have hm : (fun j => drive23 (lift b) (k,j) * x j) = (fun _ => (0:ℂ)) := by
      funext j
      rcases le_or_gt j N with hj | hj
      · rw [drive23_above27 b (show j+2 < k by omega),zero_mul]
      rw [ex j hj,mul_zero]
    rw [hm,tsum_zero]
  have eb : blocks25 h l m x k = 0 := by
    have hd : det24 (signed25 h m) x k =
        ((![signed25 h m,-signed25 h m] (side23 k) : ℝ):ℂ)*x k :=
      laneDiag23_diag _ x k
    have ef : flip24 x k = 0 := by
      change x (mate24 k) = _
      apply ex
      unfold mate24 slot23 key23
      omega
    change block24 (signed25 h m) l x k = _
    rw [block24_apply,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
      hd,ef,ex k (by omega),mul_zero,smul_zero,zero_add]
  rw [source25,lp.coeFn_smul,Pi.smul_apply,em,eb,ex k (by omega)]
  simp

theorem generator27_sparse (A : ℕ → ℝ) (h l : ℝ) (ω : Frequency 2) (ls : List (Link25 2)) :
    Column27 (generator25 ls ω A drive23 h l) := (source27_sparse A h l).chain ls ω

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMLive.ExampleCut -/
section

/-! Every finite set in a v26 local train is contained in a finite
closed component with a common cutoff. The given cuts may themselves
be infinite. -/
noncomputable section
namespace KAMDrift.MatrixNF.Train26
variable {d : ℕ} {T : Train26 d} {C D : Set ℕ} {N M : ℕ}

theorem Cut.union27 (H : T.Cut C N) (H' : T.Cut D M) : T.Cut (C ∪ D) (max N M) := by
  intro n
  obtain ⟨i,j,h,e,hi,hn⟩ := H n
  obtain ⟨u,v,f,g,hu,hm⟩ := H' n
  rw [e] at g
  cases g
  refine ⟨i,j,h,e,or_congr hi hu,?_⟩
  rintro (hc | hd)
  · exact lt_of_lt_of_le (hn hc) (le_max_left _ _)
  exact lt_of_lt_of_le (hm hd) (le_max_right _ _)

theorem Local.single27 (H : T.Local) (k : ℕ) :
    ∃ (D : Set ℕ) (N : ℕ), D.Finite ∧ k ∈ D ∧ T.Cut D N := by
  obtain ⟨C,N,hk,h⟩ := H k
  choose i j hij he hmem hcut using h
  let E := insert k (i '' Set.Iio N ∪ j '' Set.Iio N)
  have hE : E.Finite :=
    (((Set.finite_Iio N).image i).union ((Set.finite_Iio N).image j)).insert k
  refine ⟨E ∩ C,N,hE.subset Set.inter_subset_left,⟨Set.mem_insert _ _,hk⟩,fun n =>
    ⟨i n,j n,hij n,he n,?_,fun hi => hcut n hi.2⟩⟩
  constructor
  · intro hi
    exact ⟨Or.inr (Or.inr ⟨n,hcut n hi.2,rfl⟩),(hmem n).mp hi.2⟩
  intro hj
  have hi := (hmem n).mpr hj.2
  exact ⟨Or.inr (Or.inl ⟨n,hcut n hi,rfl⟩),hi⟩

theorem Local.cover27 (H : T.Local) (hC : C.Finite) :
    ∃ (D : Set ℕ) (N : ℕ), D.Finite ∧ C ⊆ D ∧ T.Cut D N := by
  induction C,hC using Set.Finite.induction_on with
  | empty =>
    obtain ⟨D,M,hd,_,h⟩ := H.single27 0
    exact ⟨D,M,hd,Set.empty_subset _,h⟩
  | @insert k S _ _ ih =>
    obtain ⟨D,M,hd,hs,h⟩ := ih
    obtain ⟨E,N,he,hk,h'⟩ := H.single27 k
    refine ⟨E ∪ D,max N M,he.union hd,?_,h'.union27 h⟩
    rintro i (rfl | hi)
    · exact Or.inl hk
    exact Or.inr (hs hi)

end KAMDrift.MatrixNF.Train26

end
end

/- KAMLive.ExampleObstruction -/
section

/-! The inverse, product and velocity of a local train preserve
finite support. Thus its complete generator inherits finite columns
from the source, despite possibly unbounded cutoffs. -/
noncomputable section
namespace KAMDrift.MatrixNF.Train26
open KAMGeneral.Band KAMGeneral.Divisor
variable {d : ℕ} {T : Train26 d} {C : Set ℕ} {N : ℕ}

def Inside27 (C : Set ℕ) (x : ℕ → ℂ) : Prop := ∀ k, k ∉ C → x k = 0

theorem Cut.turn27 (H : T.Cut C N) {x : Space25} (hx : Inside27 C x) (n : ℕ) (z : ℂ) :
    Inside27 C ((T.link n).mask.turn z x) := by
  obtain ⟨i,j,h,e,hi,_⟩ := H n
  intro k hk
  rw [e,Mask25.turn]
  by_cases hm : i ∈ C
  · have h1 : k ≠ i := by rintro rfl; contradiction
    have h2 : k ≠ j := by rintro rfl; exact hk (hi.mp hm)
    rw [turn25_off h1 h2,hx k hk]
  simp only [turn25_apply,avg25,hx i hm,hx j (mt hi.mpr hm),hx k hk]
  ring

theorem Cut.push27 (H : T.Cut C N) {x v : ℕ → ℂ} (hx : Inside27 C x)
    (hv : Inside27 C v) (n : ℕ) (z dz : ℂ) :
    Inside27 C ((T.link n).mask.push z dz x v) := by
  obtain ⟨i,j,h,e,hi,_⟩ := H n
  intro k hk
  rw [e,Mask25.push,push25,hv k hk]
  by_cases hm : i ∈ C
  · have h1 : k ≠ i := by rintro rfl; contradiction
    have h2 : k ≠ j := by rintro rfl; exact hk (hi.mp hm)
    rw [beam25_off h1 h2,mul_zero,add_zero]
  simp only [avg25,hx i hm,hx j (mt hi.mpr hm),hv i hm,hv j (mt hi.mpr hm)]
  ring

theorem Cut.front27 (H : T.Cut C N) (p : Ang25 d) {x : Space25}
    (hx : Inside27 C x) (n : ℕ) : Inside27 C (T.front p n x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [front,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
    exact H.turn27 ih n _

theorem Cut.back27 (H : T.Cut C N) (p : Ang25 d) {x : Space25}
    (hx : Inside27 C x) (n : ℕ) : Inside27 C (T.back p n x) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [back,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
    exact ih (H.turn27 hx n _)

theorem Cut.jet27 (H : T.Cut C N) (ω : Frequency d) (p : Ang25 d) {x : Space25}
    {v : ℕ → ℂ} (hx : Inside27 C x) (hv : Inside27 C v) (n : ℕ) :
    Inside27 C (T.jet ω p x v n) := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [jet]
    exact H.push27 (H.front27 p hx n) ih n _ _

theorem Local.top27 (H : T.Local) (p : Ang25 d) {x : Space25} (hx : Sparse27 x) :
    Sparse27 (T.top p x) := by
  obtain ⟨S,hS,hx⟩ := hx
  obtain ⟨C,N,hC,hs,h⟩ := H.cover27 hS
  refine ⟨C,hC,fun k hk => ?_⟩
  obtain ⟨D,M,hd,h'⟩ := H.cut k
  rw [h'.row p x k hd]
  exact h.front27 p (x:=x) (fun i hi => hx i (mt (@hs i) hi)) M k hk

theorem Local.bottom27 (H : T.Local) (p : Ang25 d) {x : Space25} (hx : Sparse27 x) :
    Sparse27 (T.bottom p x) := by
  obtain ⟨S,hS,hx⟩ := hx
  obtain ⟨C,N,hC,hs,h⟩ := H.cover27 hS
  refine ⟨C,hC,fun k hk => ?_⟩
  obtain ⟨D,M,hd,h'⟩ := H.cut k
  rw [h'.inverse p x k hd]
  exact h.back27 p (x:=x) (fun i hi => hx i (mt (@hs i) hi)) M k hk

theorem Local.velocity27 (H : T.Local) (ω : Frequency d) (p : Ang25 d)
    {x : Space25} {v : ℕ → ℂ} (hx : Sparse27 x) (hv : Sparse27 v) :
    Sparse27 (T.velocity ω p x v) := by
  obtain ⟨S,hS,hx⟩ := hx
  obtain ⟨R,hR,hv⟩ := hv
  obtain ⟨C,N,hC,hs,h⟩ := H.cover27 (hS.union hR)
  refine ⟨C,hC,fun k hk => ?_⟩
  obtain ⟨D,M,hd,h'⟩ := H.cut k
  rw [h'.vel ω p x v k hd]
  exact h.jet27 ω p (x:=x) (v:=v) (fun i hi => hx i (fun e => hi (hs (Or.inl e))))
    (fun i hi => hv i (fun e => hi (hs (Or.inr e)))) M k hk

theorem Local.column27 (H : T.Local) (ω : Frequency d) {G : Lin25 d} (hg : Column27 G) :
    Column27 (T.change ω G) := by
  intro b m x hx
  have he := H.bottom27 (base25 b) hx
  exact H.velocity27 ω (base25 b) he (hg b m _ he)

end KAMDrift.MatrixNF.Train26
end

/-! The growing-gap train cannot be reproduced by a local v26 train,
even at the level of the equation. At zero angle a single column
differs on the whole tail in each channel, with no restrictions on
the comparison frequencies, diagonal, exchange or detuning. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

theorem star27_not_local_map (S : Spokes27) (c : Fin d) (a : ℕ → ℝ)
    (ha : Summable fun n => |a n|) (hs : ∀ n, 0 < a n ∧ a n < Real.pi)
    {T : Train26 d} (hT : T.Local) : (star27 S c a ha).homeo ≠ T.homeo := by
  intro e
  obtain ⟨n,hn⟩ := ((hT.top27 (crest26 d) (atom27_sparse (start25 0))).off S).exists
  apply star27_visible S c a ha hs n
  have he := congrArg (fun H : State25 d ≃ₜ State25 d =>
    (H (crest26 d,unit26 (start25 0))).2 0 (S.leaf n)) e
  exact he.trans hn

/-- The equation at one angle, on one channel and one input vector
recovers the entire amplitude sequence, including signs and zeros. -/
theorem star27_recover (S : Spokes27) (c : Fin d) {a b : ℕ → ℝ}
    (ha : Summable fun n => |a n|) (hb : Summable fun n => |b n|)
    (ω : Frequency d) (hw : ω c ≠ 0) (G : Lin25 d) (m : Fin 2)
    (he : ∀ n, (star27 S c a ha).change ω G 0 m (atom25 (start25 0)) (S.leaf n) =
      (star27 S c b hb).change ω G 0 m (atom25 (start25 0)) (S.leaf n)) : a = b := by
  funext n
  have h := he n
  rw [star27_column,star27_column] at h
  have hs : symbol (a n * ω c) = symbol (b n * ω c) := by linear_combination 2*h
  unfold symbol at hs
  exact mul_right_cancel₀ hw (Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hs))

namespace TwoAngles
variable (c : Fin 2) {r : ℝ} (ω : Frequency 2) (h l : ℝ)

theorem highStar27_not_local_map (hr : 0 < r) (hs : r < Real.pi) {T : Train26 2}
    (hT : T.Local) : (highStar27 c r).homeo ≠ T.homeo :=
  star27_not_local_map _ _ _ _ (highAmp27_small hr hs) hT

theorem highStar27_separate (hr : r ≠ 0) (hw : ω c ≠ 0) {F : Lin25 2} (hF : Column27 F)
    (m : Fin 2) :
    ∀ᶠ n in atTop, (highStar27 c r).generator ω levels25 drive23 h l 0 m
      (atom25 (start25 0)) (highSpokes27.leaf n) ≠
      F 0 m (atom25 (start25 0)) (highSpokes27.leaf n) := by
  filter_upwards [(hF 0 m _ (atom27_sparse (start25 0))).off highSpokes27] with n hn
  rw [hn]
  exact highStar27_nonzero c ω h l m hr hw n

theorem highStar27_not_sparse (hr : r ≠ 0) (hw : ω c ≠ 0) :
    ¬Column27 ((highStar27 c r).generator ω levels25 drive23 h l) := by
  intro hf
  obtain ⟨_,he⟩ := (highStar27_separate c ω h l hr hw hf 0).exists
  exact he rfl

theorem highStar27_generator_not_finite (hr : r ≠ 0) (hw : ω c ≠ 0)
    (A : ℕ → ℝ) (H L : ℝ) (Ω : Frequency 2) (ls : List (Link25 2)) :
    (highStar27 c r).generator ω levels25 drive23 h l ≠ generator25 ls Ω A drive23 H L := by
  intro e
  apply highStar27_not_sparse c ω h l hr hw
  rw [e]
  exact generator27_sparse A H L Ω ls

theorem highStar27_generator_not_local (hr : r ≠ 0) (hw : ω c ≠ 0)
    (A : ℕ → ℝ) (H L : ℝ) (Ω : Frequency 2) {T : Train26 2} (hT : T.Local) :
    (highStar27 c r).generator ω levels25 drive23 h l ≠ T.generator Ω A drive23 H L := by
  intro e
  apply highStar27_not_sparse c ω h l hr hw
  rw [e]
  exact hT.column27 Ω (source27_sparse A H L)

theorem levelStar27_separate (a : ℕ → ℝ) (ha : Summable fun n => |a n|)
    (he : ∀ᶠ n in atTop, a n ≠ 0) (hw : ω c ≠ 0) {F : Lin25 2} (hF : Column27 F)
    (m : Fin 2) :
    ∀ᶠ n in atTop, (star27 levelSpokes27 c a ha).generator ω levels25 drive23 h l 0 m
      (atom25 (start25 0)) (stop25 n) ≠ F 0 m (atom25 (start25 0)) (stop25 n) := by
  filter_upwards [(hF 0 m _ (atom27_sparse (start25 0))).off levelSpokes27,he] with n hn en
  change F _ _ _ (stop25 n) = 0 at hn
  rw [hn,levelStar27_entry]
  exact div_ne_zero (symbol_ne_zero (abs_pos.mpr (mul_ne_zero en hw)) le_rfl) (by norm_num)

end TwoAngles
end KAMDrift.MatrixNF
end

/-! Two physical observation times, common to all leaves and both
channels, read the whole signed sequence with opposite signs. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} (S : Spokes27) (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)

theorem star27_sample (ω b : Frequency d) (hb : Real.sin (b c) = 0)
    (x : Space25) (v : ℕ → ℂ) (n : ℕ) :
    (star27 S c a ha).front (base25 b) n x = x ∧
    (star27 S c a ha).jet ω (base25 b) x v n =
      (star27 S c a ha).jet (Real.cos (b c) • ω) (base25 0) x v n := by
  have hp (n : ℕ) : ((star27 S c a ha).link n).phase.val (base25 b) = 1 := by
    simp [star27,ripple25,base25,hb]
  have hz (n : ℕ) : ((star27 S c a ha).link n).phase.val (base25 0) = 1 := by
    simp [star27,ripple25,base25]
  have hr (n : ℕ) : ((star27 S c a ha).link n).coeff ω (base25 b) =
      ((star27 S c a ha).link n).coeff (Real.cos (b c) • ω) (base25 0) := by
    simp [star27,ripple25,base25,Link25.coeff,smul_eq_mul]
    ring_nf
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    constructor
    · rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply,hp,Circle.coe_one,
        Mask25.one,ih.1]
    simp only [Train26.jet,hp,hz,hr,ih.1,ih.2,star27_front_zero]

theorem star27_column_at (ω b : Frequency d) (hb : Real.sin (b c) = 0)
    (G : Lin25 d) (m : Fin 2) (n : ℕ) :
    (star27 S c a ha).change ω G b m (atom25 (start25 0)) (S.leaf n) =
      G b m (atom25 (start25 0)) (S.leaf n) +
        symbol (a n * (Real.cos (b c) * ω c)) / 2 := by
  let x := atom25 (start25 0)
  let T := star27 S c a ha
  have hj := star27_sample S c a ha ω b hb x (G b m x)
  have ht : T.top (base25 b) x = x := by
    refine tendsto_nhds_unique (T.front_apply_lim (base25 b) x) (tendsto_const_nhds.congr' ?_)
    exact Eventually.of_forall fun i => (hj i).1.symm
  have hu := T.bottom_top (base25 b) x
  rw [ht] at hu
  have hv : T.velocity ω (base25 b) x (G b m x) =
      T.velocity (Real.cos (b c) • ω) (base25 0) x (G b m x) := by
    funext k
    unfold Train26.velocity
    simp only [T,funext (fun i => (hj i).2)]
  change T.velocity ω (base25 b) (T.bottom (base25 b) x)
    (G b m (T.bottom (base25 b) x)) (S.leaf n) = _
  rw [hu,hv]
  dsimp only [T]
  rw [star27_velocity,avg25]
  unfold x atom25
  rw [lp.single_apply_ne _ _ _ (S.sep n).symm,lp.single_apply_self,Pi.smul_apply,smul_eq_mul]
  ring

namespace TwoAngles

theorem highStar27_at (c : Fin 2) (ω b : Frequency 2) (hb : Real.sin (b c) = 0)
    (r h l : ℝ) (m : Fin 2) (n : ℕ) :
    (highStar27 c r).generator ω levels25 drive23 h l b m (atom25 (start25 0))
       (highSpokes27.leaf n) = symbol (highAmp27 r n * (Real.cos (b c) * ω c)) / 2 := by
  have e := star27_column_at highSpokes27 c (highAmp27 r) (highAmp27_sum r) ω b hb
    (source25 levels25 drive23 (blocks25 h l)) m n
  rw [show highSpokes27.leaf n = slot23 1 (Nat.pair (n+1) n) from rfl,
    raw27_zero,zero_add] at e
  exact e

theorem highStar27_timed (c : Fin 2) (ω b : Frequency 2) (hw : ω c ≠ 0) :
    ∃ t₀ t₁ : ℝ, ∀ (r h l : ℝ) (m : Fin 2) (n : ℕ),
      (highStar27 c r).generator ω levels25 drive23 h l (b+t₀ • ω) m
        (atom25 (start25 0)) (highSpokes27.leaf n) = symbol (highAmp27 r n * ω c) / 2 ∧
      (highStar27 c r).generator ω levels25 drive23 h l (b+t₁ • ω) m
        (atom25 (start25 0)) (highSpokes27.leaf n) = -(symbol (highAmp27 r n * ω c) / 2) := by
  let t := fun u : ℝ => (u - b c)/ω c
  have ht (u : ℝ) : (b+t u • ω) c = u := by
    change b c + ((u - b c)/ω c) * ω c = u
    rw [div_mul_cancel₀ _ hw,add_sub_cancel]
  refine ⟨t 0,t Real.pi,fun r h l m n => ?_⟩
  rw [highStar27_at c ω (b+t 0 • ω) (by rw [ht,Real.sin_zero]),
    highStar27_at c ω (b+t Real.pi • ω) (by rw [ht,Real.sin_pi]),ht,ht,
    Real.cos_zero,Real.cos_pi,one_mul,neg_one_mul,mul_neg]
  simp only [symbol,Complex.ofReal_neg]
  exact ⟨trivial,by ring⟩

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMLive.VariationCore -/
section

/-! Subtracting two jets on the same train eliminates any common
unbounded part of the spectrum before estimating the operator norm. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {a b : ℕ → ℝ} {ω ν : Frequency d} {L : Link25 d}
    {C D : Ang25 d → Op26}

theorem Defect27.unique (h : Defect27 L a ω C) (h' : Defect27 L a ω D) : C = D := by
  funext p
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  exact add_left_cancel ((h p x k).symm.trans (h' p x k))

private theorem push_diff27 (M : Mask25) (z r s : ℂ) (x v w : ℕ → ℂ) (k : ℕ) :
    M.push z (r-s) x (v-w) k = M.push z r x v k - M.push z s x w k := by
  cases M <;> simp only [Mask25.push,parPush25,push25,avg25,Pi.sub_apply] <;> ring

private theorem free_diff27 (a b : ℕ → ℝ) (x : Space25) :
    free27 (a-b) x = free27 a x - free27 b x := by
  funext k
  simp only [free27,Pi.sub_apply,symbol,Complex.ofReal_sub]
  ring

theorem Defect27.sub_ripple (h : Defect27 L a ω C) (h' : Defect27 L b ν D)
    {c : Fin d} {u : ℝ} (hp : L.phase = ripple25 c u) :
    Defect27 L (a-b) (ω-ν) (C-D) := by
  intro p x k
  have hc : L.coeff (ω-ν) p = L.coeff ω p - L.coeff ν p := by
    simp only [Link25.coeff,hp,ripple25,Pi.sub_apply,symbol,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  rw [hc,sub_mul,free_diff27,push_diff27,h p x k,h' p x k,free_diff27]
  change _ = (free27 a (L.act p x) k - free27 b (L.act p x) k) + (C p x k - D p x k)
  abel

theorem Defect27.diff_bound (h : Defect27 L a ω C) (h' : Defect27 L b ν D)
    {c : Fin d} {u g : ℝ} (hp : L.phase = ripple25 c u)
    (hg : 0 ≤ g) (hgap : Gap27 L.mask (a-b) g) (p : Ang25 d) :
    ‖C p - D p‖ ≤ g/2 * ‖(L.phase.val p : ℂ)-1‖ + |u| * ‖ω-ν‖ := by
  have hrate := ripple27_rate c u (ω-ν)
  obtain ⟨E,he,_,hb⟩ := defect27_exists L (a-b) (ω-ν) g hg hgap
    (by rw [hp]; exact hrate.1)
  rw [he.unique (h.sub_ripple h' hp)] at hb
  exact (hb p).trans (add_le_add le_rfl (by rw [hp]; exact hrate.2 p))

end KAMDrift.MatrixNF

end
end

/- KAMLive.Variation -/
section

/-! Bounds on the same physical Hilbert space for two different spectra
and frequencies. The choices of controls can be completely independent. -/
noncomputable section
namespace KAMDrift.MatrixNF.Control27
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {T : Train26 d} {a b : ℕ → ℝ} {ω ν : Frequency d}
    (H : Control27 T a ω) (K : Control27 T b ν)

theorem rem_diff (p : Ang25 d) (S S' : Op26) {v : ℕ → ℝ}
    (hv : Summable v) (h : ∀ n, ‖H.C n p - K.C n p‖ ≤ v n) :
    ‖H.remainder p S - K.remainder p S'‖ ≤ ‖S-S'‖ + ∑' n, v n := by
  have ht : ‖H.total p - K.total p‖ ≤ ∑' n, v n := by
    have h₁ := Summable.of_norm_bounded H.summable (fun i => H.increment_le i p)
    have h₂ := Summable.of_norm_bounded K.summable (fun i => K.increment_le i p)
    unfold total
    rw [← h₁.tsum_sub h₂]
    refine tsum_of_norm_bounded hv.hasSum (fun n => ?_)
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (h n)) fun x => ?_
    simp only [sub_apply,increment,ContinuousLinearMap.comp_apply,← map_sub,T.back_norm]
    exact ((H.C n p - K.C n p).le_of_opNorm_le (h n) (T.front p n x)).trans_eq
      (by rw [T.front_norm])
  have hb : ‖(S + H.total p) - (S' + K.total p)‖ ≤ ‖S-S'‖ + ∑' n, v n := by
    rw [add_sub_add_comm]
    exact norm_add_le_of_le le_rfl ht
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hb) fun x => ?_
  simp only [sub_apply,remainder,ContinuousLinearMap.comp_apply,← map_sub,T.top_norm]
  exact (((S + H.total p) - (S' + K.total p)).le_of_opNorm_le hb (T.bottom p x)).trans_eq
    (by rw [T.bottom_norm])

theorem rem_gap_lip (p : Ang25 d) (S S' : Op26) (c : ℕ → Fin d) (u : ℕ → ℝ)
    (hp : ∀ n, (T.link n).phase = ripple25 (c n) (u n)) (hu : Summable fun n => |u n|)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (hgap : ∀ n, Gap27 (T.link n).mask (a-b) (g n))
    (hs : Summable fun n => g n / 2 * |u n|) :
    ‖H.remainder p S - K.remainder p S'‖ ≤
      ‖S-S'‖ + ((∑' n, g n / 2 * |u n|) + (∑' n, |u n|) * ‖ω-ν‖) := by
  rw [← tsum_mul_right, ← hs.tsum_add (hu.mul_right ‖ω-ν‖)]
  refine H.rem_diff K p S S' (hs.add (hu.mul_right ‖ω-ν‖)) fun n => ?_
  apply ((H.defect n).diff_bound (K.defect n) (hp n) (hg n) (hgap n) p).trans
  rw [hp n]
  exact add_le_add (mul_le_mul_of_nonneg_left (ripple25_small _ _ p)
    (div_nonneg (hg n) zero_le_two)) le_rfl

theorem rem_lip (K' : Control27 T a ν) (p : Ang25 d) (S S' : Op26)
    (c : ℕ → Fin d) (u : ℕ → ℝ) (hp : ∀ n, (T.link n).phase = ripple25 (c n) (u n))
    (hu : Summable fun n => |u n|) :
    ‖H.remainder p S - K'.remainder p S'‖ ≤ ‖S-S'‖ + (∑' n, |u n|) * ‖ω-ν‖ := by
  have hg (n : ℕ) : Gap27 (T.link n).mask (a-a) 0 := by
    cases (T.link n).mask <;> simp [Gap27]
  simpa only [zero_div,zero_mul,tsum_zero,zero_add] using
    H.rem_gap_lip K' p S S' c u hp hu (fun _ => 0) (fun _ => le_rfl) hg
      (by simp)

end KAMDrift.MatrixNF.Control27

end
end

/- KAMLive.VariationSeed -/
section

/-! Frequency variation for the KAM input, after arbitrary relabelling. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {T : Train26 d} {ω ν : Frequency d}
  {ρ M r : ℝ} {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ}
  {F : Frequency d → MatrixData d}

theorem Seed19.rem_lip27 (h : Seed19 Ω A F ρ M r) (hr : 0 < ρ)
    (hw : ω ∈ Ω) (hv : ν ∈ Ω) (φ : ℕ → ℕ)
    (H : Control27 T (A ω ∘ φ) ω) (K : Control27 T (A ν ∘ φ) ν)
    (c : ℕ → Fin d) (u : ℕ → ℝ) (hp : ∀ n, (T.link n).phase = ripple25 (c n) (u n))
    (hu : Summable fun n => |u n|) (B : Fin 2 → Op26) (b : Frequency d) (m : Fin 2) :
    ‖H.remainder (base25 b) (boundedPart25 (synth (twin23 ∘ F ω)) B b m) -
      K.remainder (base25 b) (boundedPart25 (synth (twin23 ∘ F ν)) B b m)‖ ≤
      (2*r + 9/8 * (∑' n, |u n|)) * ‖ω-ν‖ := by
  let g := 1/4 * ‖ω-ν‖
  have hg : 0 ≤ g := by unfold g; positivity
  let a := (A ω ∘ φ) - (A ν ∘ φ)
  have hdiff (i j : ℕ) : |a i - a j| ≤ g :=
    (abs_sub _ _).trans ((add_le_add (h.slow ω hw ν hv (φ i)) (h.slow ω hw ν hv (φ j))).trans_eq
      (by unfold g; ring))
  have hgap (n : ℕ) : Gap27 (T.link n).mask a g := by
    cases (T.link n).mask with
    | pair i j _ => exact hdiff i j
    | bank f _ => exact fun k => hdiff k (f k)
  apply (H.rem_gap_lip K _ _ _ c u hp hu (fun _ => g) (fun _ => hg) hgap (hu.mul_left (g/2))).trans
  apply (add_le_add (h.variation27 hr hw hv B b m) le_rfl).trans_eq
  rw [tsum_mul_left]
  unfold g
  ring

end KAMDrift.MatrixNF

end
end
