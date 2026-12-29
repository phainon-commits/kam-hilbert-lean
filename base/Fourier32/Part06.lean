import Fourier32.Part05

/- KAMFourier.Example -/
section

/-! A mixed ladder with positive and negative entries. Every layer has
a new mode. Its exact normal weight threshold persists after multiplying
by the cubic spectral gaps of the high spokes. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {r R ρ δ τ : ℝ} {ν ω : Frequency 2}

def tower31 (n : ℕ) : Mode 2 := ![(n : ℤ) + 1,-1]

def amp31 (r R : ℝ) (n : ℕ) : ℝ := r * Real.exp (-R * (n + 2 : ℝ))

theorem tower31_mixed (n : ℕ) : 0 < tower31 n 0 ∧ tower31 n 1 < 0 := by
  simp [tower31]

theorem tower31_injective : Function.Injective tower31 := by
  intro i j he
  simpa [tower31] using congrFun he 0

theorem tower31_length (n : ℕ) : length₁ (tower31 n) = (n : ℝ) + 2 := by
  simp [length₁,Fin.sum_univ_two,tower31,abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  ring

theorem tower31_unbounded : Tendsto (fun n => length₁ (tower31 n)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro n
  rw [tower31_length]
  linarith

theorem tower31_mode (ω : Frequency 2) (n : ℕ) :
    mode (tower31 n) ω = (n + 1 : ℝ) * ω 0 - ω 1 := by
  simp [mode,Fin.sum_univ_two,tower31,sub_eq_add_neg]

theorem tower31_divisor (hf : Free18 (Fin.append ν ω) δ τ) (n : ℕ) :
    3 * δ ≤ |mode (tower31 n) ω| * ((n : ℝ)+2)^τ := by
  let k : Mode (2+2) := Fin.append (0 : Mode 2) (tower31 n)
  have hk : k ≠ 0 := by
    intro he
    have hi := congrFun he (Fin.natAdd 2 (1 : Fin 2))
    simp only [k,Fin.append_right,Pi.zero_apply] at hi
    exact (tower31_mixed n).2.ne hi
  have hm : mode k (Fin.append ν ω) = mode (tower31 n) ω := by
    rw [mode_append20]
    simp only [k,Fin.append_left,Fin.append_right,mode,Pi.zero_apply,Int.cast_zero,
      zero_mul,Finset.sum_const_zero,zero_add]
  have hl : length₁ k = length₁ (tower31 n) := by
    rw [length₁,Fin.sum_univ_add]
    simp only [k,Fin.append_left,Fin.append_right,length₁,Pi.zero_apply,Int.cast_zero,
      abs_zero,Finset.sum_const_zero,zero_add]
  simpa only [hm,hl,tower31_length] using hf k hk

theorem tower31_nonzero (hd : 0 < δ) (hf : Free18 (Fin.append ν ω) δ τ) (n : ℕ) :
    mode (tower31 n) ω ≠ 0 := by
  intro he
  have h := tower31_divisor hf n
  rw [he,abs_zero,zero_mul] at h
  linarith

theorem amp31_ne (hr : r ≠ 0) (R : ℝ) (n : ℕ) : amp31 r R n ≠ 0 :=
  mul_ne_zero hr (Real.exp_pos _).ne'

theorem amp31_weight (r R ρ : ℝ) (n : ℕ) :
    |amp31 r R n| * stripWeight ρ (tower31 n) =
      |r| * Real.exp (((n+2 : ℕ) : ℝ) * (ρ-R)) := by
  rw [amp31,abs_mul,Real.abs_exp,stripWeight,tower31_length,mul_assoc,← Real.exp_add]
  push_cast
  ring_nf

theorem amp31_iff (hr : r ≠ 0) : Weighted31 ρ tower31 (amp31 r R) ↔ ρ < R := by
  simp only [Weighted31,amp31_weight,summable_mul_left_iff (abs_ne_zero.mpr hr)]
  change Summable (fun n : ℕ => (fun m : ℕ => Real.exp ((m : ℝ) * (ρ-R))) (n+2)) ↔ _
  refine (summable_nat_add_iff (f := fun m : ℕ => Real.exp ((m : ℝ) * (ρ-R))) 2).trans ?_
  rw [Real.summable_exp_nat_mul_iff,sub_neg]

theorem amp31_weighted (r : ℝ) (h : ρ < R) : Weighted31 ρ tower31 (amp31 r R) := by
  by_cases hr : r = 0
  · simp [Weighted31,amp31,hr]
  exact (amp31_iff hr).mpr h

theorem amp31_sum (r : ℝ) (h : 0 < R) : Summable fun n => |amp31 r R n| :=
  (amp31_weighted r h).plain le_rfl

theorem amp31_gap_weighted (r : ℝ) (h : ρ < R) :
    Summable fun n => |levels25 (start25 0) - levels25 (highSpokes27.leaf n)| *
      |amp31 r R n| * stripWeight ρ (tower31 n) := by
  have hs := (summable_nat_add_iff 2).mpr (Real.summable_pow_mul_exp_neg_nat_mul 3 (sub_pos.mpr h))
  apply (hs.mul_left |r|).of_nonneg_of_le
  · intro n
    unfold stripWeight
    positivity
  intro n
  rw [highGap27_exact,mul_assoc,amp31_weight]
  have he : ((n+2 : ℕ) : ℝ) * (ρ-R) = -(R-ρ) * ((n+2 : ℕ) : ℝ) := by ring
  rw [he,mul_left_comm]
  have hm : highGap27 n ≤ ((n+2 : ℕ) : ℝ)^3 := by
    unfold highGap27
    push_cast
    linarith
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le) (abs_nonneg _)

theorem amp31_gap (r : ℝ) (h : 0 < R) :
    Summable fun n => |levels25 (start25 0) - levels25 (highSpokes27.leaf n)| *
      |amp31 r R n| := by
  simpa only [stripWeight,zero_mul,Real.exp_zero,mul_one] using amp31_gap_weighted r h

theorem amp31_gap_iff (hr : r ≠ 0) :
    (Summable fun n => |levels25 (start25 0) - levels25 (highSpokes27.leaf n)| *
      |amp31 r R n| * stripWeight ρ (tower31 n)) ↔ ρ < R := by
  refine ⟨fun hs => (amp31_iff hr).mp ?_,amp31_gap_weighted r⟩
  apply hs.of_nonneg_of_le
  · intro n
    unfold stripWeight
    positivity
  intro n
  rw [highGap27_exact]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  exact le_mul_of_one_le_left (abs_nonneg _) ((le_add_of_nonneg_left (Nat.cast_nonneg n)).trans
    (highGap27_lower n))

def towerTrain31 (r : ℝ) {R : ℝ} (h : 0 < R) :=
  highSpokes27.mesh31.fourier31 tower31 (amp31 r R) (amp31_sum r h)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMFourier.Generator -/
section

/-! At angle zero the product is the identity, but its velocity need not
vanish. Each newly visited leaf reads exactly its own angular rate, with
no contribution from the other infinitely many factors. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} (S : Spokes27) (w : ℕ → Mode d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)

theorem spoke31_front_zero (x : Space25) (n : ℕ) :
    (S.mesh31.fourier31 w a ha).front (base25 0) n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply,ih]
    change turn25 (start25 0) (S.leaf n) ((ripple31 (w n) (a n)).val (base25 0)) x = x
    simp [ripple31,char31_zero,turn25_one]

theorem spoke31_top_zero (x : Space25) : (S.mesh31.fourier31 w a ha).top (base25 0) x = x := by
  refine tendsto_nhds_unique ((S.mesh31.fourier31 w a ha).front_apply_lim (base25 0) x)
    (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun n => (spoke31_front_zero S w a ha x n).symm

theorem spoke31_bottom_zero (x : Space25) : (S.mesh31.fourier31 w a ha).bottom (base25 0) x = x := by
  have h := (S.mesh31.fourier31 w a ha).bottom_top (base25 0) x
  rw [spoke31_top_zero] at h
  exact h

variable (ω : Frequency d) (x : Space25) (v : ℕ → ℂ)

theorem spoke31_next (n k : ℕ) :
    (S.mesh31.fourier31 w a ha).jet ω (base25 0) x v (n+1) k =
    (S.mesh31.fourier31 w a ha).jet ω (base25 0) x v n k +
      symbol (a n * mode (w n) ω) * avg25 (start25 0) (S.leaf n) x * beam25 (start25 0) (S.leaf n) k := by
  rw [Train26.jet,spoke31_front_zero]
  simp [Mesh29.fourier31,Spokes27.mesh31,Mask25.push,push25,Link25.coeff,ripple31,char31_zero]

theorem spoke31_jet (n m : ℕ) :
    (S.mesh31.fourier31 w a ha).jet ω (base25 0) x v m (S.leaf n) =
    v (S.leaf n) + if n < m then symbol (a n * mode (w n) ω) * avg25 (start25 0) (S.leaf n) x else 0 := by
  induction m with
  | zero => simp [Train26.jet]
  | succ m ih =>
    rw [spoke31_next,ih]
    by_cases e : n = m
    · subst m
      simp [beam25_right (S.sep n)]
    have he : n < m+1 ↔ n < m := by omega
    simp only [beam25_off (S.sep n).symm (S.inj.ne e),mul_zero,add_zero,he]

theorem spoke31_velocity (n : ℕ) :
    (S.mesh31.fourier31 w a ha).velocity ω (base25 0) x v (S.leaf n) =
    v (S.leaf n) + symbol (a n * mode (w n) ω) * avg25 (start25 0) (S.leaf n) x := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop n] with m hm
  simp only [spoke31_jet,if_pos hm]

theorem spoke31_change (G : Lin25 d) (m : Fin 2) (n : ℕ) :
    (S.mesh31.fourier31 w a ha).change ω G 0 m x (S.leaf n) =
      G 0 m x (S.leaf n) + symbol (a n * mode (w n) ω) * avg25 (start25 0) (S.leaf n) x := by
  simp only [Train26.change,spoke31_bottom_zero,spoke31_velocity]

theorem spoke31_column (G : Lin25 d) (m : Fin 2) (n : ℕ) :
    (S.mesh31.fourier31 w a ha).change ω G 0 m (atom25 (start25 0)) (S.leaf n) =
      G 0 m (atom25 (start25 0)) (S.leaf n) + symbol (a n * mode (w n) ω) / 2 := by
  rw [spoke31_change,avg25,atom25,lp.single_apply_ne _ _ _ (S.sep n).symm,
    lp.single_apply_self]
  ring


namespace TwoAngles
variable {R r δ : ℝ} {ν ξ : Frequency 2} (b : Frequency 2) (h l : ℝ) (m : Fin 2)

theorem tower31_entry (r : ℝ) (hR : 0 < R) (n : ℕ) :
    (towerTrain31 r hR).generator b levels25 drive23 h l 0 m
      (atom25 (start25 0)) (highSpokes27.leaf n) = symbol (amp31 r R n * mode (tower31 n) b) / 2 := by
  have e := spoke31_column highSpokes27 tower31 (amp31 r R) (amp31_sum r hR) b
    (source25 levels25 drive23 (blocks25 h l)) m n
  rw [show highSpokes27.leaf n = slot23 1 (Nat.pair (n+1) n) from rfl,
    raw27_zero,zero_add] at e
  exact e

theorem tower31_nonzero_entry (hr : r ≠ 0) (hR : 0 < R) (hd : 0 < δ)
    (hf : Free18 (Fin.append ν ξ) δ 6) (n : ℕ) :
    (towerTrain31 r hR).generator ξ levels25 drive23 h l 0 m
      (atom25 (start25 0)) (highSpokes27.leaf n) ≠ 0 := by
  rw [tower31_entry]
  exact div_ne_zero (symbol_ne_zero
    (abs_pos.mpr (mul_ne_zero (amp31_ne hr R n) (tower31_nonzero hd hf n))) le_rfl) (by norm_num)

theorem tower31_sparse_failure (hr : r ≠ 0) (hR : 0 < R) (hd : 0 < δ)
    (hf : Free18 (Fin.append ν ξ) δ 6) :
    ¬Column27 ((towerTrain31 r hR).generator ξ levels25 drive23 h l) := by
  intro ht
  obtain ⟨n,hn⟩ := ((ht 0 0 _ (atom27_sparse (start25 0))).off highSpokes27).exists
  exact tower31_nonzero_entry h l 0 hr hR hd hf n hn

theorem tower31_not_local (hr : r ≠ 0) (hR : 0 < R) (hd : 0 < δ)
    (hf : Free18 (Fin.append ν ξ) δ 6) :
    ¬(towerTrain31 r hR).Local :=
  fun ht => tower31_sparse_failure 0 0 hr hR hd hf (ht.column27 ξ (source27_sparse _ 0 0))

theorem tower31_not_finite (hr : r ≠ 0) (hR : 0 < R) (hd : 0 < δ)
    (hf : Free18 (Fin.append ν ξ) δ 6)
    (A : ℕ → ℝ) (H L : ℝ) (Ω : Frequency 2) (ls : List (Link25 2)) :
    (towerTrain31 r hR).generator ξ levels25 drive23 h l ≠ generator25 ls Ω A drive23 H L := by
  intro e
  apply tower31_sparse_failure h l hr hR hd hf
  rw [e]
  exact generator27_sparse A H L Ω ls

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Cross -/
section

/-! Noncommuting layers at a common crest despite the unbounded degrees. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

def crest31 : Ang25 2 := base25 ![0,-(Real.pi/2)]

theorem tower31_crest (n : ℕ) : (char31 (tower31 n) crest31 : ℂ).im = 1 := by
  rw [crest31,char31_base,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,tower31_mode]
  simp

variable {R r : ℝ} (hR : 0 < R)

theorem tower31_step (r : ℝ) (n : ℕ) :
    (towerTrain31 r hR).stepOp crest31 n =
      (star27 highSpokes27 (0 : Fin 2) (amp31 r R) (amp31_sum r hR)).stepOp (crest26 2) n := by
  apply ContinuousLinearMap.ext
  intro x
  rw [star27_step,Train26.stepOp,Mask25.clm_apply]
  change turn25 (start25 0) (highSpokes27.leaf n)
    (Circle.exp (amp31 r R n * (char31 (tower31 n) crest31 : ℂ).im)) x = _
  rw [tower31_crest,mul_one]

theorem tower31_noncommute (hr : 0 < r) (hs : r < Real.pi) {i j : ℕ} (hij : i ≠ j) :
    ¬Commute ((towerTrain31 r hR).stepOp crest31 i)
      ((towerTrain31 r hR).stepOp crest31 j) := by
  rw [tower31_step,tower31_step]
  apply star27_noncommute _ _ _ _ _ hij
  intro n
  have he : 0 < (n:ℝ)+2 := by positivity
  exact ⟨mul_pos hr (Real.exp_pos _),(mul_le_of_le_one_right hr.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) he.le))).trans_lt hs⟩

theorem tower31_regular (r : ℝ) (ω : Frequency 2) :
    Regular28 (towerTrain31 r hR) levels25 ω :=
  (highSpokes27.mesh31.tame31 levels25 tower31 (amp31 r R) (amp31_sum r hR) ω
    ((amp31_weighted r (half_lt_self hR)).first (half_pos hR)) (amp31_gap r hR)).regular28

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMFourier.Slow -/
section

/-! Logarithmic growth of the mixed mode allows the old harmonic
gap-weighted example to retain a nonzero, exact normal strip width. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

def slow31 (n : ℕ) : Mode 2 := tower31 ⌊Real.log ((n:ℝ)+1)⌋₊

theorem slow31_mixed (n : ℕ) : 0 < slow31 n 0 ∧ slow31 n 1 < 0 :=
  tower31_mixed _

theorem slow31_crest (n : ℕ) : (char31 (slow31 n) crest31 : ℂ).im = 1 :=
  tower31_crest _

theorem slow31_nonzero {ν ω : Frequency 2} {δ τ : ℝ}
    (hd : 0 < δ) (hf : Free18 (Fin.append ν ω) δ τ) (n : ℕ) :
    mode (slow31 n) ω ≠ 0 :=
  tower31_nonzero hd hf _

theorem slow31_length (n : ℕ) :
    Real.log ((n:ℝ)+1) + 1 ≤ length₁ (slow31 n) ∧
    length₁ (slow31 n) ≤ Real.log ((n:ℝ)+1) + 2 := by
  rw [slow31,tower31_length]
  have hl := Nat.lt_floor_add_one (Real.log ((n:ℝ)+1))
  have hu := Nat.floor_le (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) n)))
  constructor <;> linarith

theorem slow31_unbounded : Tendsto (fun n => length₁ (slow31 n)) atTop atTop := by
  have hx : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans
    (slow31_length n).1) (Real.tendsto_log_atTop.comp hx)

theorem slow31_exponent (r ρ : ℝ) (n : ℕ) :
    |midAmp28 r n| * ((n:ℝ)+1)^ρ = |powerAmp28 r (1-ρ) n| := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hx := Real.rpow_pos_of_pos hn ρ
  rw [midAmp28,powerAmp28,Real.rpow_sub hn,Real.rpow_one,abs_div,abs_div,abs_div,abs_div,
    abs_div,abs_of_pos hn,abs_of_pos hx,div_div_eq_mul_div]
  ring

variable {r ρ : ℝ}

theorem slow31_bounds (r : ℝ) (hp : 0 ≤ ρ) (n : ℕ) :
    |powerAmp28 r (1-ρ) n| ≤ |midAmp28 r n| * stripWeight ρ (slow31 n) ∧
    |midAmp28 r n| * stripWeight ρ (slow31 n) ≤
      |powerAmp28 r (1-ρ) n| * Real.exp (2*ρ) := by
  rw [← slow31_exponent,stripWeight,mul_assoc,Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ)+1),
    ← Real.exp_add]
  have hl := mul_le_mul_of_nonneg_right (slow31_length n).1 hp
  have hu := mul_le_mul_of_nonneg_right (slow31_length n).2 hp
  constructor <;> apply mul_le_mul_of_nonneg_left _ (abs_nonneg _) <;>
    apply Real.exp_le_exp.mpr <;> linarith

theorem slow31_weighted (r : ℝ) (hρ : ρ < 3) :
    Weighted31 ρ slow31 (midAmp28 r) := by
  have hp : 0 ≤ max ρ 0 := le_max_right _ _
  have hs : max ρ 0 < 3 := max_lt hρ (by norm_num)
  apply Weighted31.mono _ (le_max_left ρ 0)
  exact ((powerAmp28_sum r (show -2 < 1 - max ρ 0 by linarith)).mul_right _).of_nonneg_of_le
    (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (fun n => (slow31_bounds r hp n).2)

theorem slow31_iff (hr : r ≠ 0) :
    Weighted31 ρ slow31 (midAmp28 r) ↔ ρ < 3 := by
  refine ⟨fun hw => lt_of_not_ge fun h => ?_,slow31_weighted r⟩
  have hs := (hw.mono h).summable.of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun n => (slow31_bounds r (show 0 ≤ (3:ℝ) by norm_num) n).1)
  have hbad := (powerAmp28_sum_iff hr _).mp hs
  norm_num at hbad

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMFourier.Average -/
section

/-! Symmetric translations remove one cosine, even in the resonant case. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

theorem quarter31 {v : Mode d} (h : v ≠ 0) :
    ∃ y : Frequency d, 2 * mode v y = Real.pi/2 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  have hn : (v j : ℝ) ≠ 0 := by exact_mod_cast (show v j ≠ 0 from hj)
  refine ⟨Pi.single j (Real.pi / (4 * (v j : ℝ))),?_⟩
  unfold mode
  rw [Finset.sum_eq_single j,Pi.single_eq_same]
  · field_simp
    norm_num
  · intro i _ he
    rw [Pi.single_eq_of_ne he,mul_zero]
  · simp

theorem cos31_pair (v : Mode d) (x y : Frequency d) :
    Real.cos (2 * mode v (x+y)) + Real.cos (2 * mode v (x-y)) =
    2 * Real.cos (2 * mode v x) * Real.cos (2 * mode v y) := by
  have hp : mode v (x+y) = mode v x + mode v y := by
    simp only [mode,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  have hm : mode v (x-y) = mode v x - mode v y := by
    simp only [mode,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  rw [hp,hm,mul_add,mul_sub,Real.cos_add,Real.cos_sub]
  ring

theorem cos31_min {ι : Type} (s : Finset ι) (v : ι → Mode d)
    (h : ∀ i ∈ s, v i ≠ 0) (w : ι → ℝ) :
    ∃ x : Frequency d, ∑ i ∈ s, w i * Real.cos (2 * mode (v i) x) ≤ 0 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy⟩ := quarter31 (h i (Finset.mem_insert_self ..))
    obtain ⟨x,hx⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j => w j * Real.cos (2 * mode (v j) y))
    let f (b : Frequency d) (j : ι) := w j * Real.cos (2 * mode (v j) b)
    have he : (∑ j ∈ insert i s, f (x+y) j) + (∑ j ∈ insert i s, f (x-y) j) ≤ 0 := by
      rw [← Finset.sum_add_distrib,Finset.sum_insert hi]
      simp only [f,← mul_add,cos31_pair,hy,Real.cos_pi_div_two,mul_zero,zero_add]
      apply le_trans _ (mul_nonpos_of_nonneg_of_nonpos zero_le_two hx)
      rw [Finset.mul_sum]
      exact le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)
    by_cases hp : ∑ j ∈ insert i s, f (x+y) j ≤ 0
    · exact ⟨x+y,hp⟩
    exact ⟨x-y,le_of_add_le_of_nonneg_right he (not_le.mp hp).le⟩

theorem sin31_energy (s : Finset ℕ) (k : ℕ → Mode d) (h : ∀ i ∈ s, k i ≠ 0)
    (w : ℕ → ℝ) :
    ∃ x : Frequency d, (∑ i ∈ s, (w i)^2) ≤
      2 * ∑ i ∈ s, (w i * Real.sin (mode (k i) x))^2 := by
  obtain ⟨x,hx⟩ := cos31_min s k h (fun i => (w i)^2)
  refine ⟨x,?_⟩
  have he : (∑ i ∈ s, w i ^ 2 * Real.cos (2 * mode (k i) x)) =
      (∑ i ∈ s, w i ^ 2) - 2 * ∑ i ∈ s, (w i * Real.sin (mode (k i) x))^2 := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.cos_two_mul']
    linear_combination (w i)^2 * Real.sin_sq_add_cos_sq (mode (k i) x)
  exact sub_nonpos.mp (he ▸ hx)

end KAMDrift.MatrixNF

end
end

/- KAMFourier.Square -/
section

/-! A sharp criterion on simple edges for arbitrary nonzero integer modes.
The testing angle may depend on the interval, never on a conjectured crest. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ)
  {H : Finset ℕ} {L : ℕ} (hh : M.Centres H)
include hh

theorem energy31_le (hl : M.Multiplicity L) (s : Finset ℕ) (p : Ang25 d) :
    ‖∑ i ∈ s, M.term a (at31 k u p) i‖^2 ≤ L * ∑ i ∈ s, (M.weight a u i)^2 := by
  refine (M.term_sum_sq_le a _ hh hl s).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _))
  rw [← sq_abs,← sq_abs (M.weight a u i)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [weight,weight,abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (at31_le k u p i) (abs_nonneg _)

theorem energy31_ge (hl : M.Multiplicity 1) (s : Finset ℕ) (hk : ∀ i ∈ s, k i ≠ 0) :
    ∃ p, (∑ i ∈ s, (M.weight a u i)^2) ≤
      2 * (H.card * ‖∑ i ∈ s, M.term a (at31 k u p) i‖^2) := by
  obtain ⟨x,hx⟩ := sin31_energy s k hk (M.weight a u)
  refine ⟨base25 x,hx.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)⟩
  simpa only [weight,at31_base,mul_assoc] using M.simple_lower a (at31 k u (base25 x)) hh hl s

theorem signed31_of_square (hl : M.Multiplicity L)
    (hs : Summable fun n => (M.weight a u n)^2) : M.Signed31 a k u := by
  intro ε he
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hs.mul_left (L:ℝ)).hasSum.tendsto_sum_nat.cauchySeq
    (ε^2) (pow_pos he 2)
  refine ⟨N,fun n hn m hm p => ?_⟩
  apply le_of_sq_le_sq _ he.le
  apply (M.energy31_le a k u hh hl _ p).trans
  have hi := hN m (hn.trans hm) n hn
  rw [Real.dist_eq,← Finset.sum_Ico_eq_sub _ hm,← Finset.mul_sum] at hi
  exact (le_abs_self _).trans hi.le

theorem square31_iff (hl : M.Multiplicity 1) (hk : ∀ i, k i ≠ 0) :
    M.Signed31 a k u ↔ Summable (fun i => (M.weight a u i)^2) := by
  refine ⟨fun hs => ?_,M.signed31_of_square a k u hh hl⟩
  by_contra hn
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => sq_nonneg (M.weight a u i))).mp hn
  obtain ⟨N,hN⟩ := hs 1 zero_lt_one
  obtain ⟨m,hm,hb⟩ := ((eventually_ge_atTop N).and (ht.eventually (eventually_gt_atTop
    (2*(H.card:ℝ) + ∑ i ∈ Finset.range N, (M.weight a u i)^2)))).exists
  obtain ⟨p,hp⟩ := M.energy31_ge a k u hh hl (Finset.Ico N m) (fun i _ => hk i)
  have h := hp.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hN N le_rfl m hm p) 2) (Nat.cast_nonneg _)) zero_le_two)
  rw [Finset.sum_Ico_eq_sub _ hm,one_pow,mul_one] at h
  exact (not_lt.mpr (sub_le_iff_le_add.mp h)) hb

end Mesh29

theorem Spokes27.square31_iff (S : Spokes27) (a : ℕ → ℝ) (k : ℕ → Mode d)
    (u : ℕ → ℝ) (hk : ∀ i, k i ≠ 0) :
    S.mesh31.Signed31 a k u ↔ Square28 S a u := by
  have hc : S.mesh31.Centres {start25 0} :=
    ⟨fun _ => Finset.mem_singleton_self _,fun n he => S.sep n (Finset.mem_singleton.mp he).symm⟩
  have hl : S.mesh31.Multiplicity 1 := S.mesh31.multiplicity_one
    (fun _ _ he => S.inj (congrArg Prod.snd he))
  rw [S.mesh31.square31_iff a k u hc hl hk]
  simp only [Mesh29.weight,mesh31,Square28,← abs_mul,sq_abs]

end KAMDrift.MatrixNF

end
end

/- KAMFourier.Sharp -/
section

/-! The normal majorant hypothesis is sharp for the prescribed sequence
of layers. Evaluate the entire extension along both imaginary polar rays,
then let the radius increase to the full open strip width. Uniqueness
from the real slice means no different extension can lower this price. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ : ℝ}

/-- Along an imaginary ray the scalar multiplier is positive real. -/
theorem ext31_ray (k : Mode d) (u t : ℝ) :
    ext31 k u ((-(t:ℂ) * Complex.I) • lift (polarity k)) =
      (Real.exp (u * Real.sinh (t * length₁ k)) : ℂ) := by
  have e : (∑ j, (k j : ℂ) * ((-(t:ℂ) * Complex.I) • lift (polarity k)) j) =
      -((t * length₁ k : ℝ) : ℂ) * Complex.I := by
    rw [← mode_polarity,mode,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum,
      ← Finset.sum_neg_distrib,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul,lift,Complex.ofReal_mul,Complex.ofReal_intCast]
    ring
  rw [ext31,e,Complex.sin_mul_I,Complex.sinh_neg,← Complex.ofReal_sinh,Complex.ofReal_exp,
    Complex.ofReal_mul]
  congr 1
  rw [mul_assoc,mul_assoc,Complex.I_mul_I,mul_neg_one,neg_neg]

theorem ext31_cost {k : Mode d} {u B : ℝ}
    (hb : ∀ z ∈ strip d ρ, ‖ext31 k u z - 1‖ ≤ B)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < ρ) :
    |u| * Real.sinh (r * length₁ k) ≤ B := by
  have h (t : ℝ) (ht : (-(t:ℂ) * Complex.I) • lift (polarity k) ∈ strip d ρ) :
      u * Real.sinh (t * length₁ k) ≤ B := by
    have H := (norm_sub_norm_le _ _).trans (hb _ ht)
    rw [ext31_ray,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_one] at H
    exact (le_sub_iff_add_le.mpr (Real.add_one_le_exp _)).trans H
  have hp := move_inside hr hr' k
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    exact h _ hp
  have hn : (-((-r:ℝ):ℂ) * Complex.I) • lift (polarity k) ∈ strip d ρ := by
    rw [Complex.ofReal_neg,neg_neg,show (r:ℂ) * Complex.I = -(-(r:ℂ) * Complex.I) by ring,
      neg_smul]
    intro j
    rw [Pi.neg_apply, Complex.neg_im, abs_neg]
    exact hp j
  have H := h (-r) hn
  rw [neg_mul, Real.sinh_neg, mul_neg] at H
  rwa [abs_of_nonpos hu, neg_mul]

theorem ext31_weight {k : Mode d} {u B : ℝ} (hρ : 0 < ρ)
    (hb : ∀ z ∈ strip d ρ, ‖ext31 k u z - 1‖ ≤ B) :
    |u| * stripWeight ρ k ≤ |u| + 2*B := by
  have hlim : Tendsto (fun r => |u| * Real.sinh (r * length₁ k)) (𝓝[<] ρ)
      (𝓝 (|u| * Real.sinh (ρ * length₁ k))) :=
    (show Continuous (fun r : ℝ => |u| * Real.sinh (r * length₁ k)) by
      fun_prop).continuousWithinAt
  have hh : |u| * Real.sinh (ρ * length₁ k) ≤ B := by
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hρ)]
      with r hr hr0
    exact ext31_cost hb (show (0:ℝ) < r from hr0).le hr
  have hn : Real.exp (-(ρ * length₁ k)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hρ.le (length31_nonneg k)))
  rw [Real.sinh_eq] at hh
  unfold stripWeight
  linarith only [hh, mul_le_of_le_one_right (abs_nonneg u) hn]

theorem Train26.weighted31 {T : Train26 d} (hT : T.OnStrip ρ)
    (hρ : 0 < ρ) (k : ℕ → Mode d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)
    (hp : ∀ n, (T.link n).phase = ripple31 (k n) (u n)) :
    Weighted31 ρ k u := by
  obtain ⟨F,B,hB,hF,he,hb⟩ := hT
  refine (hu.add (hB.mul_left 2)).of_nonneg_of_le
    (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) ?_
  intro n
  refine ext31_weight hρ ?_
  have hi : Set.EqOn (ext31 (k n) (u n)) (F n) (strip d ρ) := by
    apply polystrip_identity ((ext31_smooth _ _).differentiable (by simp)).differentiableOn
      ((hF n).differentiable (by simp)).differentiableOn
    intro b
    rw [ext31_real, he n b, hp n]
  intro z hz
  rw [hi hz]
  exact hb n z hz

theorem Train26.onStrip31_iff {T : Train26 d} (hρ : 0 < ρ)
    (k : ℕ → Mode d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)
    (hp : ∀ n, (T.link n).phase = ripple31 (k n) (u n)) :
    T.OnStrip ρ ↔ Weighted31 ρ k u :=
  ⟨fun hT => Train26.weighted31 hT hρ k u hu hp, fun hw => T.onStrip31 hw hp⟩

end KAMDrift.MatrixNF

end
end

/- KAMFourier.Critical -/
section

/-! Unbounded mixed modes at the harmonic threshold. At one phase the
transported series is unconditionally summable but not absolutely summable. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {r ρ : ℝ}

def slowTrain31 (r : ℝ) :=
  highSpokes27.mesh31.fourier31 slow31 (midAmp28 r) (midAmp28_sum r)

theorem slow31_signed (r : ℝ) :
    highSpokes27.mesh31.Signed31 levels25 slow31 (midAmp28 r) := by
  apply (highSpokes27.square31_iff _ _ _ (fun i he => (slow31_mixed i).1.ne'
    (congrFun he 0))).mpr
  exact midAmp28_square r

theorem slow31_onStrip (hr : r ≠ 0) (hρ : 0 < ρ) :
    (slowTrain31 r).OnStrip ρ ↔ ρ < 3 :=
  (Train26.onStrip31_iff hρ slow31 (midAmp28 r) (midAmp28_sum r) (fun _ => rfl)).trans
    (slow31_iff hr)

theorem slow31_classification (hr : r ≠ 0) (ω : Frequency 2)
    (C : ℕ → Ang25 2 → Op26)
    (hc : ∀ n, Defect27 ((slowTrain31 r).link n) levels25 ω (C n)) :
    (∀ p, Summable (fun i => routed28 (slowTrain31 r) C i p)) ∧
    ¬Summable (fun i => ‖routed28 (slowTrain31 r) C i crest31‖) := by
  have hv := (slow31_weighted r (show (1:ℝ) < 3 by norm_num)).first zero_lt_one
  have hh : highSpokes27.mesh31.Centres {start25 0} :=
    ⟨fun _ => Finset.mem_singleton_self _,
      fun n he => highSpokes27.sep n (Finset.mem_singleton.mp he).symm⟩
  have hl : highSpokes27.mesh31.Multiplicity 1 := highSpokes27.mesh31.multiplicity_one
    (fun _ _ he => highSpokes27.inj (congrArg Prod.snd he))
  constructor
  · intro p
    apply (highSpokes27.mesh31.summable31 levels25 slow31 _ (midAmp28_sum r) ω hv C hc p).mpr
    apply highSpokes27.mesh31.summable_of_square _ _ hh hl
    apply (midAmp28_square r).of_nonneg_of_le (fun _ => sq_nonneg _)
    intro n
    rw [← sq_abs,Mesh29.weight,abs_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (at31_le slow31 (midAmp28 r) p n) (abs_nonneg _)) 2
  intro ht
  have he := (highSpokes27.mesh31.abs31 levels25 slow31 _ (midAmp28_sum r) ω hv C hc crest31).mp ht
  apply midAmp28_not_abs hr
  simpa only [Mesh29.weight,Spokes27.mesh31,abs_mul,highGap27_exact,at31,slow31_crest,mul_one] using he

theorem slow31_no_control (hr : r ≠ 0) (ω : Frequency 2) :
    ¬Nonempty (Control27 (slowTrain31 r) levels25 ω) := by
  rintro ⟨H⟩
  apply (slow31_classification hr ω H.C H.defect).2
  exact H.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
    rw [routed28,Train26.wrap28_norm]
    exact H.bound i crest31

theorem slow31_entry (r : ℝ) (ω : Frequency 2) (h l : ℝ) (m : Fin 2) (n : ℕ) :
    (slowTrain31 r).generator ω levels25 drive23 h l 0 m (atom25 (start25 0))
      (highSpokes27.leaf n) = symbol (midAmp28 r n * mode (slow31 n) ω) / 2 := by
  have e := spoke31_column highSpokes27 slow31 (midAmp28 r) (midAmp28_sum r) ω
    (source25 levels25 drive23 (blocks25 h l)) m n
  rw [show highSpokes27.leaf n = slot23 1 (Nat.pair (n+1) n) from rfl,
    raw27_zero,zero_add] at e
  exact e

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMFourier.Barrier -/
section

/-! A converse for the actual holomorphic operator product on a star.
A single compact complex ball controls all the scalar entries. Injectivity
of the frequency sequence then permits the lattice counting estimate. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ σ t : ℝ}

theorem ray31_mem (v : Mode d) (t : ℝ) :
    (-(t:ℂ) * Complex.I) • lift (polarity v) ∈ Metric.closedBall (0 : Point d) |t| := by
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro j
  simp only [Pi.smul_apply,smul_eq_mul,lift,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,mul_one,polarity]
  split <;> simp

theorem ext31_ball {v : Mode d} {u B : ℝ}
    (hb : ∀ z ∈ Metric.closedBall (0 : Point d) t, ‖ext31 v u z - 1‖ ≤ B)
    (ht : 0 < t) : |u| * stripWeight t v ≤ |u| + 2*B := by
  have hx (s : ℝ) (hs : |s| = t) : u * Real.sinh (s * length₁ v) ≤ B := by
    have h := ray31_mem v s
    rw [hs] at h
    have H := (norm_sub_norm_le _ _).trans (hb _ h)
    rw [ext31_ray,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_one] at H
    exact (le_sub_iff_add_le.mpr (Real.add_one_le_exp _)).trans H
  have hh : |u| * Real.sinh (t * length₁ v) ≤ B := by
    rcases le_total 0 u with hu|hu
    · rw [abs_of_nonneg hu]
      exact hx _ (abs_of_pos ht)
    have h := hx (-t) (by rw [abs_neg,abs_of_pos ht])
    rw [neg_mul,Real.sinh_neg,mul_neg] at h
    rwa [abs_of_nonpos hu,neg_mul]
  have hn : Real.exp (-(t * length₁ v)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (length31_nonneg v)))
  rw [Real.sinh_eq] at hh
  unfold stripWeight
  linarith only [hh,mul_le_of_le_one_right (abs_nonneg u) hn]

theorem count31 (k : ℕ → Mode d) (hk : Function.Injective k) (h : σ < t) :
    Summable (fun n => Real.exp ((σ-t) * length₁ (k n))) := by
  let ε := min (t-σ) 1
  have he : 0 < ε := lt_min (sub_pos.mpr h) zero_lt_one
  have hl : Summable (fun v : Mode d => Real.exp (-ε * length₁ v)) :=
    summable_of_sum_le (fun _ => (Real.exp_pos _).le) (lattice_exp_sum_le he (min_le_right _ _))
  have hs : σ - t ≤ -ε := by
    linarith only [show ε ≤ t-σ from min_le_left _ _]
  exact (hl.comp_injective hk).of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (length31_nonneg _)))

namespace Spokes27
variable (S : Spokes27) (k : ℕ → Mode d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)

theorem interior31 (h : Train26.Hol ρ (S.mesh31.fourier31 k u hu).top)
    (ht : 0 < t) (ht' : t < ρ) :
    ∃ C : ℝ, ∀ n, |u n| * stripWeight t (k n) ≤ C := by
  obtain ⟨A,ha,he⟩ := h
  have hsub : Metric.closedBall (0 : Point d) t ⊆ strip d ρ := by
    intro z hz j
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact (Complex.abs_im_le_norm _).trans_lt ((norm_le_pi_norm z j).trans_lt (hz.trans_lt ht'))
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Point d) t).exists_bound_of_continuousOn
    (ha.continuousOn.mono hsub)
  refine ⟨(∑' i, |u i|) + 2 * (2 * B + 2),fun n => ?_⟩
  have hn : |u n| ≤ ∑' i, |u i| := hu.le_tsum n (fun _ _ => abs_nonneg _)
  refine le_trans (ext31_ball ?_ ht) (add_le_add_left hn _)
  intro z hz
  have h₁ := S.read31_bound (S.mesh31.fourier31 k u hu) (fun _ => rfl) n ha he
    (k := k) (u := u) (fun _ => rfl) (hsub hz)
  linarith only [h₁,hB z hz]

theorem hol31_iff (hk : Function.Injective k) (hρ : 0 < ρ) :
    Train26.Hol ρ (S.mesh31.fourier31 k u hu).top ↔
      ∀ σ, 0 < σ → σ < ρ → Weighted31 σ k u := by
  constructor
  · intro h s hs hs'
    obtain ⟨v,hv,hv'⟩ := exists_between hs'
    obtain ⟨C,hC⟩ := S.interior31 k u hu h (hs.trans hv) hv'
    apply ((count31 k hk hv).mul_left C).of_nonneg_of_le
    · intro n
      exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    intro n
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC n) (Real.exp_pos ((s-v)*length₁ (k n))).le)
    rw [stripWeight,stripWeight,mul_assoc,← Real.exp_add,
      show v * length₁ (k n) + (s-v)*length₁ (k n) = s * length₁ (k n) by ring]
  intro h
  refine Train26.hol31_glue hρ ?_
  intro s hs hs'
  let T := S.mesh31.fourier31 k u hu
  exact T.hol_of_strip hs (T.onStrip31 (h s hs hs') (fun _ => rfl)) T.top T.front_lim

end Spokes27

namespace TwoAngles
variable {r R : ℝ}

theorem tower31_onStrip_iff (hr : r ≠ 0) (h : 0 < R) (hp : 0 < ρ) :
    (towerTrain31 r h).OnStrip ρ ↔ ρ < R :=
  (Train26.onStrip31_iff hp tower31 (amp31 r R) (amp31_sum r h) (fun _ => rfl)).trans
    (amp31_iff hr)

theorem tower31_hol_iff (hr : r ≠ 0) (h : 0 < R) (hp : 0 < ρ) :
    Train26.Hol ρ (towerTrain31 r h).top ↔ ρ ≤ R := by
  rw [towerTrain31,highSpokes27.hol31_iff _ _ _ tower31_injective hp]
  refine ⟨fun hf => le_of_not_gt fun h' => ?_,fun hs s _ hs' => amp31_weighted r (hs'.trans_le hs)⟩
  exact lt_irrefl R ((amp31_iff hr).mp (hf R h h'))

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Counting -/
section

/-! Subexponential mode counts suffice for the converse. In particular
a fixed bound on multiplicities only costs that factor in the estimate. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d L : ℕ} {ρ σ t : ℝ} {k : ℕ → Mode d} {u : ℕ → ℝ}

def Counts31 (k : ℕ → Mode d) : Prop :=
  ∀ ε : ℝ, 0 < ε → Summable fun n => Real.exp (-ε * length₁ (k n))

def Multiplicity31 (k : ℕ → Mode d) (L : ℕ) : Prop :=
  ∀ (s : Finset ℕ) (v : Mode d), (s.filter (fun i => k i = v)).card ≤ L

theorem Counts31.of_injective (hk : Function.Injective k) : Counts31 k := by
  intro ε hε
  simpa only [zero_sub] using count31 k hk hε

theorem Multiplicity31.bound (h : Multiplicity31 k L) (hσ : 0 < σ) (hs : σ ≤ 1)
    (s : Finset ℕ) : ∑ n ∈ s, Real.exp (-σ * length₁ (k n)) ≤ (L : ℝ) * (3 / σ)^d := by
  let f (n : ℕ) := Real.exp (-σ * length₁ (k n))
  have hg := Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image k) (g := k)
    (fun i hi => Finset.mem_image_of_mem _ hi) f
  refine hg.ge.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lattice_exp_sum_le hσ hs (s.image k))
    (Nat.cast_nonneg L))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have he : ∑ n ∈ s.filter (fun i => k i = v), f n =
      ∑ _n ∈ s.filter (fun i => k i = v), Real.exp (-σ * length₁ v) :=
    Finset.sum_congr rfl fun i hi => by unfold f; rw [(Finset.mem_filter.mp hi).2]
  rw [he,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h s v)) (Real.exp_pos _).le

theorem Multiplicity31.counts (h : Multiplicity31 k L) : Counts31 k := by
  intro ε hε
  have hs := lt_min hε zero_lt_one
  have hl := summable_of_sum_le (fun _ => (Real.exp_pos _).le)
    (h.bound hs (min_le_right _ _))
  exact hl.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) (length31_nonneg _)))

theorem Counts31.weighted (hk : Counts31 k) (h : σ < t) {C : ℝ}
    (hc : ∀ n, |u n| * stripWeight t (k n) ≤ C) : Weighted31 σ k u := by
  apply ((hk (t-σ) (sub_pos.mpr h)).mul_left C).of_nonneg_of_le
  · intro n
    exact mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  intro n
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc n) (Real.exp_pos (-(t-σ)*length₁ (k n))).le)
  rw [stripWeight,stripWeight,mul_assoc,← Real.exp_add,
    show t * length₁ (k n) + -(t-σ)*length₁ (k n) = σ * length₁ (k n) by ring]

theorem Spokes27.hol31_counts (S : Spokes27) (k : ℕ → Mode d) (u : ℕ → ℝ)
    (hu : Summable fun n => |u n|) (hk : Counts31 k) (hρ : 0 < ρ) :
    Train26.Hol ρ (S.mesh31.fourier31 k u hu).top ↔
      ∀ σ, 0 < σ → σ < ρ → Weighted31 σ k u := by
  constructor
  · intro h s hs hs'
    obtain ⟨v,hv,hv'⟩ := exists_between hs'
    obtain ⟨C,hC⟩ := S.interior31 k u hu h (hs.trans hv) hv'
    exact hk.weighted hv hC
  intro h
  refine Train26.hol31_glue hρ ?_
  intro s hs hs'
  let T := S.mesh31.fourier31 k u hu
  exact T.hol_of_strip hs (T.onStrip31 (h s hs hs') (fun _ => rfl)) T.top T.front_lim

end KAMDrift.MatrixNF

end
end

/- KAMFourier.Inverse -/
section

/-! Sharp widths for the inverse follow from the conjugate diagonal on the
real locus. No reordering of the noncommuting factors is involved. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {ρ t : ℝ}

theorem coord31_inner (i : ℕ) (x : Space25) : ⟪atom25 i,x⟫_ℂ = x i := by
  rw [atom25,lp.inner_single_left]
  change x i * star (1:ℂ) = _
  rw [star_one,mul_one]

theorem Train26.inverse31_diag (T : Train26 d) (p : Ang25 d) (i : ℕ) :
    T.bottom p (atom25 i) i = star (T.top p (atom25 i) i) := by
  let U : Space25 →ₗᵢ[ℂ] Space25 := ⟨(T.top p).toLinearMap,T.top_norm p⟩
  rw [← coord31_inner,← coord31_inner i (T.top p (atom25 i)),← U.inner_map_map]
  change ⟪T.top p (atom25 i),T.top p (T.bottom p (atom25 i))⟫_ℂ = _
  rw [T.top_bottom]
  exact (inner_conj_symm _ _).symm

namespace Spokes27
variable (S : Spokes27) (k : ℕ → Mode d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)

theorem inverse31_read (p : Ang25 d) (n : ℕ) :
    (S.mesh31.fourier31 k u hu).bottom p (atom25 (S.leaf n)) (S.leaf n) =
      (1 + ((ripple31 (k n) (-u n)).val p : ℂ)) / 2 := by
  rw [Train26.inverse31_diag,S.read31 _ (fun _ => rfl)]
  change star ((1 + ((ripple31 (k n) (u n)).val p : ℂ)) / 2) = _
  simp only [ripple31,neg_mul,Circle.exp_neg,Circle.coe_inv_eq_conj]
  simp

theorem inverse31_bound {A : Point d → Op26} (ha : DifferentiableOn ℂ A (strip d ρ))
    (he : ∀ b, A (lift b) = (S.mesh31.fourier31 k u hu).bottom (base25 b))
    (n : ℕ) {z : Point d} (hz : z ∈ strip d ρ) :
    ‖ext31 (k n) (-u n) z - 1‖ ≤ 2 * ‖A z‖ + 2 := by
  let x := atom25 (S.leaf n)
  have hd : Differentiable ℂ (ext31 (k n) (-u n)) :=
    (ext31_smooth _ _).differentiable (by simp)
  have ht : Differentiable ℂ (fun w => (1 + ext31 (k n) (-u n) w) / 2) := by
    simp only [div_eq_mul_inv]
    fun_prop
  have hy : A z x (S.leaf n) = (1 + ext31 (k n) (-u n) z) / 2 := by
    refine polystrip_identity (coord31_hol ha _ _) ht.differentiableOn ?_ hz
    intro b
    rw [he,ext31_real]
    exact S.inverse31_read k u hu _ _
  have hb := (lp.norm_apply_le_norm (by norm_num) (A z x) (S.leaf n)).trans ((A z).le_opNorm x)
  rw [show ‖x‖ = 1 from atom25_norm _,mul_one,hy,norm_div,Complex.norm_ofNat] at hb
  rw [show ext31 (k n) (-u n) z - 1 = (1 + ext31 (k n) (-u n) z) - 2 by ring]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_ofNat]
  linarith only [hb]

theorem inverse31_interior (h : Train26.Hol ρ (S.mesh31.fourier31 k u hu).bottom)
    (ht : 0 < t) (ht' : t < ρ) :
    ∃ C : ℝ, ∀ n, |u n| * stripWeight t (k n) ≤ C := by
  obtain ⟨A,ha,he⟩ := h
  have hsub : Metric.closedBall (0 : Point d) t ⊆ strip d ρ := by
    intro z hz j
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact (Complex.abs_im_le_norm _).trans_lt ((norm_le_pi_norm z j).trans_lt (hz.trans_lt ht'))
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Point d) t).exists_bound_of_continuousOn
    (ha.continuousOn.mono hsub)
  refine ⟨(∑' i, |u i|) + 2 * (2 * B + 2),fun n => ?_⟩
  have hn : |u n| ≤ ∑' i, |u i| := hu.le_tsum n (fun _ _ => abs_nonneg _)
  have hb (z : Point d) (hz : z ∈ Metric.closedBall (0 : Point d) t) :
      ‖ext31 (k n) (-u n) z - 1‖ ≤ 2 * B + 2 := by
    have h₁ := S.inverse31_bound k u hu ha he n (hsub hz)
    linarith only [h₁,hB z hz]
  have hx := ext31_ball hb ht
  rw [abs_neg] at hx
  exact hx.trans (add_le_add_left hn _)

theorem inverse31_hol_iff (hk : Counts31 k) (hρ : 0 < ρ) :
    Train26.Hol ρ (S.mesh31.fourier31 k u hu).bottom ↔
      ∀ σ, 0 < σ → σ < ρ → Weighted31 σ k u := by
  constructor
  · intro h s hs hs'
    obtain ⟨v,hv,hv'⟩ := exists_between hs'
    obtain ⟨C,hC⟩ := S.inverse31_interior k u hu h (hs.trans hv) hv'
    exact hk.weighted hv hC
  intro h
  refine Train26.hol31_glue hρ ?_
  intro s hs hs'
  let T := S.mesh31.fourier31 k u hu
  have H := T.jointBump31 hs (h s hs hs') (fun _ => rfl)
  exact ⟨_,H.reverse.differentiableOn (by simp),fun b => (H.slice b).2⟩

theorem inverse31_iff_top (hk : Counts31 k) (hρ : 0 < ρ) :
    Train26.Hol ρ (S.mesh31.fourier31 k u hu).bottom ↔
      Train26.Hol ρ (S.mesh31.fourier31 k u hu).top :=
  (S.inverse31_hol_iff k u hu hk hρ).trans (S.hol31_counts k u hu hk hρ).symm

end Spokes27

namespace TwoAngles
variable {r R : ℝ}

theorem tower31_inverse_iff (hr : r ≠ 0) (h : 0 < R) (hp : 0 < ρ) :
    Train26.Hol ρ (towerTrain31 r h).bottom ↔ ρ ≤ R :=
  (highSpokes27.inverse31_iff_top tower31 (amp31 r R) (amp31_sum r h)
    (Counts31.of_injective tower31_injective) hp).trans (tower31_hol_iff hr h hp)

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Instances -/
section

/-! Exact width at the endpoint and nonabsolute convergence are both
compatible with one common choice of frequencies and initial chart. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

def Family31 (ω ν : Frequency 2) (Ψ : Flows24 2) (Z : Chart24 2) (v : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/2 →
  ∀ (M : Mesh29) (k : ℕ → Mode 2) (u : ℕ → ℝ) (hu : Summable fun n => |u n|),
    Inside31 ρ k u → M.Signed31 levels25 k u →
    Outcome31 (M.fourier31 k u hu) ω ν Ψ Z v ρ

variable {ω ν : Frequency 2} {Ψ : Flows24 2} {Z : Chart24 2} {v δ r R : ℝ}

theorem Family31.tower (f : Family31 ω ν Ψ Z v) (hr : r ≠ 0) (h : 0 < R)
    (hd : 0 < δ) (hf : Free18 (Fin.append ν ω) δ 6) :
    let T := towerTrain31 r h
    Outcome31 T ω ν Ψ Z v (min R (1/2)) ∧
    (∀ s : ℝ, 0 < s → (T.OnStrip s ↔ s < R) ∧ (Train26.Hol s T.top ↔ s ≤ R) ∧
      (Train26.Hol s T.bottom ↔ s ≤ R)) ∧
    ¬ T.Local ∧
    (∀ b l, ¬ Column27 (T.generator ω levels25 drive23 b l) ∧
      ∀ (m : Fin 2) n, T.generator ω levels25 drive23 b l 0 m (atom25 (start25 0))
        (highSpokes27.leaf n) ≠ 0) ∧
    (0 < r → r < Real.pi → ∀ i j, i ≠ j → ¬ Commute (T.stepOp crest31 i) (T.stepOp crest31 j)) := by
  refine ⟨?_,fun s hs => ⟨tower31_onStrip_iff hr h hs,tower31_hol_iff hr h hs,
    tower31_inverse_iff hr h hs⟩,tower31_not_local hr h hd hf,fun b l =>
    ⟨tower31_sparse_failure b l hr h hd hf,fun m n => tower31_nonzero_entry b l m hr h hd hf n⟩,
    fun hp hs _ _ e => tower31_noncommute h hp hs e⟩
  exact f _ (lt_min h (by norm_num)) (min_le_right _ _) highSpokes27.mesh31 tower31
    (amp31 r R) (amp31_sum r h) (fun _ _ hs => amp31_weighted r (lt_min_iff.mp hs).1)
    (highSpokes27.mesh31.signed31_of_mass levels25 tower31 _ (amp31_gap r h))

theorem Family31.slow (f : Family31 ω ν Ψ Z v) (hr : r ≠ 0)
    (hd : 0 < δ) (hf : Free18 (Fin.append ν ω) δ 6) :
    let T := slowTrain31 r
    Outcome31 T ω ν Ψ Z v (1/2) ∧
    (∀ s : ℝ, 0 < s → (T.OnStrip s ↔ s < 3)) ∧
    ¬Nonempty (Control27 T levels25 ω) ∧
    (∀ b l, ¬ Column27 (T.generator ω levels25 drive23 b l)) ∧
    (∀ C : ℕ → Ang25 2 → Op26, (∀ n, Defect27 (T.link n) levels25 ω (C n)) →
      (∀ p, Summable (fun i => routed28 T C i p)) ∧
      ¬Summable (fun i => ‖routed28 T C i crest31‖)) := by
  refine ⟨f _ (by norm_num) le_rfl highSpokes27.mesh31 slow31 _ (midAmp28_sum r)
    (slow31_weighted r (by norm_num)).inside (slow31_signed r),
    fun _ hs => slow31_onStrip hr hs,slow31_no_control hr ω,?_,slow31_classification hr ω⟩
  intro b l ht
  obtain ⟨n,hn⟩ := ((ht 0 0 _ (atom27_sparse (start25 0))).off highSpokes27).exists
  rw [slow31_entry] at hn
  have he : midAmp28 r n ≠ 0 :=
    div_ne_zero (div_ne_zero hr (by positivity)) (highGap27_pos n).ne'
  exact div_ne_zero (symbol_ne_zero
    (abs_pos.mpr (mul_ne_zero he (slow31_nonzero hd hf n))) le_rfl) (by norm_num) hn

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMFourier.Jets -/
section

/-! Higher operator-valued angular derivatives. Divide the entire width loss
equally among the derivatives. The center is strictly inside the smaller
open strip, so no additional width has to be reserved for the last ball. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology Metric KAMGeneral.Band KAMGeneral.Divisor
open scoped ContDiff
variable {d : ℕ} {ρ r σ : ℝ} {z : Point d}

theorem ball31_strip (hz : z ∈ strip d (ρ-r)) : closedBall z r ⊆ strip d ρ := by
  intro w hw
  rw [mem_closedBall,dist_eq_norm] at hw
  simpa only [add_sub_cancel] using strip_shift hz hw

theorem cauchy31 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : Point d → E} {B : ℝ} (hg : ContDiffOn ℂ ∞ g (strip d ρ))
    (hB : 0 ≤ B) (hb : ∀ y ∈ strip d ρ, ‖g y‖ ≤ B)
    (hr : 0 < r) (m : ℕ) (hz : z ∈ strip d (ρ - m*r)) :
    ‖iteratedFDeriv ℂ m g z‖ ≤ B * (r⁻¹)^m := by
  induction m generalizing E ρ B with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using
      hb z (by simpa only [Nat.cast_zero,zero_mul,sub_zero] using hz)
  | succ n ih =>
    have ho := strip_open d ρ
    have sub : strip d (ρ-r) ⊆ strip d ρ :=
      fun y hy => ball31_strip hy (mem_closedBall_self hr.le)
    have hd := (hg.fderiv_of_isOpen ho (m := ∞) (by simp)).mono sub
    have he (y : Point d) (hy : y ∈ strip d (ρ-r)) : ‖fderiv ℂ g y‖ ≤ B/r :=
      KAMGeneral.Ten.hol_derivative_bound ho (hg.differentiableOn (by simp)) hr
        (ball31_strip hy) hB hb
    rw [Nat.cast_succ, show ρ - (n + 1 : ℝ) * r = ρ - r - n*r by ring] at hz
    rw [← norm_iteratedFDeriv_fderiv]
    exact (ih hd (div_nonneg hB hr.le) he hz).trans_eq (by rw [div_eq_mul_inv,pow_succ]; ring)

theorem cauchy31_inner {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : Point d → E} {B : ℝ} (hg : ContDiffOn ℂ ∞ g (strip d ρ))
    (hB : 0 ≤ B) (hb : ∀ y ∈ strip d ρ, ‖g y‖ ≤ B)
    (hσ : σ < ρ) (m : ℕ) (hz : z ∈ strip d σ) :
    ‖iteratedFDeriv ℂ m g z‖ ≤ B * (m / (ρ - σ)) ^ m := by
  by_cases hm : m = 0
  · rw [hm,norm_iteratedFDeriv_zero,pow_zero,mul_one]
    exact hb z fun j => (hz j).trans hσ
  have h : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hr := div_pos (sub_pos.mpr hσ) h
  have he : ρ - m * ((ρ - σ) / m) = σ := by rw [mul_div_cancel₀ _ h.ne',sub_sub_cancel]
  rw [← inv_div]
  exact cauchy31 hg hB hb hr m (he.symm ▸ hz)

def Jets31 (ρ : ℝ) (b : ℕ → ℝ) (P : ℕ → Point d → Op26) (Q : Point d → Op26) : Prop :=
  ∀ σ < ρ, ∀ m : ℕ,
    TendstoUniformlyOn (fun n => iteratedFDeriv ℂ m (P n))
      (iteratedFDeriv ℂ m Q) atTop (strip d σ) ∧
    ∀ z ∈ strip d σ,
      ‖iteratedFDeriv ℂ m Q z‖ ≤ Real.exp (∑' i, b i) * (m / (ρ - σ)) ^ m ∧
      ∀ n, ‖iteratedFDeriv ℂ m (P n) z - iteratedFDeriv ℂ m Q z‖ ≤
        Train26.stripError b n * (m / (ρ - σ)) ^ m

theorem jets31_of_tail {P : ℕ → Point d → Op26} {Q : Point d → Op26} {b : ℕ → ℝ}
    (hp : ∀ n, ContDiff ℂ ∞ (P n)) (hq : ContDiffOn ℂ ∞ Q (strip d ρ))
    (hb : ∀ z ∈ strip d ρ, ‖Q z‖ ≤ Real.exp (∑' i, b i))
    (he : ∀ z ∈ strip d ρ, ∀ n, ‖P n z - Q z‖ ≤ Train26.stripError b n) :
    Jets31 ρ b P Q := by
  intro σ hσ m
  have h (z : Point d) (hz : z ∈ strip d σ) (n : ℕ) :
      ‖iteratedFDeriv ℂ m (P n) z - iteratedFDeriv ℂ m Q z‖ ≤
        Train26.stripError b n * (m / (ρ - σ)) ^ m := by
    have hz' : z ∈ strip d ρ := fun j => (hz j).trans hσ
    have hx := (strip_open d ρ).mem_nhds hz'
    have hp' : ContDiffAt ℂ m (P n) z := ((contDiff_infty.mp (hp n)) m).contDiffAt
    have hq' := ((contDiffOn_infty.mp hq) m).contDiffAt hx
    rw [← iteratedFDeriv_sub_apply hp' hq']
    exact cauchy31_inner ((hp n).contDiffOn.sub hq) ((norm_nonneg _).trans (he z hz' n))
      (fun y hy => he y hy n) hσ m hz
  refine ⟨?_,fun z hz => ⟨cauchy31_inner hq (Real.exp_pos _).le hb hσ m hz,h z hz⟩⟩
  have h₀ : Tendsto (fun n => Train26.stripError b n * (m / (ρ - σ)) ^ m)
      atTop (𝓝 0) := by simpa only [zero_mul] using
    (Train26.stripError_zero b).mul_const ((m / (ρ - σ)) ^ m)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [h₀.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm,dist_eq_norm]
  exact (h z hz n).trans_lt hn

namespace Train26
variable (T : Train26 d) {k : ℕ → Mode d} {u : ℕ → ℝ}

theorem jets31 (hρ : 0 < ρ) (hw : Weighted31 ρ k u)
    (hphase : ∀ n, (T.link n).phase = ripple31 (k n) (u n)) :
    Jets31 ρ (charge31 ρ k u) (T.complexFront (forward31 k u))
      (T.complexTop (forward31 k u)) ∧
    Jets31 ρ (charge31 ρ k u) (T.complexBack (reverse31 k u))
      (T.complexBottom (reverse31 k u)) := by
  have H := T.joint31 hρ hw hphase
  exact ⟨jets31_of_tail (T.complexFront_smooth (fun _ => ext31_smooth _ _)) H.direct
      (fun y hy => (H.size y hy).1) (fun y hy n => (H.tail y hy n).1),
    jets31_of_tail (T.complexBack_smooth (fun _ => ext31_smooth _ _)) H.reverse
      (fun y hy => (H.size y hy).2) (fun y hy n => (H.tail y hy n).2)⟩

end Train26
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Cutoff -/
section

/-! A frequency cutoff need not be a prefix of the ordered product.
Zero selected amplitudes in place. Even if infinitely many modes survive,
their direct and inverse products approximate the original ones with
exponential accuracy on any smaller strip. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology Metric KAMGeneral.Band KAMGeneral.Divisor
open scoped ContDiff
variable {d : ℕ} {ρ σ τ : ℝ} {k : ℕ → Mode d} {u : ℕ → ℝ}

def cut31 (R : ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  if length₁ (k n) ≤ R then u n else 0

def cutError31 (ρ σ R : ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ) : ℝ :=
  let A := ∑' i, charge31 ρ k u i
  Real.exp (-(ρ-σ)*R) * A * Real.exp A

theorem Weighted31.cut (hw : Weighted31 ρ k u) (R : ℝ) :
    Weighted31 ρ k (cut31 R k u) := by
  refine hw.summable.of_nonneg_of_le (fun _ => charge31_nn _ _ _ _) ?_
  intro n
  unfold cut31
  split
  · exact le_rfl
  simp only [abs_zero, zero_mul]
  exact charge31_nn _ _ _ _

theorem cut31_weight (v : Mode d) (hσ : σ ≤ ρ) {R : ℝ} (h : R ≤ length₁ v) :
    stripWeight σ v ≤ Real.exp (-(ρ-σ)*R) * stripWeight ρ v := by
  rw [stripWeight, stripWeight, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hσ) (sub_nonneg.mpr h)]

theorem Mask25.cut31_step (M : Mask25) (v : Mode d) (a R : ℝ)
    {z : Point d} (hσ : σ ≤ ρ) (hz : z ∈ strip d σ) :
    let b := |a| * stripWeight ρ v
    let A := M.clm (ext31 v a z)
    let B := M.clm (ext31 v (if length₁ v ≤ R then a else 0) z)
    ‖B‖ ≤ Real.exp b ∧ ‖A - B‖ ≤ Real.exp (-(ρ-σ)*R) * b * Real.exp b := by
  have hz' : z ∈ strip d ρ := fun j => lt_of_lt_of_le (hz j) hσ
  have h : 0 ≤ |a| * stripWeight ρ v := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  dsimp only
  split
  · refine ⟨M.exp31 (ext31_exp _ _ hz'),?_⟩
    rw [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le h) (Real.exp_pos _).le
  next he =>
    have h0 : M.clm (ext31 v 0 z) = ContinuousLinearMap.id ℂ Space25 := by
      rw [Mask25.clm_affine]
      simp [ext31]
      rfl
    rw [h0]
    refine ⟨ContinuousLinearMap.norm_id_le.trans (Real.one_le_exp h),?_⟩
    have hc := mul_le_mul_of_nonneg_left (cut31_weight v hσ (le_of_not_ge he)) (abs_nonneg a)
    rw [mul_left_comm] at hc
    have hd : |a| * stripWeight σ v ≤ |a| * stripWeight ρ v :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hσ (length31_nonneg v))) (abs_nonneg a)
    exact (M.clm_estimate26 _).trans ((ext31_le v a hz).trans
      (mul_le_mul hc (Real.exp_le_exp.mpr hd) (Real.exp_pos _).le
        (mul_nonneg (Real.exp_pos _).le h)))

theorem pair31_error {A B X Y : Op26} {c b s : ℝ}
    (hB : ‖B‖ ≤ Real.exp b) (hD : ‖A-B‖ ≤ c*b*Real.exp b)
    (hX : ‖X‖ ≤ Real.exp s) (hY : ‖X-Y‖ ≤ c*s*Real.exp s) :
    ‖A.comp X - B.comp Y‖ ≤ c*(s+b)*Real.exp (s+b) ∧
    ‖X.comp A - Y.comp B‖ ≤ c*(s+b)*Real.exp (s+b) := by
  have he : A.comp X - B.comp Y = (A-B).comp X + B.comp (X-Y) := by
    ext x : 1
    simp only [sub_apply,add_apply,ContinuousLinearMap.comp_apply,map_sub]
    abel
  have hf : X.comp A - Y.comp B = X.comp (A-B) + (X-Y).comp B := by
    ext x : 1
    simp only [sub_apply,add_apply,ContinuousLinearMap.comp_apply,map_sub]
    abel
  rw [he,hf,Real.exp_add]
  have hD' := (norm_nonneg _).trans hD
  have hY' := (norm_nonneg _).trans hY
  constructor
  · have h₁ := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hD hX (norm_nonneg _) hD')
    have h₂ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hB hY (norm_nonneg _) (Real.exp_pos _).le)
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    ring
  have h₁ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hX hD (norm_nonneg _) (Real.exp_pos _).le)
  have h₂ := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hY hB (norm_nonneg _) hY')
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  ring

namespace Train26
variable (T : Train26 d) {z : Point d}

theorem cut31_finite (k : ℕ → Mode d) (u : ℕ → ℝ) (R : ℝ)
    (hσ : σ ≤ ρ) (hz : z ∈ strip d σ) (n : ℕ) :
    let s := ∑ i ∈ Finset.range n, charge31 ρ k u i
    ‖T.complexFront (forward31 k u) n z - T.complexFront (forward31 k (cut31 R k u)) n z‖ ≤
      Real.exp (-(ρ-σ)*R) * s * Real.exp s ∧
    ‖T.complexBack (reverse31 k u) n z - T.complexBack (reverse31 k (cut31 R k u)) n z‖ ≤
      Real.exp (-(ρ-σ)*R) * s * Real.exp s := by
  have hz' : z ∈ strip d ρ := fun j => lt_of_lt_of_le (hz j) hσ
  dsimp only
  induction n with
  | zero => simp [complexFront,complexBack]
  | succ n ih =>
    have h := T.finite31 (k:=k) (u:=u) hz' n
    have ha := (T.link n).mask.cut31_step (k n) (u n) R hσ hz
    have hb := (T.link n).mask.cut31_step (k n) (-u n) R hσ hz
    have hneg : (if length₁ (k n) ≤ R then -u n else 0) = -(cut31 R k u n) := by
      unfold cut31
      split <;> simp
    simp only [abs_neg,hneg] at hb
    rw [Finset.sum_range_succ,complexFront,complexFront,complexBack,complexBack]
    exact ⟨(pair31_error ha.1 ha.2 h.1 ih.1).1, (pair31_error hb.1 hb.2 h.2 ih.2).2⟩

theorem cut31_limit (hw : Weighted31 ρ k u) (R : ℝ) (hσ : σ ≤ ρ) (hz : z ∈ strip d σ) :
    ‖T.complexTop (forward31 k u) z - T.complexTop (forward31 k (cut31 R k u)) z‖ ≤
      cutError31 ρ σ R k u ∧
    ‖T.complexBottom (reverse31 k u) z - T.complexBottom (reverse31 k (cut31 R k u)) z‖ ≤
      cutError31 ρ σ R k u := by
  have hz' : z ∈ strip d ρ := fun j => lt_of_lt_of_le (hz j) hσ
  have hf := T.complexFront_lim hw.bump (fun i => hw.forward i z hz')
  have hg := T.complexBack_lim hw.bump (fun i => hw.reverse i z hz')
  have hf' := T.complexFront_lim (hw.cut R).bump (fun i => (hw.cut R).forward i z hz')
  have hg' := T.complexBack_lim (hw.cut R).bump (fun i => (hw.cut R).reverse i z hz')
  have hb : Summable (charge31 ρ k u) := hw
  have hs := hb.hasSum.tendsto_sum_nat
  have ht := (hs.const_mul (Real.exp (-(ρ-σ)*R))).mul hs.rexp
  exact ⟨le_of_tendsto_of_tendsto (hf.sub hf').norm ht
      (Eventually.of_forall fun n => (T.cut31_finite k u R hσ hz n).1),
    le_of_tendsto_of_tendsto (hg.sub hg').norm ht
      (Eventually.of_forall fun n => (T.cut31_finite k u R hσ hz n).2)⟩

end Train26

theorem cut31_jet_aux {P Q : Point d → Op26} {B : ℝ}
    (hp : ContDiffOn ℂ ∞ P (strip d σ)) (hq : ContDiffOn ℂ ∞ Q (strip d σ))
    (h : ∀ y ∈ strip d σ, ‖P y - Q y‖ ≤ B) (hτ : τ < σ)
    (m : ℕ) {z : Point d} (hz : z ∈ strip d τ) :
    ‖iteratedFDeriv ℂ m P z - iteratedFDeriv ℂ m Q z‖ ≤ B * (m / (σ-τ)) ^ m := by
  have hz' : z ∈ strip d σ := fun j => (hz j).trans hτ
  have hx := (strip_open d σ).mem_nhds hz'
  have hp' := ((contDiffOn_infty.mp hp) m).contDiffAt hx
  have hq' := ((contDiffOn_infty.mp hq) m).contDiffAt hx
  rw [← iteratedFDeriv_sub_apply hp' hq']
  exact cauchy31_inner (hp.sub hq) ((norm_nonneg _).trans (h z hz')) h hτ m hz

theorem Train26.cut31_jets (T : Train26 d) (hw : Weighted31 ρ k u) (R : ℝ)
    (hσ : σ ≤ ρ) (hτ : τ < σ) (m : ℕ) {z : Point d} (hz : z ∈ strip d τ) :
    ‖iteratedFDeriv ℂ m (T.complexTop (forward31 k u)) z -
       iteratedFDeriv ℂ m (T.complexTop (forward31 k (cut31 R k u))) z‖ ≤
      cutError31 ρ σ R k u * (m / (σ-τ)) ^ m ∧
    ‖iteratedFDeriv ℂ m (T.complexBottom (reverse31 k u)) z -
       iteratedFDeriv ℂ m (T.complexBottom (reverse31 k (cut31 R k u))) z‖ ≤
      cutError31 ρ σ R k u * (m / (σ-τ)) ^ m := by
  have h := hw.mono hσ
  have hf := T.complexTop_smooth h.bump (fun _ => ext31_smooth _ _) h.forward
  have hg := T.complexBottom_smooth h.bump (fun _ => ext31_smooth _ _) h.reverse
  have hf' := T.complexTop_smooth (h.cut R).bump (fun _ => ext31_smooth _ _) (h.cut R).forward
  have hg' := T.complexBottom_smooth (h.cut R).bump (fun _ => ext31_smooth _ _) (h.cut R).reverse
  exact ⟨cut31_jet_aux hf hf' (fun _ hy => (T.cut31_limit hw R hσ hy).1) hτ m hz,
    cut31_jet_aux hg hg' (fun _ hy => (T.cut31_limit hw R hσ hy).2) hτ m hz⟩

theorem cutError31_zero (hσ : σ < ρ) (k : ℕ → Mode d) (u : ℕ → ℝ) :
    Tendsto (fun R => cutError31 ρ σ R k u) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop_of_neg (neg_lt_zero.mpr (sub_pos.mpr hσ)))
  let A := ∑' i, charge31 ρ k u i
  simpa only [zero_mul] using! (he.mul_const A).mul_const (Real.exp A)

theorem Train26.cut31_uniform (T : Train26 d) (hw : Weighted31 ρ k u) (hτ : τ < ρ) (m : ℕ) :
    TendstoUniformlyOn
      (fun R => iteratedFDeriv ℂ m (T.complexTop (forward31 k (cut31 R k u))))
      (iteratedFDeriv ℂ m (T.complexTop (forward31 k u))) atTop (strip d τ) ∧
    TendstoUniformlyOn
      (fun R => iteratedFDeriv ℂ m (T.complexBottom (reverse31 k (cut31 R k u))))
      (iteratedFDeriv ℂ m (T.complexBottom (reverse31 k u))) atTop (strip d τ) := by
  obtain ⟨s,hs,hs'⟩ := exists_between hτ
  have ht : Tendsto (fun R => cutError31 ρ s R k u * (m / (s-τ)) ^ m)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (cutError31_zero hs' k u).mul_const ((m / (s-τ)) ^ m)
  constructor
  · refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with R hR z hz
    rw [dist_eq_norm]
    exact (T.cut31_jets hw R hs'.le hs m hz).1.trans_lt hR
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with R hR z hz
  rw [dist_eq_norm]
  exact (T.cut31_jets hw R hs'.le hs m hz).2.trans_lt hR

end KAMDrift.MatrixNF

end
end

/- KAMFourier.Track -/
section

/-! The frequency cutoff defines an actual second train. On the real torus
the steps are isometries. Hence the frame error has no exponential prefactor
in the size of the perturbation. Conservation transfers the bound to orbits
for every real time, with initial points matched by the two frames. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ : ℝ} {k : ℕ → Mode d} {u : ℕ → ℝ}

def trackPrice31 (ρ R : ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ) :=
  Real.exp (-ρ*R) * ∑' n, charge31 ρ k u n

theorem trackPrice31_nonneg (ρ R : ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ) :
    0 ≤ trackPrice31 ρ R k u :=
  mul_nonneg (Real.exp_pos _).le (tsum_nonneg (charge31_nn ρ k u))

theorem trackPrice31_zero (hρ : 0 < ρ) (k : ℕ → Mode d) (u : ℕ → ℝ) :
    Tendsto (fun R => trackPrice31 ρ R k u) atTop (𝓝 0) := by
  have he := Real.tendsto_exp_atBot.comp
    ((tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop_of_neg
      (neg_lt_zero.mpr hρ))
  simpa only [zero_mul] using! he.mul_const (∑' n, charge31 ρ k u n)

theorem cut31_plain (R : ℝ) (k : ℕ → Mode d) (hu : Summable fun n => |u n|) :
    Summable fun n => |cut31 R k u n| := by
  refine hu.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
  intro n
  unfold cut31
  split <;> simp

theorem cut31_real_step (M : Mask25) (k : ℕ → Mode d) (u : ℕ → ℝ)
    (hρ : 0 ≤ ρ) (R : ℝ) (p : Ang25 d) (n : ℕ) :
    ‖M.clm ((ripple31 (k n) (u n)).val p) -
      M.clm ((ripple31 (k n) (cut31 R k u n)).val p)‖ ≤
      Real.exp (-ρ*R) * charge31 ρ k u n := by
  apply (M.clm_lipschitz _ _).trans
  unfold cut31
  split
  · rw [sub_self, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (charge31_nn _ _ _ _)
  next h =>
    have he : ((ripple31 (k n) 0).val p : ℂ) = 1 := by simp [ripple31]
    rw [he]
    apply (ripple31_small _ _ _).trans
    have hb : 1 ≤ Real.exp (-ρ*R) * stripWeight ρ (k n) := by
      simpa only [stripWeight, zero_mul, Real.exp_zero, sub_zero] using
        cut31_weight (k n) hρ (le_of_not_ge h)
    rw [charge31, mul_left_comm]
    exact le_mul_of_one_le_right (abs_nonneg _) hb

namespace Mesh29
variable (M : Mesh29) (k : ℕ → Mode d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)

def cutTrain31 (R : ℝ) : Train26 d :=
  M.fourier31 k (cut31 R k u) (cut31_plain R k hu)

theorem cut31_frames (hρ : 0 ≤ ρ) (hw : Weighted31 ρ k u) (R : ℝ) (p : Ang25 d) :
    let T := M.fourier31 k u hu
    let U := M.cutTrain31 k u hu R
    ‖T.top p - U.top p‖ ≤ trackPrice31 ρ R k u ∧
      ‖T.bottom p - U.bottom p‖ ≤ trackPrice31 ρ R k u := by
  let T := M.fourier31 k u hu
  let U := M.cutTrain31 k u hu R
  have hs : Summable (charge31 ρ k u) := hw
  have ht : ‖T.top p - U.top p‖ ≤ trackPrice31 ρ R k u := by
    rw [trackPrice31,← tsum_mul_left]
    exact T.top_compare U p p (hs.mul_left _) (fun n =>
      cut31_real_step ((T.link n).mask) k u hρ R p n)
  exact ⟨ht,(T.bottom_compare U p p).trans ht⟩

theorem cut31_actions (hρ : 0 ≤ ρ) (hw : Weighted31 ρ k u) (R : ℝ)
    (p : Ang25 d) (x : Pair25) :
    let T := M.fourier31 k u hu
    let U := M.cutTrain31 k u hu R
    ‖T.act p x - U.act p x‖ ≤ trackPrice31 ρ R k u * ‖x‖ ∧
      ‖T.undo p x - U.undo p x‖ ≤ trackPrice31 ρ R k u * ‖x‖ := by
  let T := M.fourier31 k u hu
  let U := M.cutTrain31 k u hu R
  have hb := mul_le_mul_of_nonneg_right (M.cut31_frames k u hu hρ hw R p).1 (norm_nonneg x)
  exact ⟨(T.act_compare U p p x).trans hb, (T.undo_compare U p p x).trans hb⟩

variable {ω : Frequency d} {a : ℕ → ℝ} {P : Point d → HS} {Ψ : Flows24 d}

theorem cut31_all_time (hρ : 0 ≤ ρ) (hw : Weighted31 ρ k u) (R : ℝ)
    (H : Dynamics24 ω a P Ψ) (h : ℝ × ℝ) (t : ℝ) (x : State25 d) :
    let T := M.fourier31 k u hu
    let U := M.cutTrain31 k u hu R
    ‖(T.family Ψ h t (T.homeo x)).2 - (U.family Ψ h t (U.homeo x)).2‖ ≤
      trackPrice31 ρ R k u * Train26.radius x.2 := by
  simp only [Train26.family,Train26.intertwine]
  have he : Train26.radius (Ψ h t x).2 = Train26.radius x.2 := by
    rw [Train26.radius,Train26.radius,(H.conserved h t x).1]
  exact (M.cut31_actions k u hu hρ hw R (Ψ h t x).1 (Ψ h t x).2).1.trans
    (mul_le_mul_of_nonneg_left ((Train26.radius_le _).trans_eq he)
      (trackPrice31_nonneg _ _ _ _))

theorem cut31_time_uniform (hρ : 0 < ρ) (hw : Weighted31 ρ k u)
    (H : Dynamics24 ω a P Ψ) (x : State25 d) :
    let T := M.fourier31 k u hu
    let U := M.cutTrain31 k u hu
    TendstoUniformly (fun R (w : (ℝ × ℝ) × ℝ) => ((U R).family Ψ w.1 w.2 ((U R).homeo x)).2)
      (fun w => (T.family Ψ w.1 w.2 (T.homeo x)).2) atTop := by
  have he := (trackPrice31_zero hρ k u).mul_const (Train26.radius x.2)
  rw [zero_mul] at he
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [he.eventually (gt_mem_nhds hε)] with R hR w
  rw [dist_eq_norm]
  exact (M.cut31_all_time k u hu hρ.le hw R H w.1 w.2 x).trans_lt hR

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Project -/
section
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor UnitAddTorus MeasureTheory Filter Topology
open scoped ComplexConjugate
variable {d : ℕ}
theorem prop31_orth (q v : Mode d) :
    (∫ x : Tor d, mFourier (-q) x * mFourier v x ∂torusMeasure d) =
      if q = v then (1 : ℂ) else 0 := by
  simpa only [ContinuousMap.inner_toLp,← mFourier_neg,mul_comm] using!
    (orthonormal_iff_ite.mp orthonormal_mFourier q v)

theorem finite31_modes (d : ℕ) (R : ℝ) : {v : Mode d | length₁ v ≤ R}.Finite := by
  have h : Summable (fun v : Mode d => Real.exp (-1 * length₁ v)) :=
    summable_of_sum_le (fun _ => (Real.exp_pos _).le) (lattice_exp_sum_le zero_lt_one le_rfl)
  have he := h.tendsto_cofinite_zero.eventually (gt_mem_nhds (Real.exp_pos (-R)))
  refine (eventually_cofinite.mp he).subset ?_
  intro v hv
  change length₁ v ≤ R at hv
  change ¬Real.exp (-1 * length₁ v) < Real.exp (-R)
  exact not_lt.mpr (Real.exp_le_exp.mpr (by linarith))

def project31 (R : ℝ) (x : Tor d) : ℂ :=
  ∑ q ∈ (finite31_modes d R).toFinset, mFourier (-q) x

theorem project31_cont (R : ℝ) : Continuous (project31 (d := d) R) := by
  unfold project31
  fun_prop

theorem project31_le (R : ℝ) (x : Tor d) :
    ‖project31 R x‖ ≤ ((finite31_modes d R).toFinset.card : ℝ) := by
  apply (norm_sum_le _ _).trans
  simp [char_norm]

theorem project31_one (R : ℝ) (v : Mode d) :
    (∫ x : Tor d, project31 R x * mFourier v x ∂torusMeasure d) =
      if length₁ v ≤ R then (1 : ℂ) else 0 := by
  simp only [project31,Finset.sum_mul]
  rw [integral_finsetSum]
  · simp only [prop31_orth,Finset.sum_ite_eq',Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  intro i _
  exact ((mFourier (-i)).continuous.mul (mFourier v).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem project31_im (R : ℝ) (v : Mode d) (z : ℂ) :
    (∫ x : Tor d, project31 R x * ((z * mFourier v x).im : ℂ) ∂torusMeasure d) =
      if length₁ v ≤ R then (z.im : ℂ) else 0 := by
  have he (x : Tor d) : project31 R x * ((z * mFourier v x).im : ℂ) =
      (z / (2*Complex.I)) * (project31 R x * mFourier v x) -
      (conj z / (2*Complex.I)) * (project31 R x * mFourier (-v) x) := by
    rw [Complex.im_eq_sub_conj,map_mul,mFourier_neg]
    ring
  have hi (w : Mode d) (c : ℂ) : Integrable (fun x : Tor d =>
      c * (project31 R x * mFourier w x)) (torusMeasure d) :=
    (continuous_const.mul ((project31_cont R).mul (mFourier w).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [he]
  rw [integral_sub (hi _ _) (hi _ _),integral_const_mul,integral_const_mul,
    project31_one,project31_one,show length₁ (-v) = length₁ v by simp [length₁]]
  rw [Complex.im_eq_sub_conj]
  split <;> ring

def shift31 (p : Ang25 d) (x : Tor d) : Ang25 d :=
  fun j => p j * AddCircle.toCircle (x j)

theorem shift31_eval (p : Ang25 d) (x : Tor d) (v : Mode d) :
    (char31 v (shift31 p x) : ℂ) = (char31 v p : ℂ) * mFourier v x := by
  simp only [char31,shift31,mul_zpow,Finset.prod_mul_distrib,Circle.coe_mul,mFourier,
    ContinuousMap.coe_mk,fourier_apply,AddCircle.toCircle_zsmul]
  congr 1
  simp

  exact map_prod Circle.coeHom (fun i => AddCircle.toCircle (x i) ^ v i) Finset.univ

namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ)

theorem shift31_term (p : Ang25 d) (n : ℕ) :
    M.term a (at31 k u p) n = ((char31 (k n) p : ℂ).im : ℂ) • M.term a u n := by
  rw [term,term,weight,weight,at31,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_mul,smul_smul]
  congr 1
  ring

theorem project31_term (R : ℝ) (p : Ang25 d) (n : ℕ) :
    (∫ x : Tor d, project31 R x • M.term a (at31 k u (shift31 p x)) n ∂torusMeasure d) =
      M.term a (at31 k (cut31 R k u) p) n := by
  simp_rw [M.shift31_term a k u,shift31_eval,smul_smul]
  rw [integral_smul_const,project31_im]
  unfold cut31
  by_cases h : length₁ (k n) ≤ R
  · rw [if_pos h]
    simp only [term,weight,at31,if_pos h,Complex.ofReal_mul,smul_smul]
    congr 1
    ring
  simp [h,term,weight,at31]

theorem project31_interval (R : ℝ) (p : Ang25 d) (s : Finset ℕ) {B : ℝ}
    (hb : ∀ q, ‖∑ n ∈ s, M.term a (at31 k u q) n‖ ≤ B) :
    ‖∑ n ∈ s, M.term a (at31 k (cut31 R k u) p) n‖ ≤
      ((finite31_modes d R).toFinset.card : ℝ) * B := by
  have hi (n : ℕ) (_ : n ∈ s) : Integrable
      (fun x => project31 R x • M.term a (at31 k u (shift31 p x)) n) (torusMeasure d) := by
    simp_rw [M.shift31_term a k u,shift31_eval]
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    have hc := project31_cont (d := d) R
    fun_prop
  simp_rw [← M.project31_term a k u R p]
  rw [← integral_finsetSum _ hi]
  have hh (x : Tor d) :
      ‖∑ n ∈ s, project31 R x • M.term a (at31 k u (shift31 p x)) n‖ ≤
        ((finite31_modes d R).toFinset.card : ℝ) * B := by
    rw [← Finset.smul_sum,norm_smul]
    exact mul_le_mul (project31_le R x) (hb _) (norm_nonneg _) (Nat.cast_nonneg _)
  simpa only [probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := torusMeasure d) (Eventually.of_forall hh)

theorem cut31_signed (hs : M.Signed31 a k u) (R : ℝ) :
    M.Signed31 a k (cut31 R k u) := by
  intro ε he
  let c := ((finite31_modes d R).toFinset.card : ℝ)
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hp : 0 < c+1 := by positivity
  obtain ⟨N,hN⟩ := hs (ε/(c+1)) (div_pos he hp)
  refine ⟨N,fun n hn m hm p => ?_⟩
  refine (M.project31_interval a k u R p _ (hN n hn m hm)).trans ?_
  change c * (ε/(c+1)) ≤ ε
  rw [← mul_div_assoc,div_le_iff₀ hp]
  nlinarith

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Main -/
section

/-! A single frequency selection for all mixed trains and all Fourier cutoffs,
including a genuine endpoint example at exactly the original width 1/2. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

def Complete31 (ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) : Prop :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ v : ℝ) (Z : Chart24 2),
    Dynamics24 ω levels25 drive23 Ψ ∧ (ω,v) ∈ K ∧ 0 < δ ∧ Free18 (Fin.append ν ω) δ 6 ∧
    Family31 ω ν Ψ Z v ∧
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1/2 →
      ∀ (M : Mesh29) (k : ℕ → Mode 2) (u : ℕ → ℝ) (hu : Summable fun n => |u n|),
        Inside31 ρ k u → M.Signed31 levels25 k u →
        let T := M.fourier31 k u hu
        let U := M.cutTrain31 k u hu
        (∀ N, Outcome31 (U N) ω ν Ψ Z v ρ) ∧
        (∀ x : State25 2, TendstoUniformly
          (fun N (w : (ℝ × ℝ) × ℝ) => ((U N).family Ψ w.1 w.2 ((U N).homeo x)).2)
          (fun w => (T.family Ψ w.1 w.2 (T.homeo x)).2) atTop) ∧
        ∀ σ : ℝ, 0 ≤ σ → Weighted31 σ k u →
          ∀ (N : ℝ) (h : ℝ × ℝ) (t : ℝ) (x : State25 2),
            ‖(T.family Ψ h t (T.homeo x)).2 - ((U N).family Ψ h t ((U N).homeo x)).2‖ ≤
              trackPrice31 σ N k u * Train26.radius x.2) ∧
    (∀ r : ℝ, r ≠ 0 →
      let T := towerTrain31 r (show (0:ℝ) < 1/2 by norm_num)
      Outcome31 T ω ν Ψ Z v (1/2) ∧ ¬ T.OnStrip (1/2) ∧
      (∀ s : ℝ, 1/2 < s → ¬Train26.Hol s T.top ∧ ¬Train26.Hol s T.bottom) ∧
      ¬T.Local ∧ (∀ b l, ¬Column27 (T.generator ω levels25 drive23 b l)) ∧
      (0 < r → r < Real.pi → ∀ i j, i ≠ j → ¬Commute (T.stepOp crest31 i) (T.stepOp crest31 j))) ∧
    ∀ r : ℝ, r ≠ 0 →
      let T := slowTrain31 r
      Outcome31 T ω ν Ψ Z v (1/2) ∧ ¬Nonempty (Control27 T levels25 ω) ∧
      (∀ b l, ¬Column27 (T.generator ω levels25 drive23 b l)) ∧
      (∀ C : ℕ → Ang25 2 → Op26, (∀ n, Defect27 (T.link n) levels25 ω (C n)) →
        (∀ p, Summable (fun i => routed28 T C i p)) ∧
        ¬Summable (fun i => ‖routed28 T C i crest31‖))

theorem Shared31.complete {ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}
    (H : Shared31 ω K) : Complete31 ω K := by
  obtain ⟨Ψ,ν,δ,v,Z,hΨ,hk,hd,hf,h⟩ := H
  have f : Family31 ω ν Ψ Z v := h
  refine ⟨Ψ,ν,δ,v,Z,hΨ,hk,hd,hf,f,?_,?_,?_⟩
  · intro ρ hρ hle M k u hu hw hs
    exact ⟨fun N => f ρ hρ hle M k _ (cut31_plain N k hu)
      (fun σ hp hlt => (hw σ hp hlt).cut N) (M.cut31_signed levels25 k u hs N),
      fun x => M.cut31_time_uniform k u hu (half_pos hρ)
        (hw _ (half_pos hρ) (half_lt_self hρ)) hΨ x,
      fun σ hp hg N => M.cut31_all_time k u hu hp hg N hΨ⟩
  · intro r hr
    have hp : (0:ℝ) < 1/2 := by norm_num
    obtain ⟨ho,hw,hl,hc,hm⟩ := f.tower hr hp hd hf
    rw [min_self] at ho
    refine ⟨ho,mt (hw _ hp).1.mp (lt_irrefl _),fun s hs => ?_,hl,fun b l => (hc b l).1,hm⟩
    obtain ⟨_,h₁,h₂⟩ := hw s (hp.trans hs)
    exact ⟨mt h₁.mp (not_le.mpr hs),mt h₂.mp (not_le.mpr hs)⟩
  intro r hr
  obtain ⟨ho,_,hn,hc,hs⟩ := f.slow hr hd hf
  exact ⟨ho,hn,hc,hs⟩

theorem fourier_example31 :
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss26 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ ω ∈ S, Ordered28 ω sizes20 (forcing amplitude20) repeats18 (G ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Complete31 ω K := by
  obtain ⟨_,_,_,_,_,S,hS,_,G,J,K,hR,hL,h⟩ := cross_example24
  refine ⟨S,hS,G,J,K,hR,hL.wave.limit,fun ω hw => ?_⟩
  obtain ⟨hb,ht⟩ := h ω hw
  exact ⟨hb.ordered28 (by norm_num) drive_cont27,ht.shared31.complete⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMFourier.Cancel -/
section

/-! Normal summability is a condition on the factorization, not a
necessary condition for continuation of its limit. Duplicate every
Fourier layer and reverse only the sign at its second occurrence. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ : ℝ}

def twice31 (k : ℕ → Mode d) (n : ℕ) := k (n/2)

def opposite31 (u : ℕ → ℝ) (n : ℕ) := if n%2 = 1 then -u (n/2) else u (n/2)

theorem opposite31_abs (u : ℕ → ℝ) (n : ℕ) : |opposite31 u n| = |u (n/2)| := by
  unfold opposite31
  split <;> simp

theorem twice31_sum (f : ℕ → ℝ) :
    (Summable fun n : ℕ => f (n/2)) ↔ Summable f := by
  constructor
  · intro h
    have hv := h.comp_injective (show Function.Injective (fun i : ℕ => 2*i) by
      intro i j hij
      dsimp only at hij
      omega)
    apply hv.congr
    intro n
    rw [Function.comp_apply,show 2*n/2 = n by omega]
  intro h
  apply Summable.even_add_odd
  · exact h.congr fun n => by rw [show 2*n/2 = n by omega]
  exact h.congr fun n => by rw [show (2*n+1)/2 = n by omega]

variable (k : ℕ → Mode d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)

include hu in
theorem opposite31_sum : Summable fun n => |opposite31 u n| := by
  simp only [opposite31_abs]
  exact (twice31_sum (fun i => |u i|)).mpr hu

theorem opposite31_weighted : Weighted31 ρ (twice31 k) (opposite31 u) ↔ Weighted31 ρ k u := by
  simp only [Weighted31,opposite31_abs,twice31]
  exact twice31_sum (fun i => |u i| * stripWeight ρ (k i))

def cancel31 := doubleMesh29.fourier31 (twice31 k) (opposite31 u) (opposite31_sum u hu)

theorem cancel31_iff (hρ : 0 < ρ) : (cancel31 k u hu).OnStrip ρ ↔ Weighted31 ρ k u :=
  (Train26.onStrip31_iff (T := cancel31 k u hu) hρ (twice31 k) (opposite31 u) (opposite31_sum u hu)
    (fun _ => rfl)).trans (opposite31_weighted k u)

def cancelFront31 :=
  (cancel31 k u hu).complexFront (forward31 (twice31 k) (opposite31 u))

theorem cancel31_step (z : Point d) (n : ℕ) (x : Space25) :
    cancelFront31 k u hu (n+1) z x =
      turn25 (start25 0) (highSpokes27.leaf (n/2)) (ext31 (k (n/2)) (opposite31 u n) z)
        (cancelFront31 k u hu n z x) := rfl

theorem cancel31_even (z : Point d) (n : ℕ) (x : Space25) :
    cancelFront31 k u hu (2*n) z x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,cancel31_step,cancel31_step,ih]
    simp only [opposite31,show (2*n+1)%2 = 1 by omega,show 2*n%2 = 0 by omega,
      show (2*n+1)/2 = n by omega,show 2*n/2 = n by omega,if_true,if_neg zero_ne_one]
    rw [turn25_mul (highSpokes27.sep n),mul_comm,show ext31 (k n) (u n) z *
      ext31 (k n) (-u n) z = 1 from reciprocal31 k u n z,turn25_one]

theorem cancel31_odd (z : Point d) (n : ℕ) (x : Space25) :
    cancelFront31 k u hu (2*n+1) z x =
      turn25 (start25 0) (highSpokes27.leaf n) (ext31 (k n) (u n) z) x := by
  rw [cancel31_step,cancel31_even]
  simp only [opposite31,show 2*n%2 = 0 by omega,show 2*n/2 = n by omega,if_neg zero_ne_one]

theorem cancel31_top (p : Ang25 d) : (cancel31 k u hu).top p = ContinuousLinearMap.id ℂ _ := by
  obtain ⟨b,rfl⟩ := baseCircle19_surj d p
  apply ContinuousLinearMap.ext
  intro x
  have h : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f := fun n => n) (fun n => by omega) tendsto_id
  have hl := ((cancel31 k u hu).front_apply_lim (base25 b) x).comp h
  have hF (i : ℕ) (a : Frequency d) :
      forward31 (twice31 k) (opposite31 u) i (lift a) =
        ((cancel31 k u hu).link i |>.phase.val (base25 a) : ℂ) := ext31_real _ _ _
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
  rw [Function.comp_apply,← Train26.complexFront_real _ hF]
  exact (cancel31_even k u hu (lift b) n x).symm

theorem cancel31_bottom (p : Ang25 d) : (cancel31 k u hu).bottom p = ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro x
  have he := (cancel31 k u hu).top_bottom p x
  rw [cancel31_top,ContinuousLinearMap.id_apply] at he
  exact he

theorem cancel31_hub (z : Point d) (n : ℕ) :
    dist (cancelFront31 k u hu (2*n+1) z (atom25 (start25 0)) (start25 0))
      (cancelFront31 k u hu (2*n) z (atom25 (start25 0)) (start25 0)) =
      ‖ext31 (k n) (u n) z - 1‖ / 2 := by
  rw [cancel31_odd,cancel31_even,dist_eq_norm,turn25_apply,
    beam25_left (highSpokes27.sep n),mul_one,add_sub_cancel_left,avg25,atom25,
    lp.single_apply_self,lp.single_apply_ne _ _ _ (highSpokes27.sep n).symm,add_zero,
    ← mul_div_assoc,mul_one,norm_div,Complex.norm_ofNat]

variable {r R : ℝ}

theorem cancel31_tower (hr : r ≠ 0) (hR : 0 < R) (hρ : 0 < ρ) :
    let T := cancel31 tower31 (amp31 r R) (amp31_sum r hR)
    (T.OnStrip ρ ↔ ρ < R) ∧
      ∀ p, T.top p = ContinuousLinearMap.id ℂ _ ∧ T.bottom p = ContinuousLinearMap.id ℂ _ :=
  ⟨(cancel31_iff _ _ _ hρ).trans (amp31_iff hr),fun p =>
    ⟨cancel31_top _ _ _ p,cancel31_bottom _ _ _ p⟩⟩

/-- A single corner on the boundary, common to the whole tower. -/
def corner31 (R : ℝ) := (-(R : ℂ) * Complex.I) • lift (polarity (tower31 0))

theorem corner31_inside (hR : 0 < R) (hρ : R < ρ) : corner31 R ∈ strip 2 ρ :=
  move_inside hR.le hρ _

theorem corner31_value (r R : ℝ) (n : ℕ) :
    ext31 (tower31 n) (amp31 r R n) (corner31 R) =
      (Real.exp (r * (1 - Real.exp (-(2*R) * (n+2 : ℝ))) / 2) : ℂ) := by
  have hp : polarity (tower31 0) = polarity (tower31 n) := by
    funext i
    fin_cases i <;> simp [polarity,tower31]
    exact fun h => ((by positivity : 0 ≤ (n:ℝ) + 1).not_gt h).elim
  rw [corner31,hp,ext31_ray,tower31_length,amp31,Real.sinh_eq]
  congr 2
  have h1 : Real.exp (-R * (n + 2 : ℝ)) * Real.exp (R * (n + 2 : ℝ)) = 1 := by
    rw [← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]
  have h2 : Real.exp (-R * (n + 2 : ℝ)) * Real.exp (-(R * (n + 2 : ℝ))) =
      Real.exp (-(2*R) * (n + 2 : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [mul_div_assoc',mul_assoc r,mul_sub,h1,h2]

/-- At the boundary even the central scalar entry does not settle.
Consequently the canonical prefixes have no operator limit there. -/
theorem corner31_not_cauchy (hr : 0 < r) (hR : 0 < R) :
    ¬CauchySeq (fun n => cancelFront31 tower31 (amp31 r R) (amp31_sum r hR) n
      (corner31 R) (atom25 (start25 0)) (start25 0)) := by
  intro hc
  have hpos : 0 < r * (1 - Real.exp (-(4*R))) / 2 / 2 := by
    have hh := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -(4*R) < 0))
    positivity
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc _ hpos
  have h := hN (2*N+1) (by omega) (2*N) (by omega)
  rw [cancel31_hub,corner31_value] at h
  apply h.not_ge
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_one]
  refine le_trans ?_ (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.mpr ?_) _) hr.le
  nlinarith only [mul_nonneg hR.le (Nat.cast_nonneg (α:=ℝ) N)]

theorem cancel31_hol (σ : ℝ) :
    Train26.Hol σ (cancel31 k u hu).top ∧ Train26.Hol σ (cancel31 k u hu).bottom :=
  ⟨⟨fun _ => ContinuousLinearMap.id ℂ _,differentiableOn_const _,
    fun _ => (cancel31_top _ _ _ _).symm⟩,
    ⟨fun _ => ContinuousLinearMap.id ℂ _,differentiableOn_const _,
    fun _ => (cancel31_bottom _ _ _ _).symm⟩⟩

theorem cancel31_cauchy (hw : Weighted31 ρ k u) :
    UniformCauchySeqOn (cancelFront31 k u hu) atTop (strip d ρ) := by
  have hp := (opposite31_weighted k u).mpr hw
  exact ((cancel31 k u hu).complexFront_uniform hp.bump hp.forward).uniformCauchySeqOn

theorem cancel31_cont (k : ℕ → Mode 2) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)
    (n : ℕ) : Continuous (fun t => cancelFront31 k u hu n (corner31 t)) := by
  have h := (cancel31 k u hu).complexFront_smooth
    (F := forward31 (twice31 k) (opposite31 u)) (fun _ => ext31_smooth _ _) n
  exact h.continuous.comp (show Continuous corner31 by unfold corner31; fun_prop)

/-- The entire continuation of the real limit does not guarantee uniform
Cauchy convergence on the open strip of the critical width. -/
theorem cancel31_uniform_iff (hr : 0 < r) (hR : 0 < R) :
    UniformCauchySeqOn (cancelFront31 tower31 (amp31 r R) (amp31_sum r hR)) atTop
      (strip 2 ρ) ↔ ρ < R := by
  refine ⟨fun hc => ?_,fun h => cancel31_cauchy _ _ _ (amp31_weighted r h)⟩
  by_contra! h
  let F := cancelFront31 tower31 (amp31 r R) (amp31_sum r hR)
  apply corner31_not_cauchy hr hR
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hc (ε/2) (half_pos hε)
  refine ⟨N,fun m hm n hn => ?_⟩
  have hlim : Tendsto (fun t => dist (F m (corner31 t)) (F n (corner31 t)))
      (𝓝[<] R) (𝓝 (dist (F m (corner31 R)) (F n (corner31 R)))) :=
    ((cancel31_cont tower31 _ (amp31_sum r hR) m).dist
      (cancel31_cont tower31 _ (amp31_sum r hR) n)).continuousWithinAt
  have hd : dist (F m (corner31 R)) (F n (corner31 R)) ≤ ε/2 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hR)]
      with t ht ht0
    exact (hN m hm n hn _ (corner31_inside ht0 (lt_of_lt_of_le ht h))).le
  rw [dist_eq_norm] at hd ⊢
  let D := F m (corner31 R) - F n (corner31 R)
  have hs := (lp.norm_apply_le_norm (by norm_num) (D (atom25 (start25 0))) (start25 0)).trans
    (D.le_opNorm _)
  rw [atom25_norm,mul_one] at hs
  exact hs.trans_lt (hd.trans_lt (half_lt_self hε))

end KAMDrift.MatrixNF.TwoAngles

end
end
