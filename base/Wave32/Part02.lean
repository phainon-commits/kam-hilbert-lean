import Wave32.Part01

/- KAMWave.Matching -/
section

/-! Perfect matchings between the two lanes. A permutation on the first
pairing index exchanges spectral labels while preserving every copy index. -/
noncomputable section
namespace KAMDrift.MatrixNF

def mate25 (e : Equiv.Perm ℕ) (k : ℕ) : ℕ :=
  if side23 k = 0 then slot23 1 (e (key23 k))
  else slot23 0 (e.symm (key23 k))

theorem mate25_left (e : Equiv.Perm ℕ) (n : ℕ) :
    mate25 e (slot23 0 n) = slot23 1 (e n) := by simp [mate25]

theorem mate25_odd (e : Equiv.Perm ℕ) (n : ℕ) :
    mate25 e (slot23 1 n) = slot23 0 (e.symm n) := by simp [mate25]

theorem mate25_right (e : Equiv.Perm ℕ) (n : ℕ) :
    mate25 e (slot23 1 (e n)) = slot23 0 n := by
  rw [mate25_odd,Equiv.symm_apply_apply]

theorem mate25_inv (e : Equiv.Perm ℕ) : Function.Involutive (mate25 e) := by
  intro k
  by_cases h : side23 k = 0
  · have hx : mate25 e k = slot23 1 (e (key23 k)) := by simp [mate25,h]
    rw [hx,mate25_right,← h,slot_key23]
  · have h1 : side23 k = 1 := by omega
    have hx : mate25 e k = slot23 0 (e.symm (key23 k)) := by simp [mate25,h]
    rw [hx,mate25_left,Equiv.apply_symm_apply,← h1,slot_key23]

theorem mate25_ne (e : Equiv.Perm ℕ) (k : ℕ) : mate25 e k ≠ k := by
  intro he
  have hh := congrArg side23 he
  by_cases h : side23 k = 0
  · simp [mate25,h] at hh
  exact h (by simpa [mate25,h] using hh.symm)

def liftPerm25 (σ : Equiv.Perm ℕ) : Equiv.Perm ℕ where
  toFun n := Nat.pair (σ (Nat.unpair n).1) (Nat.unpair n).2
  invFun n := Nat.pair (σ.symm (Nat.unpair n).1) (Nat.unpair n).2
  left_inv n := by simp only [Nat.unpair_pair,Equiv.symm_apply_apply,Nat.pair_unpair]
  right_inv n := by simp only [Nat.unpair_pair,Equiv.apply_symm_apply,Nat.pair_unpair]

theorem liftPerm25_apply (σ : Equiv.Perm ℕ) (a n : ℕ) :
    liftPerm25 σ (Nat.pair a n) = Nat.pair (σ a) n := by
  change Nat.pair (σ (Nat.unpair (Nat.pair a n)).1) (Nat.unpair (Nat.pair a n)).2 = _
  rw [Nat.unpair_pair]

def liftSwap25 : Equiv.Perm ℕ := liftPerm25 (Equiv.swap 0 1)

theorem liftSwap25_hit (n : ℕ) : liftSwap25 (Nat.pair 0 n) = Nat.pair 1 n := by
  rw [liftSwap25,liftPerm25_apply,Equiv.swap_apply_left]

theorem liftSwap25_back (n : ℕ) : liftSwap25 (Nat.pair 1 n) = Nat.pair 0 n := by
  rw [liftSwap25,liftPerm25_apply,Equiv.swap_apply_right]

theorem liftSwap25_edges :
    Set.Infinite {k : ℕ | (Nat.unpair (key23 k)).1 = 0 ∧
      (Nat.unpair (key23 (mate25 liftSwap25 k))).1 = 1} := by
  have hi : Function.Injective (Nat.pair 0) := fun _ _ h => (Nat.pair_eq_pair.mp h).2
  apply (Set.infinite_range_of_injective ((slot_inj23 0).comp hi)).mono
  rintro _ ⟨n,rfl⟩
  simp only [Set.mem_ofPred_eq,Function.comp_apply,mate25_left,liftSwap25_hit,key_slot23,
    Nat.unpair_pair,and_self]

end KAMDrift.MatrixNF

end
end

/- KAMWave.Signal -/
section

/-! Infinitely many directly observable entries of the generator. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ}

def sweep25 (c : Fin d) (α : ℝ) : Link25 d :=
  ⟨.bank (mate25 liftSwap25) (mate25_inv liftSwap25),ripple25 c α⟩

def start25 (n : ℕ) := slot23 0 (Nat.pair 0 n)
def stop25 (n : ℕ) := slot23 1 (Nat.pair 1 n)

theorem sweep25_edge (c : Fin d) (α : ℝ) (n : ℕ) :
    (sweep25 c α).mask.Edge (start25 n) (stop25 n) := by
  have he : mate25 liftSwap25 (start25 n) = stop25 n := by
    rw [start25,mate25_left,liftSwap25_hit,stop25]
  exact .parallel (fun h => mate25_ne _ _ (he.trans h.symm)) he

def read25 (G : Lin25 d) (b : Frequency d) (m : Fin 2) (n : ℕ) :=
  G b m (atom25 (start25 n)) (stop25 n)

def contrast25 (c : Fin d) (α : ℝ) (ω b : Frequency d) (gap : ℝ) : ℂ :=
  ((gap * Real.sin (α * Real.sin (b c)) / 2 : ℝ) : ℂ) +
    symbol (α * ω c * Real.cos (b c))/2

theorem sweep25_column (c : Fin d) (α : ℝ) (ω b : Frequency d) (G : Lin25 d)
    (m : Fin 2) (n : ℕ) (u v : ℝ)
    (hi : ∀ r s : ℂ, G b m (r • atom25 (start25 n) + s • atom25 (stop25 n)) (start25 n) =
      symbol u*r)
    (hj : ∀ r s : ℂ, G b m (r • atom25 (start25 n) + s • atom25 (stop25 n)) (stop25 n) =
      symbol v*s) :
    read25 ((sweep25 c α).change ω G) b m n = contrast25 c α ω b (v-u) := by
  rw [read25,Link25.real_column _ (sweep25_edge c α n) ω b G m _ _ hi hj]
  simp only [sweep25,ripple25,base25,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,
    Complex.exp_ofReal_mul_I_re,Link25.coeff,contrast25]

def crest25 (d : ℕ) : Frequency d := fun _ => Real.pi / 2

theorem contrast25_zero (c : Fin d) (α : ℝ) (ω : Frequency d) (gap : ℝ) :
    contrast25 c α ω 0 gap = symbol (α * ω c)/2 := by simp [contrast25]

theorem contrast25_crest (c : Fin d) (α : ℝ) (ω : Frequency d) (gap : ℝ) :
    contrast25 c α ω (crest25 d) gap = ((gap * Real.sin α / 2 : ℝ) : ℂ) := by
  simp [contrast25,crest25,symbol]

theorem contrast25_strong (c : Fin d) {α : ℝ} (hp : 0 < α) (hu : α < Real.pi)
    (ω : Frequency d) {gap : ℝ} (hg : gap ≤ -6) :
    (contrast25 c α ω (crest25 d) gap).re ≤ -3 * Real.sin α ∧
    (contrast25 c α ω (crest25 d) gap).re < (contrast25 c α ω 0 gap).re := by
  rw [contrast25_crest,contrast25_zero]
  have h := Real.sin_pos_of_pos_of_lt_pi hp hu
  simp only [Complex.ofReal_re,symbol,Complex.div_ofNat_re,Complex.mul_re,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,zero_div]
  constructor <;> linarith only [h,mul_le_mul_of_nonneg_right hg h.le]

theorem no_hs25 {z : ℂ} (hz : z ≠ 0) :
    ¬ ∃ B : HS, ∀ n, B (stop25 n,start25 n) = z := by
  rintro ⟨B,he⟩
  have hi : Function.Injective (fun n => (stop25 n,start25 n)) := by
    intro n m h
    have hn := (slot_inj23 0) (congrArg Prod.snd h)
    exact (Nat.pair_eq_pair.mp hn).2
  have hs := ((lp.memℓp B).summable (by norm_num : 0 < (2 : ENNReal).toReal)).comp_injective hi
  change Summable (fun n : ℕ => ‖B (stop25 n,start25 n)‖ ^ (2 : ENNReal).toReal) at hs
  simp only [he] at hs
  exact Infinite.not_finite (Finite.of_summable_const (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _) hs)

end KAMDrift.MatrixNF

end
end

/- KAMWave.Test -/
section

/-! Test the formula on two coordinate columns without assuming that
the plane spanned by them is invariant under the input drive. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ}

theorem test25 (c : Fin d) (α : ℝ) (ω b : Frequency d) (m : Fin 2) (n : ℕ)
    (a : ℕ → ℝ) (P : Point d → HS) (B : Fin 2 → Space25 →L[ℂ] Space25) (h : ℝ)
    (hP : ∀ i ∈ ({start25 n,stop25 n} : Set ℕ), ∀ j ∈ ({start25 n,stop25 n} : Set ℕ),
      P (lift b) (i,j) = 0)
    (hB : ∀ r s : ℂ,
      let x := r • atom25 (start25 n) + s • atom25 (stop25 n)
      B m x (start25 n) = h*r ∧ B m x (stop25 n) = -(h:ℂ)*s) :
    read25 ((sweep25 c α).change ω (source25 a P B)) b m n =
      contrast25 c α ω b (a (start25 n)-a (stop25 n)-2*h) := by
  have hn := (sweep25_edge c α n).ne
  let i := start25 n
  let j := stop25 n
  have hi : i ∈ ({i,j} : Set ℕ) := by simp
  have hj : j ∈ ({i,j} : Set ℕ) := by simp
  have hp (r s : ℂ) (k : ℕ) (hk : k ∈ ({i,j} : Set ℕ)) :
      mv (P (lift b)) (r • atom25 i + s • atom25 j) k = 0 := by
    rw [map_add,map_smul,map_smul,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,lp.coeFn_smul,
      Pi.smul_apply,Pi.smul_apply,atom25,atom25,mv_single,mv_single,hP k hk i hi,hP k hk j hj]
    simp
  rw [show a (start25 n)-a (stop25 n)-2*h = (-h-a j)-(h-a i) by unfold i j; ring]
  refine sweep25_column c α ω b _ m n _ _ ?_ ?_
  · intro r s
    rw [source25,hp r s i hi,lp.coeFn_smul,Pi.smul_apply,(hB r s).1,
      lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply,
      atom25,atom25,lp.single_apply_self,lp.single_apply_ne _ _ _ hn]
    simp only [symbol,smul_eq_mul,Complex.ofReal_sub,i]
    ring
  intro r s
  rw [source25,hp r s j hj,lp.coeFn_smul,Pi.smul_apply,(hB r s).2,
    lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply,
    atom25,atom25,lp.single_apply_ne _ _ _ hn.symm,lp.single_apply_self]
  simp only [symbol,smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_neg,j]
  ring

end KAMDrift.MatrixNF

end
end

/- KAMWave.Example -/
section

/-! In the original two-angle example one parallel layer connects every
copy of level 1 in the first lane to a different copy of level 8 in the
second lane. Both the old drive and the exchange are present. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory

def signed25 (h : ℝ) (m : Fin 2) := if m = 0 then h else -h
def gap25 (h : ℝ) (m : Fin 2) := -7 - 2*signed25 h m
def levels25 := sizes20 ∘ key23
def driven25 (c : Fin 2) (α : ℝ) (ω : Frequency 2) (h l : ℝ) :=
  generator25 [sweep25 c α] ω levels25 drive23 h l

theorem slots25 (n : ℕ) : levels25 (start25 n) = 1 ∧ levels25 (stop25 n) = 8 := by
  norm_num [levels25,sizes20,levels20,repeats18,start25,stop25,Nat.unpair_pair]

theorem gap25_bound (k : ℕ) :
    |levels25 k - levels25 (mate25 liftSwap25 k)| ≤ 7 := by
  have he : (Nat.unpair (key23 (mate25 liftSwap25 k))).1 =
      Equiv.swap 0 1 (Nat.unpair (key23 k)).1 := by
    unfold mate25
    split <;> simp [liftSwap25,liftPerm25]
  simp only [levels25,sizes20,repeats18,Function.comp_apply,he]
  by_cases ha : (Nat.unpair (key23 k)).1 = 0
  · norm_num [ha,levels20]
  by_cases hb : (Nat.unpair (key23 k)).1 = 1
  · norm_num [hb,levels20]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb,sub_self,abs_zero]
  norm_num

theorem driven25_bound (c : Fin 2) (α : ℝ) (ω b : Frequency 2) (h l : ℝ) (m : Fin 2) :
    ∃ E : V →L[ℂ] V,
      (∀ y k, driven25 c α ω h l b m y k -
        source25 levels25 drive23 (blocks25 h l) b m y k = E y k) ∧
      ‖E‖ ≤ (2 * ‖boundedPart25 drive23 (blocks25 h l) b m‖ + 7/2 + |ω c|) * |α| := by
  let g := fun k => levels25 k - levels25 (mate25 liftSwap25 k)
  have hd := diagOp23_diag g gap25_bound
  exact rippleBank25_bound _ (mate25_inv liftSwap25) ω b m levels25 drive23 (blocks25 h l)
    _ hd ((hd.norm_le_iff 7).mpr gap25_bound) c α

theorem drive20_diag25 (b : Frequency 2) (n : ℕ) : drive20 (lift b) (n,n) = 0 := by
  have he : drive20 (lift b) =
      synth (shiftPair (axis 0) amplitude20) (lift b) -
      synth (shiftPair (axis 1) (amplitude20/2)) (lift b) :=
    (shiftPair_wiener _ _ 1).synth_sub (shiftPair_wiener _ _ 1)
      ((real_lift b).mem zero_lt_one)
  rw [he,shiftPair,shiftPair,adjointPair_synth,adjointPair_synth]
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    lp.star_apply,transHS_apply,shiftHS_zero (show n ≠ n+1 by omega),mul_zero,star_zero,sub_zero]

theorem drive25_plane (b : Frequency 2) (n : ℕ) :
    ∀ i ∈ ({start25 n,stop25 n} : Set ℕ), ∀ j ∈ ({start25 n,stop25 n} : Set ℕ),
      drive23 (lift b) (i,j) = 0 := by
  have hw := (small 1 cross_example24.1).1
  have he : drive23 (lift b) = twin23 (drive20 (lift b)) :=
    twin_synth23 hw ((real_lift _).mem zero_lt_one)
  intro i hi j hj
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp [start25,stop25,he,twin_slot23,drive20_diag25]

theorem block25_plane (h l : ℝ) (m : Fin 2) (n : ℕ) (r s : ℂ) :
    let x := r • atom25 (start25 n) + s • atom25 (stop25 n)
    blocks25 h l m x (start25 n) = (signed25 h m : ℂ)*r ∧
      blocks25 h l m x (stop25 n) = -(signed25 h m : ℂ)*s := by
  intro x
  have hne : Nat.pair 0 n ≠ Nat.pair 1 n :=
    fun e => Nat.zero_ne_one (Nat.pair_eq_pair.mp e).1
  have hx (i : Fin 2) (a : ℕ) :
      x (slot23 i a) = (if i = 0 ∧ a = Nat.pair 0 n then r else 0) +
        (if i = 1 ∧ a = Nat.pair 1 n then s else 0) := by
    have es (j : Fin 2) (b : ℕ) : slot23 i a = slot23 j b ↔ i = j ∧ a = b := by
      constructor
      · intro e
        exact ⟨by simpa using congrArg side23 e,by simpa using congrArg key23 e⟩
      rintro ⟨rfl,rfl⟩
      rfl
    have et (j : Fin 2) (b : ℕ) (c : ℂ) :
        (c • atom25 (slot23 j b) : V) (slot23 i a) = if i = j ∧ a = b then c else 0 := by
      rw [lp.coeFn_smul,Pi.smul_apply,atom25]
      split
      · rename_i e
        rw [(es j b).mpr e,lp.single_apply_self,smul_eq_mul,mul_one]
      · rename_i e
        rw [lp.single_apply_ne _ _ _ (mt (es j b).mp e),smul_zero]
    unfold x start25 stop25
    rw [lp.coeFn_add,Pi.add_apply,et,et]
  have hd (k : ℕ) : det24 (signed25 h m) x k =
      ((![signed25 h m,-signed25 h m] (side23 k) : ℝ):ℂ)*x k :=
    laneDiag23_diag _ x k
  change block24 (signed25 h m) l x (start25 n) = _ ∧
    block24 (signed25 h m) l x (stop25 n) = _
  simp only [block24_apply,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
    hd,start25,stop25,flip24_slot,hx,side_slot23]
  simp [hne,hne.symm]

theorem driven25_read (c : Fin 2) (α : ℝ) (ω b : Frequency 2) (h l : ℝ) (m : Fin 2) (n : ℕ) :
    read25 (driven25 c α ω h l) b m n = contrast25 c α ω b (gap25 h m) := by
  have e := test25 c α ω b m n levels25 drive23 (blocks25 h l) (signed25 h m)
    (drive25_plane b n) (block25_plane h l m n)
  rw [(slots25 n).1,(slots25 n).2,show (1:ℝ)-8 = -7 by norm_num] at e
  exact e

theorem driven25_nonHS (c : Fin 2) {α : ℝ} (hp : 0 < α) (hu : α < Real.pi)
    (ω : Frequency 2) {h l : ℝ} (hw : Window24 (h,l)) (m : Fin 2) :
    (∀ n, (read25 (driven25 c α ω h l) (crest25 2) m n).re ≤ -3 * Real.sin α ∧
      (read25 (driven25 c α ω h l) (crest25 2) m n).re <
        (read25 (driven25 c α ω h l) 0 m n).re) ∧
    ¬ ∃ B : HS, ∀ n, B (stop25 n,start25 n) =
      read25 (driven25 c α ω h l) (crest25 2) m n -
      read25 (driven25 c α ω h l) 0 m n := by
  have hh : |h| ≤ 1/64 := hw.1
  have hg : gap25 h m ≤ -6 := by
    unfold gap25 signed25
    split <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2]
  have ht := contrast25_strong c hp hu ω hg
  simp only [driven25_read]
  exact ⟨fun _ => ht,no_hs25 (sub_ne_zero.mpr (fun e =>
    ht.2.ne (congrArg Complex.re e)))⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMWave.Uniform -/
section

/-! One perturbation size on the full external box, phase torus,
two channels and the entire detuning and exchange square. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory

theorem uniform25 (c : Fin 2) (α : ℝ) {ω : Frequency 2} (hω : ω ∈ box) (b : Frequency 2)
    {h l : ℝ} (hw : Window24 (h,l)) (m : Fin 2) :
    ∃ E : V →L[ℂ] V,
      (∀ y k, driven25 c α ω h l b m y k -
        source25 levels25 drive23 (blocks25 h l) b m y k = E y k) ∧
      ‖E‖ ≤ (4 * mass 1 amplitude20 + 73/16) * |α| := by
  obtain ⟨E,he,hn⟩ := driven25_bound c α ω b h l m
  refine ⟨E,he,hn.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))⟩
  have hc : |ω c| ≤ 1 := by
    rw [box,Metric.mem_closedBall,dist_zero_right] at hω
    exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm ω c).trans hω)
  have hp : ‖mv (drive23 (lift b))‖ ≤ 2 * mass 1 amplitude20 := by
    obtain ⟨ha,_,hs⟩ := small 1 cross_example24.1
    have hz := (real_lift b).mem zero_lt_one
    have ht : drive23 (lift b) = twin23 (synth (forcing amplitude20) (lift b)) :=
      twin_synth23 ha hz
    rw [ht]
    exact (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (mv_bound _)).trans
      ((twin_bound23 _).trans (mul_le_mul_of_nonneg_left ((ha.norm_synth hz).trans hs)
        (by norm_num)))
  have hb : ‖(Complex.I • blocks25 h l m : V →L[ℂ] V)‖ ≤ 1/32 := by
    rw [norm_smul,Complex.norm_I,one_mul]
    have heq : |signed25 h m| = |h| := by unfold signed25; split <;> simp
    have hs : Real.sqrt ((signed25 h m)^2 + l^2) ≤ 1/32 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by norm_num,?_⟩
      have hx : |signed25 h m| ≤ 1/64 := heq.trans_le hw.1
      have hy : |l| ≤ 1/64 := hw.2
      have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
      have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
      rw [sq_abs] at hx' hy'
      linarith only [hx',hy']
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    exact (block24_norm (signed25 h m) l x).trans_le
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  unfold boundedPart25
  have ht := (norm_add_le _ _).trans (add_le_add hp hb)
  linarith only [ht,hc]

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMWave.Compact -/
section

/-! Repeated disjoint entries give a lower bound in operator norm even
after subtraction of any compact operator. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMInfinite Filter Topology

theorem atom25_norm (k : ℕ) : ‖atom25 k‖ = 1 := by
  rw [atom25,lp.norm_single (by norm_num : (0:ENNReal) < 2),norm_one]

theorem stop25_inj : Function.Injective stop25 := by
  intro i j h
  exact (Nat.pair_eq_pair.mp (slot_inj23 1 h)).2

private theorem decay25 (x : Space25) {φ : ℕ → ℕ} (hi : StrictMono φ) :
    Tendsto (fun n => ‖x (stop25 (φ n))‖) atTop (𝓝 0) := by
  have h := ((lp.memℓp x).summable (by norm_num : 0 < (2:ENNReal).toReal)).comp_injective
    (stop25_inj.comp hi.injective)
  have hs : Tendsto (fun n => ‖x (stop25 (φ n))‖ ^ (2:ℕ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_ofNat,Real.rpow_two] using h.tendsto_atTop_zero
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt

theorem compact_distance25 {a : ℝ} (E : Space25 →L[ℂ] Space25)
    (hE : ∀ n, a ≤ ‖E (atom25 (start25 n)) (stop25 n)‖)
    (K : Space25 →L[ℂ] Space25) (hK : IsCompactOperator K) : a ≤ ‖E-K‖ := by
  obtain ⟨C,hC,h⟩ := (isCompactOperator_iff_image_closedBall_subset_compact
    K.toLinearMap zero_lt_one).mp hK
  have hk (n : ℕ) : K (atom25 (start25 n)) ∈ C := by
    apply h
    exact ⟨_,by rw [Metric.mem_closedBall,dist_zero_right,atom25_norm],rfl⟩
  obtain ⟨x,_,φ,hφ,ht⟩ := hC.tendsto_subseq hk
  have hs : Tendsto (fun n => ‖K (atom25 (start25 (φ n))) - x‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp ht
  have hl := (tendsto_const_nhds (x:=‖E-K‖)).add (hs.add (decay25 x hφ))
  rw [add_zero,add_zero] at hl
  apply ge_of_tendsto hl
  refine Eventually.of_forall fun n => ?_
  let u := atom25 (start25 (φ n))
  let j := stop25 (φ n)
  have e : E u j = (E-K) u j + ((K u-x : Space25) j + x j) := by
    change E u j = (E u j-K u j)+(K u j-x j+x j)
    ring
  have he := (E-K).le_opNorm u
  rw [show ‖u‖ = 1 from atom25_norm _,mul_one] at he
  apply (hE (φ n)).trans
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((small_coord _ _).trans he)
    ((norm_add_le _ _).trans (add_le_add_left (small_coord _ _) _)))

end KAMDrift.MatrixNF

end
end

/- KAMWave.Essential -/
section

/-! At angular zero the whole change of generators is a scalar
multiple of one projection. A separated sequence in its range
establishes the exact distance to the compact operators. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

def symProj25 := parProj25 _ (mate25_inv liftSwap25)
def probe25 (n : ℕ) := beam25 (start25 n) (stop25 n)
def delta25 (r : ℝ) : Space25 →L[ℂ] Space25 := symbol r • symProj25

theorem delta25_apply (r : ℝ) (x : Space25) (k : ℕ) :
    delta25 r x k = symbol r * avg25 k (mate25 liftSwap25 k) x := by
  change symbol r * symProj25 x k = _
  rw [symProj25,parProj25_apply]

theorem probe25_mem (n : ℕ) : probe25 n ∈ Metric.closedBall (0 : Space25) 2 := by
  rw [Metric.mem_closedBall,dist_zero_right,probe25,beam25]
  apply (norm_add_le _ _).trans
  rw [atom25_norm,atom25_norm,one_add_one_eq_two]

theorem probe25_eigen (n : ℕ) : symProj25 (probe25 n) = probe25 n := by
  let f := mate25 liftSwap25
  have hi : f (start25 n) = stop25 n := by
    unfold f; rw [start25,stop25,mate25_left,liftSwap25_hit]
  have hj : f (stop25 n) = start25 n := by rw [← hi]; exact mate25_inv _ _
  have hn := (sweep25_edge (0 : Fin 2) 0 n).ne
  apply lp.ext
  funext k
  rw [symProj25,parProj25_apply,avg25]
  have he : probe25 n (f k) = probe25 n k := by
    by_cases ha : k = start25 n
    · rw [ha,hi,probe25,beam25_left hn,beam25_right hn]
    by_cases hb : k = stop25 n
    · rw [hb,hj,probe25,beam25_left hn,beam25_right hn]
    have h1 : f k ≠ start25 n := fun e => hb ((mate25_inv _).injective (e.trans hj.symm))
    have h2 : f k ≠ stop25 n := fun e => ha ((mate25_inv _).injective (e.trans hi.symm))
    rw [probe25,beam25_off ha hb,beam25_off h1 h2]
  rw [he]
  ring

theorem probe25_separated {i j : ℕ} (h : i ≠ j) : 1 ≤ ‖probe25 i - probe25 j‖ := by
  have hn := (sweep25_edge (0 : Fin 2) 0 i).ne
  have h1 : stop25 i ≠ start25 j := by
    intro e
    have hh := congrArg side23 e
    simp [stop25,start25] at hh
  have h2 : stop25 i ≠ stop25 j := fun e => h (stop25_inj e)
  apply le_trans _ (small_coord _ (stop25 i))
  rw [lp.coeFn_sub,Pi.sub_apply,probe25,probe25,beam25_right hn,beam25_off h1 h2,sub_zero,norm_one]

theorem delta25_mod_compact (r : ℝ) (K : Space25 →L[ℂ] Space25) (hk : IsCompactOperator K) :
    |r| ≤ ‖delta25 r-K‖ := by
  obtain ⟨C,hC,h⟩ := (isCompactOperator_iff_image_closedBall_subset_compact
    K.toLinearMap (by norm_num : (0:ℝ) < 2)).mp hk
  have hc (n : ℕ) : K (probe25 n) ∈ C := h ⟨_,probe25_mem n,rfl⟩
  obtain ⟨x,_,φ,hφ,ht⟩ := hC.tendsto_subseq hc
  by_contra! hbad
  let ε := |r| - ‖delta25 r-K‖
  have he : 0 < ε := sub_pos.mpr hbad
  obtain ⟨n,hn⟩ := Metric.tendsto_atTop.mp ht (ε/2) (half_pos he)
  let y := probe25 (φ n) - probe25 (φ (n+1))
  have hy : 1 ≤ ‖y‖ := probe25_separated (hφ (Nat.lt_succ_self n)).ne
  have hky : ‖K y‖ < ε := by
    rw [show K y = K (probe25 (φ n)) - K (probe25 (φ (n+1))) from map_sub _ _ _,← dist_eq_norm]
    refine (dist_triangle_right _ _ x).trans_lt ?_
    exact (add_lt_add (hn n le_rfl) (hn (n+1) (Nat.le_succ n))).trans_eq (add_halves _)
  have hsy : symProj25 y = y := by unfold y; rw [map_sub,probe25_eigen,probe25_eigen]
  have hm : ‖delta25 r y‖ = |r| * ‖y‖ := by
    change ‖symbol r • symProj25 y‖ = _
    rw [hsy,norm_smul,symbol,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hb : ‖delta25 r y‖ ≤ ‖delta25 r-K‖ * ‖y‖ + ‖K y‖ := by
    rw [show delta25 r y = (delta25 r-K) y + K y from (sub_add_cancel _ _).symm]
    exact (norm_add_le _ _).trans (add_le_add ((delta25 r-K).le_opNorm y) le_rfl)
  have hu := mul_le_mul_of_nonneg_left hy he.le
  unfold ε at hky hu
  linarith only [hb,hm,hu,hky]

theorem delta25_norm (r : ℝ) : ‖delta25 r‖ = |r| := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun y => ?_) ?_
  · change ‖symbol r • symProj25 y‖ ≤ _
    rw [norm_smul,symbol,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hp : ‖y‖^2 = ‖symProj25 y‖^2 + ‖y-symProj25 y‖^2 :=
      parProj25_pythagoras _ (mate25_inv liftSwap25) y
    nlinarith only [hp,sq_nonneg (‖y-symProj25 y‖),norm_nonneg y]
  simpa only [sub_zero] using delta25_mod_compact r 0
    (show IsCompactOperator (0 : Space25 →L[ℂ] Space25) from
      ⟨{0},isCompact_singleton,Filter.mem_of_superset Filter.univ_mem (fun _ _ => rfl)⟩)

theorem sweep25_at_zero (c : Fin d) (α : ℝ) (ω : Frequency d) (G : Lin25 d)
    (m : Fin 2) (x : Space25) (k : ℕ) :
    (sweep25 c α).change ω G 0 m x k = G 0 m x k + delta25 (α*ω c) x k := by
  have h0 : base25 (0 : Frequency d) = fun _ => 1 := by funext j; simp [base25]
  simp only [Link25.change,Link25.undo,Link25.coeff,sweep25,h0,ripple25_one,
    inv_one,Circle.coe_one,Mask25.turn,par25_one,Mask25.push,parPush25,delta25_apply]
  simp [ripple25]

theorem sweep25_difference (c : Fin d) (α β : ℝ) (ω : Frequency d) (G : Lin25 d)
    (m : Fin 2) (x : Space25) (k : ℕ) :
    (sweep25 c α).change ω G 0 m x k - (sweep25 c β).change ω G 0 m x k =
      delta25 ((α-β)*ω c) x k := by
  rw [sweep25_at_zero,sweep25_at_zero,delta25_apply,delta25_apply,delta25_apply]
  simp only [symbol,Complex.ofReal_mul,Complex.ofReal_sub]
  ring

end KAMDrift.MatrixNF

end
end

/- KAMWave.Contrast -/
section

/-! The correction at the crest can be small in operator norm but
separated in that same norm from the whole class of compact operators. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

theorem raw_read25 (b : Frequency 2) (h l : ℝ) (m : Fin 2) (n : ℕ) :
    read25 (source25 levels25 drive23 (blocks25 h l)) b m n = 0 := by
  have hp := drive25_plane b n (stop25 n) (by simp) (start25 n) (by simp)
  have hb := (block25_plane h l m n 1 0).2
  rw [one_smul,zero_smul,add_zero,mul_zero] at hb
  have hn := (sweep25_edge (0 : Fin 2) 0 n).ne
  have he : atom25 (start25 n) (stop25 n) = 0 := by
    rw [atom25,lp.single_apply_ne _ _ _ hn.symm]
  rw [read25,source25,lp.coeFn_smul,Pi.smul_apply,hb,he,atom25,mv_single,hp]
  simp

def Visible25 (c : Fin 2) (α : ℝ) (ω : Frequency 2) (h l : ℝ) (m : Fin 2) :=
  ∃ E : V →L[ℂ] V,
    (∀ y k, driven25 c α ω h l (crest25 2) m y k -
      source25 levels25 drive23 (blocks25 h l) (crest25 2) m y k = E y k) ∧
    ‖E‖ ≤ (2 * ‖boundedPart25 drive23 (blocks25 h l) (crest25 2) m‖ + 7/2 + |ω c|) * |α| ∧
    (∀ K : V →L[ℂ] V, IsCompactOperator K → 3 * Real.sin α ≤ ‖E-K‖) ∧
    ¬ IsCompactOperator E

theorem visible25 (c : Fin 2) {α : ℝ} (hp : 0 < α) (hu : α < Real.pi)
    (ω : Frequency 2) {h l : ℝ} (hw : Window24 (h,l)) (m : Fin 2) :
    Visible25 c α ω h l m := by
  obtain ⟨E,he,hn⟩ := driven25_bound c α ω (crest25 2) h l m
  have hb : ∀ n, 3 * Real.sin α ≤ ‖E (atom25 (start25 n)) (stop25 n)‖ := by
    intro n
    rw [← he]
    change _ ≤ ‖read25 (driven25 c α ω h l) (crest25 2) m n -
      read25 (source25 levels25 drive23 (blocks25 h l)) (crest25 2) m n‖
    rw [raw_read25,sub_zero]
    apply le_trans _ (Complex.abs_re_le_norm _)
    have h1 := ((driven25_nonHS c hp hu ω hw m).1 n).1
    exact (by linarith only [h1] : 3 * Real.sin α ≤
      -(read25 (driven25 c α ω h l) (crest25 2) m n).re).trans (neg_le_abs _)
  refine ⟨E,he,hn,compact_distance25 E hb,fun hk => ?_⟩
  have hh := compact_distance25 E hb E hk
  rw [sub_self,norm_zero] at hh
  linarith only [hh,Real.sin_pos_of_pos_of_lt_pi hp hu]

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMWave.Observe -/
section

/-! The change of a matrix entry is seen in physical time from every
initial base point. The two observing times work simultaneously for
every copy, channel and admissible pair of coefficients. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {ω ν : Frequency 2}

theorem free25_coord {δ τ : ℝ} (hd : 0 < δ) (hf : Free18 (Fin.append ν ω) δ τ)
    (c : Fin 2) : ω c ≠ 0 := by
  intro he
  let i := Fin.natAdd 2 c
  let k : Mode (2+2) := Pi.single i 1
  have hk : k ≠ 0 := by
    intro e
    have hi := congrFun e i
    simp [k] at hi
  have hz : mode k (Fin.append ν ω) = 0 := by
    unfold mode
    rw [Finset.sum_eq_single i]
    · rw [show Fin.append ν ω i = ω c by unfold i; rw [Fin.append_right],he,mul_zero]
    · intro j _ hj
      simp [k,Pi.single_eq_of_ne hj]
    simp
  have h := hf k hk
  rw [hz,abs_zero,zero_mul] at h
  linarith

def Timed25 (ω : Frequency 2) :=
  ∀ (b : Frequency 2) (c : Fin 2), ∃ t₀ t₁ : ℝ, ∀ α : ℝ, 0 < α → α < Real.pi →
    ∀ h l, Window24 (h,l) → ∀ m n,
      (read25 (driven25 c α ω h l) (b+t₀ • ω) m n).re = 0 ∧
      (read25 (driven25 c α ω h l) (b+t₁ • ω) m n).re ≤ -3 * Real.sin α

theorem timed25 {δ τ : ℝ} (hd : 0 < δ) (hf : Free18 (Fin.append ν ω) δ τ) :
    Timed25 ω := by
  intro b c
  have he := free25_coord hd hf c
  let t := fun u : ℝ => (u - b c)/ω c
  have ht (u : ℝ) : (b+t u • ω) c = u := by
    change b c + ((u - b c)/ω c) * ω c = u
    rw [div_mul_cancel₀ _ he,add_sub_cancel]
  refine ⟨t 0,t (Real.pi/2),fun α hp hu h l hw m n => ?_⟩
  have hz : read25 (driven25 c α ω h l) (b+t 0 • ω) m n =
      contrast25 c α ω 0 (gap25 h m) := by
    rw [driven25_read,contrast25,ht,contrast25,Pi.zero_apply]
  have hc : read25 (driven25 c α ω h l) (b+t (Real.pi/2) • ω) m n =
      read25 (driven25 c α ω h l) (crest25 2) m n := by
    rw [driven25_read,driven25_read,contrast25,contrast25,ht]
    rfl
  rw [hz,contrast25_zero,hc]
  exact ⟨by simp [symbol],((driven25_nonHS c hp hu ω hw m).1 n).1⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMWave.Main -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory Topology
variable {d : ℕ}

theorem sweep25_close (c : Fin d) (α : ℝ) (X : Graph25 d) (p : Ang25 d) (q : Ang25 2) :
    ‖chart25 [sweep25 c α] X p q - X p q‖ ≤ |α| * ‖X p q‖ := by
  have he := net25_close [sweep25 c α] p (X p q)
  rw [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_right (ripple25_small c α p) (norm_nonneg _))

theorem sweep25_analytic (c : Fin d) (X : Graph25 d) (p : Ang25 d) (q : Ang25 2) (a : ℝ) :
    AnalyticAt ℝ (fun α => chart25 [sweep25 c α] X p q) a := by
  let Y : Pair25 := fun j => parProj25 _ (mate25_inv liftSwap25) (X p q j)
  have e : (fun α => chart25 [sweep25 c α] X p q) =
      (fun α => X p q + (((ripple25 c α).val p : ℂ)-1) • Y) := rfl
  rw [e]
  exact analyticAt_const.add (((ripple25_analytic c p a).sub analyticAt_const).smul analyticAt_const)

theorem sweep25_lipschitz (c : Fin d) (α β : ℝ) (X : Graph25 d) (p : Ang25 d) (q : Ang25 2) :
    ‖chart25 [sweep25 c α] X p q - chart25 [sweep25 c β] X p q‖ ≤ |α-β| * ‖X p q‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  let y := X p q m
  let u := ((ripple25 c α).val p : ℂ)
  let v := ((ripple25 c β).val p : ℂ)
  have hy : ‖symProj25 y‖ ≤ ‖y‖ := by
    have e : ‖y‖^2 = ‖symProj25 y‖^2 + ‖y-symProj25 y‖^2 :=
      parProj25_pythagoras _ (mate25_inv liftSwap25) y
    nlinarith only [e,norm_nonneg y,sq_nonneg (‖y-symProj25 y‖)]
  change ‖y+(u-1) • symProj25 y - (y+(v-1) • symProj25 y)‖ ≤ _
  rw [add_sub_add_left_eq_sub,← sub_smul,sub_sub_sub_cancel_right,norm_smul]
  exact mul_le_mul (ripple25_lip c α β p) (hy.trans (norm_le_pi_norm (X p q) m))
    (norm_nonneg _) (abs_nonneg _)

theorem sweep25_all_time {U : Time25 d} {X : Graph25 d} {ω : Frequency d} {ν : Frequency 2}
    {ρ : ℝ} (H : Torus21 U ω ν ρ X) (c : Fin d) (α β t : ℝ) (p : Ang25 d) (q : Ang25 2) :
    let Y := fun a => chart25 [sweep25 c a] X
    let W := fun a => orbit25 [sweep25 c a] U
    ‖(W α t (p,Y α p q)).2 - (W β t (p,Y β p q)).2‖ ≤ |α-β| * ‖(U t (p,X p q)).2‖ := by
  dsimp only
  have hs (a : ℝ) : Extends25 [sweep25 c a] ρ := by
    intro L hL
    rw [List.mem_singleton] at hL
    subst L
    exact (ripple25_entire c a).extendsOn ρ
  rw [(H.wave _ (hs α)).rotate,(H.wave _ (hs β)).rotate,H.rotate]
  exact sweep25_lipschitz c α β X _ _

namespace TwoAngles

def Witness25 (ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ u : ℝ) (Z : Chart24 2),
    (ω,u) ∈ K ∧ 0 < δ ∧ Free18 (Fin.append ν ω) δ 6 ∧
    ∀ ls, Extends25 ls (1/2) → Dynamics25 ls ω levels25 drive23 (family25 ls Ψ) ∧
      ∀ h : ℝ × ℝ, Window24 h →
      Torus21 (family25 ls Ψ h) ω ν (1/2) (atlas25 ls Z (same21 u,h)) ∧
      (∀ t p q, Active24 h.1 h.2 (family25 ls Ψ h t (p,atlas25 ls Z (same21 u,h) p q)).2) ∧
      ∀ t p q,
        let e := ‖(family25 ls Ψ h t (p,atlas25 ls Z (same21 u,h) p q)).2 -
          (family25 ls Ψ 0 t (p,atlas25 ls Z (same21 u,0) p q)).2‖
        ‖h‖/40 ≤ e ∧ e ≤ 14*|h.1| + |h.2|

theorem Witness24.wave {ω : Frequency 2} {K : Set (Frequency 2 × ℝ)} (H : Witness24 ω K) :
    Witness25 ω K := by
  obtain ⟨Ψ,ν,δ,u,Z,hΨ,hu,hd,hf,ht⟩ := H
  refine ⟨Ψ,ν,δ,u,Z,hu,hd,hf,fun ls hs => ⟨hΨ.wave ls,fun h hh => ?_⟩⟩
  obtain ⟨hc,ha,hb⟩ := ht h hh
  refine ⟨hc.wave ls hs,?_,?_⟩
  · intro t p q
    rw [family25,atlas25,orbit25_graph]
    exact active25 _ _ (ha t p q)
  intro t p q
  dsimp only [atlas25]
  rw [track25 hΨ]
  exact hb t p q

theorem wave_example25 :
    (∀ n, levels25 (start25 n) = 1 ∧ levels25 (stop25 n) = 8) ∧
    (∀ (ω : Frequency 2) (c : Fin 2) (α : ℝ), 0 < α → α < Real.pi →
      ∀ h l, Window24 (h,l) → ∀ m, Visible25 c α ω h l m) ∧
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss25 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ ω ∈ S, Wave25 ω sizes20 (forcing amplitude20) repeats18 (G ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Witness25 ω K ∧ Timed25 ω := by
  obtain ⟨_,_,_,_,_,S,hS,_,G,J,K,hR,hL,h⟩ := cross_example24
  exact ⟨slots25,fun ω c _ hp hu _ _ hw m => visible25 c hp hu ω hw m,
    S,hS,G,J,K,hR,hL.wave,fun ω hw => ⟨(h ω hw).1.wave,(h ω hw).2.wave,by
      obtain ⟨_,_,_,_,_,_,_,hd,hf,_⟩ := (h ω hw).2
      exact timed25 hd hf⟩⟩

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMLimit.Basic -/
section

/-! Ordered products, with the newest factor acting on the left. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
abbrev Op26 := Space25 →L[ℂ] Space25

structure Train26 (d : ℕ) where
  link : ℕ → Link25 d
  cost : ℕ → ℝ
  summable : Summable cost
  bound : ∀ n p, ‖((link n).phase.val p : ℂ)-1‖ ≤ cost n

namespace Train26
variable {d : ℕ} (T : Train26 d)

def front (p : Ang25 d) : ℕ → Op26
  | 0 => ContinuousLinearMap.id ℂ _
  | n+1 => ((T.link n).mask.clm ((T.link n).phase.val p)).comp (front p n)

def back (p : Ang25 d) : ℕ → Op26
  | 0 => ContinuousLinearMap.id ℂ _
  | n+1 => (back p n).comp ((T.link n).mask.clm (((T.link n).phase.val p)⁻¹ : Circle))

def Hol (ρ : ℝ) (top : Ang25 d → Op26) :=
  ∃ A : Point d → Op26, DifferentiableOn ℂ A (strip d ρ) ∧ ∀ b, A (lift b) = top (base25 b)

def steps : ℕ → List (Link25 d)
  | 0 => []
  | n+1 => T.link n :: steps n

end Train26
end KAMDrift.MatrixNF

end
end

/- KAMLimit.Locality -/
section

/-! Each coordinate lies in a subnetwork isolated from its complement.
Its last active layer may depend on that subnetwork. -/
noncomputable section
namespace KAMDrift.MatrixNF.Train26
variable {d : ℕ}

def Local (T : Train26 d) : Prop :=
  ∀ k : ℕ, ∃ (C : Set ℕ) (N : ℕ), k ∈ C ∧ ∀ n, ∃ (i j : ℕ) (h : i ≠ j),
    (T.link n).mask = Mask25.pair i j h ∧ (i ∈ C ↔ j ∈ C) ∧ (i ∈ C → n < N)

end KAMDrift.MatrixNF.Train26

end
end

/- KAMLimit.ProductCore -/
section

/-! Affine extension of a single step in the operator norm. -/
noncomputable section
namespace KAMDrift.MatrixNF

theorem Mask25.clm_affine (M : Mask25) (z : ℂ) :
    M.clm z = 1 + (z-1) • (1-M.clm 0) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [add_apply,one_apply_eq_self,
    smul_apply,sub_apply,Mask25.clm_apply]
  apply lp.ext
  funext k
  cases M <;>
    simp only [Mask25.turn,turn25_apply,par25_apply,lp.coeFn_add,lp.coeFn_smul,lp.coeFn_sub,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem Mask25.clm_diff (M : Mask25) : Differentiable ℂ M.clm := by
  have he : M.clm = fun z => 1 + (z-1) • (1-M.clm 0) := funext M.clm_affine
  rw [he]
  fun_prop

end KAMDrift.MatrixNF

end
end

/- KAMLimit.Product -/
section

/-! Ordered products of summably small unitary links converge in operator
norm, uniformly on the real torus. The inverse products have the very
same error estimate. No commutator or support hypotheses are used here. -/

noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology

theorem op26_tendsto {F : ℕ → Op26} {u : ℕ → Space25} {A : Op26} {x : Space25}
    (hf : Tendsto F atTop (𝓝 A)) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => F n (u n)) atTop (𝓝 (A x)) :=
  (show Continuous (fun p : Op26 × Space25 => p.1 p.2) from
    continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (hf.prodMk_nhds hu)

namespace Train26
variable {d : ℕ} (T : Train26 d)

theorem cost_nn (n : ℕ) : 0 ≤ T.cost n := (norm_nonneg _).trans (T.bound n 1)

theorem front_norm (p : Ang25 d) (n : ℕ) (x : Space25) :
    ‖T.front p n x‖ = ‖x‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [front,ContinuousLinearMap.comp_apply,Mask25.clm_apply,Mask25.isometry,ih]

theorem back_norm (p : Ang25 d) (n : ℕ) (x : Space25) :
    ‖T.back p n x‖ = ‖x‖ := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [back,ContinuousLinearMap.comp_apply,ih,Mask25.clm_apply,Mask25.isometry]

theorem front_back (p : Ang25 d) (n : ℕ) (x : Space25) :
    T.front p n (T.back p n x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [front,back,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,ih,
      Mask25.clm_apply,Mask25.clm_apply]
    exact (T.link n).act_undo p x

theorem back_front (p : Ang25 d) (n : ℕ) (x : Space25) :
    T.back p n (T.front p n x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [front,back,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
      Mask25.clm_apply,Mask25.clm_apply]
    change T.back p n ((T.link n).undo p ((T.link n).act p _)) = _
    rw [Link25.undo_act,ih]

theorem front_step (p : Ang25 d) (n : ℕ) :
    dist (T.front p n) (T.front p n.succ) ≤ T.cost n := by
  rw [dist_comm,dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (T.cost_nn n) fun x => ?_
  rw [sub_apply,front,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
  refine (Mask25.close _ _ _).trans ?_
  rw [T.front_norm]
  exact mul_le_mul_of_nonneg_right (T.bound n p) (norm_nonneg _)

theorem back_step (p : Ang25 d) (n : ℕ) :
    dist (T.back p n) (T.back p n.succ) ≤ T.cost n := by
  rw [dist_comm,dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (T.cost_nn n) fun x => ?_
  rw [sub_apply,← T.front_norm p n.succ, map_sub,T.front_back,front,
    ContinuousLinearMap.comp_apply,T.front_back,Mask25.clm_apply,norm_sub_rev]
  exact (Mask25.close _ _ _).trans (mul_le_mul_of_nonneg_right (T.bound n p) (norm_nonneg _))

def top (p : Ang25 d) : Op26 := limUnder atTop (T.front p)

def bottom (p : Ang25 d) : Op26 := limUnder atTop (T.back p)

theorem front_lim (p : Ang25 d) : Tendsto (T.front p) atTop (𝓝 (T.top p)) :=
  (cauchySeq_of_dist_le_of_summable _ (T.front_step p) T.summable).tendsto_limUnder

theorem back_lim (p : Ang25 d) : Tendsto (T.back p) atTop (𝓝 (T.bottom p)) :=
  (cauchySeq_of_dist_le_of_summable _ (T.back_step p) T.summable).tendsto_limUnder

theorem front_tail (p : Ang25 d) (n : ℕ) :
    ‖T.front p n - T.top p‖ ≤ ∑' i, T.cost (n+i) := by
  rw [← dist_eq_norm]
  exact dist_le_tsum_of_dist_le_of_tendsto _ (T.front_step p) T.summable (T.front_lim p) n

theorem back_tail (p : Ang25 d) (n : ℕ) :
    ‖T.back p n - T.bottom p‖ ≤ ∑' i, T.cost (n+i) := by
  rw [← dist_eq_norm]
  exact dist_le_tsum_of_dist_le_of_tendsto _ (T.back_step p) T.summable (T.back_lim p) n

theorem top_close (p : Ang25 d) : ‖T.top p - 1‖ ≤ ∑' i, T.cost i := by
  rw [norm_sub_rev]
  simpa only [zero_add,front,show ContinuousLinearMap.id ℂ Space25 = 1 from rfl] using T.front_tail p 0

theorem bottom_close (p : Ang25 d) : ‖T.bottom p - 1‖ ≤ ∑' i, T.cost i := by
  rw [norm_sub_rev]
  simpa only [zero_add,back,show ContinuousLinearMap.id ℂ Space25 = 1 from rfl] using T.back_tail p 0

theorem front_apply_lim (p : Ang25 d) (x : Space25) :
    Tendsto (fun n => T.front p n x) atTop (𝓝 (T.top p x)) :=
  op26_tendsto (T.front_lim p) tendsto_const_nhds

theorem back_apply_lim (p : Ang25 d) (x : Space25) :
    Tendsto (fun n => T.back p n x) atTop (𝓝 (T.bottom p x)) :=
  op26_tendsto (T.back_lim p) tendsto_const_nhds

theorem top_bottom (p : Ang25 d) (x : Space25) :
    T.top p (T.bottom p x) = x := by
  have h := op26_tendsto (T.front_lim p) (T.back_apply_lim p x)
  simp only [T.front_back] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem bottom_top (p : Ang25 d) (x : Space25) :
    T.bottom p (T.top p x) = x := by
  have h := op26_tendsto (T.back_lim p) (T.front_apply_lim p x)
  simp only [T.back_front] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem top_norm (p : Ang25 d) (x : Space25) : ‖T.top p x‖ = ‖x‖ := by
  have h := (T.front_apply_lim p x).norm
  simp only [T.front_norm] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem bottom_norm (p : Ang25 d) (x : Space25) : ‖T.bottom p x‖ = ‖x‖ := by
  rw [← T.top_norm p (T.bottom p x),T.top_bottom]

theorem front_cont (n : ℕ) : Continuous (fun p => T.front p n) := by
  induction n with
  | zero => simp only [front]; exact continuous_const
  | succ n ih =>
    simp only [front]
    exact (Mask25.clm_diff _).continuous.comp
      (continuous_subtype_val.comp (T.link n).phase.cont) |>.clm_comp ih

theorem back_cont (n : ℕ) : Continuous (fun p => T.back p n) := by
  induction n with
  | zero => simp only [back]; exact continuous_const
  | succ n ih =>
    simp only [back]
    exact ih.clm_comp <| (Mask25.clm_diff _).continuous.comp
      (continuous_subtype_val.comp (T.link n).phase.cont.inv)

theorem tail_zero : Tendsto (fun n => ∑' i, T.cost (n+i)) atTop (𝓝 0) := by
  simpa only [Nat.add_comm] using tendsto_sum_nat_add T.cost

theorem front_uniform :
    TendstoUniformly (fun n p => T.front p n) T.top atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [T.tail_zero.eventually (gt_mem_nhds hε)] with n hn p
  rw [dist_comm,dist_eq_norm]
  exact (T.front_tail p n).trans_lt hn

theorem back_uniform :
    TendstoUniformly (fun n p => T.back p n) T.bottom atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [T.tail_zero.eventually (gt_mem_nhds hε)] with n hn p
  rw [dist_comm,dist_eq_norm]
  exact (T.back_tail p n).trans_lt hn

theorem top_cont : Continuous T.top :=
  T.front_uniform.continuous (Eventually.of_forall T.front_cont).frequently

theorem bottom_cont : Continuous T.bottom :=
  T.back_uniform.continuous (Eventually.of_forall T.back_cont).frequently

end Train26
end KAMDrift.MatrixNF

end
end

/- KAMLimit.Jet -/
section

/-! Finite tangent maps on the full sequence space. No square-summability
of a coordinate velocity is assumed. -/
noncomputable section
namespace KAMDrift.MatrixNF.Train26
open KAMGeneral.Band KAMGeneral.Divisor Filter Topology
variable {d : ℕ} (T : Train26 d)

def jet (ω : Frequency d) (p : Ang25 d) (x : Space25) (v : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0 => v
  | n+1 =>
    let L := T.link n
    let z : ℂ := L.phase.val p
    L.mask.push z (L.coeff ω p * z) (T.front p n x) (jet ω p x v n)

theorem jet_linear (ω : Frequency d) (p : Ang25 d) (a : ℂ)
    (x y : Space25) (v w : ℕ → ℂ) (n k : ℕ) :
    T.jet ω p (a • x+y) (fun i => a*v i+w i) n k =
      a*T.jet ω p x v n k + T.jet ω p y w n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have he := funext ih
    simp only [jet,map_add,map_smul,he]
    exact Mask25.push_linear _ _ _ _ _ _ _ _ _

theorem jet_add (ω : Frequency d) (p : Ang25 d) (x y : Space25)
    (v : ℕ → ℂ) (n k : ℕ) :
    T.jet ω p x (fun i => v i+y i) n k = T.jet ω p x v n k + T.front p n y k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have he := funext ih
    simp only [jet,he,front,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
    exact (Mask25.push_add _ _ _ _ _ _ _).symm

theorem jet_deriv (ω b : Frequency d) (t : ℝ) (x : ℝ → Space25) (v : ℕ → ℂ)
    (h : ∀ k, HasDerivAt (fun s => x s k) (v k) t) (n k : ℕ) :
    HasDerivAt (fun s => T.front (base25 (b+s • ω)) n (x s) k)
      (T.jet ω (base25 (b+t • ω)) (x t) v n k) t := by
  induction n generalizing k with
  | zero => exact h k
  | succ n ih =>
    simp only [front,ContinuousLinearMap.comp_apply,Mask25.clm_apply,jet]
    exact (T.link n).mask.deriv (x:=fun s => T.front (base25 (b+s • ω)) n (x s))
      ((T.link n).phase.deriv ω b t) ih k

theorem back_diff (ω b : Frequency d) (t : ℝ) (y : ℝ → Space25)
    (h : ∀ k, DifferentiableAt ℝ (fun s => y s k) t) (n k : ℕ) :
    DifferentiableAt ℝ (fun s => T.back (base25 (b+s • ω)) n (y s) k) t := by
  induction n generalizing y with
  | zero => exact h k
  | succ n ih =>
    simp only [back,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
    apply ih (fun s => (T.link n).undo (base25 (b+s • ω)) (y s))
    intro j
    exact ((T.link n).mask.deriv (x:=y) (v:=fun i => deriv (fun s => y s i) t)
      (phase25_inv_deriv (T.link n).phase ω b t) (fun i => (h i).hasDerivAt) j).differentiableAt

/-- The finite transformed coefficient can be evaluated on the forward
image, without putting the unbounded diagonal into the Hilbert space. -/
theorem jet_system (ω b : Frequency d) (G : Lin25 d) (m : Fin 2) (x : Space25) (n : ℕ) :
    system25 ω G (T.steps n) b m (T.front (base25 b) n x) =
    T.jet ω (base25 b) x (G b m x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [steps,system25,front,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
    change (T.link n).change ω (system25 ω G (T.steps n)) b m
      ((T.link n).act (base25 b) (T.front (base25 b) n x)) = _
    simp only [Link25.change,Link25.undo_act,ih,jet]

end KAMDrift.MatrixNF.Train26

end
end

/- KAMLimit.Rows -/
section

/-! A finite cut for testing a single coordinate. A different cut may be
used for every coordinate. Cut supports may overlap. -/
noncomputable section
namespace KAMDrift.MatrixNF.Train26
open KAMGeneral.Band KAMGeneral.Divisor Filter Topology
variable {d : ℕ} {T : Train26 d} {C : Set ℕ} {N : ℕ}

def Cut (T : Train26 d) (C : Set ℕ) (N : ℕ) :=
  ∀ n, ∃ (i j : ℕ) (h : i ≠ j), (T.link n).mask = Mask25.pair i j h ∧
    (i ∈ C ↔ j ∈ C) ∧ (i ∈ C → n < N)

theorem Cut.forward (H : T.Cut C N) (p : Ang25 d) (x : Space25)
    (n : ℕ) (hn : N ≤ n) (k : ℕ) (hk : k ∈ C) :
    T.front p n x k = T.front p N x k := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨i,j,h,e,hi,hj⟩ := H n
    have hm : i ∉ C := fun hu => (hj hu).not_ge hn
    have hki : k ≠ i := by rintro rfl; contradiction
    have hkj : k ≠ j := by rintro rfl; exact hm (hi.mpr hk)
    rw [front,ContinuousLinearMap.comp_apply,Mask25.clm_apply,e,Mask25.turn,turn25_off hki hkj,ih]

theorem Cut.row (H : T.Cut C N) (p : Ang25 d) (x : Space25) (k : ℕ) (hk : k ∈ C) :
    T.top p x k = T.front p N x k := by
  have h : Tendsto (fun n => T.front p n x k) atTop (𝓝 (T.top p x k)) :=
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).continuous.continuousAt.tendsto.comp (T.front_apply_lim p x)
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (H.forward p x n hn k hk).symm))

theorem Cut.pull (H : T.Cut C N) (p : Ang25 d) (n : ℕ)
    (x y : Space25) (he : ∀ k ∈ C, x k = y k) :
    ∀ k ∈ C, T.back p n x k = T.back p n y k := by
  induction n generalizing x y with
  | zero => exact he
  | succ n ih =>
    obtain ⟨i,j,h,e,hi,_⟩ := H n
    simp only [back,ContinuousLinearMap.comp_apply,Mask25.clm_apply,e,Mask25.turn]
    apply ih
    intro k hk
    by_cases hu : i ∈ C
    · simp only [turn25_apply,avg25,he i hu,he j (hi.mp hu),he k hk]
    have hki : k ≠ i := by rintro rfl; contradiction
    have hkj : k ≠ j := by rintro rfl; exact hu (hi.mpr hk)
    rw [turn25_off hki hkj,turn25_off hki hkj,he k hk]

theorem Cut.inverse (H : T.Cut C N) (p : Ang25 d) (x : Space25) (k : ℕ) (hk : k ∈ C) :
    T.bottom p x k = T.back p N x k := by
  have he (j) (hj : j ∈ C) : T.front p N (T.bottom p x) j = x j := by
    rw [← H.row p _ j hj,T.top_bottom]
  simpa only [T.back_front] using H.pull p N _ _ he k hk

theorem Cut.tangent (H : T.Cut C N) (ω : Frequency d) (p : Ang25 d)
    (x : Space25) (v : ℕ → ℂ) (n : ℕ) (hn : N ≤ n) (k : ℕ) (hk : k ∈ C) :
    T.jet ω p x v n k = T.jet ω p x v N k := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨i,j,h,e,hi,hj⟩ := H n
    have hm : i ∉ C := fun hu => (hj hu).not_ge hn
    have hki : k ≠ i := by rintro rfl; contradiction
    have hkj : k ≠ j := by rintro rfl; exact hm (hi.mpr hk)
    simp only [jet,e,Mask25.push,push25,beam25_off hki hkj,mul_zero,add_zero,ih]

theorem Cut.cancel (H : T.Cut C N) (ω : Frequency d) (p : Ang25 d)
    (x : Space25) (v w : ℕ → ℂ) (n : ℕ)
    (he : ∀ k ∈ C, T.jet ω p x v n k = T.jet ω p x w n k) :
    ∀ k ∈ C, v k = w k := by
  induction n with
  | zero => exact he
  | succ n ih =>
    obtain ⟨i,j,h,e,hi,_⟩ := H n
    apply ih
    let z : ℂ := (T.link n).phase.val p
    have hz : z ≠ 0 := Circle.coe_ne_zero _
    let u := T.jet ω p x v n
    let r := T.jet ω p x w n
    let y := T.front p n x
    let b := (T.link n).coeff ω p * z
    have hq (k) (hk : k ∈ C) : push25 i j z b y u k = push25 i j z b y r k := by
      simpa only [jet,e,Mask25.push] using he k hk
    intro k hk
    change u k = r k
    by_cases ha : i ∈ C
    · have hm := hq i ha
      have hn := hq j (hi.mp ha)
      simp only [push25,beam25_left h,beam25_right h,avg25,mul_one] at hm hn
      have heq : avg25 i j u = avg25 i j r := by
        apply mul_left_cancel₀ hz
        unfold avg25
        linear_combination hm/2 + hn/2
      have h0 := hq k hk
      rw [push25,push25,heq] at h0
      exact add_right_cancel h0
    have hki : k ≠ i := by rintro rfl; contradiction
    have hkj : k ≠ j := by rintro rfl; exact ha (hi.mpr hk)
    simpa only [push25,beam25_off hki hkj,mul_zero,add_zero] using hq k hk

end KAMDrift.MatrixNF.Train26

end
end

/- KAMLimit.Velocity -/
section

/-! The limit velocity acts on arbitrary sequences. It is defined before
any choice of invariant graph, and recovered as a limit on transported
inputs. -/
noncomputable section
namespace KAMDrift.MatrixNF.Train26
open KAMGeneral.Band KAMGeneral.Divisor Filter Topology
variable {d : ℕ} {T : Train26 d} {C : Set ℕ} {N : ℕ}

def velocity (T : Train26 d) (ω : Frequency d) (p : Ang25 d)
    (x : Space25) (v : ℕ → ℂ) (k : ℕ) : ℂ :=
  limUnder atTop (fun n => T.jet ω p x v n k)

def change (T : Train26 d) (ω : Frequency d) (G : Lin25 d) : Lin25 d := fun b m y =>
  let p := base25 b
  let x := T.bottom p y
  T.velocity ω p x (G b m x)

theorem Cut.vel (H : T.Cut C N) (ω : Frequency d) (p : Ang25 d)
    (x : Space25) (v : ℕ → ℂ) (k : ℕ) (hk : k ∈ C) :
    T.velocity ω p x v k = T.jet ω p x v N k := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (H.tangent ω p x v n hn k hk).symm

theorem Local.cut (H : T.Local) (k : ℕ) : ∃ C N, k ∈ C ∧ T.Cut C N := H k

theorem Local.linear (H : T.Local) {G : Lin25 d} (hg : Linear25 G) (ω : Frequency d) :
    Linear25 (T.change ω G) := by
  intro b m x y a k
  obtain ⟨C,N,hk,h⟩ := H.cut k
  simp only [change,map_add,map_smul,h.vel ω _ _ _ _ hk]
  rw [funext (hg b m _ _ a)]
  exact T.jet_linear _ _ _ _ _ _ _ _ _

theorem Local.add (H : T.Local) (ω : Frequency d) (p : Ang25 d)
    (x y : Space25) (v : ℕ → ℂ) (k : ℕ) :
    T.velocity ω p x (fun j => v j + y j) k = T.velocity ω p x v k + T.top p y k := by
  obtain ⟨C,N,hk,h⟩ := H.cut k
  rw [h.vel _ _ _ _ k hk,h.vel _ _ _ _ k hk,h.row p _ k hk,T.jet_add]

theorem Local.injective (H : T.Local) (ω : Frequency d) (p : Ang25 d) (x : Space25) :
    Function.Injective (T.velocity ω p x) := by
  intro v w e
  funext k
  obtain ⟨C,N,hk,h⟩ := H.cut k
  refine h.cancel ω p x v w N (fun i hi => ?_) k hk
  rw [← h.vel _ _ _ _ i hi,← h.vel _ _ _ _ i hi,e]

theorem Local.on_front (H : T.Local) (ω b : Frequency d) (G : Lin25 d) (m : Fin 2)
    (x : Space25) (k : ℕ) :
    ∀ᶠ n in atTop, system25 ω G (T.steps n) b m (T.front (base25 b) n x) k =
      T.change ω G b m (T.top (base25 b) x) k := by
  obtain ⟨C,N,hk,h⟩ := H.cut k
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [T.jet_system,change,T.bottom_top,h.vel ω _ _ _ k hk]
  exact h.tangent _ _ _ _ n hn k hk

theorem Local.deriv (H : T.Local) (ω b : Frequency d) (t : ℝ) (x : ℝ → Space25)
    (v : ℕ → ℂ) (h : ∀ k, HasDerivAt (fun s => x s k) (v k) t) (k : ℕ) :
    HasDerivAt (fun s => T.top (base25 (b+s • ω)) (x s) k)
      (T.velocity ω (base25 (b+t • ω)) (x t) v k) t := by
  obtain ⟨C,N,hk,hc⟩ := H.cut k
  simp only [hc.row _ _ k hk,hc.vel _ _ _ _ k hk]
  exact T.jet_deriv _ _ _ _ _ h N k

theorem Local.diff (H : T.Local) (ω b : Frequency d) (t : ℝ) (y : ℝ → Space25)
    (h : ∀ k, DifferentiableAt ℝ (fun s => y s k) t) (k : ℕ) :
    DifferentiableAt ℝ (fun s => T.bottom (base25 (b+s • ω)) (y s) k) t := by
  obtain ⟨C,N,hk,hc⟩ := H.cut k
  simp only [hc.inverse _ _ k hk]
  exact T.back_diff _ _ _ _ h N k

end KAMDrift.MatrixNF.Train26

end
end

/- KAMLimit.Fibre -/
section

/-! The two physical channels carry the same limiting operator.
The resulting bundle map preserves the cubic and the masses, and has
the same uniform error estimates as the single-channel products. -/
noncomputable section
namespace KAMDrift.MatrixNF.Train26
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} (T : Train26 d)

def act (p : Ang25 d) : Pair25 →L[ℂ] Pair25 :=
  ContinuousLinearMap.pi fun m => (T.top p).comp (ContinuousLinearMap.proj m)

def undo (p : Ang25 d) : Pair25 →L[ℂ] Pair25 :=
  ContinuousLinearMap.pi fun m => (T.bottom p).comp (ContinuousLinearMap.proj m)

theorem act_apply (p : Ang25 d) (x : Pair25) (m : Fin 2) :
    T.act p x m = T.top p (x m) := rfl

theorem undo_apply (p : Ang25 d) (x : Pair25) (m : Fin 2) :
    T.undo p x m = T.bottom p (x m) := rfl

theorem act_undo (p : Ang25 d) (x : Pair25) :
    T.act p (T.undo p x) = x := funext fun m => T.top_bottom p (x m)

theorem undo_act (p : Ang25 d) (x : Pair25) :
    T.undo p (T.act p x) = x := funext fun m => T.bottom_top p (x m)

theorem act_cont : Continuous (fun u : State25 d => T.act u.1 u.2) :=
  continuous_pi fun m => (T.top_cont.comp continuous_fst).clm_apply
    ((continuous_apply m).comp continuous_snd)

theorem undo_cont : Continuous (fun u : State25 d => T.undo u.1 u.2) :=
  continuous_pi fun m => (T.bottom_cont.comp continuous_fst).clm_apply
    ((continuous_apply m).comp continuous_snd)

def homeo : State25 d ≃ₜ State25 d where
  toFun x := (x.1,T.act x.1 x.2)
  invFun x := (x.1,T.undo x.1 x.2)
  left_inv x := Prod.ext rfl (T.undo_act x.1 x.2)
  right_inv x := Prod.ext rfl (T.act_undo x.1 x.2)
  continuous_toFun := continuous_fst.prodMk T.act_cont
  continuous_invFun := continuous_fst.prodMk T.undo_cont

theorem act_norm (p : Ang25 d) (x : Pair25) (m : Fin 2) :
    ‖T.act p x m‖ = ‖x m‖ := T.top_norm p (x m)

theorem act_pair_norm (p : Ang25 d) (x : Pair25) : ‖T.act p x‖ = ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun m => ?_
    exact (T.act_norm p x m).trans_le (norm_le_pi_norm x m)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun m => ?_
  exact (T.act_norm p x m).symm.trans_le (norm_le_pi_norm (T.act p x) m)

theorem act_dist (p : Ang25 d) (x y : Pair25) :
    ‖T.act p x - T.act p y‖ = ‖x-y‖ := by
  rw [← map_sub,T.act_pair_norm]

theorem mass (p : Ang25 d) (x : Pair25) :
    mass21 (T.act p x) = mass21 x :=
  funext fun j => congrArg (fun r : ℝ => r^2) (T.act_norm p x j)

theorem merge (p : Ang25 d) (x : Pair25) :
    merge21 (T.act p x) = T.act p (merge21 x) := by
  funext j
  fin_cases j
  · exact (map_add (T.top p) (x 0) (x 1)).symm
  exact (map_sub (T.top p) (x 0) (x 1)).symm

theorem nonlinear_for (p : Ang25 d) (x : Pair25) (f : Frequency 2 → Frequency 2) :
    coupled21 f (T.act p x) = T.act p (coupled21 f x) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse split21 merge21 from
    split21_merge21)
  rw [merge21_coupled21,T.merge,T.merge,merge21_coupled21]
  funext j
  change symbol (f (mass21 (T.act p (merge21 x))) j) • T.top p (merge21 x j) =
    T.top p (symbol (f (mass21 (merge21 x)) j) • merge21 x j)
  rw [T.mass,map_smul]

theorem nonlinear (p : Ang25 d) (x : Pair25) :
    coupled21 root21 (T.act p x) = T.act p (coupled21 root21 x) :=
  T.nonlinear_for p x root21

theorem chart_analytic {ρ : ℝ} (h : Train26.Hol ρ T.top) {Z : Graph25 d}
    (hz : Hol25 Z ρ) : Hol25 (fun p q => T.act p (Z p q)) ρ := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨U,hU,hu⟩ := hz
  refine ⟨fun z m => A z.1 (U z m),differentiableOn_pi.mpr fun m => ?_,?_⟩
  · exact (hA.comp differentiable_fst.differentiableOn
      (fun _ hp => hp.1)).clm_apply (differentiableOn_pi.mp hU m)
  intro b q
  funext m
  change A (lift b) (U (lift b,lift q) m) = _
  rw [ha,hu]
  rfl

theorem net_front (n : ℕ) (p : Ang25 d) (x : Pair25) (m : Fin 2) :
    (net25 (T.steps n) (p,x)).2 m = T.front p n (x m) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps,net25_cons,front,ContinuousLinearMap.comp_apply,Mask25.clm_apply,
      Link25.send,Link25.act,ih]

theorem net_back (n : ℕ) (p : Ang25 d) (x : Pair25) (m : Fin 2) :
    ((net25 (T.steps n)).symm (p,x)).2 m = T.back p n (x m) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change ((net25 (T.steps n)).symm (p,(T.link n).pull p x)).2 m = _
    rw [ih,back,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
    rfl

theorem net_tail (n : ℕ) (p : Ang25 d) (x : Pair25) :
    ‖(net25 (T.steps n) (p,x)).2 - T.act p x‖ ≤ (∑' i, T.cost (n+i))*‖x‖ := by
  have hc : 0 ≤ ∑' i, T.cost (n+i) := tsum_nonneg fun _ => T.cost_nn _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  rw [Pi.sub_apply,T.net_front,T.act_apply,← sub_apply]
  exact ((T.front p n - T.top p).le_opNorm (x m)).trans
    (mul_le_mul (T.front_tail p n) (norm_le_pi_norm x m) (norm_nonneg _) hc)

theorem symm_tail (n : ℕ) (p : Ang25 d) (x : Pair25) :
    ‖((net25 (T.steps n)).symm (p,x)).2 - T.undo p x‖ ≤ (∑' i, T.cost (n+i))*‖x‖ := by
  have hc : 0 ≤ ∑' i, T.cost (n+i) := tsum_nonneg fun _ => T.cost_nn _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  rw [Pi.sub_apply,T.net_back,T.undo_apply,← sub_apply]
  exact ((T.back p n - T.bottom p).le_opNorm (x m)).trans
    (mul_le_mul (T.back_tail p n) (norm_le_pi_norm x m) (norm_nonneg _) hc)

end KAMDrift.MatrixNF.Train26

end
end

/- KAMLimit.Motion -/
section

/-! Forward and backward coordinate equations for the limiting change.
The inverse uses differentiability of each coordinate and injectivity of
the velocity map, without interchanging an infinite product and a derivative. -/
noncomputable section
namespace KAMDrift.MatrixNF.Train26
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {T : Train26 d} {ω b : Frequency d} {G : Lin25 d}
  {x y : ℝ → Pair25}

def along (T : Train26 d) (ω b : Frequency d) (x : ℝ → Pair25) (s : ℝ) :=
  T.act (base25 (b+s • ω)) (x s)

def against (T : Train26 d) (ω b : Frequency d) (y : ℝ → Pair25) (s : ℝ) :=
  T.undo (base25 (b+s • ω)) (y s)

theorem along_against (T : Train26 d) (ω b : Frequency d) (y : ℝ → Pair25) :
    T.along ω b (T.against ω b y) = y := funext fun _ => T.act_undo _ _

theorem Local.rhs (H : T.Local) (ω b : Frequency d) (G : Lin25 d)
    (x : Pair25) (m : Fin 2) (k : ℕ) :
    T.change ω G b m (T.act (base25 b) x m) k + coupled21 root21 (T.act (base25 b) x) m k =
    T.velocity ω (base25 b) (x m) (fun i => G b m (x m) i + coupled21 root21 x m i) k := by
  rw [T.nonlinear,H.add ω _ _ (coupled21 root21 x m)]
  simp only [act_apply,change,T.bottom_top]

theorem Local.forward (H : T.Local) (hx : Motion25 ω b G (coupled21 root21) x) :
    Motion25 ω b (T.change ω G) (coupled21 root21) (T.along ω b x) := by
  refine ⟨?_,fun t m k => ?_⟩
  · exact T.act_cont.comp (f:=fun s => (base25 (b+s • ω),x s))
      ((cont25_base ω b).prodMk hx.1)
  simp only [along,H.rhs]
  exact H.deriv ω b t (fun s => x s m)
    (fun i => G (b+t • ω) m (x t m) i + coupled21 root21 (x t) m i) (hx.2 t m) k

theorem Local.reflect (H : T.Local) (hx : Continuous x)
    (hd : ∀ (t : ℝ) (m : Fin 2) (k : ℕ), DifferentiableAt ℝ (fun s => x s m k) t)
    (hy : Motion25 ω b (T.change ω G) (coupled21 root21) (T.along ω b x)) :
    Motion25 ω b G (coupled21 root21) x := by
  refine ⟨hx,fun t m k => ?_⟩
  let v (i : ℕ) := _root_.deriv (fun s => x s m i) t
  let w (i : ℕ) := G (b+t • ω) m (x t m) i + coupled21 root21 (x t) m i
  have hv (i) : HasDerivAt (fun s => x s m i) (v i) t := (hd t m i).hasDerivAt
  have he : v = w := by
    apply H.injective ω (base25 (b+t • ω)) (x t m)
    funext i
    have ha := hy.2 t m i
    simp only [along,H.rhs] at ha
    exact (H.deriv ω b t (fun s => x s m) v hv i).unique ha
  rw [he] at hv
  exact hv k

theorem Local.backward (H : T.Local)
    (hy : Motion25 ω b (T.change ω G) (coupled21 root21) y) :
    Motion25 ω b G (coupled21 root21) (T.against ω b y) := by
  refine H.reflect ?_ ?_ ?_
  · exact T.undo_cont.comp (f:=fun s => (base25 (b+s • ω),y s))
      ((cont25_base ω b).prodMk hy.1)
  · exact fun t m => H.diff ω b t (fun s => y s m) (fun k => (hy.2 t m k).differentiableAt)
  rw [T.along_against]
  exact hy

end KAMDrift.MatrixNF.Train26

end
end

/- KAMLimit.Conjugate -/
section

/-! All-time transport. The group property and the conserved quantities
need no locality. The coordinate ODE and uniqueness use the cut lemma. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ω : Frequency d} {G : Lin25 d} {Φ : Time25 d}
  {a : ℕ → ℝ} {P : Point d → HS} {Ψ : Flows24 d}

namespace Train26
variable (T : Train26 d)
def orbit (U : Time25 d) : Time25 d := fun t => T.homeo.symm.trans ((U t).trans T.homeo)
def family (V₀ : Flows24 d) : Flows24 d := fun a => T.orbit (V₀ a)
def integral (b : ℝ × ℝ) (x : State25 d) := energy24 b.1 b.2 (T.homeo.symm x).2
def generator (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS) (h l : ℝ) :=
  T.change ω (source25 a P (blocks25 h l))

theorem orbit_apply (U : Time25 d) (t : ℝ) (p : State25 d) :
    T.orbit U t p = T.homeo (U t (T.homeo.symm p)) := rfl

theorem intertwine (U : Time25 d) (t : ℝ) (x : State25 d) :
    T.orbit U t (T.homeo x) = T.homeo (U t x) := by
  rw [orbit_apply,T.homeo.symm_apply_apply]

theorem solution (H : Flow25 ω G (coupled21 root21) Φ) (b : Frequency d) (x : Pair25) :
    (fun t => (T.orbit Φ t (base25 b,x)).2) =
      T.along ω b (fun t => (Φ t (base25 b,T.undo (base25 b) x)).2) := by
  funext t
  let y := (base25 b,T.undo (base25 b) x)
  change T.act (Φ t y).1 (Φ t y).2 = T.act (base25 (b+t • ω)) (Φ t y).2
  rw [H.base]
  exact congrArg (fun p => T.act p (Φ t y).2) (rot25_base ω b t)

variable {T}
theorem Local.flow (h : T.Local) (H : Flow25 ω G (coupled21 root21) Φ) :
    Flow25 ω (T.change ω G) (coupled21 root21) (T.orbit Φ) := by
  constructor
  · exact T.homeo.continuous.comp (H.joint.comp
      (continuous_fst.prodMk (T.homeo.symm.continuous.comp continuous_snd)))
  · intro p
    rw [orbit_apply,H.zero,T.homeo.apply_symm_apply]
  · intro s t p
    rw [orbit_apply,orbit_apply,orbit_apply,T.homeo.symm_apply_apply,H.add]
  · intro t
    apply Homeomorph.ext
    intro p
    change T.homeo ((Φ t).symm (T.homeo.symm p)) = T.homeo (Φ (-t) (T.homeo.symm p))
    rw [H.inverse]
  · intro t p
    exact H.base t (T.homeo.symm p)
  · intro b x
    rw [T.solution H]
    exact h.forward (H.solves b _)
  intro b x y hy hy0
  have hb := h.backward hy
  have hz : T.against ω b y 0 = T.undo (base25 b) x := by
    rw [against,zero_smul,add_zero,hy0]
  rw [T.solution H,← H.unique b _ _ hb hz,T.along_against]

end Train26

structure Dynamics26 (T : Train26 d) (ω : Frequency d) (a : ℕ → ℝ)
    (P : Point d → HS) (Ψ : Flows24 d) : Prop where
  linear : ∀ p : ℝ × ℝ, Linear25 (T.generator ω a P p.1 p.2)
  flow : ∀ p, Flow25 ω (T.generator ω a P p.1 p.2) (coupled21 root21) (Ψ p)
  joint : Continuous (fun p : (ℝ × ℝ) × ℝ × State25 d => Ψ p.1 p.2.1 p.2.2)
  conserved : ∀ p t x, (∑ j, mass21 (Ψ p t x).2 j = ∑ j, mass21 x.2 j) ∧
    T.integral p (Ψ p t x) = T.integral p x

theorem Dynamics24.limit (H : Dynamics24 ω a P Ψ) (T : Train26 d) (h : T.Local) :
    Dynamics26 T ω a P (T.family Ψ) := by
  refine ⟨fun _ => h.linear (source25_linear _ _ _) _,fun p =>
    h.flow (H.flow p).toWave,?_,?_⟩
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

/- KAMLimit.Hol -/
section

/-! Holomorphic products on a common open polystrip.
Normal summability of the complex phase increments suffices. No derivative
bounds on individual phases and no commutation hypotheses are required. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology KAMGeneral.Band KAMGeneral.Divisor
open scoped ContDiff

theorem Mask25.clm_estimate26 (M : Mask25) (z : ℂ) :
    ‖M.clm z - ContinuousLinearMap.id ℂ Space25‖ ≤ ‖z-1‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [sub_apply,ContinuousLinearMap.id_apply,M.clm_apply]
  exact M.close z x

theorem Mask25.clm_contDiff26 (M : Mask25) :
    ContDiff ℂ ∞ M.clm := by
  rw [show M.clm = _ from funext M.clm_affine]
  fun_prop

namespace Train26
variable {d : ℕ} (T : Train26 d)

def OnStrip (ρ : ℝ) : Prop :=
  ∃ (F : ℕ → Point d → ℂ) (u : ℕ → ℝ), Summable u ∧
    (∀ n, ContDiff ℂ ∞ (F n)) ∧
    (∀ n b, F n (lift b) = ((T.link n).phase.val (base25 b) : ℂ)) ∧
    ∀ n z, z ∈ strip d ρ → ‖F n z - 1‖ ≤ u n

def complexFront (F : ℕ → Point d → ℂ) : ℕ → Point d → Op26
  | 0 => fun _ => ContinuousLinearMap.id ℂ _
  | n+1 => fun z => ((T.link n).mask.clm (F n z)).comp (complexFront F n z)

theorem complexFront_real {F : ℕ → Point d → ℂ}
    (hF : ∀ n b, F n (lift b) = ((T.link n).phase.val (base25 b) : ℂ))
    (b : Frequency d) (n : ℕ) :
    T.complexFront F n (lift b) = T.front (base25 b) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [complexFront,front,hF,ih]

theorem complexFront_smooth {F : ℕ → Point d → ℂ} (hF : ∀ n, ContDiff ℂ ∞ (F n)) (n : ℕ) :
    ContDiff ℂ ∞ (T.complexFront F n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    rw [complexFront]
    exact (((T.link n).mask.clm_contDiff26).comp (hF n)).clm_comp ih

theorem complexFront_bound {F : ℕ → Point d → ℂ} {z : Point d} {u : ℕ → ℝ}
    (h : ∀ n, ‖F n z - 1‖ ≤ u n) (n : ℕ) :
    ‖T.complexFront F n z‖ ≤ Real.exp (∑ i ∈ Finset.range n, u i) := by
  induction n with
  | zero => simpa [complexFront] using
      (ContinuousLinearMap.norm_id_le (𝕜:=ℂ) (E:=Space25))
  | succ n ih =>
    rw [complexFront,Finset.sum_range_succ,add_comm,Real.exp_add]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ?_ ih (norm_nonneg _) (Real.exp_pos _).le)
    have hb := ((T.link n).mask.clm_estimate26 (F n z)).trans (h n)
    have hi := (ContinuousLinearMap.norm_id_le (𝕜:=ℂ) (E:=Space25))
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add hb hi).trans (Real.add_one_le_exp _))

theorem complexFront_inc {F : ℕ → Point d → ℂ} {z : Point d} {u : ℕ → ℝ}
    (hu : Summable u) (h : ∀ n, ‖F n z - 1‖ ≤ u n) (n : ℕ) :
    ‖T.complexFront F (n+1) z - T.complexFront F n z‖ ≤
      u n * Real.exp (∑' i, u i) := by
  let A := (T.link n).mask.clm (F n z)
  let I₀ : Op26 := ContinuousLinearMap.id ℂ _
  have hw (i : ℕ) := (norm_nonneg _).trans (h i)
  have e : T.complexFront F (n+1) z - T.complexFront F n z =
      (A - I₀).comp (T.complexFront F n z) := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  rw [e]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (((T.link n).mask.clm_estimate26 _).trans (h n))
      ((T.complexFront_bound h n).trans (Real.exp_le_exp.mpr
        (hu.sum_le_tsum _ (fun i _ => hw i)))) (norm_nonneg _) (hw n))

theorem hol_of_strip {ρ : ℝ} (hr : 0 < ρ) (h : T.OnStrip ρ) (top : Ang25 d → Op26)
    (ht : ∀ p, Tendsto (T.front p) atTop (𝓝 (top p))) : Train26.Hol ρ top := by
  obtain ⟨F,u,hu,hd,he,hb⟩ := h
  let f (n : ℕ) (z : Point d) := T.complexFront F (n+1) z - T.complexFront F n z
  let S (n : ℕ) (z : Point d) := ∑ k ∈ Finset.range n, f k z
  let g (z : Point d) := ∑' k, f k z
  have e (n : ℕ) (z : Point d) : S n z = T.complexFront F n z - T.complexFront F 0 z :=
    Finset.sum_range_sub (fun i => T.complexFront F i z) n
  have hv : TendstoUniformlyOn S g atTop (strip d ρ) :=
    tendstoUniformlyOn_tsum_nat (hu.mul_right (Real.exp (∑' i, u i)))
      fun n z hz => T.complexFront_inc hu (fun i => hb i z hz) n
  have hs (n : ℕ) : ContDiffOn ℂ ∞ (S n) (strip d ρ) := by
    rw [show S n = _ from funext (e n)]
    exact ((T.complexFront_smooth hd n).sub (T.complexFront_smooth hd 0)).contDiffOn
  have hg := KAMGeneral.Ten.hol_limit (strip_open d ρ) hs hv
  refine ⟨fun z => g z + T.complexFront F 0 z,?_,?_⟩
  · exact (hg.differentiableOn (by simp)).add (differentiableOn_const _)
  intro b
  have hx : lift b ∈ strip d ρ := fun _ => by simpa [lift] using hr
  refine tendsto_nhds_unique ((hv.tendsto_at hx).add tendsto_const_nhds) ?_
  apply (ht (base25 b)).congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [e n,sub_add_cancel,T.complexFront_real he]

theorem onStrip_const (ρ : ℝ) (hc : ∀ n p q, (T.link n).phase.val p = (T.link n).phase.val q) :
    T.OnStrip ρ :=
  ⟨fun n _ => (T.link n).phase.val 1,T.cost,T.summable,fun _ => contDiff_const,
    fun n b => congrArg (fun x : Circle => (x : ℂ)) (hc n 1 (base25 b)),
    fun n _ _ => T.bound n 1⟩

end Train26
end KAMDrift.MatrixNF

end
end
