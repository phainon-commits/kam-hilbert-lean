import Base32.Part02

/- KAMDrift.Drift -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Divisor
open Filter Topology

variable {d : ℕ} {ι : Type} {ω : Frequency d} {γ τ ρ σ δ : ℝ}

theorem Near.space {a : ℕ → ℝ} (h : Near a) {i j : ℕ} (hij : i < j) :
    2 ≤ a j - a i := by
  have hi := abs_le.mp (h i)
  have hj := abs_le.mp (h j)
  have he : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
  have hx := mul_self_le_mul_self (by positivity : 0 ≤ (i:ℝ)+1+1)
    (show (i:ℝ)+1+1 ≤ (j:ℝ)+1 by linarith)
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

theorem Near.separated {a : ℕ → ℝ} (h : Near a) (hg : γ ≤ 2) :
    Separated γ (diff a) := by
  rintro ⟨i,j⟩ hn
  change γ ≤ |a i - a j|
  rcases lt_trichotomy i j with he | he | he
  · rw [abs_sub_comm]; exact hg.trans ((h.space he).trans (le_abs_self _))
  · subst j; exact (hn (sub_self _)).elim
  · exact hg.trans ((h.space he).trans (le_abs_self _))

theorem Near.no_collision {a : ℕ → ℝ} (h : Near a) : Function.Injective a := by
  intro i j he
  rcases lt_trichotomy i j with hi | hi | hi
  · linarith [h.space hi]
  · exact hi
  · linarith [h.space hi]

def UpTo (γ τ N : ℝ) (ω : Frequency d) (a : ι → ℝ) : Prop :=
  ∀ k : Mode d, k ≠ 0 → length₁ k ≤ N → ∀ i j,
    γ ≤ |mode k ω + (a i - a j)| * length₁ k ^ τ

theorem Gap.upto {a : ι → ℝ} (h : Gap γ τ ω (diff a)) (N : ℝ) : UpTo γ τ N ω a :=
  fun k hk _ i j => h k hk (i,j)

theorem UpTo.move {a b : ι → ℝ} {N γ' : ℝ}
    (h : UpTo γ τ N ω a) (ht : 0 ≤ τ) (hδ : 0 ≤ δ)
    (hs : ∀ i, |b i - a i| ≤ δ) (hbudget : γ' + 2*δ * N^τ ≤ γ) :
    UpTo γ' τ N ω b := by
  intro k hk hn i j
  have ho : 0 ≤ length₁ k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he : |mode k ω + (a i - a j)| ≤ |mode k ω + (b i - b j)| + 2 * δ := by
    have hi := abs_le.mp (hs i)
    have hj := abs_le.mp (hs j)
    rw [abs_le]
    constructor <;> linarith [le_abs_self (mode k ω + (b i - b j)),
      neg_le_abs (mode k ω + (b i - b j))]
  have ha := (h k hk hn i j).trans
    (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg ho τ))
  have hb := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ho hn ht)
    (show 0 ≤ 2 * δ by positivity)
  rw [add_mul] at ha
  linarith

/-- An increasing exhaustion with a positive limiting gap.
Pointwise convergence suffices, with no interchange of an infimum and a limit. -/
theorem gap_limit {a : ℕ → ι → ℝ} {A : ι → ℝ} {g N : ℕ → ℝ}
    (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (A i)))
    (hg : Tendsto g atTop (𝓝 γ)) (hn : Tendsto N atTop atTop)
    (h : ∀ n, UpTo (g n) τ (N n) ω (a n)) : Gap γ τ ω (diff A) := by
  rintro k hk ⟨i,j⟩
  exact le_of_tendsto_of_tendsto hg
    (((tendsto_const_nhds (x := mode k ω)).add ((ha i).sub (ha j))).abs.mul_const _)
    ((hn.eventually (eventually_ge_atTop (length₁ k))).mono fun n hN => h n k hk hN i j)


end KAMDrift

end
end

/- KAMDrift.RealCutoff -/
section

/-! Solving a finite angular band while leaving the entire normal Hilbert space
untouched. Only the divisors for |k|₁ ≤ N are required at each finite step. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {γ τ ρ σ δ : ℝ}
variable {p q : ι → ℝ} {F G : Data d ι} {z : Point d}
variable {N D : ℝ}

def BandGap (γ τ N : ℝ) (ω : Frequency d) (p : ι → ℝ) : Prop :=
  ∀ k : Mode d, k ≠ 0 → length₁ k ≤ N → ∀ i, γ ≤ |mode k ω + p i| * length₁ k ^ τ

theorem UpTo.band {a : ι → ℝ} (h : UpTo γ τ N ω a) : BandGap γ τ N ω (diff a) :=
  fun k hk hn ij => h k hk hn ij.1 ij.2

theorem Gap.band (h : Gap γ τ ω p) (N : ℝ) : BandGap γ τ N ω p :=
  fun k hk _ => h k hk

def cut (N : ℝ) (F : Data d ι) : Data d ι := fun k => if length₁ k ≤ N then F k else 0

theorem cut_zero (hn : 0 ≤ N) (F : Data d ι) : cut N F 0 = F 0 := by
  simp [cut,length₁,hn]

theorem cut_block (hn : 0 ≤ N) (p : ι → ℝ) (F : Data d ι) :
    block p (cut N F) = block p F := by
  apply lp.ext
  funext i
  rw [block_apply,block_apply,cut_zero hn]

theorem cut_wiener (N : ℝ) (hf : Wiener ρ F) :
    Wiener ρ (cut N F) ∧ size ρ (cut N F) ≤ size ρ F := by
  have hb (k : Mode d) :
      stripWeight ρ k * ‖cut N F k‖ ≤ stripWeight ρ k * ‖F k‖ := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    unfold cut
    split
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  unfold Wiener at hf
  have hy := hf.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hb
  exact ⟨hy,hy.tsum_le_tsum hb hf⟩

theorem cut_remainder (N : ℝ) (hs : 0 < σ) (hf : Wiener ρ F) :
    size (ρ-σ) (F - cut N F) ≤ Real.exp (-σ*N) * size ρ F := by
  have hx := (hf.sub (cut_wiener N hf).1).restrict (sub_le_self _ hs.le)
  unfold Wiener at hx hf
  unfold size
  rw [← tsum_mul_left]
  apply hx.tsum_le_tsum _ (hf.mul_left _)
  intro k
  simp only [Pi.sub_apply,cut]
  split
  · rw [sub_self,norm_zero,mul_zero]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  · rename_i hk
    rw [sub_zero,← mul_assoc,stripWeight,stripWeight,← Real.exp_add]
    apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (norm_nonneg _)
    nlinarith [lt_of_not_ge hk]

theorem cut_synth (N : ℝ) (hs : 0 < σ) (hf : Wiener ρ F) (hz : z ∈ strip d (ρ-σ)) :
    ‖synth F z - synth (cut N F) z‖ ≤ Real.exp (-σ*N) * size ρ F := by
  have h₁ := hf.restrict (sub_le_self _ hs.le)
  have h₂ := (cut_wiener N h₁).1
  rw [← h₁.synth_sub h₂ hz]
  exact ((h₁.sub h₂).norm_synth hz).trans (cut_remainder N hs hf)

theorem BandGap.lower (h : BandGap γ τ N ω p) (hp : Separated γ p) (hg : 0 < γ)
    {k : Mode d} (hn : length₁ k ≤ N) (i : ι) :
    0 < scale γ τ k ∧
      (k ≠ 0 ∨ p i ≠ 0 → scale γ τ k ≤ |mode k ω + p i|) := by
  by_cases hk : k = 0
  · subst k
    simp only [scale,if_true,mode,Pi.zero_apply,Int.cast_zero,zero_mul,
      Finset.sum_const_zero,zero_add,ne_eq,not_true_eq_false,false_or]
    exact ⟨hg,hp i⟩
  rw [scale,if_neg hk]
  have ht := pos_of_mul_pos_right (hg.trans_le (h k hk hn i)) (abs_nonneg _)
  exact ⟨div_pos hg ht,fun _ => (div_le_iff₀ ht).mpr (h k hk hn i)⟩

theorem BandGap.estimate (h : BandGap γ τ N ω p) (hp : Separated γ p) (hg : 0 < γ)
    (F : Data d ι) (k : Mode d) (i : ι) :
    ‖solve (mode k ω + p i) (cut N F k i)‖ ≤ (scale γ τ k)⁻¹ * ‖F k i‖ := by
  have ha := mul_nonneg (inv_nonneg.mpr (scale_nn hg τ k)) (norm_nonneg (F k i))
  by_cases hn : length₁ k ≤ N
  · rw [cut,if_pos hn]
    by_cases he : k ≠ 0 ∨ p i ≠ 0
    · obtain ⟨h₁,h₂⟩ := h.lower hp hg hn i
      rw [inv_mul_eq_div]
      exact norm_solve h₁ (h₂ he) _
    · push Not at he
      rwa [show solve (mode k ω + p i) (F k i) = 0 by simp [he.1,he.2,solve,mode,symbol],
        norm_zero]
  · rw [cut,if_neg hn]
    simpa [solve] using ha

def bandInverse (h : BandGap γ τ N ω p) (hp : Separated γ p) (hg : 0 < γ) (F : Data d ι) :
    Data d ι := fun k => ⟨fun i => solve (mode k ω + p i) (cut N F k i),
      mem_bound (x := F k) (inv_nonneg.mpr (scale_nn hg τ k))
        (fun i => h.estimate hp hg F k i)⟩

theorem band_apply (h : BandGap γ τ N ω p) (hp : Separated γ p) (hg : 0 < γ)
    (F : Data d ι) (k : Mode d) (i : ι) :
    bandInverse h hp hg F k i = solve (mode k ω + p i) (cut N F k i) := rfl

theorem recover_cut (h : BandGap γ τ N ω p) (hp : Separated γ p) (hg : 0 < γ)
    (hn : 0 ≤ N) (F : Data d ι) (k : Mode d) (i : ι) :
    symbol (mode k ω + p i) * bandInverse h hp hg F k i =
      cut N F k i - if k = 0 then block p (cut N F) i else 0 := by
  rw [band_apply]
  by_cases hk : k = 0
  · subst k
    have h₀ : length₁ (0 : Mode d) ≤ N := by simpa [length₁] using hn
    obtain ⟨ha,hs⟩ := h.lower hp hg h₀ i
    rw [if_pos rfl,block_apply]
    split
    · rename_i hi
      simp [hi,symbol,mode]
    · rename_i hi
      rw [sub_zero]
      exact symbol_solve ha (hs (.inr hi)) _
  · rw [if_neg hk,sub_zero]
    by_cases hN : length₁ k ≤ N
    · obtain ⟨ha,hs⟩ := h.lower hp hg hN i
      exact symbol_solve ha (hs (.inl hk)) _
    · simp [cut,hN,solve]

theorem band_wiener (h : BandGap γ τ N ω p) (hp : Separated γ p) (hg : 0 < γ)
    (ht : 0 < τ) (hs : 0 < σ) (hf : Wiener ρ F) :
    Wiener (ρ-σ) (bandInverse h hp hg F) ∧
    size (ρ-σ) (bandInverse h hp hg F) ≤ price γ τ σ * size ρ F := by
  have hb (k : Mode d) :
      stripWeight (ρ-σ) k * ‖bandInverse h hp hg F k‖ ≤
      price γ τ σ * (stripWeight ρ k * ‖F k‖) := by
    have hi : ‖bandInverse h hp hg F k‖ ≤ (scale γ τ k)⁻¹ * ‖F k‖ :=
      norm_bound (inv_nonneg.mpr (scale_nn hg τ k))
        (fun i => h.estimate hp hg F k i)
    exact (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans (by
      rw [← mul_assoc,← mul_assoc]; exact mul_le_mul_of_nonneg_right
        (scale_bound ρ hg ht hs k) (norm_nonneg _))
  unfold Wiener at hf
  have hx := hf.mul_left (price γ τ σ)
  have hy := hx.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hb
  exact ⟨hy,(hy.tsum_le_tsum hb hx).trans_eq tsum_mul_left⟩

def bandResponse (h : BandGap γ τ N ω p) (hp : Separated γ p) (hg : 0 < γ) (F : Data d ι) :=
  synth (bandInverse h hp hg F)

theorem solve_cut (h : BandGap γ τ N ω p) (hp : Separated γ p) (hg : 0 < γ)
    (hn : 0 ≤ N) (ht : 0 < τ) (hs : 0 < σ) (hd : 0 < δ) (hf : Wiener ρ F) :
    RealSolution ω p (cut N F) (bandResponse h hp hg F) (ρ-σ-δ) (price γ τ σ * size ρ F)
      (loss 1 δ * (price γ τ σ * size ρ F)) := by
  obtain ⟨hu,hb⟩ := band_wiener h hp hg ht hs hf
  have he (z : Point d) (hz : z ∈ strip d (ρ-σ-δ)) :=
    real_balance (cut_wiener N hf).1 hu (recover_cut h hp hg hn F) hd hz
      (mem_larger hz (by linarith : ρ-σ-δ ≤ ρ))
  exact ⟨fun _ hz => (hu.derivative hd hz).differentiableAt.differentiableWithinAt,
    synth_period_shift _,
    fun _ hz => (hu.norm_synth (mem_larger hz (sub_le_self _ hd.le))).trans hb,
    fun _ hz => (hu.derivative_bound hd hz).trans
      (mul_le_mul_of_nonneg_left hb (loss_pos zero_lt_one hd).le),by
        intro z hz
        let y := synth (cut N F) z - block p (cut N F) - fderiv ℂ (bandResponse h hp hg F) z (lift ω)
        have hy : (fun i => symbol (p i) * bandResponse h hp hg F z i) = ⇑y := by
          funext i
          exact eq_sub_of_add_eq' (he z hz i)
        unfold RealDomain
        rw [hy]; exact lp.memℓp y, he⟩

end KAMDrift

end
end

/- KAMDrift.OneStep -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ι : Type} {ω : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}

variable {a : ℕ → ℝ} {κ r : ℝ} {F : MatrixData d}
variable {X P G Z : Point d → HS}


theorem corrected_step {C : MatrixData d} {B L M e : ℝ}
    (hs : RealSolution ω (diff a) C X r B L) (hb : B ≤ 1/2)
    (hp : ∀ z ∈ strip d r, ‖P z‖ ≤ M) (hd : ‖block (diff a) C‖ ≤ M)
    (ht : ∀ z ∈ strip d r, ‖P z - synth C z‖ ≤ e) :
    ∃ Y : Point d → HS, Change ω a P X (fun z => block (diff a) C + Y z) r B ∧
      ∀ z ∈ strip d r, ‖Y z‖ ≤ 2*e + 4*M*B := by
  have H (z : Point d) (hz : z ∈ strip d r) := invert_gauge ((hs.bound _ hz).trans hb)
  classical
  let Q := fun z => if hz : z ∈ strip d r then (H z hz).choose else (0 : V →L[ℂ] V)
  have hQ (z : Point d) (hz : z ∈ strip d r) : InvertibleAt (X z) (Q z) := by
    simp only [Q,dif_pos hz]; exact (H z hz).choose_spec
  let Y := fun z => leftHS (Q z) (residual (P z) (synth C z) (X z) (block (diff a) C))
  refine ⟨Y,⟨⟨hs.hol,?_⟩,hs.periodic,hs.bound,H⟩,
    fun z hz => correction_bound (hQ z hz) (hp z hz) hd (hs.bound z hz) (ht z hz)⟩
  intro z hz p
  have he : rhs P X (fun v => block (diff a) C + Y v) z = synth C z - block (diff a) C :=
    corrected (hQ z hz) _ _ _
  rw [he]; exact hs.equation _ hz p

theorem full_step (h : Gap γ τ ω (diff a)) (hp : Separated γ (diff a)) (hg : 0 < γ)
    (ht : 0 < τ) (hs : 0 < σ) (hd : 0 < δ) (hf : Wiener ρ F)
    (hsmall : price γ τ σ * size ρ F ≤ 1/2) :
    ∃ Y : Point d → HS, Change ω a (synth F) (realResponse h hp hg F)
      (fun z => block (diff a) F + Y z) (ρ-σ-δ) (price γ τ σ * size ρ F) ∧
      ∀ z ∈ strip d (ρ-σ-δ), ‖Y z‖ ≤ 4 * price γ τ σ * size ρ F ^ 2 := by
  have hu := solve_real h hp hg ht hs hd hf
  obtain ⟨Y,he,hY⟩ := corrected_step (P := synth F) (e := 0) hu hsmall
    (fun _ hz => hf.norm_synth (mem_larger hz (by linarith : ρ-σ-δ ≤ ρ)))
    (norm_block_le _ hf) (fun z _ => by simp)
  exact ⟨Y,he,fun z hz => (hY z hz).trans_eq (by ring)⟩

theorem cutoff_step {N : ℝ} (h : UpTo γ τ N ω a) (hp : Separated γ (diff a))
    (hg : 0 < γ) (ht : 0 < τ) (hn : 0 ≤ N) (hs : 0 < σ) (hd : 0 < δ) (hf : Wiener ρ F)
    (hsmall : price γ τ σ * size ρ F ≤ 1/2) :
    ∃ Y : Point d → HS, Change ω a (synth F) (bandResponse h.band hp hg F)
      (fun z => block (diff a) F + Y z) (ρ-σ-δ) (price γ τ σ * size ρ F) ∧
      ∀ z ∈ strip d (ρ-σ-δ), ‖Y z‖ ≤
        2 * Real.exp (-σ*N) * size ρ F + 4 * price γ τ σ * size ρ F ^ 2 := by
  have hu := solve_cut h.band hp hg hn ht hs hd hf
  obtain ⟨Y,he,hY⟩ := corrected_step (P := synth F) hu hsmall
    (fun _ hz => hf.norm_synth (mem_larger hz (by linarith : ρ-σ-δ ≤ ρ)))
    (by rw [cut_block hn]; exact norm_block_le _ hf)
    (fun _ hz => cut_synth N hs hf (mem_larger hz (sub_le_self _ hd.le)))
  rw [cut_block hn] at he
  exact ⟨Y,he,fun z hz => (hY z hz).trans_eq (by ring)⟩

end KAMDrift

end
end

/- KAMGeneral.Cover -/
section

/-!
Covering argument at one fixed physical angle. The first lemmas assume the displacement
has already been extended to the ambient action space. On the excluded
set its values need not correspond to invariant tori.
-/

namespace KAMGeneral.Cover

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] {κ : ℝ≥0} {r : E → E}

/-- The action map at a fixed physical angle. -/
def shift (r : E → E) (x : E) : E := x + r x

/-- The forward factor in the bi-Lipschitz estimate. -/
theorem shift_lipschitz (hr : ContractingWith κ r) :
    LipschitzWith (1 + κ) (shift r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    dist (shift r x) (shift r y) ≤ dist x y + dist (r x) (r y) := by
      rw [shift, shift, dist_eq_norm, add_sub_add_comm, dist_eq_norm, dist_eq_norm]
      exact norm_add_le _ _
    _ ≤ dist x y + κ * dist x y := by exact add_le_add le_rfl (hr.dist_le_mul x y)
    _ = _ := by rw [NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]

/-- Contraction whose fixed point solves the inverse equation. -/
theorem inverse_contraction (hr : ContractingWith κ r) (y : E) :
    ContractingWith κ (fun z => y - r z) := by
  refine ⟨hr.1, LipschitzWith.of_dist_le_mul ?_⟩
  intro x z
  change dist (y - r x) (y - r z) ≤ _
  rw [dist_eq_norm, sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm]
  exact hr.dist_le_mul x z

/-- The inverse bound does not require surjectivity. -/
theorem shift_inverse_estimate (hr : ContractingWith κ r) (x y : E) :
    dist x y ≤ dist (shift r x) (shift r y) / (1 - (κ : ℝ)) := by
  apply (inverse_contraction hr (shift r x)).dist_fixedPoint_fixedPoint_of_dist_le'
    (fun z => shift r y - r z)
  · exact add_sub_cancel_right x (r x)
  · exact add_sub_cancel_right y (r y)
  · intro z
    change dist (shift r x - r z) (shift r y - r z) ≤ _
    rw [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]

theorem shift_injective (hr : ContractingWith κ r) : Function.Injective (shift r) := by
  intro x y he
  exact (inverse_contraction hr (shift r x)).fixedPoint_unique'
    (show shift r x - r x = x from add_sub_cancel_right _ _)
    (show shift r x - r y = y by rw [he, shift, add_sub_cancel_right])

variable [CompleteSpace E]

theorem shift_surjective (hr : ContractingWith κ r) : Function.Surjective (shift r) := by
  intro y
  have hc := inverse_contraction hr y
  exact ⟨_, (sub_eq_iff_eq_add.mp hc.fixedPoint_isFixedPt.eq).symm⟩

theorem shift_bijective (hr : ContractingWith κ r) : Function.Bijective (shift r) :=
  ⟨shift_injective hr, shift_surjective hr⟩

/-- The inner strip where an outside parameter could land. -/
def boundaryStrip (B : Set E) (δ : ℝ) : Set E :=
  {y ∈ B | ∃ x ∉ B, dist y x ≤ δ}

/-- Missed points lie in the transported excluded set or the boundary strip. -/
theorem missed_subset (hr : ContractingWith κ r) {δ : ℝ} (hb : ∀ x, ‖r x‖ ≤ δ)
    (B good : Set E) :
    B \ (shift r '' good) ⊆ (shift r '' (B \ good)) ∪ boundaryStrip B δ := by
  rintro y ⟨hy, hm⟩
  obtain ⟨x, rfl⟩ := shift_surjective hr y
  by_cases hx : x ∈ B
  · exact Or.inl ⟨x, ⟨hx, fun hg => hm ⟨x, hg, rfl⟩⟩, rfl⟩
  · refine Or.inr ⟨hy, x, hx, ?_⟩
    rw [shift, dist_eq_norm, add_sub_cancel_left]
    exact hb x

variable {ι : Type*} [Fintype ι]

/-- Coordinatewise clipping after McShane extension preserves both bounds
in the finite product sup norm. No regularity of the good set is needed. -/
theorem bounded_extension {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {f : α → ι → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hf : LipschitzOnWith κ f s)
    (hb : ∀ x ∈ s, ‖f x‖ ≤ δ) :
    ∃ g : α → ι → ℝ, LipschitzWith κ g ∧ Set.EqOn f g s ∧ ∀ x, ‖g x‖ ≤ δ := by
  obtain ⟨g, hg, he⟩ := hf.extend_pi
  refine ⟨fun x i => max (-δ) (min δ (g x i)), ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y =>
      (dist_pi_le_iff (mul_nonneg κ.2 dist_nonneg)).2 fun i => ?_
    have hi : LipschitzWith κ (fun z => g z i) :=
      LipschitzWith.of_dist_le_mul fun a b =>
        (dist_le_pi_dist (g a) (g b) i).trans (hg.dist_le_mul a b)
    exact ((hi.const_min δ).const_max (-δ)).dist_le_mul x y
  · intro x hx
    funext i
    have hi : ‖f x i‖ ≤ δ := (norm_le_pi_norm (f x) i).trans (hb x hx)
    rw [Real.norm_eq_abs, abs_le] at hi
    change f x i = max (-δ) (min δ (g x i))
    rw [← he hx, min_eq_right hi.2, max_eq_right hi.1]
  · intro x
    refine (pi_norm_le_iff_of_nonneg hδ).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (neg_nonpos.mpr hδ |>.trans hδ) (min_le_left _ _)⟩

/-- Covering from the original restricted data alone. Only the transported
excluded set uses an artificial continuation of the action map. -/
theorem covering_of_displacement (B good : Set (ι → ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    {f : (ι → ℝ) → ι → ℝ} (hκ : κ < 1) (hf : LipschitzOnWith κ f good)
    (hb : ∀ x ∈ good, ‖f x‖ ≤ δ) :
    ∃ F : (ι → ℝ) → ι → ℝ, Set.EqOn (shift f) F good ∧ Function.Bijective F ∧
      LipschitzWith (1 + κ) F ∧
      B \ (shift f '' good) ⊆ (F '' (B \ good)) ∪ boundaryStrip B δ := by
  obtain ⟨g, hg, he, hbound⟩ := bounded_extension hδ hf hb
  have hc : ContractingWith κ g := ⟨hκ, hg⟩
  have he' : Set.EqOn (shift f) (shift g) good := fun x hx => congrArg (x + ·) (he hx)
  refine ⟨shift g, he', shift_bijective hc, shift_lipschitz hc, ?_⟩
  rw [he'.image_eq]
  exact missed_subset hc hbound B good

end KAMGeneral.Cover

end

/- KAMGeneral.Volume -/
section

/-!
Lebesgue measure estimates in one action slice at fixed physical angle.
The sup norm makes a closed ball a closed cube. All inequalities use
outer measure, so no measurability of the extended images is needed.
-/

namespace KAMGeneral.Volume

open KAMGeneral.Cover MeasureTheory
open scoped NNReal ENNReal

variable {ι : Type*} [Fintype ι] {κ : ℝ≥0}

/-- A Lipschitz map increases the ambient Lebesgue outer measure by at most
its Lipschitz constant raised to the dimension. -/
theorem image_volume_le {F : (ι → ℝ) → ι → ℝ}
    (hF : LipschitzWith κ F) (s : Set (ι → ℝ)) :
    volume (F '' s) ≤ (κ : ℝ≥0∞) ^ Fintype.card ι * volume s := by
  simpa only [hausdorffMeasure_pi_real, ENNReal.rpow_natCast] using
    hF.hausdorffMeasure_image_le (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) s

/-- From a small displacement on a restricted parameter set to a volume
bound on the missed actions. Only the excluded actions pay the Lipschitz factor. -/
theorem missed_volume_le (B good : Set (ι → ℝ)) {δ : ℝ} (hδ : 0 ≤ δ)
    {f : (ι → ℝ) → ι → ℝ} (hκ : κ < 1) (hf : LipschitzOnWith κ f good)
    (hb : ∀ x ∈ good, ‖f x‖ ≤ δ) :
    volume (B \ (shift f '' good)) ≤
      (1 + (κ : ℝ≥0∞)) ^ Fintype.card ι * volume (B \ good) +
        volume (boundaryStrip B δ) := by
  obtain ⟨F, _, _, hF, hmiss⟩ := covering_of_displacement B good hδ hκ hf hb
  refine (measure_mono hmiss).trans ((measure_union_le _ _).trans (add_le_add ?_ le_rfl))
  simpa only [ENNReal.coe_add, ENNReal.coe_one] using image_volume_le hF (B \ good)

/-- The inner strip of a cube is contained in the difference of two cubes. -/
theorem strip_subset_shell (a : ι → ℝ) (R δ : ℝ) :
    boundaryStrip (Metric.closedBall a R) δ ⊆
      Metric.closedBall a R \ Metric.closedBall a (R - δ) := by
  rintro y ⟨hy, x, hx, hdist⟩
  refine ⟨hy, fun hi => hx (Metric.mem_closedBall.mpr ?_)⟩
  exact (dist_triangle x y a).trans
    ((add_le_add ((dist_comm x y).le.trans hdist) (Metric.mem_closedBall.mp hi)).trans
      (add_sub_cancel _ _).le)

/-- Explicit linear loss in the displacement at the boundary of a cube. -/
theorem strip_volume_le (a : ι → ℝ) {R δ : ℝ} (hδ : 0 ≤ δ) (hR : δ ≤ R) :
    volume (boundaryStrip (Metric.closedBall a R) δ) ≤
      ENNReal.ofReal (2 * δ * Fintype.card ι * (2 * R) ^ (Fintype.card ι - 1)) := by
  have hi := sub_nonneg.mpr hR
  have hr := hδ.trans hR
  have hfin : volume (Metric.closedBall a (R - δ)) ≠ ∞ := by
    rw [Real.volume_pi_closedBall a hi]
    exact ENNReal.ofReal_ne_top
  refine (measure_mono (strip_subset_shell a R δ)).trans ?_
  rw [measure_sdiff (Metric.closedBall_subset_closedBall (sub_le_self R hδ))
      measurableSet_closedBall.nullMeasurableSet hfin,
    Real.volume_pi_closedBall a hr, Real.volume_pi_closedBall a hi,
    ← ENNReal.ofReal_sub _ (pow_nonneg (mul_nonneg zero_le_two hi) _)]
  apply ENNReal.ofReal_le_ofReal
  refine (le_abs_self _).trans ((abs_pow_sub_pow_le _ _ _).trans ?_)
  rw [abs_of_nonneg (mul_nonneg zero_le_two hr), abs_of_nonneg (mul_nonneg zero_le_two hi),
    max_eq_left (mul_le_mul_of_nonneg_left (sub_le_self R hδ) zero_le_two),
    ← mul_sub, sub_sub_cancel, abs_of_nonneg (mul_nonneg zero_le_two hδ)]

/-- Explicit slice bound for a cube of radius R. -/
theorem missed_cube_volume_le (a : ι → ℝ) {R δ : ℝ} (hδ : 0 ≤ δ) (hR : δ ≤ R)
    (good : Set (ι → ℝ)) {f : (ι → ℝ) → ι → ℝ} (hκ : κ < 1)
    (hf : LipschitzOnWith κ f good) (hb : ∀ x ∈ good, ‖f x‖ ≤ δ) :
    volume (Metric.closedBall a R \ (shift f '' good)) ≤
      (1 + (κ : ℝ≥0∞)) ^ Fintype.card ι * volume (Metric.closedBall a R \ good) +
        ENNReal.ofReal (2 * δ * Fintype.card ι * (2 * R) ^ (Fintype.card ι - 1)) :=
  (missed_volume_le _ good hδ hκ hf hb).trans (add_le_add le_rfl (strip_volume_le a hδ hR))

end KAMGeneral.Volume

end

/- KAMGeneral.Resonance -/
section

/-! Sum the volumes of resonance slabs at the classical threshold by a
product majorant, avoiding an exact count of lattice shells. -/
namespace KAMGeneral.Resonance
open KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {d : ℕ} {τ γ : ℝ}

theorem lattice_summable (hd : 0 < d) (ht : (d : ℝ) - 1 < τ) :
    Summable (fun k : Mode d => (length₁ k) ^ (-(τ+1))) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let p := (τ+1) / (d : ℝ)
  have hp : 1 < p := (lt_div_iff₀ hd').mpr (by linarith)
  let w : ℤ → ℝ := fun n => |(n : ℝ)| ^ (-p) + if n = 0 then 1 else 0
  have hw : Summable w :=
    (Real.summable_abs_int_rpow hp).add (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable
  have hw0 : ∀ n, 0 ≤ w n := by
    intro n
    unfold w
    split <;> positivity
  have hl : ∀ k : Mode d, 0 ≤ length₁ k :=
    fun _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : ∀ k : Mode d, k ≠ 0 → 1 ≤ length₁ k := by
    intro k hk
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra! hz
      exact hk (funext hz)
    have hi' : (1:ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
    exact hi'.trans (Finset.single_le_sum (f := fun j => |(k j : ℝ)|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ i))
  have hb : ∀ k : Mode d, (length₁ k) ^ (-(τ+1)) ≤ ∏ j, w (k j) := by
    intro k
    by_cases hk : k = 0
    · rw [hk, show length₁ (0 : Mode d) = 0 by simp [length₁],
        Real.zero_rpow (by linarith)]
      exact Finset.prod_nonneg fun j _ => hw0 _
    have hpow : -(τ+1) = -p * (d : ℝ) := by
      rw [neg_mul, show p * (d : ℝ) = τ + 1 from div_mul_cancel₀ _ hd'.ne']
    rw [hpow, Real.rpow_mul_natCast (hl k), show (length₁ k ^ (-p)) ^ d =
      ∏ _j : Fin d, length₁ k ^ (-p) by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
    refine Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg (hl k) _) ?_
    intro j _
    by_cases hj : k j = 0
    · have h := Real.rpow_le_rpow_of_nonpos zero_lt_one (h1 k hk)
        (show -p ≤ 0 by linarith)
      rw [Real.one_rpow] at h
      refine h.trans ?_
      simp [w, hj, Real.zero_rpow (show -p ≠ 0 by linarith)]
    · simp only [w, if_neg hj, add_zero]
      have hj' : 0 < |(k j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
      exact Real.rpow_le_rpow_of_nonpos hj' (Finset.single_le_sum
        (f := fun i => |(k i : ℝ)|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))
        (by linarith)
  refine summable_of_sum_le (fun k => Real.rpow_nonneg (hl k) _)
    (c := (∑' n, w n) ^ d) ?_
  intro s
  let t : Fin d → Finset ℤ := fun j => s.image (fun k => k j)
  have hsub : s ⊆ Fintype.piFinset (δ := fun _ : Fin d => ℤ) t :=
    fun k hk => Fintype.mem_piFinset.mpr (fun j => Finset.mem_image_of_mem _ hk)
  calc
    _ ≤ ∑ k ∈ s, ∏ j, w (k j) := Finset.sum_le_sum (fun k _ => hb k)
    _ ≤ ∑ k ∈ Fintype.piFinset (δ := fun _ : Fin d => ℤ) t, ∏ j, w (k j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.prod_nonneg
        (fun _ _ => hw0 _))
    _ = ∏ j, ∑ n ∈ t j, w n :=
      (Finset.prod_univ_sum (κ := fun _ : Fin d => ℤ) t (fun _ n => w n)).symm
    _ ≤ ∏ _j : Fin d, ∑' n, w n := Finset.prod_le_prod
      (fun _ _ => Finset.sum_nonneg (fun _ _ => hw0 _))
      (fun j _ => hw.sum_le_tsum (t j) (fun n _ => hw0 n))
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- With individual slab bounds, the total excluded volume is linear in γ.
Independence and measurability of slabs are unnecessary for this upper bound. -/
theorem excluded_volume (hd : 0 < d) (ht : (d : ℝ) - 1 < τ)
    (B : Set (Frequency d)) (C : ℝ)
    (slab : ∀ k : Mode d, k ≠ 0 →
      volume {ω ∈ B | |mode k ω| * (length₁ k) ^ τ < γ} ≤
        ENNReal.ofReal C * ENNReal.ofReal γ * ENNReal.ofReal ((length₁ k) ^ (-(τ+1)))) :
    volume {ω ∈ B | ¬ Diophantine γ τ ω} ≤
      ENNReal.ofReal C * ENNReal.ofReal γ *
        ENNReal.ofReal (∑' k : Mode d, (length₁ k) ^ (-(τ+1))) := by
  let E := fun k : Mode d => {ω ∈ B | k ≠ 0 ∧ |mode k ω| * (length₁ k) ^ τ < γ}
  have hsub : {ω ∈ B | ¬ Diophantine γ τ ω} ⊆ ⋃ k, E k := by
    rintro ω ⟨hb,hn⟩
    unfold Diophantine at hn
    push Not at hn
    obtain ⟨k,hk,h⟩ := hn
    exact Set.mem_iUnion.mpr ⟨k,hb,hk,h⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => Real.rpow_nonneg
      (show 0 ≤ length₁ k from Finset.sum_nonneg fun _ _ => abs_nonneg _) _)
      (lattice_summable hd ht), ← ENNReal.tsum_mul_left]
  refine (measure_mono hsub).trans ((measure_iUnion_le E).trans (ENNReal.tsum_le_tsum ?_))
  intro k
  by_cases hk : k = 0
  · simp [E, hk]
  · refine le_trans (measure_mono ?_) (slab k hk)
    intro ω h
    exact ⟨h.1, h.2.2⟩

end KAMGeneral.Resonance

end

/- KAMGeneral.Family -/
section

/-!
From action slices at fixed physical angles to a bound on the missed phase
volume. The angle measure can be arbitrary, in particular normalized Haar
measure. The correction at each angle is existential and only the missed
set itself must be measurable. No joint measurability of the chosen family
of extensions is needed.
-/

namespace KAMGeneral.Family

open KAMGeneral.Cover KAMGeneral.Volume MeasureTheory
open scoped NNReal ENNReal

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] {κ : ℝ≥0}

/-- Uniform control of sections bounds the product measure. -/
theorem uniform_section_bound {β : Type*} [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] {M : Set (α × β)}
    (hM : MeasurableSet M) {b : ℝ≥0∞} (h : ∀ x, ν (Prod.mk x ⁻¹' M) ≤ b) :
    μ.prod ν M ≤ μ Set.univ * b := by
  rw [Measure.prod_apply hM, mul_comm, ← lintegral_const]
  exact lintegral_mono h

/-- At every physical angle the covered set contains all shifted good actions.
This assumption is local in the angle and does not assert that the graph
correction exists at excluded actions. -/
def HasSlices (T : Set (α × (ι → ℝ))) (good : Set (ι → ℝ)) (κ : ℝ≥0) (δ : ℝ) : Prop :=
  ∀ x : α, ∃ f : (ι → ℝ) → ι → ℝ, LipschitzOnWith κ f good ∧
    (∀ y ∈ good, ‖f y‖ ≤ δ) ∧ ∀ y ∈ good, (x, shift f y) ∈ T

/-- Total missed measure in the angular domain times a closed action cube. -/
theorem missed_phase_volume_le (μ : Measure α) (a : ι → ℝ) {R δ : ℝ}
    (hδ : 0 ≤ δ) (hR : δ ≤ R) (hκ : κ < 1) {good : Set (ι → ℝ)}
    {T : Set (α × (ι → ℝ))}
    (hmiss : MeasurableSet ((Set.univ ×ˢ Metric.closedBall a R) \ T))
    (hs : HasSlices T good κ δ) :
    μ.prod volume ((Set.univ ×ˢ Metric.closedBall a R) \ T) ≤ μ Set.univ *
      ((1 + (κ : ℝ≥0∞)) ^ Fintype.card ι * volume (Metric.closedBall a R \ good) +
        ENNReal.ofReal (2 * δ * Fintype.card ι * (2 * R) ^ (Fintype.card ι - 1))) := by
  refine uniform_section_bound μ volume hmiss fun x => ?_
  obtain ⟨f, hf, hb, hc⟩ := hs x
  refine (measure_mono ?_).trans (missed_cube_volume_le a hδ hR good hκ hf hb)
  rintro z ⟨⟨_, hz⟩, hnot⟩
  refine ⟨hz, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact hnot (hc y hy)

/-- With normalized angles, the phase loss has exactly the same upper bound
as a single action slice. -/
theorem normalized_phase_volume_le (μ : Measure α) [IsProbabilityMeasure μ]
    (a : ι → ℝ) {R δ : ℝ} (hδ : 0 ≤ δ) (hR : δ ≤ R) (hκ : κ < 1)
    {good : Set (ι → ℝ)} {T : Set (α × (ι → ℝ))}
    (hT : MeasurableSet T) (hs : HasSlices T good κ δ) :
    μ.prod volume ((Set.univ ×ˢ Metric.closedBall a R) \ T) ≤
      (1 + (κ : ℝ≥0∞)) ^ Fintype.card ι * volume (Metric.closedBall a R \ good) +
        ENNReal.ofReal (2 * δ * Fintype.card ι * (2 * R) ^ (Fintype.card ι - 1)) := by
  simpa only [measure_univ, one_mul] using
    missed_phase_volume_le μ a hδ hR hκ
      (MeasurableSet.diff (MeasurableSet.prod MeasurableSet.univ measurableSet_closedBall) hT) hs

/-- Positive measure inside the phase box follows if the explicit loss
budget is smaller than its volume. -/
theorem positive_covered_volume (μ : Measure α) [IsProbabilityMeasure μ]
    (a : ι → ℝ) {R δ : ℝ} (hδ : 0 ≤ δ) (hR : δ ≤ R) (hκ : κ < 1)
    {good : Set (ι → ℝ)} {T : Set (α × (ι → ℝ))}
    (hT : MeasurableSet T) (hs : HasSlices T good κ δ)
    (hloss : (1 + (κ : ℝ≥0∞)) ^ Fintype.card ι * volume (Metric.closedBall a R \ good) +
      ENNReal.ofReal (2 * δ * Fintype.card ι * (2 * R) ^ (Fintype.card ι - 1)) <
        ENNReal.ofReal ((2 * R) ^ Fintype.card ι)) :
    0 < μ.prod volume ((Set.univ ×ˢ Metric.closedBall a R) ∩ T) := by
  have hlt := (normalized_phase_volume_le μ a hδ hR hκ hT hs).trans_lt hloss
  refine pos_iff_ne_zero.mpr fun hz => ?_
  have he := measure_sdiff_add_inter (μ := μ.prod volume)
    (Set.univ ×ˢ Metric.closedBall a R) hT
  rw [hz, add_zero, Measure.prod_prod, measure_univ, one_mul,
    Real.volume_pi_closedBall a (hδ.trans hR)] at he
  exact hlt.ne he

end KAMGeneral.Family

end

/- KAMGeneral.Slice -/
section

/-!
A Fubini bound for a measurable subset of a cube using sections in one
arbitrary coordinate direction. The remaining cube has dimension n.
-/

namespace KAMGeneral.Slice

open MeasureTheory
open scoped ENNReal

/-- A set inside the cube of radius R with all sections parallel to the
i-th axis of length at most b has volume at most (2R)^n b. -/
theorem sliced_volume {n : ℕ} (i : Fin (n + 1)) {R b : ℝ} (hR : 0 ≤ R)
    (E : Set (Fin (n + 1) → ℝ)) (hE : MeasurableSet E)
    (hbox : ∀ x ∈ E, ∀ j, |x j| ≤ R)
    (hsec : ∀ y : Fin n → ℝ,
      volume {t : ℝ | Fin.insertNth i t y ∈ E} ≤ ENNReal.ofReal b) :
    volume E ≤ ENNReal.ofReal ((2 * R) ^ n) * ENNReal.ofReal b := by
  let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  let B := Metric.closedBall (0 : Fin n → ℝ) R
  have hB : MeasurableSet B := measurableSet_closedBall
  have hv : volume B = ENNReal.ofReal ((2 * R) ^ n) := by
    rw [show B = Metric.closedBall (0 : Fin n → ℝ) R from rfl,
      Real.volume_pi_closedBall _ hR, Fintype.card_fin]
  rw [← he.measure_preimage_equiv E, Measure.prod_apply_symm (he.measurable hE)]
  calc
    _ ≤ ∫⁻ y, B.indicator (fun _ => ENNReal.ofReal b) y ∂volume := by
      refine lintegral_mono fun y => ?_
      change volume {t : ℝ | Fin.insertNth i t y ∈ E} ≤ B.indicator _ y
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        exact hsec y
      · rw [Set.indicator_of_notMem hy]
        have hempty : {t : ℝ | Fin.insertNth i t y ∈ E} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun t ht => hy ?_
          rw [show B = Metric.closedBall (0 : Fin n → ℝ) R from rfl, Metric.mem_closedBall,
            dist_zero_right, pi_norm_le_iff_of_nonneg hR]
          intro j
          simpa only [Fin.insertNth_apply_succAbove, Real.norm_eq_abs] using
            hbox (Fin.insertNth i t y) ht (i.succAbove j)
        rw [hempty, measure_empty]
    _ = _ := by rw [lintegral_indicator_const hB, hv, mul_comm]

end KAMGeneral.Slice

end

/- KAMInfinite.MeasureSlab -/
section

/-! The centre of a resonant interval depends on the spectral shift, but its length
does not. Each Fourier mode meets only finitely many of these intervals on a box. -/

noncomputable section
namespace KAMInfinite
open KAMGeneral KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {n d : ℕ} {D τ γ : ℝ}

-- The argument follows KAMGeneral.Line.line_volume with a translated centre.
private theorem affine_line (p : ℤ) (hγ : 0 < γ) (k : Mode (n+1)) (hk : k ≠ 0) :
    ∃ i : Fin (n+1), ∀ y : Fin n → ℝ,
      volume {t : ℝ | |mode k (Fin.insertNth i t y) + p| * (length₁ k)^τ < γ} ≤
        ENNReal.ofReal ((2 * ((n : ℝ)+1)) * γ * (length₁ k)^(-(τ+1))) := by
  obtain ⟨i, hi, hmax⟩ := Finset.univ.exists_max_image
    (fun j => |(k j : ℝ)|) Finset.univ_nonempty
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  change k j ≠ 0 at hj
  have ha : 0 < |(k i : ℝ)| :=
    (abs_pos.mpr (show (k j : ℝ) ≠ 0 by exact_mod_cast hj)).trans_le
      (hmax j (Finset.mem_univ j))
  have hL : 0 < length₁ k := ha.trans_le
    (Finset.single_le_sum (f := fun r => |(k r : ℝ)|) (fun _ _ => abs_nonneg _) hi)
  have hb : length₁ k ≤ ((n : ℝ) + 1) * |(k i : ℝ)| := by
    simpa only [length₁, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] using
      Finset.sum_le_card_nsmul Finset.univ (fun j => |(k j : ℝ)|) |(k i : ℝ)| hmax
  have hp := Real.rpow_pos_of_pos hL τ
  let r := ((n : ℝ) + 1) * γ * (length₁ k)^(-(τ+1))
  have hrad : γ / (|(k i : ℝ)| * (length₁ k)^τ) ≤ r := by
    unfold r
    rw [Real.rpow_neg hL.le, Real.rpow_add_one hL.ne', ← div_eq_mul_inv,
      div_le_div_iff₀ (mul_pos ha hp) (mul_pos hp hL)]
    calc
      _ ≤ γ * ((length₁ k)^τ * (((n : ℝ) + 1) * |(k i : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hp.le) hγ.le
      _ = _ := by ring
  refine ⟨i, ?_⟩
  intro y
  let b := ∑ l : Fin n, (k (i.succAbove l) : ℝ) * y l
  let c := -(b + p) / (k i : ℝ)
  have hline (t : ℝ) : mode k (Fin.insertNth i t y) + p = (k i : ℝ) * (t - c) := by
    rw [mode, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    change (k i : ℝ) * t + b + p = (k i : ℝ) * (t - -(b+p) / (k i : ℝ))
    rw [mul_sub, mul_div_cancel₀ _ (abs_pos.mp ha), sub_neg_eq_add,add_assoc]
  refine (measure_mono (t := Set.Icc (c-r) (c+r)) ?_).trans ?_
  · intro t ht
    change |mode k (Fin.insertNth i t y) + p| * (length₁ k)^τ < γ at ht
    rw [hline, abs_mul] at ht
    have hdist : |t - c| ≤ r := by
      refine le_trans ((le_div_iff₀ (mul_pos ha hp)).mpr ?_) hrad
      rw [← mul_assoc, mul_comm |t - c|]
      exact ht.le
    obtain ⟨h₁, h₂⟩ := abs_sub_le_iff.mp hdist
    exact ⟨by linarith only [h₂], by linarith only [h₁]⟩
  · rw [Real.volume_Icc]
    apply ENNReal.ofReal_le_ofReal
    unfold r
    exact le_of_eq (by ring)

def stripCost (n : ℕ) (D : ℝ) : ℝ := (2*D)^n * (2*((n:ℝ)+1))

theorem translated_slab (hD : 0 ≤ D) (hg : 0 < γ) (τ : ℝ)
    (k : Mode (n+1)) (hk : k ≠ 0) (p : ℤ) :
    volume {ω ∈ Metric.closedBall (0 : Frequency (n+1)) D |
      |mode k ω + p| * (length₁ k)^τ < γ} ≤
      ENNReal.ofReal (stripCost n D * γ * (length₁ k)^(-(τ+1))) := by
  obtain ⟨i,hi⟩ := affine_line (τ := τ) p hg k hk
  have hm' : Continuous (mode k) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  have he : MeasurableSet {ω ∈ Metric.closedBall (0 : Frequency (n+1)) D |
      |mode k ω + p| * (length₁ k)^τ < γ} :=
    measurableSet_closedBall.inter
      (isOpen_lt ((hm'.add continuous_const).abs.mul continuous_const) continuous_const).measurableSet
  have hs := Slice.sliced_volume i hD _ he (fun x hx j => by
    have h : ‖x‖ ≤ D := by simpa using hx.1
    simpa using (norm_le_pi_norm x j).trans h)
    (fun y => le_trans (measure_mono (fun _ h => h.2)) (hi y))
  refine hs.trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold stripCost
  ring

private theorem length_one_MeasureSlab {k : Mode d} (hk : k ≠ 0) : 1 ≤ length₁ k := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hk
  change k j ≠ 0 at hj
  have h : (1 : ℝ) ≤ |(k j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
  exact h.trans (Finset.single_le_sum (f := fun i => |(k i:ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

def shifts (D : ℝ) (k : Mode d) : Finset ℤ :=
  Finset.Icc (-⌊(D+1)*length₁ k⌋) ⌊(D+1)*length₁ k⌋

theorem card_shifts (hD : 0 ≤ D) {k : Mode d} (hk : k ≠ 0) :
    ((shifts D k).card : ℝ) ≤ (2*D+3)*length₁ k := by
  have h1 := length_one_MeasureSlab hk
  have hL := zero_lt_one.trans_le h1
  let N := ⌊(D+1)*length₁ k⌋
  have hN : 0 ≤ N := Int.floor_nonneg.mpr (by positivity)
  have ht : 0 ≤ N+1-(-N) := by omega
  rw [shifts, Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg ht]
  push_cast
  linarith [show (N:ℝ) ≤ (D+1)*length₁ k from Int.floor_le _]

theorem shift_mem {k : Mode d} {ω : Frequency d} {p : ℤ} (ht : 0 ≤ τ)
    (h1 : γ ≤ 1) (hk : k ≠ 0) (hω : ω ∈ Metric.closedBall (0 : Frequency d) D)
    (hr : |mode k ω + p| * length₁ k ^ τ < γ) : p ∈ shifts D k := by
  have hu := length_one_MeasureSlab hk
  have hl := zero_le_one.trans hu
  have hs : |mode k ω + p| ≤ 1 :=
    (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hu ht)).trans (hr.le.trans h1)
  have hw : ‖ω‖ ≤ D := by simpa using hω
  have hmode : |mode k ω| ≤ length₁ k * D := by
    have hh : |mode k ω| ≤ length₁ k * ‖ω‖ := by simpa [mode] using mode_sub_le k ω 0
    exact hh.trans (mul_le_mul_of_nonneg_left hw hl)
  have hp : |(p:ℝ)| ≤ (D+1)*length₁ k := by
    calc
      _ = |(mode k ω + p) - mode k ω| := by rw [add_sub_cancel_left]
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have hn : -(p:ℝ) ≤ (D+1)*length₁ k := (neg_le_abs _).trans hp
  exact Finset.mem_Icc.mpr ⟨neg_le.mp (Int.le_floor.mpr (by simpa using hn)),
    Int.le_floor.mpr ((le_abs_self _).trans hp)⟩

theorem all_shifts (hD : 0 ≤ D) (ht : 0 ≤ τ) (hg : 0 < γ) (h1 : γ ≤ 1)
    (k : Mode (n+1)) (hk : k ≠ 0) :
    volume {ω ∈ Metric.closedBall (0 : Frequency (n+1)) D |
      ∃ p : ℤ, |mode k ω + p| * (length₁ k)^τ < γ} ≤
      ENNReal.ofReal ((2*D+3) * stripCost n D * γ * (length₁ k)^(-τ)) := by
  let E (p : ℤ) := {ω ∈ Metric.closedBall (0 : Frequency (n+1)) D |
      |mode k ω + p| * (length₁ k)^τ < γ}
  have hL := zero_lt_one.trans_le (length_one_MeasureSlab hk)
  have hC : 0 ≤ stripCost n D := by unfold stripCost; positivity
  let b := stripCost n D * γ * (length₁ k)^(-(τ+1))
  have hb : 0 ≤ b := by unfold b; positivity
  have hc (p : ℤ) : volume (E p) ≤ ENNReal.ofReal b := translated_slab hD hg τ k hk p
  have sub : {ω ∈ Metric.closedBall (0 : Frequency (n+1)) D |
      ∃ p : ℤ, |mode k ω + p| * (length₁ k)^τ < γ} ⊆ ⋃ p ∈ shifts D k, E p := by
    rintro ω ⟨hω,p,hp⟩
    exact Set.mem_iUnion₂.mpr ⟨p,shift_mem ht h1 hk hω hp,hω,hp⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ E).trans ?_)
  refine (Finset.sum_le_sum (fun p _ => hc p)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul' hb]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (card_shifts hD hk) hb).trans_eq ?_)
  have hpow : length₁ k * length₁ k ^ (-(τ+1)) = length₁ k ^ (-τ) := by
    nth_rw 1 [← Real.rpow_one (length₁ k)]
    rw [← Real.rpow_add hL]
    ring_nf
  unfold b
  rw [← hpow]
  ring

end KAMInfinite

end
end

/- KAMInfinite.Measure -/
section

/-! Exclusion of all integer translates in bounded frequency windows. Each nonzero
mode has O(|k|₁) relevant translates and an O(γ |k|₁^(-τ-1)) slab estimate. -/

noncomputable section
namespace KAMInfinite
open KAMGeneral KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {n d : ℕ} {D τ γ : ℝ}

def gapCost (n : ℕ) (D τ : ℝ) : ℝ :=
  (2*D+3) * stripCost n D * ∑' k : Mode (n+1), length₁ k ^ (-τ)

theorem gapCost_nonneg (n : ℕ) (hD : 0 ≤ D) (τ : ℝ) : 0 ≤ gapCost n D τ := by
  unfold gapCost stripCost
  refine mul_nonneg (by positivity) (tsum_nonneg (fun k => ?_))
  exact Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) _

theorem fullGap_loss (hD : 0 ≤ D) (ht : (n:ℝ)+1 < τ) (hg : 0 < γ) (h1 : γ ≤ 1)
    (W : Set (Frequency (n+1))) (hb : ∀ x ∈ W, ∀ j, |x j| ≤ D) :
    volume {ω ∈ W | ¬ FullGap γ τ ω} ≤ ENNReal.ofReal (gapCost n D τ * γ) := by
  have ht' : 0 ≤ τ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : Summable (fun k : Mode (n+1) => (length₁ k)^(-τ)) := by
    have h := Resonance.lattice_summable (Nat.succ_pos n) (τ := τ-1)
      (by push_cast; linarith)
    simpa only [sub_add_cancel] using h
  let E (k : Mode (n+1)) := {ω ∈ Metric.closedBall (0 : Frequency (n+1)) D |
    k ≠ 0 ∧ ∃ p : ℤ, |mode k ω + p| * length₁ k ^ τ < γ}
  have sub : {ω ∈ W | ¬ FullGap γ τ ω} ⊆ ⋃ k, E k := by
    rintro ω ⟨hw,hn⟩
    unfold FullGap at hn
    push Not at hn
    obtain ⟨k,hk,p,hp⟩ := hn
    refine Set.mem_iUnion.mpr ⟨k,?_,hk,p,hp⟩
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hD]
    exact fun j => by simpa using hb ω hw j
  let c := (2*D+3)*stripCost n D*γ
  have hc : 0 ≤ c := by unfold c stripCost; positivity
  unfold gapCost
  rw [mul_right_comm,
    ENNReal.ofReal_mul hc, ENNReal.ofReal_tsum_of_nonneg (fun k =>
      Real.rpow_nonneg (show 0 ≤ length₁ k from Finset.sum_nonneg (fun _ _ => abs_nonneg _)) _) hs,
    ← ENNReal.tsum_mul_left]
  refine (measure_mono sub).trans ((measure_iUnion_le E).trans (ENNReal.tsum_le_tsum ?_))
  intro k
  by_cases hk : k = 0
  · simp [E,hk]
  · rw [← ENNReal.ofReal_mul hc]
    refine (measure_mono ?_).trans (all_shifts hD ht' hg h1 k hk)
    exact fun _ h => ⟨h.1,h.2.2⟩

theorem isClosed_fullGap (d : ℕ) (γ τ : ℝ) :
    IsClosed {ω : Frequency d | FullGap γ τ ω} := by
  simp only [FullGap,Set.ofPred_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun p => ?_
  have h : Continuous (mode k) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  exact isClosed_le continuous_const ((h.add continuous_const).abs.mul continuous_const)

theorem fullGap_positive (hD : 0 ≤ D) (ht : (n:ℝ)+1 < τ)
    (W : Set (Frequency (n+1))) (hb : ∀ x ∈ W, ∀ j, |x j| ≤ D) (hv : 0 < volume W) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ g →
      0 < volume {ω ∈ W | FullGap γ τ ω} := by
  obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hv
  have hr0 := ENNReal.ofReal_pos.mp hr
  have hc := gapCost_nonneg n hD τ
  have hp : 0 < gapCost n D τ + 1 := by positivity
  refine ⟨min 1 (r/(gapCost n D τ + 1)),lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  intro γ hg h1
  have hu : gapCost n D τ * γ ≤ r := by
    have hy := (le_div_iff₀ hp).mp (h1.trans (min_le_right _ _))
    nlinarith
  have hbad := (fullGap_loss hD ht hg (h1.trans (min_le_left _ _)) W hb).trans_lt
    ((ENNReal.ofReal_le_ofReal hu).trans_lt hr')
  have ht : volume W ≤ volume {ω ∈ W | FullGap γ τ ω} + volume {ω ∈ W | ¬FullGap γ τ ω} := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω hw
    by_cases h : FullGap γ τ ω
    · exact Or.inl ⟨hw,h⟩
    · exact Or.inr ⟨hw,h⟩
  by_contra! hn
  rw [nonpos_iff_eq_zero.mp hn,zero_add] at ht
  exact hbad.not_ge ht

end KAMInfinite

end
end

/- KAMDrift.Slab -/
section
/-! Lipschitz shifts of resonant slabs. The bound uses the diameter of each
one-dimensional bad section, and needs no derivatives of the spectral shift. -/

noncomputable section
namespace KAMDrift
open KAMGeneral KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {D τ γ : ℝ}

def SlowShift (p : Frequency d → ℝ) : Prop := ∀ x y, |p x - p y| ≤ (1/2) * ‖x-y‖

theorem SlowShift.continuous {p : Frequency d → ℝ} (hp : SlowShift p) : Continuous p := by
  have hh : LipschitzWith (1/2) p := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,dist_eq_norm]
    simpa using hp x y
  exact hh.continuous

private theorem length_one_Slab {k : Mode d} (hk : k ≠ 0) : 1 ≤ length₁ k := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hk
  change k j ≠ 0 at hj
  have h : (1 : ℝ) ≤ |(k j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
  exact h.trans (Finset.single_le_sum (f := fun i => |(k i:ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j))


private theorem shifted_section {p : Frequency (n+1) → ℝ} (hslow : SlowShift p)
    (hγ : 0 < γ) (k : Mode (n+1)) (hk : k ≠ 0) :
    ∃ i : Fin (n+1), ∀ y : Fin n → ℝ,
      volume {t : ℝ | |mode k (Fin.insertNth i t y) + p (Fin.insertNth i t y)| *
        (length₁ k)^τ < γ} ≤
        ENNReal.ofReal ((8 * ((n:ℝ)+1)) * γ * (length₁ k)^(-(τ+1))) := by
  obtain ⟨i,_,hmax⟩ := Finset.univ.exists_max_image
    (fun j => |(k j : ℝ)|) Finset.univ_nonempty
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hk
  change k j ≠ 0 at hj
  have ha : 1 ≤ |(k i : ℝ)| :=
    (show (1:ℝ) ≤ |(k j:ℝ)| by exact_mod_cast Int.one_le_abs hj).trans
      (hmax j (Finset.mem_univ j))
  have hL := zero_lt_one.trans_le (length_one_Slab hk)
  have hv := zero_lt_one.trans_le ha
  have hb : length₁ k ≤ ((n : ℝ) + 1) * |(k i : ℝ)| := by
    simpa only [length₁, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one] using
      Finset.sum_le_card_nsmul Finset.univ (fun j => |(k j : ℝ)|) |(k i : ℝ)| hmax
  have hp := Real.rpow_pos_of_pos hL τ

  let r := 4 * ((n:ℝ) + 1) * γ * (length₁ k)^(-(τ+1))
  have hrad : 4 * (γ / length₁ k^τ) / |(k i:ℝ)| ≤ r := by
    have hbase : γ / (|(k i : ℝ)| * (length₁ k)^τ) ≤ ((n:ℝ) + 1) * γ * (length₁ k)^(-(τ+1)) := by
      rw [Real.rpow_neg hL.le, Real.rpow_add_one hL.ne', ← div_eq_mul_inv,
        div_le_div_iff₀ (mul_pos hv hp) (mul_pos hp hL)]
      calc
        _ ≤ γ * ((length₁ k)^τ * (((n : ℝ) + 1) * |(k i : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hp.le) hγ.le
        _ = _ := by ring
    unfold r
    convert! mul_le_mul_of_nonneg_left hbase (by norm_num : (0:ℝ) ≤ 4) using 1 <;> ring
  refine ⟨i,?_⟩
  intro y
  let x : ℝ → Frequency (n+1) := fun t : ℝ =>  Fin.insertNth i t y
  let f := fun t => mode k (x t) + p (x t)
  have diff (t s : ℝ) : (k i : ℝ) * (t-s) = (f t - f s) - (p (x t) - p (x s)) := by
    simp only [f, mode, Fin.sum_univ_succAbove _ i,x,Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    ring
  have hd (t s : ℝ) (ht : |f t| * length₁ k^τ < γ) (hs : |f s| * length₁ k^τ < γ) :
      |t-s| ≤ r := by
    have e : ‖x t - x s‖ = |t-s| := by
      rw [← dist_eq_norm, show x t = Fin.insertNth i t y from rfl,
        show x s = Fin.insertNth i s y from rfl,Fin.dist_insertNth_insertNth,
        dist_self,max_eq_left dist_nonneg,Real.dist_eq]
    have h₁ := hslow (x t) (x s)
    rw [e] at h₁
    have h₂ : |(k i:ℝ)| * |t-s| ≤ |f t| + |f s| + |p (x t)-p (x s)| := by
      rw [← abs_mul,diff]
      exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    refine le_trans ((le_div_iff₀ hv).mpr ?_) hrad
    nlinarith only [h₁,h₂,(lt_div_iff₀ hp).mpr ht,(lt_div_iff₀ hp).mpr hs,
      mul_le_mul_of_nonneg_right ha (abs_nonneg (t-s))]
  by_cases h : ∃ s, |f s| * length₁ k^τ < γ
  · obtain ⟨s,hs⟩ := h
    refine (measure_mono (t := Set.Icc (s-r) (s+r)) ?_).trans ?_
    · intro t ht
      obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp (hd t s ht hs)
      exact ⟨by linarith only [h₂],by linarith only [h₁]⟩
    · rw [Real.volume_Icc]
      apply ENNReal.ofReal_le_ofReal
      unfold r
      exact le_of_eq (by ring)
  · have he : {t | |f t| * length₁ k^τ < γ} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun t ht => h ⟨t,ht⟩)
    change volume {t | |f t| * length₁ k^τ < γ} ≤ _
    rw [he,measure_empty]
    exact zero_le

def rayCost (n : ℕ) (D : ℝ) : ℝ := (2*D)^n * (8*((n:ℝ)+1))

theorem moving_slab (hD : 0 ≤ D) (hg : 0 < γ) (τ : ℝ)
    (k : Mode (n+1)) (hk : k ≠ 0) {p : Frequency (n+1) → ℝ} (hp : SlowShift p) :
    volume {ω ∈ Metric.closedBall (0 : Frequency (n+1)) D |
      |mode k ω + p ω| * (length₁ k)^τ < γ} ≤
      ENNReal.ofReal (rayCost n D * γ * (length₁ k)^(-(τ+1))) := by
  obtain ⟨i,hi⟩ := shifted_section (τ := τ) hp hg k hk
  have hm' : Continuous (mode k) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  have he : MeasurableSet {ω ∈ Metric.closedBall (0 : Frequency (n+1)) D |
      |mode k ω + p ω| * (length₁ k)^τ < γ} :=
    measurableSet_closedBall.inter
      (isOpen_lt ((hm'.add hp.continuous).abs.mul continuous_const) continuous_const).measurableSet
  have hs := Slice.sliced_volume i hD _ he (fun x hx j => by
    have h : ‖x‖ ≤ D := by simpa using hx.1
    simpa using (norm_le_pi_norm x j).trans h)
    (fun y => le_trans (measure_mono (fun _ h => h.2)) (hi y))
  refine hs.trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold rayCost
  ring

end KAMDrift

end
end

/- KAMDrift.SlabPairs -/
section

/-! Counting the potentially resonant normal indices. Different roots must
be paid for individually. All exactly cancelling diagonal pairs give one slab. -/

noncomputable section
namespace KAMDrift
open KAMGeneral KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {D τ γ : ℝ}

variable {a : Frequency d → ℕ → ℝ} {p : Frequency d → ℕ × ℕ → ℝ}

structure Regular (a : Frequency d → ℕ → ℝ) : Prop where
  near : ∀ ω, Near (a ω)
  slow : ∀ ω ν i, |a ω i - a ν i| ≤ (1/4) * ‖ω-ν‖

theorem regular_const {b : ℕ → ℝ} (hb : Near b) :
    Regular (d := d) (fun _ => b) :=
  ⟨fun _ => hb, fun _ _ _ => by rw [sub_self,abs_zero]; positivity⟩

/-- A shift that either collapses to the reference pair or grows at least
linearly in the larger index, allowing a half-unit error. -/
structure PairControl (p : Frequency d → ℕ × ℕ → ℝ) : Prop where
  slow : ∀ ij, SlowShift (fun ω => p ω ij)
  growth : ∀ ω (i j : ℕ), p ω (i,j) = p ω (0,0) ∨
    (max i j : ℕ) + (1:ℝ) ≤ |p ω (i,j)| + 1/2

theorem Regular.difference (ha : Regular a) : PairControl (fun ω => diff (a ω)) := by
  constructor
  · rintro ⟨i,j⟩ u v
    change |(a u i - a u j) - (a v i - a v j)| ≤ _
    rw [show a u i - a u j - (a v i - a v j) =
        (a u i - a v i) - (a u j - a v j) by ring]
    exact (abs_sub _ _).trans ((add_le_add (ha.slow _ _ _) (ha.slow _ _ _)).trans_eq (by ring))
  intro ω i j
  simp only [diff,sub_self]
  have h (r s : ℕ) (hrs : s < r) : (r:ℝ)+1 ≤ |a ω r - a ω s| + 1/2 := by
    have he : (s:ℝ)+1 ≤ r := by exact_mod_cast hrs
    have hl := (abs_le.mp (ha.near ω r)).1
    have hu := (abs_le.mp (ha.near ω s)).2
    nlinarith [le_abs_self (a ω r - a ω s),sq_le_sq' (by linarith : -(r:ℝ) ≤ s+1) he]
  rcases lt_trichotomy i j with hij|hij|hij
  · right; rw [max_eq_right hij.le,abs_sub_comm]; exact h j i hij
  · subst j; simp
  · right; rw [max_eq_left hij.le]; exact h i j hij

theorem Regular.addition (ha : Regular a) :
    PairControl (fun ω ij => a ω ij.1 + a ω ij.2) := by
  constructor
  · rintro ⟨i,j⟩ u v
    change |a u i + a u j - (a v i + a v j)| ≤ _
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (ha.slow _ _ _) (ha.slow _ _ _)).trans_eq (by ring))
  intro ω i j
  right
  have h (r : ℕ) : (r:ℝ)+1 ≤ a ω r + 1/4 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) r,(abs_le.mp (ha.near ω r)).1]
  change _ ≤ |a ω i + a ω j| + 1/2
  have hh : ((max i j : ℕ):ℝ) ≤ (i:ℝ)+j := by
    exact_mod_cast (max_le (Nat.le_add_right i j) (Nat.le_add_left j i))
  linarith [h i,h j,le_abs_self (a ω i + a ω j)]

theorem Regular.single (ha : Regular a) :
    PairControl (fun ω ij => a ω (max ij.1 ij.2)) := by
  constructor
  · intro ij u v
    refine (ha.slow _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)
  intro ω i j
  right
  change _ ≤ |a ω (max i j)| + 1/2
  nlinarith [Nat.cast_nonneg (α := ℝ) (max i j),(abs_le.mp (ha.near ω (max i j))).1,
    le_abs_self (a ω (max i j))]

private theorem length_one_SlabPairs {k : Mode d} (hk : k ≠ 0) : 1 ≤ length₁ k := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hk
  change k j ≠ 0 at hj
  have h : (1 : ℝ) ≤ |(k j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
  exact h.trans (Finset.single_le_sum (f := fun i => |(k i:ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

def pairs (D : ℝ) (k : Mode d) : Finset (ℕ × ℕ) :=
  Finset.range ⌊(D+2)*length₁ k⌋₊ ×ˢ Finset.range ⌊(D+2)*length₁ k⌋₊

theorem card_pairs (hD : 0 ≤ D) {k : Mode d} (hk : k ≠ 0) :
    ((pairs D k).card : ℝ) ≤ (D+2)^2 * (length₁ k)^2 := by
  rw [pairs,Finset.card_product,Finset.card_range,Nat.cast_mul,← sq,← mul_pow]
  have hl := length_one_SlabPairs hk
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) _

theorem pair_representative (ha : PairControl p) (hD : 0 ≤ D)
    {k : Mode d} {ω : Frequency d} {ij : ℕ × ℕ} (ht : 0 ≤ τ)
    (h1 : γ ≤ 1) (hk : k ≠ 0) (hω : ω ∈ Metric.closedBall (0 : Frequency d) D)
    (hr : |mode k ω + p ω ij| * length₁ k ^ τ < γ) :
    ∃ ij' ∈ pairs D k, p ω ij' = p ω ij := by
  have hu := length_one_SlabPairs hk
  have hl := zero_le_one.trans hu
  have hs : |mode k ω + p ω ij| ≤ 1 :=
    (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow hu ht)).trans (hr.le.trans h1)
  have hw : ‖ω‖ ≤ D := by simpa using hω
  have hmode : |mode k ω| ≤ length₁ k * D := by
    have hh : |mode k ω| ≤ length₁ k * ‖ω‖ := by simpa [mode] using mode_sub_le k ω 0
    exact hh.trans (mul_le_mul_of_nonneg_left hw hl)
  have hp : |p ω ij| ≤ length₁ k * D + 1 := by
    calc
      _ = |(mode k ω + p ω ij) - mode k ω| := by rw [add_sub_cancel_left]
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  have hm (i j : ℕ) (he : ((max i j : ℕ):ℝ)+1 ≤ (D+2)*length₁ k) :
      (i,j) ∈ pairs D k := by
    have hn : max i j + 1 ≤ ⌊(D+2)*length₁ k⌋₊ := Nat.le_floor (by exact_mod_cast he)
    simp only [pairs,Finset.mem_product,Finset.mem_range]
    omega
  obtain ⟨i,j⟩ := ij
  rcases ha.growth ω i j with hh|hh
  · exact ⟨(0,0),hm _ _ (by simp; nlinarith),hh.symm⟩
  · exact ⟨(i,j),hm _ _ (by linarith),rfl⟩

end KAMDrift

end
end

/- KAMDrift.SlabCount -/
section
/-! A single full-spectrum Melnikov estimate. Counting both indices costs
two powers while transverse slicing restores one. -/

noncomputable section
namespace KAMDrift
open KAMGeneral KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {D τ γ : ℝ}

variable {p : Frequency (n+1) → ℕ × ℕ → ℝ}

private theorem length_one_SlabCount {k : Mode d} (hk : k ≠ 0) : 1 ≤ length₁ k := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hk
  change k j ≠ 0 at hj
  have h : (1 : ℝ) ≤ |(k j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
  exact h.trans (Finset.single_le_sum (f := fun i => |(k i:ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j))


theorem pair_slab (ha : PairControl p) (hD : 0 ≤ D)
    (ht : 0 ≤ τ) (hg : 0 < γ) (h1 : γ ≤ 1)
    (k : Mode (n+1)) (hk : k ≠ 0) :
    volume {ω ∈ Metric.closedBall (0 : Frequency (n+1)) D |
      ∃ ij, |mode k ω + p ω ij| * (length₁ k)^τ < γ} ≤
      ENNReal.ofReal ((D+2)^2 * rayCost n D * γ * (length₁ k)^(-(τ-1))) := by
  let E (ij : ℕ × ℕ) := {ω ∈ Metric.closedBall (0 : Frequency (n+1)) D |
      |mode k ω + p ω ij| * (length₁ k)^τ < γ}
  have hL := zero_lt_one.trans_le (length_one_SlabCount hk)
  have hC : 0 ≤ rayCost n D := by unfold rayCost; positivity
  let b := rayCost n D * γ * (length₁ k)^(-(τ+1))
  have hb : 0 ≤ b := by unfold b; positivity
  have hc (ij : ℕ × ℕ) : volume (E ij) ≤ ENNReal.ofReal b :=
    moving_slab hD hg τ k hk (ha.slow ij)
  have sub : {ω ∈ Metric.closedBall (0 : Frequency (n+1)) D |
      ∃ ij, |mode k ω + p ω ij| * (length₁ k)^τ < γ} ⊆ ⋃ ij ∈ pairs D k, E ij := by
    rintro ω ⟨hω,ij,hp⟩
    obtain ⟨l,hl,he⟩ := pair_representative ha hD ht h1 hk hω hp
    exact Set.mem_iUnion₂.mpr ⟨l,hl,hω,by rwa [he]⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ E).trans ?_)
  refine (Finset.sum_le_sum (fun ij _ => hc ij)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul' hb]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (card_pairs hD hk) hb).trans_eq ?_)
  have hpow : length₁ k ^ (2 : ℕ) * length₁ k ^ (-(τ+1)) = length₁ k ^ (-(τ-1)) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hL]
    push_cast
    ring_nf
  unfold b
  rw [← hpow]
  ring

def pairCost (n : ℕ) (D τ : ℝ) : ℝ :=
  (D+2)^2 * rayCost n D * ∑' k : Mode (n+1), length₁ k ^ (-(τ-1))

theorem pairCost_nonneg (n : ℕ) (hD : 0 ≤ D) (τ : ℝ) : 0 ≤ pairCost n D τ := by
  unfold pairCost rayCost
  refine mul_nonneg (by positivity) (tsum_nonneg (fun k => ?_))
  exact Real.rpow_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) _

def Charged (γ τ : ℝ) (ω : Frequency d)
    (P : Mode d → Frequency d → ℕ × ℕ → ℝ) : Prop :=
  ∀ k : Mode d, k ≠ 0 → ∀ ij, γ ≤ |mode k ω + P k ω ij| * length₁ k ^ τ

theorem charged_loss {P : Mode (n+1) → Frequency (n+1) → ℕ × ℕ → ℝ}
    (ha : ∀ k, PairControl (P k)) (hD : 0 ≤ D)
    (ht : (n:ℝ)+2 < τ) (hg : 0 < γ) (h1 : γ ≤ 1)
    (W : Set (Frequency (n+1))) (hb : ∀ x ∈ W, ∀ j, |x j| ≤ D) :
    volume {ω ∈ W | ¬ Charged γ τ ω P} ≤ ENNReal.ofReal (pairCost n D τ * γ) := by
  have ht' : 0 ≤ τ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : Summable (fun k : Mode (n+1) => (length₁ k)^(-(τ-1))) := by
    have h := Resonance.lattice_summable (Nat.succ_pos n) (τ := τ-1-1)
      (by push_cast; linarith)
    simpa only [sub_add_cancel] using h
  let E (k : Mode (n+1)) := {ω ∈ Metric.closedBall (0 : Frequency (n+1)) D |
    k ≠ 0 ∧ ∃ ij, |mode k ω + P k ω ij| * (length₁ k)^τ < γ}
  have sub : {ω ∈ W | ¬ Charged γ τ ω P} ⊆ ⋃ k, E k := by
    rintro ω ⟨hw,hn⟩
    unfold Charged at hn
    push Not at hn
    obtain ⟨k,hk,ij,hp⟩ := hn
    refine Set.mem_iUnion.mpr ⟨k,?_,hk,ij,hp⟩
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hD]
    intro j
    simpa using hb ω hw j
  let c := (D+2)^2*rayCost n D*γ
  have hc : 0 ≤ c := by unfold c rayCost; positivity
  unfold pairCost
  rw [mul_right_comm,
    ENNReal.ofReal_mul hc, ENNReal.ofReal_tsum_of_nonneg (fun k =>
      Real.rpow_nonneg (show 0 ≤ length₁ k from Finset.sum_nonneg (fun _ _ => abs_nonneg _)) _) hs,
    ← ENNReal.tsum_mul_left]
  refine (measure_mono sub).trans ((measure_iUnion_le E).trans (ENNReal.tsum_le_tsum ?_))
  intro k
  by_cases hk : k = 0
  · simp [E,hk]
  · rw [← ENNReal.ofReal_mul hc]
    refine (measure_mono ?_).trans (pair_slab (ha k) hD ht' hg h1 k hk)
    exact fun _ h => ⟨h.1,h.2.2⟩

theorem pair_loss (ha : PairControl p) (hD : 0 ≤ D)
    (ht : (n:ℝ)+2 < τ) (hg : 0 < γ) (h1 : γ ≤ 1)
    (W : Set (Frequency (n+1))) (hb : ∀ x ∈ W, ∀ j, |x j| ≤ D) :
    volume {ω ∈ W | ¬ Gap γ τ ω (p ω)} ≤ ENNReal.ofReal (pairCost n D τ * γ) :=
  charged_loss (P := fun _ => p) (fun _ => ha) hD ht hg h1 W hb

theorem closed_pair_gap (ha : PairControl p) (γ τ : ℝ) :
    IsClosed {ω | Gap γ τ ω (p ω)} := by
  simp only [Gap,Set.ofPred_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun ij => ?_
  have h : Continuous (mode k) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  exact isClosed_le continuous_const ((h.add (ha.slow ij).continuous).abs.mul continuous_const)

end KAMDrift

end
end

/- KAMDrift.SlabRound -/
section

/-! Simultaneous first and second Melnikov conditions for varying real roots.
A separate summable budget also handles countably many unrelated rounds. -/

noncomputable section
namespace KAMDrift
open KAMGeneral KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {D τ γ : ℝ}

variable {a : Frequency (n+1) → ℕ → ℝ} {b : ℕ → Frequency (n+1) → ℕ → ℝ}
variable {g : ℕ → ℝ}

def melnikov (γ τ : ℝ) (ω : Frequency d) (v : ℕ → ℝ) : Prop :=
  Gap γ τ ω (diff v) ∧ Gap γ τ ω (fun ij : ℕ × ℕ => v ij.1 + v ij.2) ∧ Gap γ τ ω v

theorem Gap.opposite {ι : Type} {ω : Frequency d} {p : ι → ℝ}
    (h : Gap γ τ ω p) : Gap γ τ ω (-p) := by
  intro k hk i
  have hm : mode (-k) ω = -mode k ω := by simp [mode,Finset.sum_neg_distrib]
  have hl : length₁ (-k) = length₁ k := by simp [length₁]
  have hh := h (-k) (neg_ne_zero.mpr hk) i
  rw [hm,hl,show -mode k ω + p i = -(mode k ω + (-p i)) by ring,abs_neg] at hh
  exact hh

theorem single_iff (γ τ : ℝ) (ω : Frequency d) (v : ℕ → ℝ) :
    Gap γ τ ω (fun ij : ℕ × ℕ => v (max ij.1 ij.2)) ↔ Gap γ τ ω v := by
  constructor
  · intro h k hk i
    simpa using h k hk (i,i)
  · exact fun h k hk ij => h k hk (max ij.1 ij.2)

theorem closed_melnikov (ha : Regular a) (γ τ : ℝ) :
    IsClosed {ω | melnikov γ τ ω (a ω)} := by
  simp only [melnikov,← single_iff γ τ _ (a _),Set.ofPred_and]
  exact (closed_pair_gap ha.difference γ τ).inter ((closed_pair_gap ha.addition γ τ).inter
    (closed_pair_gap ha.single γ τ))

theorem moving_loss (ha : Regular a) (hD : 0 ≤ D)
    (ht : (n:ℝ)+2 < τ) (hg : 0 < γ) (h1 : γ ≤ 1)
    (W : Set (Frequency (n+1))) (hb : ∀ x ∈ W, ∀ j, |x j| ≤ D) :
    volume {ω ∈ W | ¬ Gap γ τ ω (diff (a ω))} ≤ ENNReal.ofReal (pairCost n D τ * γ) :=
  pair_loss ha.difference hD ht hg h1 W hb

theorem melnikov_loss (ha : Regular a) (hD : 0 ≤ D)
    (ht : (n:ℝ)+2 < τ) (hg : 0 < γ) (h1 : γ ≤ 1)
    (W : Set (Frequency (n+1))) (hb : ∀ x ∈ W, ∀ j, |x j| ≤ D) :
    volume {ω ∈ W | ¬ melnikov γ τ ω (a ω)} ≤
      ENNReal.ofReal (3 * pairCost n D τ * γ) := by
  let E (p : Frequency (n+1) → ℕ × ℕ → ℝ) := {ω ∈ W | ¬ Gap γ τ ω (p ω)}
  let c := pairCost n D τ * γ
  have hc : 0 ≤ c := mul_nonneg (pairCost_nonneg n hD τ) hg.le
  have sub : {ω ∈ W | ¬ melnikov γ τ ω (a ω)} ⊆ E (fun ω => diff (a ω)) ∪
      (E (fun ω ij => a ω ij.1 + a ω ij.2) ∪ E (fun ω ij => a ω (max ij.1 ij.2))) := by
    rintro ω ⟨hw,h⟩
    by_contra! hh
    exact h ⟨Classical.byContradiction fun he => hh (Or.inl ⟨hw,he⟩),
      Classical.byContradiction fun he => hh (Or.inr (Or.inl ⟨hw,he⟩)),
      (single_iff _ _ _ _).mp (Classical.byContradiction fun he => hh (Or.inr (Or.inr ⟨hw,he⟩)))⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [show 3 * pairCost n D τ * γ = c + (c+c) by unfold c; ring,
    ENNReal.ofReal_add hc (add_nonneg hc hc),ENNReal.ofReal_add hc hc]
  exact add_le_add (pair_loss ha.difference hD ht hg h1 W hb)
    ((measure_union_le _ _).trans (add_le_add (pair_loss ha.addition hD ht hg h1 W hb)
      (pair_loss ha.single hD ht hg h1 W hb)))

theorem rounds_loss (ha : ∀ m, Regular (b m)) (hD : 0 ≤ D)
    (ht : (n:ℝ)+2 < τ) (hg : ∀ m, 0 < g m) (h1 : ∀ m, g m ≤ 1) (hs : Summable g)
    (W : Set (Frequency (n+1))) (hb : ∀ x ∈ W, ∀ j, |x j| ≤ D) :
    volume {ω ∈ W | ¬ ∀ m, melnikov (g m) τ ω (b m ω)} ≤
      ENNReal.ofReal (3 * pairCost n D τ * ∑' m, g m) := by
  let E (m : ℕ) := {ω ∈ W | ¬ melnikov (g m) τ ω (b m ω)}
  have sub : {ω ∈ W | ¬ ∀ m, melnikov (g m) τ ω (b m ω)} ⊆ ⋃ m, E m := by
    rintro ω ⟨hw,h⟩
    obtain ⟨m,hm⟩ := not_forall.mp h
    exact Set.mem_iUnion.mpr ⟨m,hw,hm⟩
  have hc := pairCost_nonneg n hD τ
  rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
    (fun m => mul_nonneg (by positivity) (hg m).le) (hs.mul_left _)]
  exact (measure_mono sub).trans ((measure_iUnion_le E).trans (ENNReal.tsum_le_tsum
    (fun m => melnikov_loss (ha m) hD ht (hg m) (h1 m) W hb)))

theorem positive_survivors {W : Set (Frequency d)} {P : Frequency d → Prop}
    (h : volume {ω ∈ W | ¬P ω} < volume W) : 0 < volume {ω ∈ W | P ω} := by
  have ht : volume W ≤ volume {ω ∈ W | P ω} + volume {ω ∈ W | ¬P ω} := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro ω hw
    by_cases he : P ω
    · exact Or.inl ⟨hw,he⟩
    · exact Or.inr ⟨hw,he⟩
  by_contra! hn
  rw [nonpos_iff_eq_zero.mp hn,zero_add] at ht
  exact h.not_ge ht

theorem rounds_positive (ha : ∀ m, Regular (b m)) (hD : 0 ≤ D)
    (ht : (n:ℝ)+2 < τ) (hg : ∀ m, 0 < g m) (h1 : ∀ m, g m ≤ 1) (hs : Summable g)
    (W : Set (Frequency (n+1))) (hb : ∀ x ∈ W, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (3 * pairCost n D τ * ∑' m, g m) < volume W) :
    0 < volume {ω ∈ W | ∀ m, melnikov (g m) τ ω (b m ω)} :=
  positive_survivors ((rounds_loss ha hD ht hg h1 hs W hb).trans_lt hv)

end KAMDrift

end
end

/- KAMDrift.SlabTrack -/
section

/-! Pay only at first entry of each Fourier mode. Earlier modes are carried
by the deterministic drift bound, so a positive limiting gap is possible. -/

noncomputable section
namespace KAMDrift
open KAMGeneral KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {D τ γ : ℝ}

open Filter Topology
variable {g N δ : ℕ → ℝ} {η : ℝ}
variable {a : ℕ → Frequency (n+1) → ℕ → ℝ} {W : Set (Frequency (n+1))}

structure Schedule (τ γ : ℝ) (g N δ : ℕ → ℝ) : Prop where
  increasing : Monotone N
  cofinal : Tendsto N atTop atTop
  bound : ∀ m, g m ≤ γ
  nonneg : ∀ m, 0 ≤ δ m
  budget : ∀ m, g (m+1) + 2 * δ m * (N m)^τ ≤ g m

/-- The motion bound is needed only on labels that have survived through m. -/
def Tracks (W : Set (Frequency d)) (τ : ℝ) (g N δ : ℕ → ℝ)
    (a : ℕ → Frequency d → ℕ → ℝ) : Prop :=
  ∀ ω ∈ W, ∀ m, (∀ j ≤ m, UpTo (g j) τ (N j) ω (a j ω)) →
    ∀ i, |a (m+1) ω i - a m ω i| ≤ δ m

def admitted (τ : ℝ) (g N : ℕ → ℝ) (a : ℕ → Frequency d → ℕ → ℝ) (ω : Frequency d) :=
  ∀ m, UpTo (g m) τ (N m) ω (a m ω)

theorem admitted_closed (ha : ∀ m, Regular (a m)) (τ : ℝ) (g N : ℕ → ℝ) :
    IsClosed {ω | admitted τ g N a ω} := by
  simp only [admitted,UpTo,Set.ofPred_forall]
  refine isClosed_iInter fun m => isClosed_iInter fun k => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have h : Continuous (mode k) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  exact isClosed_le continuous_const
    ((h.add ((ha m).difference.slow (i,j)).continuous).abs.mul continuous_const)

private theorem first_entry (hn : Tendsto N atTop atTop) (d : ℕ) :
    ∃ index : Mode d → ℕ, ∀ k m, length₁ k ≤ N m → index k ≤ m ∧ length₁ k ≤ N (index k) := by
  classical
  have he (k : Mode d) : ∃ m, length₁ k ≤ N m :=
    (hn.eventually (eventually_ge_atTop _)).exists
  exact ⟨fun k => Nat.find (he k),fun k _ h => ⟨Nat.find_min' (he k) h,Nat.find_spec (he k)⟩⟩

theorem exhaustion_loss (ha : ∀ m, Regular (a m)) (hD : 0 ≤ D)
    (ht : (n:ℝ)+2 < τ) (hg : 0 < γ) (h1 : γ ≤ 1)
    (hb : ∀ x ∈ W, ∀ j, |x j| ≤ D)
    (hs : Schedule τ γ g N δ) (hd : Tracks W τ g N δ a) :
    volume {ω ∈ W | ¬admitted τ g N a ω} ≤ ENNReal.ofReal (pairCost n D τ * γ) := by
  obtain ⟨index,hidx⟩ := first_entry hs.cofinal (n+1)
  let P (k : Mode (n+1)) (ω : Frequency (n+1)) := diff (a (index k) ω)
  have hP (k) : PairControl (P k) := (ha (index k)).difference
  refine (measure_mono ?_).trans (charged_loss hP hD ht hg h1 W hb)
  rintro ω ⟨hw,h⟩
  refine ⟨hw,fun hc => h ?_⟩
  have hf (m) (k : Mode (n+1)) (hk : k ≠ 0) (he : index k = m) (i j : ℕ) :
      g m ≤ |mode k ω + (a m ω i - a m ω j)| * length₁ k^τ := by
    subst m
    exact (hs.bound _).trans (hc k hk (i,j))
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero =>
      intro k hk hN
      exact hf 0 k hk (Nat.eq_zero_of_le_zero (hidx k 0 hN).1)
    | succ m =>
      intro k hk hN
      by_cases hold : length₁ k ≤ N m
      · have old (j) (hj : j ≤ m) : UpTo (g j) τ (N j) ω (a j ω) :=
          ih j (Nat.lt_succ_of_le hj)
        have hτ : 0 ≤ τ := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact (old m le_rfl).move hτ (hs.nonneg m) (hd ω hw m old) (hs.budget m) k hk hold
      · obtain ⟨hi,he⟩ := hidx k (m+1) hN
        have hj : ¬ index k ≤ m := fun h => hold (he.trans (hs.increasing h))
        exact hf (m+1) k hk (by omega)

theorem admitted_limit (ha : ∀ m, Regular (a m)) (hs : Schedule τ γ g N δ)
    (hd : Tracks W τ g N δ a) (hg : Tendsto g atTop (𝓝 η)) (hsum : Summable δ)
    {ω : Frequency (n+1)} (hw : ω ∈ W) (he : admitted τ g N a ω) :
    ∃ A : ℕ → ℝ, Near A ∧ Gap η τ ω (diff A) ∧
      (∀ i, Tendsto (fun m => a m ω i) atTop (𝓝 (A i))) ∧
      ∀ m i, |a m ω i - A i| ≤ ∑' j, δ (m+j) := by
  have hb (i m : ℕ) : dist (a m ω i) (a (m+1) ω i) ≤ δ m := by
    rw [dist_comm,Real.dist_eq]
    exact hd ω hw m (fun j _ => he j) i
  have hc (i : ℕ) : CauchySeq (fun m => a m ω i) :=
    cauchySeq_of_summable_dist (hsum.of_nonneg_of_le (fun _ => dist_nonneg) (hb i))
  choose A hA using (fun i => cauchySeq_tendsto_of_complete (hc i))
  refine ⟨A,?_,gap_limit hA hg hs.cofinal he,hA,?_⟩
  · intro i
    exact le_of_tendsto ((hA i).sub_const _).abs
      (Eventually.of_forall fun m => (ha m).near ω i)
  · intro m i
    rw [← Real.dist_eq]
    exact dist_le_tsum_of_dist_le_of_tendsto δ (hb i) hsum (hA i) m

end KAMDrift

end
end

/- KAMDrift.SlabLocal -/
section

/-! Localisation to the survivor sets. An extension of each real root can
be clipped back to its prescribed interval without losing its Lipschitz
constant. The extension has exactly the same survivors as the input. -/

noncomputable section
namespace KAMDrift
open KAMGeneral KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {D τ γ : ℝ}

open Filter Topology
variable {g N δ : ℕ → ℝ} {η : ℝ}
variable {a : ℕ → Frequency d → ℕ → ℝ} {W : Set (Frequency d)}

structure RegularOn (W : Set (Frequency d)) (v : Frequency d → ℕ → ℝ) : Prop where
  near : ∀ ω ∈ W, Near (v ω)
  slow : ∀ ω ∈ W, ∀ ν ∈ W, ∀ i, |v ω i - v ν i| ≤ (1/4) * ‖ω-ν‖

theorem Regular.regularOn {v : Frequency d → ℕ → ℝ} (h : Regular v) (W : Set (Frequency d)) :
    RegularOn W v :=
  ⟨fun ω _ => h.near ω,fun ω _ ν _ => h.slow ω ν⟩

theorem RegularOn.extend {v : Frequency d → ℕ → ℝ} (h : RegularOn W v) :
    ∃ u, Regular u ∧ Set.EqOn v u W := by
  have hL (i : ℕ) : LipschitzOnWith (1/4) (fun ω => v ω i) W := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,dist_eq_norm]
    simpa using h.slow x hx y hy i
  choose f hf he using (fun i => (hL i).extend_real)
  let c := fun i : ℕ => ((i:ℝ)+1)^2
  let u := fun (ω : Frequency d) (i : ℕ) => min (max (f i ω) (c i-1/4)) (c i+1/4)
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · intro ω i
    have hu : u ω i ≤ c i+1/4 := min_le_right _ _
    have hl : c i-1/4 ≤ u ω i := le_min (le_max_right _ _) (by linarith)
    change |u ω i - c i| ≤ _
    rw [abs_le]; constructor <;> linarith
  · intro ω ν i
    have hh : LipschitzWith (1/4) (fun x => u x i) :=
      ((hf i).max_const _).min_const _
    simpa only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_div,NNReal.coe_one,
      NNReal.coe_ofNat] using hh.dist_le_mul ω ν
  · intro ω hw
    funext i
    have heq : v ω i = f i ω := he i hw
    have hh : |v ω i - c i| ≤ 1/4 := h.near ω hw i
    rw [abs_le] at hh
    change v ω i = min (max (f i ω) (c i-1/4)) (c i+1/4)
    rw [← heq,max_eq_left (by linarith : c i-1/4 ≤ v ω i),
      min_eq_left (by linarith : v ω i ≤ c i+1/4)]

def prior (W : Set (Frequency d)) (τ : ℝ) (g N : ℕ → ℝ)
    (a : ℕ → Frequency d → ℕ → ℝ) (m : ℕ) : Set (Frequency d) :=
  {ω ∈ W | ∀ j < m, UpTo (g j) τ (N j) ω (a j ω)}

theorem extend_survivors (ha : ∀ m, RegularOn (prior W τ g N a m) (a m))
    (hd : Tracks W τ g N δ a) :
    ∃ b, (∀ m, Regular (b m)) ∧ Tracks W τ g N δ b ∧
      ∀ ω ∈ W, (admitted τ g N a ω ↔ admitted τ g N b ω) ∧
        (admitted τ g N a ω → ∀ m, a m ω = b m ω) := by
  choose b hb he using (fun m => (ha m).extend)
  have down (m : ℕ) (ω : Frequency d) (hw : ω ∈ W)
      (ht : ∀ j ≤ m, UpTo (g j) τ (N j) ω (b j ω)) :
      ∀ j ≤ m, UpTo (g j) τ (N j) ω (a j ω) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hsub : ω ∈ prior W τ g N a j :=
        ⟨hw,fun i hi => ih i hi (hi.le.trans hj)⟩
      rw [he j hsub]
      exact ht j hj
  refine ⟨b,hb,?_,?_⟩
  · intro ω hw m ht
    have h := down m ω hw ht
    have hm : ω ∈ prior W τ g N a m := ⟨hw,fun j hj => h j hj.le⟩
    have hs : ω ∈ prior W τ g N a (m+1) := ⟨hw,fun j hj => h j (Nat.lt_succ_iff.mp hj)⟩
    rw [← he m hm,← he (m+1) hs]
    exact hd ω hw m h
  · intro ω hw
    have eq (h : admitted τ g N a ω) (m : ℕ) : a m ω = b m ω :=
      he m ⟨hw,fun j _ => h j⟩
    refine ⟨⟨?_,?_⟩,eq⟩
    · intro h m
      rw [← eq h m]; exact h m
    · intro h m
      exact down m ω hw (fun j _ => h j) m le_rfl

end KAMDrift

end
end
