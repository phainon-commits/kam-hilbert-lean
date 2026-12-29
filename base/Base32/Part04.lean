import Base32.Part03

/- KAMDrift.Measure -/
section

/-! Compact survivor set and limiting Lipschitz spectrum for moving normal
roots. The hypotheses control each stage only on its surviving labels. -/

noncomputable section
namespace KAMDrift
open KAMGeneral KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {D τ γ : ℝ}

open Filter Topology
variable {g N δ : ℕ → ℝ} {η : ℝ}
variable {a : ℕ → Frequency (n+1) → ℕ → ℝ} {W : Set (Frequency (n+1))}

def survives (W : Set (Frequency d)) (τ : ℝ) (g N : ℕ → ℝ)
    (a : ℕ → Frequency d → ℕ → ℝ) :=
  {ω ∈ W | admitted τ g N a ω}

def SpectralLimit (G : Set (Frequency d)) (τ η : ℝ) (δ : ℕ → ℝ)
    (a : ℕ → Frequency d → ℕ → ℝ) (A : Frequency d → ℕ → ℝ) : Prop :=
  Regular A ∧ ∀ ω ∈ G, Gap η τ ω (diff (A ω)) ∧
      (∀ i, Tendsto (fun m => a m ω i) atTop (𝓝 (A ω i))) ∧
      ∀ m i, |a m ω i - A ω i| ≤ ∑' j, δ (m+j)

theorem local_exhaustion (hD : 0 ≤ D)
    (ht : (n:ℝ)+2 < τ) (hg : 0 < γ) (h1 : γ ≤ 1)
    (hb : ∀ x ∈ W, ∀ j, |x j| ≤ D) (hW : IsCompact W)
    (hs : Schedule τ γ g N δ) (hl : Tendsto g atTop (𝓝 η)) (hsum : Summable δ)
    (ha : ∀ m, RegularOn (prior W τ g N a m) (a m)) (hd : Tracks W τ g N δ a) :
    IsCompact (survives W τ g N a) ∧
    volume {ω ∈ W | ¬admitted τ g N a ω} ≤ ENNReal.ofReal (pairCost n D τ * γ) ∧
    ∃ A, SpectralLimit (survives W τ g N a) τ η δ a A := by
  obtain ⟨b,hb',hd',he⟩ := extend_survivors ha hd
  have hgood : survives W τ g N a = W ∩ {ω | admitted τ g N b ω} := by
    ext ω
    exact ⟨fun h => ⟨h.1,(he ω h.1).1.mp h.2⟩,fun h => ⟨h.1,(he ω h.1).1.mpr h.2⟩⟩
  have hbad : {ω ∈ W | ¬admitted τ g N a ω} ⊆ {ω ∈ W | ¬admitted τ g N b ω} :=
    fun ω h => ⟨h.1,fun h' => h.2 ((he ω h.1).1.mpr h')⟩
  refine ⟨hgood.symm ▸ hW.inter_right (admitted_closed hb' τ g N),
    (measure_mono hbad).trans (exhaustion_loss hb' hD ht hg h1 hb hs hd'),?_⟩
  let G := survives W τ g N a
  let U := fun (ω : Frequency (n+1)) i => limUnder atTop (fun m => b m ω i)
  have hU (ω) (hw : ω ∈ G) :
      Near (U ω) ∧ Gap η τ ω (diff (U ω)) ∧
      (∀ i, Tendsto (fun m => b m ω i) atTop (𝓝 (U ω i))) ∧
      ∀ m i, |b m ω i - U ω i| ≤ ∑' j, δ (m+j) := by
    obtain ⟨A,hA⟩ := admitted_limit hb' hs hd' hl hsum hw.1 ((he ω hw.1).1.mp hw.2)
    rwa [show U ω = A from funext fun i => (hA.2.2.1 i).limUnder_eq]
  have hr : RegularOn G U := by
    refine ⟨fun ω hw => (hU ω hw).1,?_⟩
    intro ω hw ν hv i
    exact le_of_tendsto (((hU ω hw).2.2.1 i).sub ((hU ν hv).2.2.1 i)).abs
      (Eventually.of_forall fun m => (hb' m).slow ω ν i)
  obtain ⟨A,hA,hx⟩ := hr.extend
  refine ⟨A,hA,?_⟩
  intro ω hw
  have hm (m) : a m ω = b m ω := (he ω hw.1).2 hw.2 m
  simp only [← hx hw,hm]
  exact (hU ω hw).2

def dyadicGap (γ : ℝ) (m : ℕ) := γ/2 * (1+(1/2:ℝ)^m)

def dyadicCut (m : ℕ) := (2:ℝ)^m

def dyadicDrift (γ τ : ℝ) (m : ℕ) := (γ/8 * (1/2:ℝ)^m)/(dyadicCut m)^τ

theorem dyadic_schedule (hg : 0 < γ) (τ : ℝ) :
    Schedule τ γ (dyadicGap γ) dyadicCut (dyadicDrift γ τ) := by
  refine ⟨fun _ _ h => pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h,
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2),?_,?_,?_⟩
  · intro m
    have hh : (1/2:ℝ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold dyadicGap
    nlinarith
  · intro m
    unfold dyadicDrift dyadicCut
    positivity
  · intro m
    have hh : 0 < (dyadicCut m)^τ := by unfold dyadicCut; positivity
    rw [dyadicDrift,mul_assoc 2,div_mul_cancel₀ _ hh.ne',dyadicGap,dyadicGap,pow_succ]
    exact le_of_eq (by ring)

theorem dyadic_limit (γ : ℝ) : Tendsto (dyadicGap γ) atTop (𝓝 (γ/2)) := by
  simpa only [add_zero,mul_one] using!
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_add 1).const_mul (γ/2)

theorem dyadic_summable (hg : 0 < γ) (ht : 0 ≤ τ) : Summable (dyadicDrift γ τ) := by
  apply (summable_geometric_two.mul_left (γ/8)).of_nonneg_of_le
  · exact (dyadic_schedule hg τ).nonneg
  · intro m
    have hh : 1 ≤ dyadicCut m := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    exact div_le_self (by positivity) (Real.one_le_rpow hh ht)

/-- A decreasing gap tending to γ/2 with one charge per angular mode.
The cutoff doubles, and no a priori limiting spectrum is assumed. -/
theorem dyadic_exhaustion (hD : 0 ≤ D) (ht : (n:ℝ)+2 < τ)
    (hb : ∀ x ∈ W, ∀ j, |x j| ≤ D) (hW : IsCompact W) (hv : 0 < volume W) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ g₀ ≤ 1 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ g₀ → ∀ a : ℕ → Frequency (n+1) → ℕ → ℝ,
      (∀ m, RegularOn (prior W τ (dyadicGap γ) dyadicCut a m) (a m)) →
      Tracks W τ (dyadicGap γ) dyadicCut (dyadicDrift γ τ) a →
      let G := survives W τ (dyadicGap γ) dyadicCut a
      IsCompact G ∧ 0 < volume G ∧
      volume (W \ G) ≤ ENNReal.ofReal (pairCost n D τ * γ) ∧
      ∃ A, SpectralLimit G τ (γ/2) (dyadicDrift γ τ) a A := by
  obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hv
  have hr0 := ENNReal.ofReal_pos.mp hr
  have hc := pairCost_nonneg n hD τ
  have hp : 0 < pairCost n D τ + 1 := by positivity
  refine ⟨min 1 (r/(pairCost n D τ + 1)),lt_min zero_lt_one (by positivity),
    min_le_left _ _,?_⟩
  intro γ hg h1 a ha hd
  have hu : pairCost n D τ * γ ≤ r := by
    have hy := (le_div_iff₀ hp).mp (h1.trans (min_le_right _ _))
    nlinarith
  have hτ : 0 ≤ τ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hs,hbad,hlim⟩ := local_exhaustion hD ht hg (h1.trans (min_le_left _ _))
    hb hW (dyadic_schedule hg τ) (dyadic_limit γ) (dyadic_summable hg hτ) ha hd
  refine ⟨hs,positive_survivors (hbad.trans_lt ((ENNReal.ofReal_le_ofReal hu).trans_lt hr')),
    (measure_mono ?_).trans hbad,hlim⟩
  exact fun _ h => ⟨h.1,fun e => h.2 ⟨h.1,e⟩⟩

end KAMDrift

end
end

/- KAMDrift.Retune -/
section

/-! Simple roots: the diagonal retained by the homological equation is
absorbed into the next real frequency. This requires an imaginary diagonal. -/

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {γ τ ρ σ δ D : ℝ} {ω : Frequency d}

variable {a b : ℕ → ℝ} {F G : MatrixData d}

def retune (a : ℕ → ℝ) (F : MatrixData d) (i : ℕ) := a i - (F 0 (i,i)).im

theorem retune_apply (ha : Near a) (hi : ∀ i, (F 0 (i,i)).re = 0)
    (x : V) (i : ℕ) :
    mv (block (diff a) F) x i - symbol (a i) * x i = -symbol (retune a F i) * x i := by
  have he : mv (block (diff a) F) x i = F 0 (i,i) * x i := by
    rw [mv_apply,tsum_eq_single i]
    · simp [block_apply,diff]
    · intro j hj
      simp [block_apply,diff,sub_eq_zero,ha.no_collision.eq_iff,Ne.symm hj]
  have hF : F 0 (i,i) = Complex.I * ((F 0 (i,i)).im:ℂ) := by
    apply Complex.ext <;> simp [hi i]
  rw [he]
  simp only [retune,symbol,Complex.ofReal_sub]
  nth_rw 1 [hF]
  ring

theorem retune_output (ha : Near a) (hi : ∀ i, (F 0 (i,i)).re = 0)
    (Y : HS) (x : V) (i : ℕ) :
    mv (block (diff a) F + Y) x i - symbol (a i) * x i =
    mv Y x i - symbol (retune a F i) * x i := by
  rw [map_add,add_apply,lp.coeFn_add,Pi.add_apply]
  have h := retune_apply ha hi x i
  rw [neg_mul] at h
  linear_combination h

theorem diagonal_size (hf : Wiener ρ F) (i : ℕ) :
    |(F 0 (i,i)).im| ≤ size ρ F :=
  (Complex.abs_im_le_norm _).trans ((small_coord _ _).trans (norm_constant hf))

theorem retune_bound (a : ℕ → ℝ) (hf : Wiener ρ F) (i : ℕ) :
    |retune a F i - a i| ≤ size ρ F := by
  simpa [retune] using diagonal_size hf i

theorem retune_diff (a b : ℕ → ℝ) (hf : Wiener ρ F) (hg : Wiener ρ G) (i : ℕ) :
    |retune a F i - retune b G i| ≤ |a i - b i| + size ρ (F-G) := by
  rw [retune,retune,sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  simpa only [Pi.sub_apply,lp.coeFn_sub,Complex.sub_im] using diagonal_size (hf.sub hg) i

theorem retune_old_modes {N g : ℝ} (h : UpTo γ τ N ω a) (ht : 0 ≤ τ)
    (hf : Wiener ρ F) (hbudget : g + 2 * size ρ F * N^τ ≤ γ) :
    UpTo g τ N ω (retune a F) :=
  h.move ht (nonneg_size _ _) (retune_bound a hf) hbudget

/-- The successive real frequencies obtained by absorbing the diagonal of
each incoming matrix. The first spectrum is exactly the positive squares. -/
def retuned (P : ℕ → Frequency d → MatrixData d) : ℕ → Frequency d → ℕ → ℝ
  | 0, _ => fun i => ((i:ℝ)+1)^2
  | m+1, x => retune (retuned P m x) (P m x)

theorem retuned_sum (P : ℕ → Frequency d → MatrixData d) (m : ℕ) (x : Frequency d) (i : ℕ) :
    retuned P m x i = ((i:ℝ)+1)^2 - ∑ j ∈ Finset.range m, (P j x 0 (i,i)).im := by
  induction m with
  | zero => simp [retuned]
  | succ m ih => rw [retuned,retune,ih,Finset.sum_range_succ,sub_add_eq_sub_sub]

variable {P : ℕ → Frequency d → MatrixData d} {Ω : Set (Frequency d)}
variable {g N η r L : ℕ → ℝ}

/-- The j-th perturbation is controlled only where the j-th test passed.
Smallness and frequency dependence have separate budgets. -/
structure UpdateBounds (Ω : Set (Frequency d)) (τ : ℝ) (g N η r L : ℕ → ℝ)
    (P : ℕ → Frequency d → MatrixData d) : Prop where
  drift : ∀ m, ∑ j ∈ Finset.range m, η j ≤ 1/4
  variation : ∀ m, ∑ j ∈ Finset.range m, L j ≤ 1/4
  input : ∀ j, ∀ x ∈ prior Ω τ g N (retuned P) (j+1),
    Wiener (r j) (P j x) ∧ size (r j) (P j x) ≤ η j ∧ ∀ i, (P j x 0 (i,i)).re = 0
  lip : ∀ j, ∀ x ∈ prior Ω τ g N (retuned P) (j+1),
    ∀ y ∈ prior Ω τ g N (retuned P) (j+1),
    size (r j) (P j x - P j y) ≤ L j * ‖x-y‖

private theorem earlier {m j : ℕ} {x : Frequency d}
    (hx : x ∈ prior Ω τ g N (retuned P) m) (hj : j ∈ Finset.range m) :
    x ∈ prior Ω τ g N (retuned P) (j+1) :=
  ⟨hx.1,fun i hi => hx.2 i (Nat.lt_of_lt_of_le hi (Finset.mem_range.mp hj))⟩

theorem UpdateBounds.regular (H : UpdateBounds Ω τ g N η r L P) (m : ℕ) :
    RegularOn (prior Ω τ g N (retuned P) m) (retuned P m) := by
  constructor
  · intro x hx i
    rw [retuned_sum,sub_right_comm,sub_self,zero_sub,abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (H.drift m))
    intro j hj
    have h := H.input j x (earlier hx hj)
    exact (diagonal_size h.1 i).trans h.2.1
  · intro x hx y hy i
    rw [retuned_sum,retuned_sum,sub_sub_sub_cancel_left,abs_sub_comm,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (H.variation m) (norm_nonneg (x-y)))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have fx := earlier hx hj
    have fy := earlier hy hj
    have hh := diagonal_size ((H.input j x fx).1.sub (H.input j y fy).1) i
    simp only [lp.coeFn_sub,Pi.sub_apply,Complex.sub_im] at hh
    exact hh.trans (H.lip j x fx y fy)

theorem UpdateBounds.tracks (H : UpdateBounds Ω τ g N η r L P) :
    Tracks Ω τ g N η (retuned P) := by
  intro x hx j hj i
  have h := H.input j x ⟨hx,fun l hl => hj l (Nat.lt_succ_iff.mp hl)⟩
  rw [retuned]
  exact (retune_bound _ h.1 i).trans h.2.1

theorem UpdateBounds.output (H : UpdateBounds Ω τ g N η r L P) {x : Frequency d} {j : ℕ}
    (hx : x ∈ prior Ω τ g N (retuned P) (j+1)) (Y : HS) (v : V) (i : ℕ) :
    mv (block (diff (retuned P j x)) (P j x) + Y) v i -
      symbol (retuned P j x i) * v i =
    mv Y v i - symbol (retuned P (j+1) x i) * v i := by
  have h := H.input j x hx
  rw [retuned]
  exact retune_output ((H.regular j).near x ⟨hx.1,fun l hl => hx.2 l (Nat.lt_succ_of_lt hl)⟩) h.2.2 Y v i

end KAMDrift

end
end

/- KAMDrift.WienerStep -/
section

/-! A Wiener-space correction for real shifted spectra. Inversion is
performed directly in the weighted matrix Fourier algebra. Consequently
the new perturbation, and not just its values on a strip, has a quadratic
estimate plus the discarded high angular tail. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ} {γ τ ρ σ δ r B L M e : ℝ}
variable {F C X : MatrixData d} {z : Point d}

private theorem eval_constant (hz : z ∈ strip d ρ) (D : HS) :
    evalW hz (lp.single 1 (0 : Mode d) D) = D := by
  simpa [stripWeight,length₁,plane,phase_apply] using evalW_single hz (0 : Mode d) D

private theorem eval_encoded (hz : z ∈ strip d ρ) (hf : Wiener ρ F) :
    evalW hz (encode hf) = synth F z := by
  rw [evalW_apply,raw_encode]

/-- Unique Wiener-algebra solution of Y + X*Y = E + P*X - X*D. -/
theorem solve_wiener_correction (hr : 0 ≤ ρ) {p x c t : W d}
    (hp : ‖p‖ ≤ M) (hx : ‖x‖ ≤ B) (hb : B ≤ 1/2) (hc : ‖c‖ ≤ M) (ht : ‖t‖ ≤ e) :
    ∃ y : W d, ‖y‖ ≤ 2 * e + 4 * M * B ∧
      y + conv hr x y = t + conv hr p x - conv hr x c ∧
      ∀ u : W d, u + conv hr x u = t + conv hr p x - conv hr x c → u = y := by
  have hs : ‖-(conv hr x)‖ ≤ 1/2 := by
    rw [norm_neg]
    exact ((conv hr x).opNorm_le_bound (norm_nonneg x) (conv_bound hr x)).trans (hx.trans hb)
  obtain ⟨Q,hQ,hI⟩ := small_inverse (-(conv hr x)) hs
  let n := t + conv hr p x - conv hr x c
  refine ⟨Q n,?_,?_,?_⟩
  · have h₁ := (conv_bound hr p x).trans
      (mul_le_mul hp hx (norm_nonneg _) ((norm_nonneg _).trans hp))
    have h₂ := (conv_bound hr x c).trans
      (mul_le_mul hx hc (norm_nonneg _) ((norm_nonneg _).trans hx))
    have hn : ‖n‖ ≤ e + M * B + B * M :=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht h₁)) h₂)
    refine (Q.le_opNorm n).trans ((mul_le_mul hQ hn (norm_nonneg _) zero_le_two).trans_eq ?_)
    ring
  · simpa only [neg_apply,sub_neg_eq_add] using (hI n).2
  · intro u hu
    change u + conv hr x u = n at hu
    rw [← hu]
    simpa only [neg_apply,sub_neg_eq_add] using (hI u).1.symm

private theorem corrected_identity {P C X D Y : HS}
    (he : Y + mm X Y = P - C + mm P X - mm X D) :
    P + mm P X - (D + Y) - mm X (D + Y) = C - D := by
  rw [map_add,show mm X Y = P - C + mm P X - mm X D - Y from eq_sub_of_add_eq' he]
  abel

theorem corrected_wiener_step (hr : 0 ≤ ρ) (hr' : r ≤ ρ)
    (hs : RealSolution ω (diff a) C (synth X) r B L) (hb : B ≤ 1/2)
    (hf : Wiener ρ F) (hc : Wiener ρ C) (hx : Wiener ρ X)
    (hF : size ρ F ≤ M) (hX : size ρ X ≤ B) (hD : ‖block (diff a) C‖ ≤ M)
    (he : size ρ (F-C) ≤ e) :
    ∃ R : MatrixData d, Wiener ρ R ∧ size ρ R ≤ 2 * e + 4 * M * B ∧
      Change ω a (synth F) (synth X) (fun z => block (diff a) C + synth R z) r B := by
  let c : W d := lp.single 1 (0 : Mode d) (block (diff a) C)
  have h₁ : ‖encode hf‖ ≤ M := (norm_encode hf).trans_le hF
  have h₂ : ‖encode hx‖ ≤ B := (norm_encode hx).trans_le hX
  have h₃ : ‖c‖ ≤ M := (lp.norm_single zero_lt_one _ _).trans_le hD
  have h₄ : ‖encode (hf.sub hc)‖ ≤ e := (norm_encode _).trans_le he
  obtain ⟨y,hy,hEq,_⟩ := solve_wiener_correction hr h₁ h₂ hb h₃ h₄
  refine ⟨raw ρ y,raw_wiener _ _,(raw_size _ _).trans_le hy,
    ⟨hs.hol,?_⟩,hs.periodic,hs.bound,fun z hz => invert_gauge ((hs.bound z hz).trans hb)⟩
  intro z hz i
  have hz' := mem_larger hz hr'
  have hsub : evalW hz' (encode (hf.sub hc)) = synth F z - synth C z := by
    rw [eval_encoded,hf.synth_sub hc hz']
  have hmul (x y : W d) :
      evalW hz' (conv hr x y) = mm (evalW hz' x) (evalW hz' y) := conv_synth hr x y hz'
  have heval := congrArg (evalW hz') hEq
  rw [map_add,map_sub,map_add,hmul,hmul,hmul,hsub,eval_encoded,eval_encoded,
    show evalW hz' c = block (diff a) C from eval_constant hz' _] at heval
  have hid : rhs (synth F) (synth X) (fun v => block (diff a) C + synth (raw ρ y) v) z =
      synth C z - block (diff a) C := corrected_identity heval
  rw [hid]
  exact hs.equation z hz i

theorem size_restrict_le (hf : Wiener ρ F) (hr : r ≤ ρ) : size r F ≤ size ρ F := by
  have hj := hf.restrict hr
  unfold Wiener at hf hj
  unfold size
  refine hj.tsum_le_tsum (fun k => ?_) hf
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr
    ((norm_nonneg _).trans (phase_bound k)))) (norm_nonneg _)

/-- One untruncated step. The remainder belongs to the same Wiener class as
the generator, with a quadratic bound there. -/
theorem full_wiener_step (h : Gap γ τ ω (diff a)) (hp : Separated γ (diff a)) (hg : 0 < γ)
    (ht : 0 < τ) (hs : 0 < σ) (hd : 0 < δ) (hr : 0 ≤ ρ-σ) (hf : Wiener ρ F)
    (hsmall : price γ τ σ * size ρ F ≤ 1/2) :
    ∃ R : MatrixData d, Wiener (ρ-σ) R ∧
      size (ρ-σ) R ≤ 4 * price γ τ σ * size ρ F ^ 2 ∧
      Change ω a (synth F) (realResponse h hp hg F)
        (fun z => block (diff a) F + synth R z) (ρ-σ-δ) (price γ τ σ * size ρ F) := by
  have hu := solve_real h hp hg ht hs hd hf
  obtain ⟨hx,hX⟩ := wiener_real h hp hg ht hs hf
  have hf' := hf.restrict (sub_le_self _ hs.le)
  obtain ⟨R,hR,he,hc⟩ := corrected_wiener_step (X := realInverse h hp hg F) (e := 0)
    hr (sub_le_self _ hd.le) hu hsmall hf' hf' hx (size_restrict_le hf (sub_le_self _ hs.le))
    hX (norm_block_le _ hf) (by simp [size])
  exact ⟨R,hR,he.trans_eq (by ring),hc⟩

/-- One truncated step, retaining the explicit high Fourier tail in the Wiener norm. -/
theorem cutoff_wiener_step {N : ℝ} (h : UpTo γ τ N ω a) (hp : Separated γ (diff a))
    (hg : 0 < γ) (ht : 0 < τ) (hn : 0 ≤ N) (hs : 0 < σ) (hd : 0 < δ) (hr : 0 ≤ ρ-σ)
    (hf : Wiener ρ F) (hsmall : price γ τ σ * size ρ F ≤ 1/2) :
    ∃ R : MatrixData d, Wiener (ρ-σ) R ∧
      size (ρ-σ) R ≤ 2 * Real.exp (-σ*N) * size ρ F + 4 * price γ τ σ * size ρ F ^ 2 ∧
      Change ω a (synth F) (bandResponse h.band hp hg F)
        (fun z => block (diff a) F + synth R z) (ρ-σ-δ) (price γ τ σ * size ρ F) := by
  have hu := solve_cut h.band hp hg hn ht hs hd hf
  obtain ⟨hx,hX⟩ := band_wiener h.band hp hg ht hs hf
  have hf' := hf.restrict (sub_le_self _ hs.le)
  obtain ⟨R,hR,he,hc⟩ := corrected_wiener_step (X := bandInverse h.band hp hg F)
    hr (sub_le_self _ hd.le) hu hsmall hf' (cut_wiener N hf').1 hx
    (size_restrict_le hf (sub_le_self _ hs.le)) hX
    (by rw [cut_block hn]; exact norm_block_le _ hf) (cut_remainder N hs hf)
  rw [cut_block hn] at hc
  exact ⟨R,hR,he.trans_eq (by ring),hc⟩

end KAMDrift

end
end

/- KAMDrift.RetuneStep -/
section
/-! At a surviving label the Wiener-space step produces a perturbation on
the next real diagonal. The old band is certified at the next threshold. -/

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {γ τ ρ σ δ D : ℝ} {ω : Frequency d}

variable {a : ℕ → ℝ} {F : MatrixData d} {N γ' : ℝ}

/-- The output contains no retained block in its new generator. -/
def Recentered (ω : Frequency d) (a : ℕ → ℝ) (F R : MatrixData d)
    (X : Point d → HS) (r B : ℝ) : Prop :=
  Change ω a (synth F) X (fun z => block (diff a) F + synth R z) r B ∧
  ∀ (z : Point d) (v : V) (i : ℕ),
    mv (block (diff a) F + synth R z) v i - symbol (a i) * v i =
    mv (synth R z) v i - symbol (retune a F i) * v i

theorem retuned_wiener_step (ha : Near a) (h : UpTo γ τ N ω a) (ht : 0 < τ)
    (hg : 0 < γ) (hu : γ ≤ 2) (hn : 0 ≤ N)
    (hs : 0 < σ) (hd : 0 < δ) (hr : 0 ≤ ρ-σ)
    (hf : Wiener ρ F) (hi : ∀ i, (F 0 (i,i)).re = 0)
    (hbudget : γ' + 2 * size ρ F * N^τ ≤ γ)
    (hsmall : price γ τ σ * size ρ F ≤ 1/2) :
    UpTo γ' τ N ω (retune a F) ∧
    ∃ R : MatrixData d, Wiener (ρ-σ) R ∧
      size (ρ-σ) R ≤ 2 * Real.exp (-σ*N) * size ρ F + 4 * price γ τ σ * size ρ F ^ 2 ∧
      Recentered ω a F R (bandResponse h.band (ha.separated hu) hg F)
        (ρ-σ-δ) (price γ τ σ * size ρ F) := by
  have hp := ha.separated hu
  have hh := sub_le_self ρ hs.le
  have hb := solve_cut h.band hp hg hn ht hs hd hf
  have hw := band_wiener h.band hp hg ht hs hf
  have hsize : size (ρ-σ) F ≤ size ρ F := by
    have hv := hf.restrict hh
    unfold Wiener at hv hf
    unfold size
    apply hv.tsum_le_tsum _ hf
    intro k
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hh
      ((norm_nonneg _).trans (phase_bound k)))) (norm_nonneg _)
  obtain ⟨R,hR,hR',hc⟩ := corrected_wiener_step hr (sub_le_self _ hd.le)
    (X := bandInverse h.band hp hg F) hb hsmall (hf.restrict hh)
    ((cut_wiener N hf).1.restrict hh) hw.1 hsize hw.2
    (by rw [cut_block hn]; exact norm_block_le _ hf) (cut_remainder N hs hf)
  rw [cut_block hn] at hc
  exact ⟨retune_old_modes h ht.le hf hbudget,R,hR,hR'.trans_eq (by ring),hc,
    fun z => retune_output ha hi (synth R z)⟩

variable {P : ℕ → Frequency d → MatrixData d} {Ω : Set (Frequency d)}
variable {g N' η r L : ℕ → ℝ}

theorem UpdateBounds.stage (H : UpdateBounds Ω τ g N' η r L P)
    (hsched : Schedule τ γ g N' η) (ht : 0 < τ) (hu : γ ≤ 2)
    {j : ℕ} (hg : 0 < g j) (hn : 0 ≤ N' j)
    (hw : ω ∈ prior Ω τ g N' (retuned P) (j+1))
    (hs : 0 < σ) (hd : 0 < δ) (hr : 0 ≤ r j-σ)
    (hsmall : price (g j) τ σ * size (r j) (P j ω) ≤ 1/2) :
    UpTo (g (j+1)) τ (N' j) ω (retuned P (j+1) ω) ∧
    ∃ (R : MatrixData d) (X : Point d → HS), Wiener (r j-σ) R ∧
      size (r j-σ) R ≤ 2 * Real.exp (-σ*N' j) * size (r j) (P j ω) +
        4 * price (g j) τ σ * size (r j) (P j ω) ^ 2 ∧
      Recentered ω (retuned P j ω) (P j ω) R X
        (r j-σ-δ) (price (g j) τ σ * size (r j) (P j ω)) := by
  have hh := (H.regular j).near ω ⟨hw.1,fun l hl => hw.2 l (Nat.lt_succ_of_lt hl)⟩
  have hf := H.input j ω hw
  have hb : g (j+1) + 2 * size (r j) (P j ω) * (N' j)^τ ≤ g j := by
    apply le_trans _ (hsched.budget j)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf.2.1
      (by norm_num)) (Real.rpow_nonneg hn _))
  obtain ⟨he,R,hR,hR',hc⟩ := retuned_wiener_step hh (hw.2 j (Nat.lt_succ_self j))
    ht hg ((hsched.bound j).trans hu) hn hs hd hr hf.1 hf.2.2 hb hsmall
  rw [retuned]
  exact ⟨he,R,_,hR,hR',hc⟩


theorem dyadicDrift_partial (hg : 0 < γ) (hu : γ ≤ 1) (ht : 0 ≤ τ) (m : ℕ) :
    ∑ j ∈ Finset.range m, dyadicDrift γ τ j ≤ 1/4 := by
  have hs := summable_geometric_two.mul_left (γ/8)
  apply le_trans _ ((hs.sum_le_tsum (Finset.range m) (fun j _ => by positivity)).trans ?_)
  · refine Finset.sum_le_sum (fun j _ => ?_)
    have hh : 1 ≤ dyadicCut j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    exact div_le_self (by positivity) (Real.one_le_rpow hh ht)
  · rw [tsum_mul_left,tsum_geometric_two]; linarith

theorem retuned_survivors (hD : 0 ≤ D) (ht : (n:ℝ)+2 < τ)
    {S : Set (Frequency (n+1))} (hb : ∀ x ∈ S, ∀ j, |x j| ≤ D)
    (hS : IsCompact S) (hv : 0 < volume S) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ g₀ ≤ 1 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ g₀ →
    ∀ (P : ℕ → Frequency (n+1) → MatrixData (n+1)) (r L : ℕ → ℝ),
      UpdateBounds S τ (dyadicGap γ) dyadicCut (dyadicDrift γ τ) r L P →
      let G := survives S τ (dyadicGap γ) dyadicCut (retuned P)
      IsCompact G ∧ 0 < volume G ∧
      volume (S \ G) ≤ ENNReal.ofReal (pairCost n D τ * γ) ∧
      ∃ A, SpectralLimit G τ (γ/2) (dyadicDrift γ τ) (retuned P) A := by
  obtain ⟨g₀,h₀,h₁,E⟩ := dyadic_exhaustion hD ht hb hS hv
  exact ⟨g₀,h₀,h₁,fun γ hg hu P _ _ H => E γ hg hu (retuned P) H.regular H.tracks⟩

end KAMDrift

end
end

/- KAMDrift.RealLimit -/
section

/-! Convergence of the finite-band inverses as both frequency systems and the
right hand side vary. The hypotheses on the shifts are uniform in the normal
indices, with no a priori global angular gap at any finite stage. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {γ τ ρ σ δ : ℝ}
variable {p q : ι → ℝ} {F G : Data d ι} {z : Point d}
variable {N D : ℝ}

open Filter Topology

theorem BandGap.alternative (h : BandGap γ τ N ω p) (hp : Separated γ p) (hg : 0 < γ)
    {k : Mode d} (hn : length₁ k ≤ N) (i : ι) :
    mode k ω + p i = 0 ∨ scale γ τ k ≤ |mode k ω + p i| := by
  by_cases he : k ≠ 0 ∨ p i ≠ 0
  · exact .inr ((h.lower hp hg hn i).2 he)
  · push Not at he
    left; simp [he.1,he.2,mode]

theorem band_inverse_diff (h : BandGap γ τ N ω p) (j : BandGap γ τ N ν q)
    (hp : Separated γ p) (hq : Separated γ q) (hg : 0 < γ)
    (hD : 0 ≤ D) (hd : ∀ i, |p i - q i| ≤ D) (F : Data d ι) (k : Mode d) :
    ‖bandInverse h hp hg F k - bandInverse j hq hg F k‖ ≤
      (length₁ k * ‖ω-ν‖ + D) / (scale γ τ k)^2 * ‖F k‖ := by
  have hk : 0 ≤ length₁ k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply norm_bound (by positivity)
  intro i
  have hb : |(mode k ω + p i) - (mode k ν + q i)| ≤ length₁ k * ‖ω-ν‖ + D := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (mode_sub_le k ω ν) (hd i))
  rw [lp.coeFn_sub,Pi.sub_apply,band_apply,band_apply]
  by_cases hn : length₁ k ≤ N
  · rw [cut,if_pos hn]
    apply (reduced_divisor_sub (h.lower hp hg hn i).1 (h.alternative hp hg hn i)
      (j.alternative hq hg hn i) (F k i)).trans
    rw [div_mul_eq_mul_div,mul_comm _ ‖F k i‖]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) (sq_nonneg _)
  · simp only [cut,if_neg hn,lp.coeFn_zero,Pi.zero_apply,solve,zero_div,sub_self,norm_zero]
    positivity

theorem band_wiener_difference (h : BandGap γ τ N ω p) (j : BandGap γ τ N ν q)
    (hp : Separated γ p) (hq : Separated γ q) (hg : 0 < γ)
    (ht : 0 < τ) (hs : 0 < σ) (hD : 0 ≤ D) (hd : ∀ i, |p i - q i| ≤ D)
    (hf : Wiener ρ F) :
    Wiener (ρ-σ) (bandInverse h hp hg F - bandInverse j hq hg F) ∧
    size (ρ-σ) (bandInverse h hp hg F - bandInverse j hq hg F) ≤
      diffPrice γ τ σ ‖ω-ν‖ D * size ρ F := by
  have hb (k : Mode d) :
      stripWeight (ρ-σ) k * ‖(bandInverse h hp hg F - bandInverse j hq hg F) k‖ ≤
      diffPrice γ τ σ ‖ω-ν‖ D * (stripWeight ρ k * ‖F k‖) := by
    have ha := band_inverse_diff h j hp hq hg hD hd F k
    exact (mul_le_mul_of_nonneg_left ha (Real.exp_pos _).le).trans (by
      rw [← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (scale_diff_bound ρ hg ht hs hD k (norm_nonneg _)) (norm_nonneg _))
  unfold Wiener at hf
  have hx := hf.mul_left (diffPrice γ τ σ ‖ω-ν‖ D)
  have hy := hx.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hb
  exact ⟨hy,(hy.tsum_le_tsum hb hx).trans_eq tsum_mul_left⟩

theorem band_sub (h : BandGap γ τ N ω p) (hp : Separated γ p) (hg : 0 < γ) (F G : Data d ι) :
    bandInverse h hp hg (F-G) = bandInverse h hp hg F - bandInverse h hp hg G := by
  funext k
  apply lp.ext
  funext i
  simp only [Pi.sub_apply,lp.coeFn_sub,band_apply,cut]
  split <;> simp [solve,sub_div]

theorem band_full (j : Gap γ τ ν q) (hq : Separated γ q) (hg : 0 < γ)
    (N : ℝ) (G : Data d ι) :
    bandInverse (j.band N) hq hg G = cut N (realInverse j hq hg G) := by
  funext k
  apply lp.ext
  funext i
  simp only [band_apply,cut]
  split <;> simp [realInverse_apply,solve]

theorem band_mixed (h : BandGap γ τ N ω p) (j : BandGap γ τ N ν q)
    (hp : Separated γ p) (hq : Separated γ q) (hg : 0 < γ)
    (ht : 0 < τ) (hs : 0 < σ) (hD : 0 ≤ D) (hd : ∀ i, |p i - q i| ≤ D)
    (hf : Wiener ρ F) (hj : Wiener ρ G) :
    size (ρ-σ) (bandInverse h hp hg F - bandInverse j hq hg G) ≤
      price γ τ σ * size ρ (F-G) + diffPrice γ τ σ ‖ω-ν‖ D * size ρ G := by
  refine (size_triangle (band_wiener h hp hg ht hs hf).1
      (band_wiener h hp hg ht hs hj).1 (band_wiener j hq hg ht hs hj).1).trans ?_
  rw [← band_sub]
  exact add_le_add (band_wiener h hp hg ht hs (hf.sub hj)).2
    (band_wiener_difference h j hp hq hg ht hs hD hd hj).2

def bandError (γ τ σ δ N A D B C : ℝ) :=
  price γ τ σ * B + diffPrice γ τ σ A D * C +
    Real.exp (-δ*N) * (price γ τ σ * C)

private theorem size_narrow {r : ℝ} (hf : Wiener ρ F) (hr : r ≤ ρ) : size r F ≤ size ρ F := by
  have hj := hf.restrict hr
  unfold Wiener at hf hj
  unfold size
  refine hj.tsum_le_tsum (fun k => ?_) hf
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr
    ((norm_nonneg _).trans (phase_bound k)))) (norm_nonneg _)

private theorem size_rev (ρ : ℝ) (F G : Data d ι) :
    size ρ (F - G) = size ρ (G - F) := by
  apply tsum_congr
  intro k
  simp only [Pi.sub_apply,norm_sub_rev (F k) (G k)]

theorem band_error (h : BandGap γ τ N ω p) (j : Gap γ τ ν q)
    (hp : Separated γ p) (hq : Separated γ q) (hg : 0 < γ)
    (ht : 0 < τ) (hs : 0 < σ) (hδ : 0 < δ) (hD : 0 ≤ D) (hd : ∀ i, |p i - q i| ≤ D)
    (hf : Wiener ρ F) (hj : Wiener ρ G) :
    size (ρ-σ-δ) (bandInverse h hp hg F - realInverse j hq hg G) ≤
      bandError γ τ σ δ N ‖ω-ν‖ D (size ρ (F-G)) (size ρ G) := by
  obtain ⟨hw,hb⟩ := wiener_real j hq hg ht hs hj
  have hv := (band_wiener h hp hg ht hs hf).1
  have hm := band_mixed h (j.band N) hp hq hg ht hs hD hd hf hj
  rw [band_full j hq hg N G] at hm
  have hc := (cut_wiener N hw).1
  have hr := sub_le_self (ρ-σ) hδ.le
  refine (size_triangle (hv.restrict hr) (hc.restrict hr) (hw.restrict hr)).trans ?_
  unfold bandError
  apply add_le_add
  · exact (size_narrow (hv.sub hc) hr).trans hm
  · rw [size_rev _ _ _]
    exact (cut_remainder N hδ hw).trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)

theorem band_error_synth (h : BandGap γ τ N ω p) (j : Gap γ τ ν q)
    (hp : Separated γ p) (hq : Separated γ q) (hg : 0 < γ)
    (ht : 0 < τ) (hs : 0 < σ) (hδ : 0 < δ) (hD : 0 ≤ D) (hd : ∀ i, |p i - q i| ≤ D)
    (hf : Wiener ρ F) (hj : Wiener ρ G) (hz : z ∈ strip d (ρ-σ-δ)) :
    ‖bandResponse h hp hg F z - realResponse j hq hg G z‖ ≤
      bandError γ τ σ δ N ‖ω-ν‖ D (size ρ (F-G)) (size ρ G) := by
  have hr := sub_le_self (ρ-σ) hδ.le
  have hv := (band_wiener h hp hg ht hs hf).1.restrict hr
  have hw := (wiener_real j hq hg ht hs hj).1.restrict hr
  unfold bandResponse realResponse
  rw [← hv.synth_sub hw hz]
  exact ((hv.sub hw).norm_synth hz).trans (band_error h j hp hq hg ht hs hδ hD hd hf hj)

end KAMDrift

end
end

/- KAMBridge.Certificate -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {γ τ ρ σ δ r N M K : ℝ}
variable {a b : ℕ → ℝ} {F X R G Y S : MatrixData d}

/-- Purely imaginary coefficient at each angular and matrix index. -/
def Reversible (F : MatrixData d) : Prop := ∀ k i, (F k i).re = 0

/-- Record the exact coefficient equation of the accepted remainder. -/
structure Correction (r N : ℝ) (a : ℕ → ℝ) (F X R : MatrixData d) : Prop where
  pos : 0 ≤ r
  input : Wiener r F
  gauge : Wiener r X
  output : Wiener r R
  equation :
    encode output + conv pos (encode gauge) (encode output) =
      encode (input.sub (cut_wiener N input).1) + conv pos (encode input) (encode gauge) -
      conv pos (encode gauge) (lp.single 1 (0 : Mode d) (block (diff a) F))

end KAMDrift

end
end

/- KAMUnit.Feedback -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {γ τ ρ σ δ r N M K b L t : ℝ}
variable {a a' : ℕ → ℝ} {F X R G Y S : MatrixData d}

namespace Cay
variable {p c x y u v w p' c' x' y' u' v' w' : W d}

/-- Symmetrized bracketing keeps reflection exact without a Fubini step. -/
def op (hr : 0 ≤ ρ) (y : W d) : W d →L[ℂ] W d :=
  let A := conv hr y
  let B := (conv hr).flip y
  B - A + (2:ℂ)⁻¹ • (B.comp A + A.comp B)

theorem op_apply (hr : 0 ≤ ρ) (y w : W d) :
    op hr y w = conv hr w y - conv hr y w + (2:ℂ)⁻¹ •
    (conv hr (conv hr y w) y + conv hr y (conv hr w y)) := rfl

theorem half_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : E) :
    ‖(2:ℂ)⁻¹ • x‖ = ‖x‖/2 := by
  rw [norm_smul,norm_inv]
  norm_num
  ring

private theorem left_bound (hr : 0 ≤ ρ) (u : W d) : ‖conv hr u‖ ≤ ‖u‖ :=
  (conv hr u).opNorm_le_bound (norm_nonneg _) (conv_bound hr u)

private theorem right_bound (hr : 0 ≤ ρ) (u : W d) : ‖(conv hr).flip u‖ ≤ ‖u‖ :=
  ((conv hr).flip u).opNorm_le_bound (norm_nonneg _) fun v =>
    (conv_bound hr v u).trans_eq (mul_comm _ _)

private theorem composition (hr : 0 ≤ ρ) (hy : ‖y‖ ≤ 1/4) (hv : ‖v‖ ≤ 1/4) :
    ‖((conv hr).flip y).comp (conv hr y) - ((conv hr).flip v).comp (conv hr v)‖ ≤
      ‖y-v‖ / 2 ∧
    ‖(conv hr y).comp ((conv hr).flip y) - (conv hr v).comp ((conv hr).flip v)‖ ≤
      ‖y-v‖ / 2 := by
  have aux (a b c e : W d →L[ℂ] W d)
      (ha : ‖a‖ ≤ 1/4) (hd : ‖e‖ ≤ 1/4) (hb : ‖a-c‖ ≤ ‖y-v‖) (hc : ‖b-e‖ ≤ ‖y-v‖) :
      ‖a.comp b - c.comp e‖ ≤ ‖y-v‖ / 2 := by
    rw [show a.comp b - c.comp e = a.comp (b-e) + (a-c).comp e by
      rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp]; abel]
    apply (norm_add_le _ _).trans
    refine (add_le_add ((a.opNorm_comp_le _).trans (mul_le_mul ha hc (norm_nonneg _) (by norm_num)))
      (((a-c).opNorm_comp_le _).trans (mul_le_mul hb hd (norm_nonneg _) (norm_nonneg _)))).trans_eq ?_
    ring
  have l := left_bound hr (y-v)
  have r := right_bound hr (y-v)
  rw [map_sub] at l r
  exact ⟨aux _ _ _ _ ((right_bound hr _).trans hy) ((left_bound hr _).trans hv) r l,
    aux _ _ _ _ ((left_bound hr _).trans hy) ((right_bound hr _).trans hv) l r⟩


theorem op_change (hr : 0 ≤ ρ) (hy : ‖y‖ ≤ 1/4) (hv : ‖v‖ ≤ 1/4) :
    ‖op hr y - op hr v‖ ≤ 3 * ‖y-v‖ := by
  have l := left_bound hr (y-v)
  have r := right_bound hr (y-v)
  rw [map_sub] at l r
  have h := composition hr hy hv
  dsimp only [op]
  rw [add_sub_add_comm,sub_sub_sub_comm,← smul_sub,add_sub_add_comm
    (((conv hr).flip y).comp (conv hr y))]
  refine (norm_add_le _ _).trans ?_
  rw [half_bound]
  exact (add_le_add ((norm_sub_le _ _).trans (add_le_add r l))
    (div_le_div_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h.1 h.2))
      (by norm_num : (0:ℝ) ≤ 2))).trans (by linarith [norm_nonneg (y-v)])

theorem op_bound (hr : 0 ≤ ρ) (hy : ‖y‖ ≤ b/2) (hb : b ≤ 1/4) :
    ‖op hr y‖ ≤ 3*b/2 := by
  have hz : op hr (0 : W d) = 0 := by
    ext w : 1
    simp [op_apply]
  have hh := op_change (v := 0) hr (y := y) (by linarith) (by simp)
  rw [hz,sub_zero,sub_zero] at hh
  linarith

theorem op_small (hr : 0 ≤ ρ) (hy : ‖y‖ ≤ b/2) (hb : b ≤ 1/4) :
    ‖op hr y‖ ≤ 1/2 := (op_bound hr hy hb).trans (by linarith)

def Balance (hr : 0 ≤ ρ) (p c w y u : W d) :=
  u - op hr y u = w + op hr y c - op hr (-y) p

theorem solve_balance (hr : 0 ≤ ρ) (hp : ‖p‖ ≤ M) (hc : ‖c‖ ≤ M)
    (hw : ‖w‖ ≤ t*M) (hy : ‖y‖ ≤ b/2) (hb : b ≤ 1/4) :
    ∃ u, Balance hr p c w y u ∧ ‖u‖ ≤ 2*t*M + 6*b*M := by
  obtain ⟨Q,hQ,hI⟩ := small_inverse _ (op_small hr hy hb)
  let f := w + op hr y c - op hr (-y) p
  have h₁ := ((op hr y).le_opNorm c).trans (mul_le_mul (op_bound hr hy hb) hc
    (norm_nonneg _) ((norm_nonneg _).trans (op_bound hr hy hb)))
  have h₂ := ((op hr (-y)).le_opNorm p).trans (mul_le_mul
    (op_bound hr (by rwa [norm_neg]) hb) hp (norm_nonneg _)
    ((norm_nonneg _).trans (op_bound hr hy hb)))
  have hf : ‖f‖ ≤ t*M + 3*b/2*M + 3*b/2*M :=
    (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hw h₁)) h₂)
  refine ⟨Q f,(hI f).2,(Q.le_opNorm f).trans
    ((mul_le_mul hQ hf (norm_nonneg _) zero_le_two).trans_eq ?_)⟩
  ring


end Cay
end KAMDrift

end
end

/- KAMBridge.Reality -/
section

/-! Purely imaginary Fourier coefficients give a reversible perturbation.
Here star is coefficientwise conjugation, with no transpose and no index reflection. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ρ γ τ N r : ℝ} {ω : Frequency d}
variable {a : ℕ → ℝ} {F X R : MatrixData d}

theorem star_mm (A B : HS) : star (mm A B) = mm (star A) (star B) := by
  apply lp.ext
  funext ⟨i,j⟩
  rw [lp.star_apply,mm_entry,mm_entry,tsum_star]
  apply tsum_congr
  intro n
  rw [lp.star_apply,lp.star_apply,star_mul,mul_comm]

theorem star_raw (ρ : ℝ) (b : W d) (k : Mode d) :
    star (raw ρ b k) = raw ρ (star b) k := by
  rw [raw,star_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,raw,lp.star_apply]

private theorem star_single (k : Mode d) (A : HS) :
    star (lp.single 1 k A : W d) = (lp.single 1 k (star A) : W d) := by
  apply lp.ext
  funext l
  rw [lp.star_apply]
  by_cases h : l = k
  · subst l
    rw [lp.single_apply_self,lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ h,star_zero]

/-- Star acts only on entries, so the order of the matrix factors is unchanged. -/
theorem star_conv (hr : 0 ≤ ρ) (a b : W d) :
    star (conv hr a b) = conv hr (star a) (star b) := by
  let f (x y : W d) (p : Mode d × Mode d) : W d :=
    lp.single 1 (p.1+p.2) ((stripWeight ρ (p.1+p.2) : ℂ) •
      mm (raw ρ x p.1) (raw ρ y p.2))
  change star (∑' p, f a b p) = ∑' p, f (star a) (star b) p
  rw [tsum_star]
  apply tsum_congr
  intro p
  unfold f
  rw [star_single,star_smul,Complex.star_def,Complex.conj_ofReal,star_mm,star_raw,star_raw]


private theorem star_imaginary (z : ℂ) : star z = -z ↔ z.re = 0 := by
  rw [Complex.star_def]
  constructor
  · intro e
    have h := congrArg Complex.re e
    rw [Complex.conj_re,Complex.neg_re] at h
    linarith
  · intro h
    apply Complex.ext <;> simp [h]

theorem Reversible.star_at (hf : Reversible F) (k : Mode d) : star (F k) = -F k := by
  apply lp.ext
  funext i
  rw [lp.star_apply]
  exact (star_imaginary _).mpr (hf k i)

theorem Reversible.cut (hf : Reversible F) (N : ℝ) : Reversible (KAMDrift.cut N F) := by
  intro k i
  unfold KAMDrift.cut
  split
  · exact hf k i
  · rfl

theorem real_band (h : UpTo γ τ N ω a) (hp : Separated γ (diff a)) (hg : 0 < γ)
    (hf : Reversible F) : ∀ k i, (bandInverse h.band hp hg F k i).im = 0 := by
  intro k i
  rw [band_apply,solve,Complex.div_im]
  simp [symbol,hf.cut N k i]

private theorem star_encode_neg (hF : Wiener r F) (hf : Reversible F) :
    star (encode hF) = -encode hF := by
  apply lp.ext
  funext k
  rw [lp.star_apply]
  change star ((stripWeight r k : ℂ) • F k) = -((stripWeight r k : ℂ) • F k)
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,hf.star_at,smul_neg]

private theorem star_encode_real (hX : Wiener r X) (hx : ∀ k i, (X k i).im = 0) :
    star (encode hX) = encode hX := by
  apply lp.ext
  funext k
  have h : star (X k) = X k := by
    apply lp.ext
    funext i
    rw [lp.star_apply,Complex.star_def,Complex.conj_eq_iff_im]
    exact hx k i
  rw [lp.star_apply]
  change star ((stripWeight r k : ℂ) • X k) = (stripWeight r k : ℂ) • X k
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,h]

private theorem star_block_neg (hf : Reversible F) (a : ℕ → ℝ) :
    star (lp.single 1 (0 : Mode d) (block (diff a) F) : W d) =
      -(lp.single 1 (0 : Mode d) (block (diff a) F) : W d) := by
  have h : star (block (diff a) F) = -block (diff a) F := by
    apply lp.ext
    funext i
    rw [lp.star_apply]
    change star (block (diff a) F i) = -(block (diff a) F i)
    rw [star_imaginary,block_apply]
    split
    · exact hf 0 i
    · rfl
  rw [star_single,h,lp.single_neg]

private theorem reversible_of_encode (hR : Wiener r R) (h : star (encode hR) = -encode hR) :
    Reversible R := by
  have he := raw_encode hR
  intro k i
  rw [← star_imaginary,← he,← lp.star_apply,star_raw,h]
  simp only [raw,lp.coeFn_neg,Pi.neg_apply,smul_neg]

/-- The real near-identity gauge preserves entrywise imaginary Fourier
coefficients for the exact solution of the remainder equation. -/
theorem Correction.reversible (H : Correction r N a F X R) (hf : Reversible F)
    (hx : ∀ k i, (X k i).im = 0) (hs : size r X ≤ 1/2) : Reversible R := by
  have ht : Reversible (F - cut N F) := by
    intro k i
    change (F k i - cut N F k i).re = 0
    rw [Complex.sub_re,hf k i,hf.cut N k i,sub_zero]
  have h1 := congrArg star H.equation
  rw [star_add,star_conv,star_encode_real H.gauge hx,star_sub,star_add,
    star_encode_neg _ ht,star_conv,star_encode_neg H.input hf,
    star_encode_real H.gauge hx,star_conv,star_encode_real H.gauge hx,
    star_block_neg hf, map_neg, neg_apply, map_neg] at h1
  let u := star (encode H.output) + encode H.output
  have hu : u + conv H.pos (encode H.gauge) u = 0 := by
    unfold u
    rw [map_add, add_add_add_comm, h1,H.equation]
    abel
  have hn : ‖u‖ = 0 := by
    have hd := (conv_bound H.pos (encode H.gauge) u).trans
      (mul_le_mul_of_nonneg_right ((norm_encode H.gauge).trans_le hs) (norm_nonneg _))
    rw [eq_neg_of_add_eq_zero_right hu,norm_neg] at hd
    linarith [norm_nonneg u]
  exact reversible_of_encode H.output (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hn))

end KAMDrift


end
end

/- KAMUnit.Adjoint -/
section

/-! Conjugate-transpose on Fourier matrices includes reflection of the angular
mode. This involution is isometric for the even strip weight. -/

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ρ γ τ N : ℝ} {ω : Frequency d}
variable {a : ℕ → ℝ} {F : MatrixData d}

/-- The coefficient condition for a skew-adjoint matrix on real angles. -/
def Anti (F : MatrixData d) : Prop :=
  ∀ k i j, star (F (-k) (j,i)) = - F k (i,j)

def dagger (x : W d) : W d := ⟨fun k => star (transHS (x (-k))), by
  apply memℓp_gen
  simp only [ENNReal.toReal_one,Real.rpow_one,norm_star,transHS_norm]
  exact (Equiv.neg (Mode d)).summable_iff.mpr (W.sum x)⟩

theorem dagger_apply (x : W d) (k : Mode d) :
    dagger x k = star (transHS (x (-k))) := rfl

theorem dagger_entry (x : W d) (k : Mode d) (i j : ℕ) :
    dagger x k (i,j) = star (x (-k) (j,i)) := rfl

private theorem w_ext {x y : W d} (h : ∀ k i j, x k (i,j) = y k (i,j)) : x = y := by
  apply lp.ext
  funext k
  apply lp.ext
  funext ⟨i,j⟩
  exact h k i j

theorem dagger_add (x y : W d) : dagger (x+y) = dagger x + dagger y := by
  apply w_ext
  intro k i j
  simp only [dagger_entry,lp.coeFn_add,Pi.add_apply,star_add]

theorem dagger_neg (x : W d) : dagger (-x) = -dagger x := by
  apply w_ext
  intro k i j
  simp only [dagger_entry,lp.coeFn_neg,Pi.neg_apply,star_neg]

theorem dagger_sub (x y : W d) : dagger (x-y) = dagger x - dagger y := by
  rw [sub_eq_add_neg,dagger_add,dagger_neg,sub_eq_add_neg]

theorem dagger_half (x : W d) :
    dagger ((2:ℂ)⁻¹ • x) = (2:ℂ)⁻¹ • dagger x := by
  apply w_ext
  intro k i j
  simp only [dagger_entry,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,star_mul,star_inv₀]
  simp [mul_comm]

theorem dagger_norm (x : W d) : ‖dagger x‖ = ‖x‖ := by
  rw [W.norm_eq,W.norm_eq]
  simp only [dagger_apply,norm_star,transHS_norm]
  exact (Equiv.neg (Mode d)).tsum_eq (fun k => ‖x k‖)

theorem dagger_twice (x : W d) : dagger (dagger x) = x := by
  apply w_ext
  intro k i j
  rw [dagger_entry,dagger_entry,neg_neg,star_star]

private def daggerEquiv (d : ℕ) : W d ≃ₗᵢ[ℝ] W d where
  toFun := dagger
  invFun := dagger
  left_inv := dagger_twice
  right_inv := dagger_twice
  norm_map' := dagger_norm
  map_add' := dagger_add
  map_smul' := by
    intro c x
    apply w_ext
    intro k i j
    simp only [dagger_entry,lp.coeFn_smul,Pi.smul_apply,star_smul,star_trivial,RingHom.id_apply]

theorem dagger_tsum {ι : Type} (x : ι → W d) :
    dagger (∑' i, x i) = ∑' i, dagger (x i) :=
  (daggerEquiv d).toContinuousLinearEquiv.map_tsum

private theorem neg_length (k : Mode d) : length₁ (-k) = length₁ k := by
  simp [length₁]

private theorem neg_weight (ρ : ℝ) (k : Mode d) :
    stripWeight ρ (-k) = stripWeight ρ k := by rw [stripWeight,neg_length,stripWeight]

private theorem adj_smul (t : ℝ) (A : HS) :
    star (transHS ((t : ℂ) • A)) = (t : ℂ) • star (transHS A) := by
  apply lp.ext
  funext ⟨i,j⟩
  simp only [lp.star_apply,transHS_apply,lp.coeFn_smul,Pi.smul_apply,star_smul,
    Complex.star_def,Complex.conj_ofReal]

private theorem raw_dagger (ρ : ℝ) (x : W d) (k : Mode d) :
    raw ρ (dagger x) (-k) = star (transHS (raw ρ x k)) := by
  simp only [raw,neg_weight,dagger_apply,neg_neg,← Complex.ofReal_inv,adj_smul]

theorem dagger_single (k : Mode d) (A : HS) :
    dagger (lp.single 1 k A : W d) = lp.single 1 (-k) (star (transHS A)) := by
  apply lp.ext
  funext l
  rw [dagger_apply]
  by_cases h : l = -k
  · subst l
    rw [neg_neg,lp.single_apply_self,lp.single_apply_self]
  · have h' : -l ≠ k := mt neg_eq_iff_eq_neg.mp h
    rw [lp.single_apply_ne _ _ _ h',lp.single_apply_ne _ _ _ h,
      show transHS 0 = 0 from rfl,star_zero]

/-- Reflection reverses the convolution after swapping the two matrix factors. -/
theorem dagger_conv (hr : 0 ≤ ρ) (x y : W d) :
    dagger (conv hr x y) = conv hr (dagger y) (dagger x) := by
  let f (a b : W d) (p : Mode d × Mode d) : W d :=
    lp.single 1 (p.1+p.2) ((stripWeight ρ (p.1+p.2) : ℂ) •
      mm (raw ρ a p.1) (raw ρ b p.2))
  let e := (Equiv.prodComm (Mode d) (Mode d)).trans
    ((Equiv.neg (Mode d)).prodCongr (Equiv.neg (Mode d)))
  change dagger (∑' p, f x y p) = ∑' p, f (dagger y) (dagger x) p
  rw [dagger_tsum,← e.tsum_eq (f (dagger y) (dagger x))]
  apply tsum_congr
  intro p
  change dagger (f x y p) = f (dagger y) (dagger x) (-p.2, -p.1)
  dsimp only [f]
  rw [dagger_single,adj_smul,mm_transpose,star_mm,raw_dagger,raw_dagger,
    ← neg_add_rev,neg_weight]

theorem Anti.encode_skew (h : Anti F) (hf : Wiener ρ F) : dagger (encode hf) = - encode hf := by
  apply w_ext
  intro k i j
  rw [dagger_entry]
  change star (((stripWeight ρ (-k) : ℂ) • F (-k)) (j,i)) = - (((stripWeight ρ k : ℂ) • F k) (i,j))
  rw [neg_weight,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply,star_smul,h,
    Complex.star_def,Complex.conj_ofReal,smul_neg]

theorem anti_raw {y : W d} (ρ : ℝ) (h : dagger y = -y) : Anti (raw ρ y) := by
  intro k i j
  have hh := dagger_entry y k i j
  rw [h,lp.coeFn_neg,Pi.neg_apply,lp.coeFn_neg,Pi.neg_apply] at hh
  rw [raw,raw,neg_weight,lp.coeFn_smul,lp.coeFn_smul,Pi.smul_apply,Pi.smul_apply,star_smul,
    ← hh,star_inv₀,Complex.star_def,Complex.conj_ofReal,smul_neg]

theorem Anti.cut_skew (h : Anti F) (N : ℝ) : Anti (cut N F) := by
  intro k i j
  simp only [cut,neg_length]
  split
  · exact h k i j
  · simp

theorem Anti.diag (h : Anti F) (i : ℕ) : (F 0 (i,i)).re = 0 := by
  have e := congrArg Complex.re (h 0 i i)
  rw [neg_zero,Complex.star_def,Complex.conj_re,Complex.neg_re] at e
  linarith

theorem Anti.block_skew (h : Anti F) (a : ℕ → ℝ) :
    dagger (lp.single 1 (0 : Mode d) (block (diff a) F)) =
    -lp.single 1 (0 : Mode d) (block (diff a) F) := by
  have hh : star (transHS (block (diff a) F)) = -block (diff a) F := by
    apply lp.ext
    funext ⟨i,j⟩
    have hh := h 0 i j
    rw [neg_zero] at hh
    rw [lp.star_apply,transHS_apply,lp.coeFn_neg,Pi.neg_apply,block_apply,block_apply]
    simp only [diff,sub_eq_zero]
    by_cases he : a i = a j
    · rw [if_pos he.symm,if_pos he]
      exact hh
    · rw [if_neg (Ne.symm he),if_neg he,star_zero,neg_zero]
  rw [dagger_single,neg_zero,hh,lp.single_neg]

/-- Reversing the mode and exchanging the indices negates the scalar divisor.
Conjugation cancels that sign in the imaginary symbol. -/
theorem anti_band (h : UpTo γ τ N ω a) (hp : Separated γ (diff a)) (hg : 0 < γ)
    (hf : Anti F) : Anti (bandInverse h.band hp hg F) := by
  intro k i j
  have hm : mode (-k) ω = - mode k ω := by simp [mode, Finset.sum_neg_distrib]
  have hd : mode (-k) ω + diff a (j,i) = -(mode k ω + diff a (i,j)) := by
    rw [hm]
    simp only [diff]
    ring
  have hs (x : ℝ) : star (symbol (-x)) = symbol x := by simp [symbol]
  rw [band_apply,band_apply,solve,solve,star_div₀,(hf.cut_skew N) k i j,hd,hs,neg_div]

end KAMDrift

end
end

/- KAMUnit.Preserve -/
section

/-! Preservation of skew-adjoint Fourier coefficients by the Cayley balance equation. -/

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

theorem Anti.tail_skew {ρ : ℝ} {d : ℕ} {F : MatrixData d}
    (h : Anti F) (N : ℝ) (hf : Wiener ρ F) :
    dagger (encode (hf.sub (cut_wiener N hf).1)) = -encode (hf.sub (cut_wiener N hf).1) := by
  apply Anti.encode_skew
  intro k i j
  simp only [Pi.sub_apply,lp.coeFn_sub,star_sub,h k i j,(h.cut_skew N) k i j]
  abel

namespace Cay

/-- The two cubic bracketings are exchanged by the adjoint. -/
theorem dagger_op {ρ : ℝ} {d : ℕ} {y : W d} (hr : 0 ≤ ρ)
    (hy : dagger y = -y) (x : W d) : dagger (op hr y x) = op hr y (dagger x) := by
  simp only [op_apply,dagger_add,dagger_sub,dagger_conv,dagger_half,hy,map_neg,
    neg_apply,neg_neg,neg_sub_neg]
  rw [add_comm (conv hr y (conv hr (dagger x) y))]

/-- Both the adjoint of the solution and its negative solve the reflected equation.
The small inverse identifies them. -/
theorem Balance.skew {ρ b : ℝ} {d : ℕ} {hr : 0 ≤ ρ} {p c w y u : W d}
    (h : Balance hr p c w y u) (hp : dagger p = -p) (hc : dagger c = -c)
    (hw : dagger w = -w) (hy : dagger y = -y) (hsize : ‖y‖ ≤ b/2) (hb : b ≤ 1/4) :
    dagger u = -u := by
  obtain ⟨Q,_,hI⟩ := small_inverse _ (op_small hr hsize hb)
  have hn : dagger (-y) = -(-y) := by rw [dagger_neg,hy]
  unfold Balance at h
  have he := congrArg dagger h
  rw [dagger_sub,dagger_op hr hy,dagger_sub,dagger_add,dagger_op hr hy,
    dagger_op hr hn,hw,hc,hp,map_neg,map_neg] at he
  have heq : dagger u - op hr y (dagger u) = -u - op hr y (-u) := by
    rw [he,map_neg,show -u - -(op hr y u) = -(u - op hr y u) by abel,h]
    abel
  exact (hI (dagger u)).1.symm.trans ((congrArg Q heq).trans (hI (-u)).1)

end Cay
end KAMDrift

end
end

/- KAMBlocks.Fixed -/
section

/-! The nonlinear Cayley equation for a bounded homological solver. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMInfinite Cay
open scoped NNReal
open Filter Topology

variable {d : ℕ} {ρ K M : ℝ} {p e p' e' : W d} {L L' D : W d →L[ℂ] W d}

/-- The only point fixed by this map in the small ball determines both
the conjugator and the retained block. -/
def update (hr : 0 ≤ ρ) (L D : W d →L[ℂ] W d) (p e : W d) :=
  p + op hr ((2:ℂ)⁻¹ • L e) (D e) - op hr (-((2:ℂ)⁻¹ • L e)) p

private theorem apply_bound (hL : ‖L‖ ≤ K) (he : ‖e‖ ≤ M) : ‖L e‖ ≤ K*M :=
  (L.le_opNorm _).trans (mul_le_mul hL he (norm_nonneg _) ((norm_nonneg _).trans hL))

private theorem op_le (hr : 0 ≤ ρ) {y : W d} (hy : ‖y‖ ≤ 1/32) :
    ‖op hr y‖ ≤ 3/32 := by
  exact (op_bound hr (b:=1/16) (by linarith) (by norm_num)).trans (by norm_num)

private theorem pair_bound (hr : 0 ≤ ρ) {x x' y y' : W d}
    (hy : ‖y‖ ≤ 1/32) (hy' : ‖y'‖ ≤ 1/32)
    {C B J : ℝ} (hx' : ‖x'‖ ≤ C) (hx : ‖x-x'‖ ≤ B) (h : ‖y-y'‖ ≤ J) :
    ‖op hr y x - op hr y' x'‖ ≤ 3/32 * B + (3*J)*C := by
  have hl : ‖op hr y - op hr y'‖ ≤ 3 * J :=
    (op_change hr (by linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [show op hr y x - op hr y' x' = op hr y (x-x') + (op hr y - op hr y') x' by
    rw [map_sub,sub_apply]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    (apply_bound (op_le hr hy) hx) (apply_bound hl hx'))

/-- Uniform joint stability, including shifts of the homological solver. -/
theorem update_lip (hr : 0 ≤ ρ) (hL : ‖L‖ ≤ K) (hL' : ‖L'‖ ≤ K) (hD : ‖D‖ ≤ 1)
    (hp' : ‖p'‖ ≤ M) (hb : K*M ≤ 1/32)
    (he : ‖e‖ ≤ 2*M) (he' : ‖e'‖ ≤ 2*M) :
    ‖update hr L D p e - update hr L' D p' e'‖ ≤
    (1/4)*‖e-e'‖ + 2*‖p-p'‖ + 16*M^2*‖L-L'‖ := by
  let y := (2:ℂ)⁻¹ • L e
  let y' := (2:ℂ)⁻¹ • L' e'
  have hy : ‖y‖ ≤ 1/32 := by
    unfold y
    rw [half_bound]
    linarith only [apply_bound hL he,hb]
  have hy' : ‖y'‖ ≤ 1/32 := by
    unfold y'
    rw [half_bound]
    linarith only [apply_bound hL' he',hb]
  have hd : ‖y-y'‖ ≤ (K*‖e-e'‖+‖L-L'‖*(2*M))/2 := by
    unfold y y'
    rw [← smul_sub,half_bound,show L e - L' e' = L (e-e') + (L-L') e' by
      rw [map_sub,sub_apply]; abel]
    exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans
      (add_le_add (apply_bound hL le_rfl) (apply_bound le_rfl he'))) (by norm_num)
  have hd' : ‖-y - -y'‖ ≤ (K*‖e-e'‖+‖L-L'‖*(2*M))/2 := by
    rw [neg_sub_neg,norm_sub_rev]; exact hd
  have hD' : ‖D e'‖ ≤ 2*M := (apply_bound hD he').trans_eq (one_mul _)
  have hD'' : ‖D e - D e'‖ ≤ ‖e-e'‖ := by
    rw [← map_sub]; exact (apply_bound hD le_rfl).trans_eq (one_mul _)
  have b := pair_bound hr hy hy' hD' hD'' hd
  have c := pair_bound hr (y:=-y) (y':=-y') (by rwa [norm_neg]) (by rwa [norm_neg])
    hp' (le_refl ‖p-p'‖) hd'
  unfold update
  rw [sub_sub_sub_comm,add_sub_add_comm]
  apply ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl b)) c)).trans
  linarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg (e-e')),
    norm_nonneg (p-p'),norm_nonneg (e-e'),mul_nonneg (sq_nonneg M) (norm_nonneg (L-L'))]

theorem fixed_lip (hr : 0 ≤ ρ) (hL : ‖L‖ ≤ K) (hL' : ‖L'‖ ≤ K) (hD : ‖D‖ ≤ 1)
    (hp' : ‖p'‖ ≤ M) (hb : K*M ≤ 1/32) (he : ‖e‖ ≤ 2*M) (he' : ‖e'‖ ≤ 2*M)
    (h : e = update hr L D p e) (h' : e' = update hr L' D p' e') :
    ‖e-e'‖ ≤ 4*‖p-p'‖ + 32*M^2*‖L-L'‖ := by
  have H := update_lip (p:=p) hr hL hL' hD hp' hb he he'
  rw [← h,← h'] at H
  linarith only [H,norm_nonneg (e-e')]

theorem update_skew (hr : 0 ≤ ρ) (ap : dagger p = -p)
    (aL : ∀ x, dagger x = -x → dagger (L x) = -L x)
    (aD : ∀ x, dagger x = -x → dagger (D x) = -D x) (ae : dagger e = -e) :
    dagger (update hr L D p e) = - update hr L D p e := by
  have h : dagger ((2:ℂ)⁻¹ • L e) = - ((2:ℂ)⁻¹ • L e) := by
    rw [dagger_half,aL _ ae,smul_neg]
  have hn : dagger (-((2:ℂ)⁻¹ • L e)) = -(-((2:ℂ)⁻¹ • L e)) := by rw [dagger_neg,h]
  unfold update
  rw [dagger_sub,dagger_add,dagger_op hr h,dagger_op hr hn,aD _ ae,ap,map_neg,map_neg]
  abel

theorem update_contract (hr : 0 ≤ ρ) (hL : ‖L‖ ≤ K) (hD : ‖D‖ ≤ 1)
    (hp : ‖p‖ ≤ M) (hb : K*M ≤ 1/32) (he : ‖e‖ ≤ 2*M) (he' : ‖e'‖ ≤ 2*M) :
    ‖update hr L D p e - update hr L D p e'‖ ≤ (1/4)*‖e-e'‖ := by
  simpa only [sub_self,norm_zero,mul_zero,add_zero] using
    update_lip (p:=p) hr hL hL hD hp hb he he'

theorem update_ball (hr : 0 ≤ ρ) (hL : ‖L‖ ≤ K) (hD : ‖D‖ ≤ 1)
    (hp : ‖p‖ ≤ M) (hb : K*M ≤ 1/32) (he : ‖e‖ ≤ 2*M) :
    ‖update hr L D p e‖ ≤ 2*M := by
  have hm := (norm_nonneg _).trans hp
  have hv : update hr L D p 0 = p := by simp [update,op_apply]
  have H := update_contract (e':=0) hr hL hD hp hb he (by rw [norm_zero]; positivity)
  rw [hv,sub_zero] at H
  linarith only [H,he,hm,hp,norm_le_norm_sub_add (update hr L D p e) p]

/-- The Picard iteration starts with zero, stays in the skew-adjoint
ball and converges in the weighted norm of that same strip. -/
theorem fixed_iterates (hr : 0 ≤ ρ) (hL : ‖L‖ ≤ K) (hD : ‖D‖ ≤ 1)
    (hp : ‖p‖ ≤ M) (hb : K*M ≤ 1/32) (ap : dagger p = -p)
    (aL : ∀ x, dagger x = -x → dagger (L x) = -L x)
    (aD : ∀ x, dagger x = -x → dagger (D x) = -D x) :
    ∃ e, e = update hr L D p e ∧ ‖e‖ ≤ 2*M ∧ dagger e = -e ∧
      Tendsto (fun n : ℕ => (update hr L D p)^[n] 0) atTop (𝓝 e) := by
  let S : Set (W d) := {x | ‖x‖ ≤ 2*M} ∩ {x | dagger x = -x}
  have hi : Isometry (dagger : W d → W d) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,← dagger_sub,dagger_norm,dist_eq_norm]
  have hS : IsComplete S :=
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_eq hi.continuous continuous_id.neg)).isComplete
  have hm := (norm_nonneg _).trans hp
  have hz : (0:W d) ∈ S := by
    refine ⟨show ‖(0:W d)‖ ≤ 2*M by rw [norm_zero]; positivity,?_⟩
    change dagger (0:W d) = -0
    rw [neg_zero,← norm_eq_zero,dagger_norm,norm_zero]
  let f := update hr L D p
  have hf : Set.MapsTo f S S := fun _ hx =>
    ⟨update_ball hr hL hD hp hb hx.1, update_skew hr ap aL aD hx.2⟩
  have hc : ContractingWith (⟨1/4,by norm_num⟩ : ℝ≥0) (hf.restrict f S S) := by
    refine ⟨by change (1/4:ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x.val) (f y.val) ≤ (1/4 : ℝ) * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    exact update_contract hr hL hD hp hb x.property.1 y.property.1
  obtain ⟨e,he,h,H,_⟩ := ContractingWith.exists_fixedPoint' hS hf hc hz (edist_ne_top _ _)
  exact ⟨e,h.symm,he.1,he.2,H⟩

theorem fixed_exists (hr : 0 ≤ ρ) (hL : ‖L‖ ≤ K) (hD : ‖D‖ ≤ 1)
    (hp : ‖p‖ ≤ M) (hb : K*M ≤ 1/32) (ap : dagger p = -p)
    (aL : ∀ x, dagger x = -x → dagger (L x) = -L x)
    (aD : ∀ x, dagger x = -x → dagger (D x) = -D x) :
    ∃ e, e = update hr L D p e ∧ ‖e‖ ≤ 2*M ∧ dagger e = -e := by
  obtain ⟨e,h,he,hDg,_⟩ := fixed_iterates hr hL hD hp hb ap aL aD
  exact ⟨e,h,he,hDg⟩

end KAMDrift.MatrixNF


end
end

/- KAMBlocks.Bounds -/
section

/-! Uniqueness, geometric convergence and the second-order displacement. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMInfinite Cay

variable {d : ℕ} {ρ K M : ℝ} {p e e' : W d} {L D : W d →L[ℂ] W d}

theorem fixed_unique (hr : 0 ≤ ρ) (hL : ‖L‖ ≤ K) (hD : ‖D‖ ≤ 1)
    (hp : ‖p‖ ≤ M) (hb : K*M ≤ 1/32) (he : ‖e‖ ≤ 2*M) (he' : ‖e'‖ ≤ 2*M)
    (h : e = update hr L D p e) (h' : e' = update hr L D p e') : e = e' := by
  have H := update_contract hr hL hD hp hb he he'
  rw [← h,← h'] at H
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (e-e')]))

theorem fixed_quadratic (hr : 0 ≤ ρ) (hL : ‖L‖ ≤ K) (hD : ‖D‖ ≤ 1)
    (hp : ‖p‖ ≤ M) (hb : K*M ≤ 1/32) (he : ‖e‖ ≤ 2*M)
    (h : e = update hr L D p e) : ‖e-p‖ ≤ 9*K*M^2 := by
  let y := (2:ℂ)⁻¹ • L e
  have hK := (norm_nonneg _).trans hL
  have hm := (norm_nonneg _).trans hp
  have hy : ‖y‖ ≤ (2*K*M)/2 := by
    unfold y
    rw [half_bound]
    linarith only [(L.le_opNorm _).trans (mul_le_mul hL he (norm_nonneg _) hK)]
  have ho (x : W d) (hx : ‖x‖ ≤ (2*K*M)/2) (w : W d) :
      ‖op hr x w‖ ≤ (3*K*M)*‖w‖ :=
    ((op hr x).le_opNorm w).trans (mul_le_mul_of_nonneg_right
      ((op_bound hr hx (by linarith)).trans_eq (by ring)) (norm_nonneg _))
  have hd : ‖D e‖ ≤ 2*M :=
    ((D.le_opNorm _).trans (mul_le_mul hD he (norm_nonneg _) zero_le_one)).trans_eq (one_mul _)
  have H : e-p = op hr y (D e) - op hr (-y) p := by
    conv_lhs => rw [h]
    unfold update y
    abel
  rw [H]
  exact (norm_sub_le _ _).trans ((add_le_add
    ((ho y hy _).trans (mul_le_mul_of_nonneg_left hd (by positivity)))
    ((ho (-y) (by rwa [norm_neg]) _).trans
      (mul_le_mul_of_nonneg_left hp (by positivity)))).trans_eq (by ring))

theorem picard_bound (hr : 0 ≤ ρ) (hL : ‖L‖ ≤ K) (hD : ‖D‖ ≤ 1)
    (hp : ‖p‖ ≤ M) (hb : K*M ≤ 1/32) (he : ‖e‖ ≤ 2*M)
    (h : e = update hr L D p e) (n : ℕ) :
    let u := (update hr L D p)^[n] 0
    ‖u‖ ≤ 2*M ∧ ‖u-e‖ ≤ (1/4:ℝ)^n*(2*M) := by
  have hm := (norm_nonneg _).trans hp
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,zero_sub,norm_neg,norm_zero,pow_zero,one_mul]
    exact ⟨by positivity,he⟩
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨update_ball hr hL hD hp hb ih.1,?_⟩
    have H := update_contract hr hL hD hp hb ih.1 he
    rw [← h] at H
    rw [pow_succ',mul_assoc]
    exact H.trans (mul_le_mul_of_nonneg_left ih.2 (by norm_num))

end KAMDrift.MatrixNF

end
end

/- KAMUnit.Identities -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {γ τ ρ σ δ r N M K b L t : ℝ}
variable {a a' : ℕ → ℝ} {F X R G Y S : MatrixData d}

namespace Cay
variable {p c x y u v w p' c' x' y' u' v' w' : W d}

variable {A B D P C Z H J : HS}
theorem half_add (A : HS) : (2:ℂ)⁻¹ • (A + A) = A := by
  rw [← two_smul ℂ A,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem right_cancel (hs : ‖A‖ ≤ 1/4) (h : B - mm B A = D - mm D A) : B = D := by
  have he : B-D = mm (B-D) A := by rw [map_sub,sub_apply]; apply sub_eq_iff_eq_add.mpr; exact (sub_eq_iff_eq_add.mp h).trans (by abel)
  have h1 := (mm_bound (B-D) A).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  rw [← he] at h1
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (B-D)]))

theorem left_cancel (hs : ‖A‖ ≤ 1/4) (h : B - mm A B = D - mm A D) : B = D := by
  have he : B-D = mm A (B-D) := by rw [map_sub]; apply sub_eq_iff_eq_add.mpr; exact (sub_eq_iff_eq_add.mp h).trans (by abel)
  have h1 := (mm_bound A (B-D)).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  rw [← he] at h1
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (B-D)]))

theorem other_side (hs : ‖A‖ ≤ 1/4) (h : H = (A + A) + mm H A) :
    H - mm A H = A + A := by
  have h₁ : H - mm H A = A + A := sub_eq_iff_eq_add.mpr h
  apply right_cancel hs
  rw [map_sub,sub_apply,mm_assoc,sub_sub_sub_comm,h₁,← map_sub,h₁]
  simp only [map_add,add_apply]

def action (A B : HS) := mm B A - mm A B + mm A (mm B A)

private theorem left_part (h : H - mm A H = A+A) (P : HS) :
    (P + mm H P) - mm A (P + mm H P) = P + mm A P := by
  have he := congrArg (fun x => mm x P) h
  simp only [map_sub,sub_apply,map_add,add_apply,mm_assoc] at he
  rw [map_add,add_sub_add_comm,he]
  abel

private theorem right_part (h : H - mm H A = A+A) (P : HS) :
    (P + mm P H) - mm (P + mm P H) A = P + mm P A := by
  have he := congrArg (mm P) h
  simp only [map_sub,map_add] at he
  rw [map_add,add_apply,mm_assoc,add_sub_add_comm,he]
  abel


def sand (A Z : HS) := (Z-mm Z A)-mm A (Z-mm Z A)

private theorem sand_sub (A Z J : HS) : sand A (Z-J) = sand A Z - sand A J := by
  simp only [sand,map_sub,sub_apply]
  abel

private theorem sand_right (h : H - mm H A = A+A) (P : HS) :
    sand A (P+mm P H) = P-action (-A) P := by
  rw [sand,right_part h]
  simp only [action,map_neg,neg_apply,map_add,neg_neg]
  abel

private theorem sand_left (h : H - mm A H = A+A) (Z : HS) :
    sand A (Z+mm H Z) = Z - action A Z := by
  have hc (W : HS) : sand A W = (W-mm A W)-mm (W-mm A W) A := by
    simp only [sand,map_sub,sub_apply,mm_assoc]
    abel
  rw [hc,left_part h]
  simp only [action,map_add,add_apply,mm_assoc]
  abel

private theorem sand_deriv (h : H - mm A H = A+A)
    (hd : D = Z + mm D A + mm H ((2:ℂ)⁻¹ • Z)) : sand A D = Z := by
  have he := congrArg (fun u => mm u ((2:ℂ)⁻¹ • Z)) h
  simp only [map_sub,sub_apply,map_add,add_apply,mm_assoc,← map_add (mm A),← smul_add,half_add] at he
  rw [sand,show D-mm D A = Z + mm H ((2:ℂ)⁻¹ • Z) by
    apply sub_eq_iff_eq_add.mpr; exact hd.trans (by abel),map_add,add_sub_add_comm,he]
  abel



theorem algebra (P C B R H X D : HS) (hs : ‖X‖ ≤ 1/4)
    (hh : H = X + mm H ((2:ℂ)⁻¹ • X))
    (hd : D = C-B + mm D ((2:ℂ)⁻¹ • X) + mm H ((2:ℂ)⁻¹ • (C-B)))
    (hb : R-action ((2:ℂ)⁻¹ • X) R = P-C + action ((2:ℂ)⁻¹ • X) B -
      action (-((2:ℂ)⁻¹ • X)) P) :
    D = P + mm P H - (B+R) - mm H (B+R) := by
  let A := (2:ℂ)⁻¹ • X
  have ha : A+A = X := by unfold A; rw [← smul_add, half_add]
  have hsize : ‖A‖ ≤ 1/4 := by unfold A; rw [half_bound]; linarith
  have he : H = A+A+mm H A := by rw [ha]; exact hh
  have h1 := sub_eq_iff_eq_add.mpr he
  have h2 := other_side hsize he
  rw [sub_sub]
  apply right_cancel hsize
  apply left_cancel hsize
  change sand A D = sand A (P + mm P H - ((B+R) + mm H (B+R)))
  rw [sand_deriv h2 hd,sand_sub,sand_left h2,sand_right h1,
    show action A (B+R) = action A B + action A R by
      simp only [action,map_add,add_apply]; abel,
    show B+R-(action A B+action A R) = B-action A B + (R-action A R) by abel,
    show R - action A R = P-C+action A B-action (-A) P from hb]
  abel


end Cay
end KAMDrift

end
end

/- KAMUnit.Balance -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {γ τ ρ σ δ r N M K b L t : ℝ}
variable {a a' : ℕ → ℝ} {F X R G Y S : MatrixData d}

namespace Cay
variable {p c x y u v w p' c' x' y' u' v' w' : W d}

private theorem joint (hr : 0 ≤ ρ) {D J : ℝ}
    (hy : ‖y‖ ≤ b/2) (hv : ‖v‖ ≤ b/2) (hb : b ≤ 1/4)
    (hd : ‖y-v‖ ≤ b*L/2) (hw : ‖w'‖ ≤ D) (h : ‖w-w'‖ ≤ J) :
    ‖op hr y w - op hr v w'‖ ≤ 3*b/2*J + 3*(b*L/2)*D := by
  have h1 := op_bound hr hy hb
  have h2 := (op_change hr (y:=y) (v:=v) (by linarith) (by linarith)).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num))
  rw [show op hr y w - op hr v w' = op hr y (w-w') + (op hr y - op hr v) w' by
    rw [map_sub,sub_apply]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    (((op hr y).le_opNorm _).trans (mul_le_mul h1 h (norm_nonneg _) ((norm_nonneg _).trans h1)))
    (((op hr y - op hr v).le_opNorm _).trans
      (mul_le_mul h2 hw (norm_nonneg _) ((norm_nonneg _).trans h2))))

theorem balance_lip (hr : 0 ≤ ρ) (h : Balance hr p c w y u) (h' : Balance hr p' c' w' v u')
    (hy : ‖y‖ ≤ b/2) (hv : ‖v‖ ≤ b/2) (hb : b ≤ 1/4)
    (hd : ‖y-v‖ ≤ b*L/2) (hp : ‖p'‖ ≤ M) (hc : ‖c'‖ ≤ M) (hu : ‖u'‖ ≤ 4*M)
    (hp' : ‖p-p'‖ ≤ M*L) (hc' : ‖c-c'‖ ≤ M*L) (hw : ‖w-w'‖ ≤ t*M*L) :
    ‖u-u'‖ ≤ (2*t*M+24*b*M)*L := by
  have h₁ := joint hr hy hv hb hd hc hc'
  have h₂ := joint (y:=-y) (v:=-v) hr (by rwa [norm_neg]) (by rwa [norm_neg]) hb
    (show ‖-y - -v‖ ≤ b*L/2 by rw [neg_sub_neg,norm_sub_rev]; exact hd) hp hp'
  have h₃ := joint hr hy hv hb hd hu (le_refl ‖u-u'‖)
  have he : u-u' = w-w' + (op hr y c - op hr v c') - (op hr (-y) p - op hr (-v) p') +
      (op hr y u - op hr v u') := by
    unfold Balance at h h'
    conv_lhs => lhs; rw [sub_eq_iff_eq_add.mp h]
    conv_lhs => rhs; rw [sub_eq_iff_eq_add.mp h']
    abel
  have hi : ‖u-u'‖ ≤ t*M*L + (3*b/2*(M*L)+3*(b*L/2)*M) +
      (3*b/2*(M*L)+3*(b*L/2)*M) + (3*b/2*‖u-u'‖+3*(b*L/2)*(4*M)) := by
    conv_lhs => rw [he]
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hw h₁)) h₂)) h₃)
  linarith only [hi, mul_le_mul_of_nonneg_right
    (by linarith : 3*b/2 ≤ 1/2) (norm_nonneg (u-u'))]

/-- Unique actual gauge increment, defined without any Fourier truncation. -/
theorem solve_inc (hr : 0 ≤ ρ) (hx : ‖x‖ ≤ b) (hb : b ≤ 1/4) :
    ∃ u, u = x + conv hr u ((2:ℂ)⁻¹ • x) ∧ ‖u‖ ≤ 2*b := by
  let y := (2:ℂ)⁻¹ • x
  have hy : ‖y‖ ≤ 1/2 := by unfold y; rw [half_bound]; linarith
  have hs : ‖(conv hr).flip y‖ ≤ 1/2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) ?_
    intro v
    exact (conv_bound hr v y).trans
      ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (mul_comm _ _))
  obtain ⟨Q,hQ,hI⟩ := small_inverse _ hs
  exact ⟨Q x, sub_eq_iff_eq_add.mp (hI x).2,
    (Q.le_opNorm _).trans (mul_le_mul hQ hx (norm_nonneg _) zero_le_two)⟩

end Cay
end KAMDrift

end
end

/- KAMUnit.Certificate -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {γ τ ρ σ δ r N M K b L t : ℝ}
variable {a a' : ℕ → ℝ} {F X R G Y S : MatrixData d}

namespace Cay
variable {p c x y u v w p' c' x' y' u' v' w' : W d}

structure Correction (r N : ℝ) (a : ℕ → ℝ) (F X R : MatrixData d) : Prop where
  pos : 0 ≤ r
  input : Wiener r F
  gauge : Wiener r X
  output : Wiener r R
  equation : Balance pos (encode input) (lp.single 1 (0:Mode d) (block (diff a) F))
    (encode (input.sub (cut_wiener N input).1)) ((2:ℂ)⁻¹ • encode gauge) (encode output)

private theorem recover_encode (ρ : ℝ) (y : W d) :
    encode (raw_wiener ρ y) = y := by
  apply lp.ext
  funext k
  have h : (stripWeight ρ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  exact smul_inv_smul₀ h (y k)

theorem Correction.obtain (hr : 0 ≤ ρ) (hf : Wiener ρ F) (hx : Wiener ρ X)
    (hF : size ρ F ≤ M) (hX : size ρ X ≤ K*M) (hs : K*M ≤ 1/4)
    (he : size ρ (F - cut N F) ≤ t*M) (a : ℕ → ℝ) :
    ∃ R, Correction ρ N a F X R ∧ size ρ R ≤ 2*t*M + 6*(K*M)*M := by
  let c : W d := lp.single 1 (0 : Mode d) (block (diff a) F)
  have h₁ : ‖encode hf‖ ≤ M := (norm_encode hf).trans_le hF
  have h₂ : ‖encode hx‖ ≤ K*M := (norm_encode hx).trans_le hX
  have h₃ : ‖c‖ ≤ M := (lp.norm_single zero_lt_one _ _).trans_le
    ((norm_block_le _ hf).trans hF)
  have h₄ : ‖encode (hf.sub (cut_wiener N hf).1)‖ ≤ t*M := (norm_encode _).trans_le he
  have hy : ‖(2:ℂ)⁻¹ • encode hx‖ ≤ K*M/2 := by rw [half_bound]; gcongr
  obtain ⟨y,hEq,hy'⟩ := solve_balance hr h₁ h₃ h₄ hy hs
  refine ⟨raw ρ y,⟨hr,hf,hx,raw_wiener _ _,?_⟩,(raw_size _ _).trans_le hy'⟩
  rw [recover_encode]
  exact hEq

theorem Correction.retain (h : Correction ρ N a F X R) (hf : Anti F) (hx : Anti X)
    (hX : size ρ X ≤ 1/4) : Anti R := by
  have hy : dagger ((2:ℂ)⁻¹ • encode h.gauge) = -((2:ℂ)⁻¹ • encode h.gauge) := by
    rw [dagger_half,hx.encode_skew,smul_neg]
  have hh := h.equation.skew (hf.encode_skew h.input) (hf.block_skew a) (hf.tail_skew N h.input)
    hy (by rw [half_bound,norm_encode]) hX
  simpa only [raw_encode] using anti_raw ρ hh

private theorem eval_data_Certificate {z : Point d} (hz : z ∈ strip d ρ) (hf : Wiener ρ F) :
    evalW hz (encode hf) = synth F z := by rw [evalW_apply,raw_encode]

theorem Correction.identity (h : Correction ρ N a F X R) {z : Point d}
    (hz : z ∈ strip d ρ) :
    synth R z - action ((2:ℂ)⁻¹ • synth X z) (synth R z) =
    synth F z - synth (cut N F) z + action ((2:ℂ)⁻¹ • synth X z) (block (diff a) F) -
    action (-((2:ℂ)⁻¹ • synth X z)) (synth F z) := by
  let c : W d := lp.single 1 (0 : Mode d) (block (diff a) F)
  have hc : evalW hz c = block (diff a) F := by
    simpa [c,stripWeight,length₁,plane,phase_apply] using
      evalW_single hz (0 : Mode d) (block (diff a) F)
  have hsub : evalW hz (encode (h.input.sub (cut_wiener N h.input).1)) =
      synth F z - synth (cut N F) z := by
    rw [eval_data_Certificate,h.input.synth_sub (cut_wiener N h.input).1 hz]
  have hmul (x y : W d) : evalW hz (conv h.pos x y) = mm (evalW hz x) (evalW hz y) :=
    conv_synth h.pos x y hz
  have hop (x y : W d) : evalW hz (op h.pos x y) = action (evalW hz x) (evalW hz y) := by
    rw [op_apply,map_add,map_sub,map_smul,map_add,hmul,hmul,hmul,hmul,hmul,hmul,mm_assoc,half_add]
    rfl
  have he := congrArg (evalW hz) h.equation
  rw [map_sub,map_sub,map_add,hop,hop,hop,hsub,map_neg,map_smul,eval_data_Certificate,eval_data_Certificate,
    eval_data_Certificate,show evalW hz (lp.single 1 (0 : Mode d) (block (diff a) F)) = _ from hc] at he
  exact he

end Cay
end KAMDrift

end
end

/- KAMUnit.Gauge -/
section

/-! Realize the Cayley increment in the weighted Wiener space. The pointwise
bounds below compare solutions even when the strip widths differ. -/

noncomputable section
namespace KAMDrift.Cay
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ}

/-- The actual increment in the change of variables `I + gauge r X`.
Off the admissible set of inputs we use zero. -/
def gauge (r : ℝ) (X : MatrixData d) : Point d → HS := by
  classical
  exact if h : 0 ≤ r ∧ Wiener r X ∧ size r X ≤ 1/4 then
    synth (raw r (solve_inc h.1 (norm_encode h.2.1).le h.2.2).choose)
  else 0

theorem gauge_spec {r : ℝ} {X : MatrixData d} (hr : 0 ≤ r) (hx : Wiener r X)
    (hs : size r X ≤ 1/4) :
    (∀ t : ℝ, 0 < t → t < r → DifferentiableOn ℂ (gauge r X) (strip d t)) ∧
    ∀ z ∈ strip d r, gauge r X z = synth X z +
      mm (gauge r X z) ((2:ℂ)⁻¹ • synth X z) := by
  have h : 0 ≤ r ∧ Wiener r X ∧ size r X ≤ 1/4 := ⟨hr,hx,hs⟩
  rw [gauge,dif_pos h]
  let u := (solve_inc hr (norm_encode hx).le hs).choose
  constructor
  · intro t _ ht z hz
    have hz' : z ∈ strip d (r-(r-t)) := by rwa [sub_sub_cancel]
    exact ((raw_wiener r u).derivative (sub_pos.mpr ht) hz').differentiableAt.differentiableWithinAt
  · intro z hz
    have hmul (x y : W d) : evalW hz (conv hr x y) = mm (evalW hz x) (evalW hz y) :=
      conv_synth hr x y hz
    have he := congrArg (evalW hz) (solve_inc hr (norm_encode hx).le hs).choose_spec.1
    rw [map_add,hmul,map_smul,evalW_apply hz (encode hx),raw_encode] at he
    exact he

theorem gauge_bound {H X : HS} (he : H = X + mm H ((2:ℂ)⁻¹ • X))
    (hs : ‖X‖ ≤ 1/4) : ‖H‖ ≤ 2 * ‖X‖ := by
  have h : ‖H‖ ≤ ‖X‖ + ‖H‖ * (‖X‖/2) := by
    conv_lhs => rw [he]
    rw [← half_bound X]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (mm_bound _ _))
  linarith only [h, mul_le_mul_of_nonneg_left (by linarith : ‖X‖/2 ≤ 1/2) (norm_nonneg H)]

theorem gauge_distance {H X U Y : HS} (he : H = X + mm H ((2:ℂ)⁻¹ • X))
    (he' : U = Y + mm U ((2:ℂ)⁻¹ • Y)) (hs : ‖X‖ ≤ 1/4) (hs' : ‖Y‖ ≤ 1/4) :
    ‖H-U‖ ≤ 4*‖X-Y‖ := by
  have hu : ‖U‖ ≤ 1/2 := by linarith [gauge_bound he' hs']
  have eq : H-U = X-Y + mm (H-U) ((2:ℂ)⁻¹ • X) + mm U ((2:ℂ)⁻¹ • (X-Y)) := by
    rw [map_sub,sub_apply,smul_sub,map_sub]
    linear_combination (norm := abel) he - he'
  have h : ‖H-U‖ ≤ ‖X-Y‖ + ‖H-U‖ * (‖X‖/2) + ‖U‖ * (‖X-Y‖/2) := by
    conv_lhs => rw [eq]
    rw [← half_bound X, ← half_bound (X-Y)]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl (mm_bound _ _))) (mm_bound _ _))
  linarith only [h, mul_le_mul_of_nonneg_left (by linarith : ‖X‖/2 ≤ 1/2) (norm_nonneg (H-U)),
    mul_le_mul_of_nonneg_right hu (div_nonneg (norm_nonneg (X-Y)) zero_le_two), norm_nonneg (X-Y)]

end KAMDrift.Cay

end
end
