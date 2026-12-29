import Base32.Part11

/- KAMIter.PatternFixed -/
section

/-! Stability of the joint support under the nonlinear Picard map,
including all bracket products and convergence in the weighted norm. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology

variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ}
variable {ρ r M g : ℝ} {F : MatrixData d} {P : Mode d → ℕ × ℕ → Prop}

variable {x y e : W d}


namespace Pattern

theorem input (hs : Pattern P F) (hf : Wiener ρ F) : Pattern P (encode hf) := by
  intro k i hne
  apply hs
  intro h
  apply hne
  change (stripWeight ρ k : ℂ) * F k i = 0
  rw [h,mul_zero]

theorem vanish (h : Pattern P x) {k : Mode d} {i : Pair} (hp : ¬ P k i) : x k i = 0 :=
  not_not.mp (mt (h _ _) hp)

theorem sum (hx : Pattern P x) (hy : Pattern P y) : Pattern P (x+y : W d) := by
  intro k i hne
  by_contra hp
  apply hne
  simp [hx.vanish hp,hy.vanish hp]

theorem neg (hx : Pattern P x) : Pattern P (-x : W d) := by
  intro k i hne
  by_contra hp
  apply hne
  simp [hx.vanish hp]

theorem sub (hx : Pattern P x) (hy : Pattern P y) : Pattern P (x-y : W d) := by
  rw [sub_eq_add_neg]
  exact hx.sum hy.neg

theorem scale (hx : Pattern P x) (c : ℂ) : Pattern P (c • x : W d) := by
  intro k i hne
  by_contra hp
  apply hne
  simp [hx.vanish hp]

theorem project (hx : Pattern P x) (a : ℕ → ℝ) : Pattern P (proj d a x) := by
  intro k i hne
  by_contra hp
  apply hne
  rw [proj_apply,hx.vanish hp,ite_self]

theorem bracket (hpath : ∀ k l i j n, P k (i,j) → P l (j,n) → P (k+l) (i,n))
    (hr : 0 ≤ ρ) (hx : Pattern P x) (hy : Pattern P y) : Pattern P (op hr x y) := by
  have mul {u v : W d} (hu : Pattern P u) (hv : Pattern P v) : Pattern P (conv hr u v) :=
    conv_support hr P hpath hu hv
  rw [op_apply]
  exact ((mul hy hx).sub (mul hx hy)).sum
    (((mul (mul hx hy) hx).sum (mul hx (mul hy hx))).scale _)

theorem limit {f : ℕ → W d} (h : Tendsto f atTop (𝓝 e))
    (hs : ∀ n, Pattern P (f n)) : Pattern P e := by
  intro k i hne
  by_contra hp
  let E : W d →L[ℂ] ℂ := (atSite i).comp (lp.evalCLM ℂ _ _ k)
  have he : E ∘ f = fun _ => 0 := by
    funext n
    exact (hs n).vanish hp
  have hl := (E.continuous.tendsto e).comp h
  rw [he] at hl
  exact hne (tendsto_nhds_unique hl tendsto_const_nhds)

end Pattern

namespace PatternGap

theorem preserve (h : PatternGap P g ω a)
    (hpath : ∀ k l i j n, P k (i,j) → P l (j,n) → P (k+l) (i,n))
    (hr : 0 ≤ ρ) (hx : Pattern P x) (hy : Pattern P y) :
    Pattern P (update hr h.inverse (proj d a) x y) := by
  have hw := (h.supported y).scale (2:ℂ)⁻¹
  rw [update]
  exact (hx.sum (Pattern.bracket hpath hr hw (hy.project _))).sub
    (Pattern.bracket hpath hr hw.neg hx)

theorem iterates (h : PatternGap P g ω a)
    (hpath : ∀ k l i j n, P k (i,j) → P l (j,n) → P (k+l) (i,n))
    (hr : 0 ≤ ρ) (hx : Pattern P x) (n : ℕ) :
    Pattern P ((update hr h.inverse (proj d a) x)^[n] 0) := by
  induction n with
  | zero =>
    intro k i hne
    exact (hne rfl).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.preserve hpath hr hx ih

theorem fixed (h : PatternGap P g ω a)
    (hpath : ∀ k l i j n, P k (i,j) → P l (j,n) → P (k+l) (i,n))
    (hr : 0 ≤ ρ) (hs : Pattern P F) (hf : Wiener ρ F) (ha : Anti F)
    (hm : size ρ F ≤ M) (hb : g⁻¹*M ≤ 1/32) :
    ∃ e : W d, e = update hr h.inverse (proj d a) (encode hf) e ∧
      ‖e‖ ≤ 2*M ∧ dagger e = -e ∧ Pattern P e ∧ ‖e-encode hf‖ ≤ 9*g⁻¹*M^2 := by
  have hp := (norm_encode hf).trans_le hm
  obtain ⟨e,he,hbe,hsk,ht⟩ := fixed_iterates hr h.bound (proj_norm d a) hp hb
    (ha.encode_skew hf) h.skew (fun _ => proj_skew a)
  exact ⟨e,he,hbe,hsk,Pattern.limit ht (h.iterates hpath hr (hs.input hf)),
    fixed_quadratic hr h.bound (proj_norm d a) hp hb hbe he⟩

end PatternGap
end KAMDrift.MatrixNF

end
end

/- KAMIter.Locked -/
section

/-! Exact analytic reducibility for data on a symmetric joint support.
Only the active entries of this support are subject to a gap condition.
There is no Fourier cutoff or tail error. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology

variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ}
variable {ρ r M g : ℝ} {F : MatrixData d} {P : Mode d → ℕ × ℕ → Prop}


/-- The full fixed point, the generator and the retained block respect
the input pattern. The conjugacy is given by a single Cayley transform. -/
theorem PatternGap.realize (h : PatternGap P g ω a)
    (hpath : ∀ k l i j n, P k (i,j) → P l (j,n) → P (k+l) (i,n))
    (hr : 0 < ρ) (hs : Pattern P F) (hf : Wiener ρ F) (ha : Anti F)
    (hm : size ρ F ≤ M) (hsmall : M ≤ g/32) :
    ∃ (B : HS) (X : MatrixData d), Pattern P X ∧ Wiener ρ X ∧ Anti X ∧
      size ρ X ≤ 2*(g⁻¹*M) ∧ (∀ i, B i ≠ 0 → P 0 i) ∧
      ExactForm ω a F ρ M g B (gauge ρ X) := by
  have hb : g⁻¹*M ≤ 1/32 := (inv_mul_le_iff₀ h.pos).mpr (by linarith)
  obtain ⟨e,he,heB,ht,hpe,hdist⟩ := h.fixed hpath hr.le hs hf ha hm hb
  have first : ‖center a ρ e - block (diff a) F‖ ≤ 9*g⁻¹*M^2 := by
    have h1 := (center_dist a ρ e (encode hf)).trans hdist
    rwa [center,center,raw_encode] at h1
  let X := raw ρ (h.inverse e)
  have hx : Wiener ρ X := raw_wiener _ _
  have ax : Anti X := anti_raw ρ (h.skew _ ht)
  have gen : size ρ X ≤ 2*(g⁻¹*M) := by
    rw [show X = raw ρ (h.inverse e) by rfl,raw_size]
    apply (h.inverse.le_opNorm _).trans
    exact (mul_le_mul h.bound heB (norm_nonneg _) (inv_nonneg.mpr h.pos.le)).trans_eq (by ring)
  have sx : size ρ X ≤ 1/4 := gen.trans (by linarith)
  have hid (z) (hz : z ∈ strip d ρ) :
      let y := (2:ℂ)⁻¹ • synth X z
      synth (raw ρ e) z = synth F z + action y (center a ρ e) - action (-y) (synth F z) := by
    have h1 := congrArg (evalW hz) he
    rw [update,map_sub,map_add,read_op,read_op,map_neg,map_smul,proj_eq a e ρ,read_block,
      read_encode] at h1
    exact h1
  have sg := gauge_spec hr.le hx sx
  have sz (z) (hz : z ∈ strip d ρ) := (hx.norm_synth hz).trans sx
  have close (z) (hz : z ∈ strip d ρ) : ‖gauge ρ X z‖ ≤ 4*(g⁻¹*M) := by
    apply (gauge_bound (sg.2 z hz) (sz z hz)).trans
    linarith [(hx.norm_synth hz).trans gen]
  have hzθ (θ : Frequency d) := (real_lift θ).mem hr
  refine ⟨center a ρ e,X,?_,hx,ax,gen,?_,?_⟩
  · intro k i hne
    by_contra hp
    exact hne (by simp [X,raw,(h.supported e).vanish hp])
  · intro i hne
    by_contra hp
    exact hne (by simp [center,block_apply,raw,hpe.vanish hp])
  apply Form.exact (R:=0)
  refine ⟨hr,le_rfl,hf,ha,hm,fun i j => center_off a ρ e,
    center_skew a ρ ht,(norm_block_le _ (raw_wiener ρ e)).trans
      ((raw_size ρ e).trans_le heB),first,sg.1,close,
    fun θ v => cayley_isometry hx ax θ (hzθ θ) _ (sg.2 _ (hzθ θ)) (sz _ (hzθ θ)) v,
    ?_,?_,?_,?_⟩
  · simp [Wiener]
  · intro k i j
    simp
  · simp [size]
  intro r hr₀ hr'
  have hzr := fun {z} (hz : z ∈ strip d r) => mem_larger hz hr'.le
  have hc := h.recovered hpe hr'
  have cont := (wiener_cont (raw_wiener ρ e) hr').sub
    (continuousOn_const (c := center a ρ e))
  obtain ⟨D,hD,hed⟩ := cayley_covariant hc cont (sg.1 r hr₀ hr')
    (fun z hz => sg.2 z (hzr hz)) (fun z hz => sz _ (hzr hz))
  refine ⟨⟨hD.1,?_⟩,gauge_period _ _,fun z hz => close z (hzr hz),
    fun z hz => invert_gauge ((close z (hzr hz)).trans (by linarith))⟩
  intro z hz i
  have eqn := hid z (hzr hz)
  dsimp only at eqn
  let y := (2:ℂ)⁻¹ • synth X z
  have balance : (0:HS) - action y 0 =
      synth F z - synth (raw ρ e) z + action y (center a ρ e) - action (-y) (synth F z) := by
    rw [show action y 0 = 0 by simp [action],eqn]
    unfold y
    abel
  rw [hD.2 z hz i,algebra (synth F z) (synth (raw ρ e) z) (center a ρ e) 0 _ _ _
    (sz z (hzr hz)) (sg.2 z (hzr hz)) (hed z hz) balance]
  simp only [rhs,show synth (0 : MatrixData d) z = 0 by simp [synth]]

/-- Exact KAM reduction with a gap only along permitted Fourier matrix paths. -/
theorem pattern_kam {P : Mode d → ℕ × ℕ → Prop}
    (hsym : ∀ k i j, P (-k) (j,i) ↔ P k (i,j))
    (hpath : ∀ k l i j n, P k (i,j) → P l (j,n) → P (k+l) (i,n))
    (hgap : ∀ k i j, P k (i,j) → k ≠ 0 ∨ a i ≠ a j → g ≤ |mode k ω + diff a (i,j)|)
    (hg : 0 < g) (hr : 0 < ρ) (hs : Pattern P F) (hf : Wiener ρ F) (ha : Anti F)
    (hm : size ρ F ≤ M) (hsmall : M ≤ g/32) : ∃ B H, ExactForm ω a F ρ M g B H := by
  have h : PatternGap P g ω a := ⟨hg,hsym,hgap⟩
  obtain ⟨B,X,_,_,_,_,_,exactForm⟩ := h.realize hpath hr hs hf ha hm hsmall
  exact ⟨B,gauge ρ X,exactForm⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.LockedModel -/
section

/-! An unbounded spectrum with repeated squares, and a skew-adjoint
weighted shift whose Fourier mode is fixed by its row and column.
The two nonconstant subdiagonals alternate with zero-mode links. -/
noncomputable section
namespace KAMDrift.MatrixNF.LockedShift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {ρ ε : ℝ} {ω : Frequency 2}

def shell (j : ℕ) := (j+1)/3 + j/3

theorem shell_formula (j : ℕ) : shell j = 2*j/3 := by
  unfold shell
  by_cases h : j%3 = 0
  · omega
  by_cases h' : j%3 = 1 <;> omega

def root (j : ℕ) := ((shell j : ℝ) + 1)^2

def label (j : ℕ) : Mode 2 := ![↑((j+1)/3),↑(j/3)]

def allowed (k : Mode 2) (p : ℕ × ℕ) : Prop := k = label p.1 - label p.2

theorem symmetry (k : Mode 2) (i j : ℕ) :
    allowed (-k) (j,i) ↔ allowed k (i,j) := by
  simp only [allowed,neg_eq_iff_eq_neg,neg_sub]

theorem compose (k l : Mode 2) (i j n : ℕ) (h : allowed k (i,j)) (h' : allowed l (j,n)) :
    allowed (k+l) (i,n) := by
  rw [h,h']
  unfold allowed
  abel

private theorem upward (hw : ∀ r, 0 ≤ ω r) {i j : ℕ} (h : shell j < shell i) :
    1 ≤ mode (label i - label j) ω + diff root (i,j) := by
  have h0 : (0:ℤ) ≤ label i 0 - label j 0 := by
    simp [label]
    unfold shell at h
    omega
  have h1 : (0:ℤ) ≤ label i 1 - label j 1 := by
    simp [label]
    unfold shell at h
    omega
  have hm : 0 ≤ mode (label i - label j) ω := by
    rw [mode,Fin.sum_univ_two]
    rw [Pi.sub_apply,Pi.sub_apply]
    exact add_nonneg (mul_nonneg (by exact_mod_cast h0) (hw 0))
      (mul_nonneg (by exact_mod_cast h1) (hw 1))
  have ha : (shell j:ℝ)+1 ≤ shell i := by exact_mod_cast h
  have hb : ((shell j:ℝ)+1+1)^2 ≤ ((shell i:ℝ)+1)^2 := by gcongr
  simp only [diff,root]
  linarith [Nat.cast_nonneg (α:=ℝ) (shell j)]

theorem gap (hw : ∀ r, 0 ≤ ω r) (k : Mode 2) (i j : ℕ)
    (hk : allowed k (i,j)) (hn : k ≠ 0 ∨ root i ≠ root j) :
    1 ≤ |mode k ω + diff root (i,j)| := by
  rw [hk] at hn ⊢
  rcases lt_trichotomy (shell j) (shell i) with h|h|h
  · exact (upward hw h).trans (le_abs_self _)
  · have he : label i = label j := by
      unfold shell at h
      funext r
      rcases le_total i j with hle|hle
      · fin_cases r <;> simp [label] <;> omega
      fin_cases r <;> simp [label] <;> omega
    simp [he,root,h] at hn
  have hm : mode (label i - label j) ω = -mode (label j - label i) ω := by
    simp [mode]
    ring
  apply le_trans (upward hw h)
  rw [hm,diff,diff]
  exact le_trans (by linarith : mode (label j - label i) ω + (root j - root i) ≤
    -(-mode (label j - label i) ω + (root i - root j))) (neg_le_abs _)

def east : Mode 2 := ![1,0]
def north : Mode 2 := ![0,1]

def modes : Finset (Mode 2) := {0,east,north,-east,-north}

theorem increment (j : ℕ) :
    label (j+1) - label j = if j%3 = 0 then 0 else if j%3 = 1 then east else north := by
  funext r
  split_ifs <;> fin_cases r <;> simp [label,east,north] <;> omega

private theorem edge (j : ℕ) : label (j+1) - label j ∈ modes ∧ label j - label (j+1) ∈ modes := by
  rw [← neg_sub (label (j+1)) (label j),increment]
  split_ifs <;> simp [modes]

def base (ε : ℝ) : HS := (ε : ℂ) • (shiftHS - star (transHS shiftHS))

def forcing (ε : ℝ) : MatrixData 2 := fun k =>
  ⟨fun i => if k = label i.1 - label i.2 then base ε i else 0,by
    apply (lp.memℓp (base ε)).mono'
    intro i
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _⟩

theorem forcing_apply (ε : ℝ) (k : Mode 2) (i j : ℕ) :
    forcing ε k (i,j) = if k = label i - label j then base ε (i,j) else 0 := rfl

theorem pattern (ε : ℝ) : Pattern allowed (forcing ε) := by
  rintro k ⟨i,j⟩ he
  by_contra hh
  exact he (if_neg hh)

theorem anti (ε : ℝ) : Anti (forcing ε) := by
  intro k i j
  simp only [forcing_apply,neg_eq_iff_eq_neg,neg_sub]
  split
  · simp only [base,lp.coeFn_smul,Pi.smul_apply,star_smul,lp.coeFn_sub,Pi.sub_apply,
      lp.star_apply,transHS_apply,star_sub,star_star,show star (ε:ℂ) = ε by simp,
      ← smul_neg,neg_sub]
  simp

theorem outside (ε : ℝ) (k : Mode 2) (hk : k ∉ modes) : forcing ε k = 0 := by
  apply lp.ext
  funext ⟨i,j⟩
  rw [forcing_apply]
  split
  · rename_i h
    subst k
    have hi : i ≠ j+1 := by rintro rfl; exact hk (edge j).1
    have hj : j ≠ i+1 := by rintro rfl; exact hk (edge i).2
    simp only [base,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sub,Pi.sub_apply,lp.star_apply,
      transHS_apply,shiftHS_zero hi,shiftHS_zero hj,star_zero,sub_zero,smul_zero]
    rfl
  rfl

theorem wiener (ε ρ : ℝ) : Wiener ρ (forcing ε) := by
  apply summable_of_ne_finset_zero (s:=modes)
  intro k hk
  simp [outside ε k hk]

def mass (ρ ε : ℝ) := 16 * Real.exp ρ * ε

private theorem count : modes.card ≤ 5 := by
  unfold modes
  iterate 4
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
  simp

private theorem weight (hr : 0 < ρ) (k : Mode 2) (hk : k ∈ modes) :
    stripWeight ρ k ≤ Real.exp ρ := by
  simp only [modes,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl <;>
    simp [stripWeight,length₁,east,north,Real.one_le_exp_iff,hr.le]

private theorem norm_mode (he : 0 < ε) (k : Mode 2) : ‖forcing ε k‖ ≤ ε * (8/3) := by
  have hh : ‖forcing ε k‖ ≤ ‖base ε‖ := by
    apply lp.norm_mono (by norm_num)
    rintro ⟨i,j⟩
    rw [forcing_apply]
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _
  apply hh.trans
  rw [base,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  apply mul_le_mul_of_nonneg_left _ he.le
  apply (norm_sub_le _ _).trans
  rw [norm_star,transHS_norm]
  linarith [shiftHS_norm_le]

theorem size_bound (hr : 0 < ρ) (he : 0 < ε) :
    size ρ (forcing ε) ≤ mass ρ ε := by
  rw [size,tsum_eq_sum (s:=modes) (fun k hk => by simp [outside ε k hk])]
  apply (Finset.sum_le_sum (fun k hk =>
    mul_le_mul (weight hr k hk) (norm_mode he k) (norm_nonneg _) (Real.exp_pos _).le)).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (show (modes.card:ℝ) ≤ 5 by exact_mod_cast count)
    (by positivity : 0 ≤ Real.exp ρ*(ε*(8/3)))).trans
  unfold mass
  linarith [mul_pos (Real.exp_pos ρ) he]

theorem entry (ε : ℝ) (z : Point 2) (i j : ℕ) :
    synth (forcing ε) z (i,j) = plane (label i - label j) z * base ε (i,j) := by
  have hs : Summable (fun k => plane k z • forcing ε k) := by
    apply summable_of_ne_finset_zero (s:=modes)
    intro k hk
    simp [outside ε k hk]
  change atSite (i,j) (∑' k, plane k z • forcing ε k) = _
  rw [ContinuousLinearMap.map_tsum _ hs,tsum_eq_single (label i-label j)]
  · change (plane _ z • forcing ε _) (i,j) = _
    rw [lp.coeFn_smul,Pi.smul_apply,forcing_apply,if_pos rfl,smul_eq_mul]
  intro k hk
  change (plane k z • forcing ε k) (i,j) = _
  rw [lp.coeFn_smul,Pi.smul_apply,forcing_apply,if_neg hk,smul_zero]

theorem subdiagonal (ε : ℝ) (z : Point 2) (j : ℕ) :
    synth (forcing ε) z (j+1,j) = plane (label (j+1)-label j) z * ((ε:ℂ) * shiftHS (j+1,j)) := by
  rw [entry]
  simp only [base,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_sub,Pi.sub_apply,
    lp.star_apply,transHS_apply,shiftHS_zero (show j ≠ j+1+1 by omega),star_zero,sub_zero]

theorem connected (he : 0 < ε) (z : Point 2) (j : ℕ) : synth (forcing ε) z (j+1,j) ≠ 0 := by
  rw [subdiagonal]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr he.ne') (shiftHS_ne j))

private theorem independent_LockedModel {A : HS} (hn : ∀ j, A (j+1,j) ≠ 0)
    (hz : ∀ i j : ℕ, i < j → A (j+1,i) = 0) : IndependentColumns A := by
  unfold IndependentColumns
  rw [linearIndependent_iff']
  intro s g hs i hi
  by_contra hg
  let t := s.filter (fun j => g j ≠ 0)
  have ht : t.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hg⟩⟩
  let j := t.max' ht
  have hj : j ∈ t := Finset.max'_mem t ht
  obtain ⟨hjs,hgj⟩ := Finset.mem_filter.mp hj
  have h := congrArg (atSite (j+1)) hs
  rw [map_sum,map_zero,Finset.sum_eq_single_of_mem j hjs] at h
  · rw [map_smul,smul_eq_mul] at h
    change g j * mv A (lp.single 2 j (1 : ℂ)) (j+1) = 0 at h
    rw [mv_single,mul_one] at h
    exact mul_ne_zero hgj (hn j) h
  · intro b hb hbj
    rw [map_smul,smul_eq_mul]
    by_cases hgb : g b = 0
    · exact mul_eq_zero_of_left hgb _
    have hbt : b ∈ t := Finset.mem_filter.mpr ⟨hb,hgb⟩
    have hlt : b < j := lt_of_le_of_ne (Finset.le_max' t b hbt) hbj
    change g b * mv A (lp.single 2 b (1 : ℂ)) (j+1) = 0
    rw [mv_single,hz b j hlt,zero_mul,mul_zero]


theorem rank (he : 0 < ε) (z : Point 2) :
    ¬ Module.Finite ℂ (LinearMap.range (mv (synth (forcing ε) z)).toLinearMap) := by
  apply IndependentColumns.infinite_rank
  apply independent_LockedModel (connected he z)
  intro i j hij
  rw [entry]
  simp only [base,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sub,Pi.sub_apply,lp.star_apply,
    transHS_apply,shiftHS_zero (show j+1 ≠ i+1 by omega),shiftHS_zero (show i ≠ j+1+1 by omega),
    star_zero,sub_zero,smul_zero,mul_zero]

private theorem axis_entry (ε : ℝ) (θ : Frequency 2) (r : Fin 2) :
    synth (forcing ε) (lift θ) (r.val+2,r.val+1) =
    Complex.exp (θ r * Complex.I) * ((ε:ℂ) * shiftHS (r.val+2,r.val+1)) := by
  rw [subdiagonal,increment]
  fin_cases r <;> norm_num [plane,phase_lift,symbol,mode,east,north,mul_comm]

theorem changes (he : 0 < ε) (θ : Frequency 2) (r : Fin 2) :
    synth (forcing ε) (lift θ) ≠ synth (forcing ε) (lift (θ + Pi.single r Real.pi)) := by
  intro h
  have hh := congrArg (fun X : HS => X (r.val+2,r.val+1)) h
  dsimp only at hh
  rw [axis_entry,axis_entry] at hh
  have hm : (ε:ℂ) * shiftHS (r.val+2,r.val+1) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr he.ne') (shiftHS_ne _)
  have hs := mul_right_cancel₀ hm hh
  simp [add_mul,Complex.exp_add,Complex.exp_pi_mul_I] at hs
  exact Complex.exp_ne_zero _ (neg_eq_self.mp hs.symm)

theorem retained_entry (ε : ℝ) : forcing ε 0 (0,1) = -((ε/2 : ℝ) : ℂ) := by
  have he : (0:Mode 2) = label 0 - label 1 := by
    rw [show label 0 = label 1 by rfl,sub_self]
  have hs : shiftHS (1,0) = denseHS (1,0) := by
    change (if (1:ℕ) = 0+1 then (if (0:ℕ)%2 = 0 then (1:ℂ) else Complex.I) * denseHS (1,0)
      else 0) = _
    simp
  rw [forcing_apply,if_pos he]
  simp only [base,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_sub,Pi.sub_apply,lp.star_apply,
    transHS_apply,shiftHS_zero (show (0:ℕ) ≠ 1+1 by omega),hs,denseHS_entry]
  norm_num
  ring

def limit (ρ : ℝ) := 1 / (16384 * (Real.exp ρ)^2)

theorem limit_pos (ρ : ℝ) : 0 < limit ρ := by unfold limit; positivity

theorem budget (hr : 0 < ρ) (he : 0 < ε) (hs : ε ≤ limit ρ) :
    mass ρ ε ≤ 1/32 ∧ 9 * (mass ρ ε)^2 < ε/4 := by
  rw [limit,le_div_iff₀ (by positivity)] at hs
  have h1 : 1 ≤ Real.exp ρ := Real.one_le_exp_iff.mpr hr.le
  have h2 : Real.exp ρ ≤ Real.exp ρ ^ 2 := by nlinarith
  unfold mass
  constructor
  · linarith [mul_le_mul_of_nonneg_left h2 he.le]
  linarith [mul_le_mul_of_nonneg_right hs he.le]

theorem retained {B : HS} {H : Point 2 → HS}
    (h : ExactForm ω root (forcing ε) ρ (mass ρ ε) 1 B H)
    (he : 0 < ε) (hs : 9 * (mass ρ ε)^2 < ε/4) :
    ε/4 < ‖B (0,1)‖ ∧ B (0,1) ≠ 0 := by
  have heq : root 0 = root 1 := by rfl
  have hx := (small_coord (B - block (diff root) (forcing ε)) (0,1)).trans h.expansion
  rw [lp.coeFn_sub,Pi.sub_apply,block_apply,if_pos (show diff root (0,1) = 0 from sub_eq_zero.mpr heq),
    retained_entry,inv_one, mul_one] at hx
  have hh := norm_le_norm_sub_add (-((ε/2:ℝ):ℂ)) (B (0,1))
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos he),norm_sub_rev] at hh
  have hm : ε/4 < ‖B (0,1)‖ := by linarith
  exact ⟨hm,norm_pos_iff.mp (lt_trans (by positivity) hm)⟩


/-- The spectrum is unbounded, with infinitely many repeated roots. -/
theorem root_pairs (m : ℕ) : root (3*m) = root (3*m+1) ∧ (m:ℝ) ≤ root (3*m) := by
  have hf : shell (3*m) = 2*m := by unfold shell; omega
  have hf' : shell (3*m+1) = 2*m := by unfold shell; omega
  simp only [root,hf,hf',true_and]
  push_cast
  nlinarith

/-- Unmodified exact reducibility with a non-scalar retained block.
There are no small-divisor exclusions in the entire closed positive quadrant. -/
theorem locked_model (hw : ∀ r, 0 ≤ ω r) (hr : 0 < ρ) (he : 0 < ε) (hs : ε ≤ limit ρ) :
    (∀ z, ¬ Module.Finite ℂ (LinearMap.range (mv (synth (forcing ε) z)).toLinearMap)) ∧
    (∀ z j, synth (forcing ε) z (j+1,j) ≠ 0) ∧
    (∀ θ r, synth (forcing ε) (lift θ) ≠ synth (forcing ε) (lift (θ + Pi.single r Real.pi))) ∧
    ∃ B H, ExactForm ω root (forcing ε) ρ (mass ρ ε) 1 B H ∧
      root 0 = root 1 ∧ ε/4 < ‖B (0,1)‖ ∧ B (0,1) ≠ 0 := by
  obtain ⟨hm,hb⟩ := budget hr he hs
  obtain ⟨B,H,h⟩ := pattern_kam symmetry compose (gap hw) zero_lt_one hr
    (pattern ε) (wiener ε ρ) (anti ε) (size_bound hr he) hm
  exact ⟨rank he,connected he,changes he,B,H,h,rfl,retained h he hb⟩

/-- A period forces both coordinate phases to wind by integer multiples of 2π. -/
theorem winding (he : 0 < ε) (θ : Frequency 2) {T : ℝ}
    (hp : Function.Periodic (fun t : ℝ => synth (forcing ε) (lift (θ + t • ω))) T)
    (r : Fin 2) : ∃ n : ℤ, T * ω r = (n:ℝ) * (2*Real.pi) := by
  have hh := congrArg (fun X : HS => X (r.val+2,r.val+1)) (hp 0)
  dsimp only at hh
  rw [axis_entry,axis_entry] at hh
  have hm : (ε:ℂ) * shiftHS (r.val+2,r.val+1) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr he.ne') (shiftHS_ne _)
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_right_cancel₀ hm hh)
  refine ⟨n,?_⟩
  have hi := congrArg Complex.im hn
  simp [Complex.mul_im,Complex.mul_re] at hi
  linarith


private theorem square_descent (m n : ℤ) (h : 2*m^2 = n^2) : m = 0 := by
  by_contra hne
  have hn : Even n := (Int.even_pow.mp (show Even (n^2) by rw [← h]; exact ⟨m^2,by ring⟩)).1
  obtain ⟨y,hy⟩ := hn
  have hm2 : m^2 = 2*y^2 := by rw [hy] at h; linarith
  have hm : Even m := (Int.even_pow.mp (show Even (m^2) by rw [hm2]; exact ⟨y^2,by ring⟩)).1
  obtain ⟨x,hx⟩ := hm
  have he : 2*x^2 = y^2 := by rw [hx] at hm2; linarith
  have hx0 := square_descent x y he
  omega
termination_by m.natAbs
decreasing_by omega

def exampleFrequency : Frequency 2 := ![1, Real.sqrt 2]

theorem example_nonnegative (r : Fin 2) : 0 ≤ exampleFrequency r := by
  fin_cases r <;> simp [exampleFrequency]

theorem no_period (he : 0 < ε) (θ : Frequency 2) {T : ℝ} (ht : T ≠ 0) :
    ¬ Function.Periodic (fun t : ℝ => synth (forcing ε) (lift (θ + t • exampleFrequency))) T := by
  intro hp
  obtain ⟨m,hm⟩ := winding he θ hp 0
  obtain ⟨n,hn⟩ := winding he θ hp 1
  simp only [exampleFrequency,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one] at hm hn
  rw [hm,mul_right_comm] at hn
  have h := mul_right_cancel₀ (show (2:ℝ)*Real.pi ≠ 0 by positivity) hn
  have hs := congrArg (fun x : ℝ => x^2) h
  rw [mul_pow,Real.sq_sqrt (by norm_num),mul_comm] at hs
  have hz : m = 0 := square_descent m n (by exact_mod_cast hs)
  exact ht (by simp [hm,hz])

/-- Every positive power of √2 − 1 occurs among the angular divisors. -/
theorem pow_mode (n : ℕ) : ∃ k : Mode 2, mode k exampleFrequency = (Real.sqrt 2 - 1)^n := by
  induction n with
  | zero =>
    refine ⟨east,?_⟩
    simp [mode,exampleFrequency,east]
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨![2*k 1 - k 0,k 0 - k 1],?_⟩
    rw [pow_succ,← hk]
    simp [mode,exampleFrequency]
    linear_combination -(k 1:ℝ) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

/-- The unrestricted uniform hypothesis of the earlier exact theorem fails
even on the first diagonal site. The support test still works with gap 1. -/
theorem no_uniform_gap (g : ℝ) : ¬ Active g exampleFrequency root (fun _ => True) := by
  intro h
  have hp : 0 < Real.sqrt 2 - 1 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hu : Real.sqrt 2 - 1 < 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one h.pos hu
  obtain ⟨k,hk⟩ := pow_mode n
  have hk0 : k ≠ 0 := by
    intro he
    have hpos := hk.trans_gt (pow_pos hp n)
    simp [he,mode] at hpos
  have ht := h.gap k trivial 0 0 (.inl hk0)
  rw [hk,diff,sub_self,add_zero,abs_of_pos (pow_pos hp n)] at ht
  exact hn.not_ge ht

/-- Exact resonance occurs outside the joint support. Thus even a full
polynomial Melnikov estimate is impossible for these data. -/
theorem resonance : mode ![3,0] exampleFrequency + diff root (0,2) = 0 ∧
    ¬ allowed ![3,0] (0,2) := by
  constructor
  · norm_num [mode,exampleFrequency,diff,root,shell]
  intro h
  have hh := congrFun h 0
  norm_num [label] at hh

theorem no_melnikov (γ τ : ℝ) (hg : 0 < γ) : ¬ Gap γ τ exampleFrequency (diff root) := by
  intro h
  have hd := h ![3,0] (by intro he; simpa using congrFun he 0) (0,2)
  rw [resonance.1,abs_zero,zero_mul] at hd
  exact hg.not_ge hd

/-- Explicit two-frequency reduction for a system with no nonzero time period. -/
theorem quasiperiodic (hr : 0 < ρ) (he : 0 < ε) (hs : ε ≤ limit ρ) :
    (∀ γ τ, 0 < γ → ¬ Gap γ τ exampleFrequency (diff root)) ∧
    (∀ g, ¬ Active g exampleFrequency root (fun _ => True)) ∧
    (∀ θ : Frequency 2, ∀ T : ℝ, T ≠ 0 → ¬ Function.Periodic
      (fun t : ℝ => synth (forcing ε) (lift (θ + t • exampleFrequency))) T) ∧
    (∀ z, ¬ Module.Finite ℂ (LinearMap.range (mv (synth (forcing ε) z)).toLinearMap)) ∧
    (∀ z j, synth (forcing ε) z (j+1,j) ≠ 0) ∧
    (∀ θ r, synth (forcing ε) (lift θ) ≠ synth (forcing ε) (lift (θ + Pi.single r Real.pi))) ∧
    ∃ B H, ExactForm exampleFrequency root (forcing ε) ρ (mass ρ ε) 1 B H ∧
      root 0 = root 1 ∧ ε/4 < ‖B (0,1)‖ ∧ B (0,1) ≠ 0 :=
  ⟨no_melnikov,no_uniform_gap,fun θ _ ht => no_period he θ ht,locked_model example_nonnegative hr he hs⟩

private def weightAt (m : ℕ) := ‖shiftHS (3*m+1,3*m)‖

private theorem lower_weights (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ m ≤ N, δ ≤ weightAt m := by
  have hw (m : ℕ) : 0 < weightAt m := norm_pos_iff.mpr (shiftHS_ne _)
  induction N with
  | zero =>
    refine ⟨min 1 (weightAt 0),lt_min zero_lt_one (hw 0),min_le_left _ _,?_⟩
    intro m hm
    rw [Nat.eq_zero_of_le_zero hm]
    exact min_le_right _ _
  | succ n ih =>
    obtain ⟨δ,hp,hu,h⟩ := ih
    refine ⟨min δ (weightAt (n+1)),lt_min hp (hw _),(min_le_left _ _).trans hu,?_⟩
    intro m hm
    rcases Nat.lt_or_eq_of_le hm with hl|rfl
    · exact (min_le_left _ _).trans (h m (Nat.le_of_lt_succ hl))
    exact min_le_right _ _

private theorem zero_link (he : 0 < ε) (m : ℕ) :
    ‖forcing ε 0 (3*m+1,3*m)‖ = ε * weightAt m := by
  have hi : label (3*m+1) - label (3*m) = 0 := by
    rw [increment,if_pos (by omega)]
  rw [forcing_apply,if_pos hi.symm]
  simp only [base,lp.coeFn_smul,Pi.smul_apply,lp.coeFn_sub,Pi.sub_apply,lp.star_apply,
    transHS_apply,shiftHS_zero (show 3*m ≠ 3*m+1+1 by omega),star_zero,sub_zero]
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  rfl

/-- For any prescribed finite number of repeated eigenvalues, a single
smallness threshold keeps all the corresponding blocks non-scalar. -/
theorem many_blocks (hw : ∀ r, 0 ≤ ω r) (hr : 0 < ρ) (N : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε ≤ η →
      ∃ B H, ExactForm ω root (forcing ε) ρ (mass ρ ε) 1 B H ∧
        ∀ m ≤ N, root (3*m+1) = root (3*m) ∧ B (3*m+1,3*m) ≠ 0 := by
  obtain ⟨δ,hp,hu,h⟩ := lower_weights N
  refine ⟨δ * limit ρ,mul_pos hp (limit_pos ρ),?_⟩
  intro ε he hs
  have hs' : ε ≤ limit ρ :=
    hs.trans (mul_le_of_le_one_left (limit_pos ρ).le hu)
  obtain ⟨_,_,_,B,H,hB,_⟩ := locked_model hw hr he hs'
  refine ⟨B,H,hB,?_⟩
  intro m hm
  have heq := (root_pairs m).1.symm
  refine ⟨heq,?_⟩
  intro hz
  have hx := (small_coord (B - block (diff root) (forcing ε)) (3*m+1,3*m)).trans hB.expansion
  rw [lp.coeFn_sub,Pi.sub_apply,block_apply,if_pos
    (show diff root (3*m+1,3*m) = 0 from sub_eq_zero.mpr heq),hz,zero_sub,norm_neg,
    zero_link he,inv_one,mul_one] at hx
  rw [limit,mul_one_div,le_div_iff₀ (by positivity)] at hs
  unfold mass at hx
  linarith [mul_le_mul_of_nonneg_right hs he.le,mul_le_mul_of_nonneg_left (h m hm) he.le,
    mul_pos he hp]

end KAMDrift.MatrixNF.LockedShift

end
end

/- KAMIter.PatternGauge -/
section

/-! The support survives the Cayley transform itself. Its increment has a
Wiener series with the same joint support, even for unbounded Fourier labels. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology

variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ}
variable {ρ r M g : ℝ} {F : MatrixData d} {P : Mode d → ℕ × ℕ → Prop}


namespace Pattern

private theorem increment {x u : W d}
    (hpath : ∀ k l i j n, P k (i,j) → P l (j,n) → P (k+l) (i,n))
    (hr : 0 ≤ ρ) (hs : Pattern P x) (hx : ‖x‖ ≤ 1/4)
    (hu : u = x + conv hr u ((2:ℂ)⁻¹ • x)) : Pattern P u := by
  let y := (2:ℂ)⁻¹ • x
  have hy : ‖y‖ ≤ 1/2 := by unfold y; rw [half_bound]; linarith
  let f := fun w : W d => x + conv hr w y
  have hf (w : W d) : ‖f w-u‖ ≤ ‖w-u‖*(1/2) := by
    have hd : f w-u = conv hr (w-u) y := by
      rw [map_sub,sub_apply]
      change x + conv hr w y - u = _
      have h : u = x + conv hr u y := hu
      linear_combination (norm := abel) -h
    rw [hd]
    exact (conv_bound hr _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have he (n : ℕ) : ‖f^[n] 0-u‖ ≤ ‖u‖*(1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',pow_succ,← mul_assoc]
      exact (hf _).trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  have ht : Tendsto (fun n : ℕ => f^[n] 0) atTop (𝓝 u) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul ‖u‖
    rw [mul_zero] at ht
    exact squeeze_zero (fun _ => norm_nonneg _) he ht
  refine Pattern.limit (P:=P) ht ?_
  intro n
  induction n with
  | zero =>
    intro k i hne
    exact (hne rfl).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hp : Pattern P (conv hr (f^[n] 0) y) := conv_support hr P hpath ih (hs.scale _)
    exact hs.sum hp

/-- A supported Fourier series of the actual change of variables. -/
theorem gauge_series (hpath : ∀ k l i j n, P k (i,j) → P l (j,n) → P (k+l) (i,n))
    (hr : 0 ≤ ρ) (hs : Pattern P F) (hf : Wiener ρ F) (hb : size ρ F ≤ 1/4) :
    ∃ Y : MatrixData d, Pattern P Y ∧ Wiener ρ Y ∧ size ρ Y ≤ 2*size ρ F ∧
      gauge ρ F = synth Y := by
  have h : 0 ≤ ρ ∧ Wiener ρ F ∧ size ρ F ≤ 1/4 := ⟨hr,hf,hb⟩
  rw [Cay.gauge,dif_pos h]
  let u := (solve_inc hr (norm_encode hf).le hb).choose
  have hu := (solve_inc hr (norm_encode hf).le hb).choose_spec
  have hp : Pattern P u := increment hpath hr (hs.input hf)
    ((norm_encode hf).trans_le hb) hu.1
  refine ⟨raw ρ u,?_,raw_wiener ρ u,(raw_size ρ u).trans_le hu.2,rfl⟩
  intro k i hne
  by_contra hn
  exact hne (by simp [raw,hp.vanish hn])

end Pattern

/-- Both the retained block and the Fourier coefficients of the exact
conjugacy inherit the prescribed support. -/
theorem PatternGap.supported_form (h : PatternGap P g ω a)
    (hpath : ∀ k l i j n, P k (i,j) → P l (j,n) → P (k+l) (i,n))
    (hr : 0 < ρ) (hs : Pattern P F) (hf : Wiener ρ F) (ha : Anti F)
    (hm : size ρ F ≤ M) (hsmall : M ≤ g/32) :
    ∃ (B : HS) (Y : MatrixData d), Pattern P Y ∧ Wiener ρ Y ∧
      size ρ Y ≤ 4*(g⁻¹*M) ∧ (∀ i, B i ≠ 0 → P 0 i) ∧
      ExactForm ω a F ρ M g B (synth Y) := by
  have hb : g⁻¹*M ≤ 1/32 := (inv_mul_le_iff₀ h.pos).mpr (by linarith)
  obtain ⟨B,X,hp,hx,_,hx',hB,H⟩ := h.realize hpath hr hs hf ha hm hsmall
  obtain ⟨Y,hY,hw,hy,he⟩ := Pattern.gauge_series hpath hr.le hp hx (hx'.trans (by linarith))
  exact ⟨B,Y,hY,hw,by linarith,hB,he ▸ H⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.Retuned -/
section

/-! Exact band inversion for a skew diagonal drift. The frequencies used
in the divisors are shifted, but the zero-mode mask is that of the original
spectrum. Thus a previously degenerate shell may split, with no lower
bound on the new internal gaps at Fourier mode zero. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology

variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ}
variable {ρ s r M g N : ℝ} {F X R : MatrixData d} {z : Point d}
variable {B : HS} {e x : W d}

variable {u : ℕ → ℝ}

def retuneBlock (a : ℕ → ℝ) (B : HS) (i : ℕ) : ℝ := a i - (B (i,i)).im

structure ShiftGap (g N : ℝ) (ω : Frequency d) (a u : ℕ → ℝ) : Prop where
  pos : 0 < g
  cutoff : 0 ≤ N
  gap : ∀ k, length₁ k ≤ N → ∀ i j, k ≠ 0 ∨ a i ≠ a j → g ≤ |mode k ω + diff u (i,j)|

namespace ShiftGap

/-- The static test only compares different original shells. -/
theorem from_band {γ τ : ℝ} (h : UpTo γ τ N ω u)
    (hp : ∀ i j, a i ≠ a j → γ ≤ |u i - u j|)
    (hg : 0 < γ) (ht : 0 ≤ τ) (hn : 0 ≤ N) :
    ShiftGap (γ / (1+N)^τ) N ω a u := by
  have hd : 0 < (1+N)^τ := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨div_pos hg hd,hn,?_⟩
  intro k hk i j he
  by_cases hz : k = 0
  · subst k
    have hu : 1 ≤ (1+N)^τ := Real.one_le_rpow (by linarith) ht
    simpa [mode,diff] using (div_le_self hg.le hu).trans (hp i j (he.resolve_left (not_not.mpr rfl)))
  have hl : 0 ≤ length₁ k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [div_le_iff₀ hd]
  refine (h k hz hk i j).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  exact Real.rpow_le_rpow hl (hk.trans (by linarith)) ht

private def val (ω : Frequency d) (a u : ℕ → ℝ) (N : ℝ) (x : W d) (k : Mode d) (i : Pair) :=
  if length₁ k ≤ N ∧ (k ≠ 0 ∨ a i.1 ≠ a i.2) then solve (mode k ω + diff u i) (x k i) else 0

private theorem val_le (h : ShiftGap g N ω a u) (x : W d) (k : Mode d) (i : Pair) :
    ‖val ω a u N x k i‖ ≤ g⁻¹*‖x k i‖ := by
  unfold val
  split
  · rename_i hk
    rw [inv_mul_eq_div]
    exact norm_solve h.pos (h.gap k hk.1 _ _ hk.2) _
  rw [norm_zero]
  exact mul_nonneg (inv_nonneg.mpr h.pos.le) (norm_nonneg _)

private def row (h : ShiftGap g N ω a u) (x : W d) (k : Mode d) : HS :=
  ⟨val ω a u N x k,mem_bound (inv_nonneg.mpr h.pos.le) (h.val_le x k)⟩

private def sol (h : ShiftGap g N ω a u) (x : W d) : W d :=
  ⟨h.row x,by
    apply (lp.memℓp (g⁻¹ • x)).mono'
    intro k
    change ‖h.row x k‖ ≤ ‖g⁻¹ • x k‖
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.pos.le)]
    exact norm_bound (inv_nonneg.mpr h.pos.le) (h.val_le x k)⟩

private theorem sol_apply (h : ShiftGap g N ω a u) (x : W d) (k : Mode d) (i : Pair) :
    h.sol x k i =
      if length₁ k ≤ N ∧ (k ≠ 0 ∨ a i.1 ≠ a i.2) then solve (mode k ω + diff u i) (x k i)
      else 0 := rfl

private theorem sol_le (h : ShiftGap g N ω a u) (x : W d) : ‖h.sol x‖ ≤ g⁻¹*‖x‖ :=
  entry_bound (inv_nonneg.mpr h.pos.le) (h.val_le x)

def inverse (h : ShiftGap g N ω a u) : W d →L[ℂ] W d :=
  LinearMap.mkContinuous
    { toFun := h.sol
      map_add' := by
        intro x y
        apply lp.ext
        funext k
        apply lp.ext
        funext i
        simp only [lp.coeFn_add,Pi.add_apply,sol_apply]
        split <;> simp [solve,add_div]
      map_smul' := by
        intro c x
        apply lp.ext
        funext k
        apply lp.ext
        funext i
        simp only [RingHom.id_apply,lp.coeFn_smul,Pi.smul_apply,sol_apply,smul_eq_mul]
        split <;> simp [solve,mul_div_assoc] }
    g⁻¹ h.sol_le

theorem inverse_apply (h : ShiftGap g N ω a u) (x : W d) (k : Mode d) (i : Pair) :
    h.inverse x k i =
      if length₁ k ≤ N ∧ (k ≠ 0 ∨ a i.1 ≠ a i.2) then solve (mode k ω + diff u i) (x k i)
      else 0 := rfl

theorem inverse_bound (h : ShiftGap g N ω a u) : ‖h.inverse‖ ≤ g⁻¹ :=
  h.inverse.opNorm_le_bound (inv_nonneg.mpr h.pos.le) h.sol_le

theorem inverse_skew (h : ShiftGap g N ω a u) (x : W d) (hx : dagger x = -x) :
    dagger (h.inverse x) = -(h.inverse x) := by
  apply lp.ext
  funext k
  apply lp.ext
  funext ⟨i,j⟩
  have he := dagger_entry x k i j
  simp only [hx,lp.coeFn_neg,Pi.neg_apply] at he
  have hm : mode (-k) ω = - mode k ω := by simp [mode,Finset.sum_neg_distrib]
  have hd : mode (-k) ω + diff u (j,i) = -(mode k ω + diff u (i,j)) := by
    rw [hm]
    simp only [diff]
    ring
  have hs (z : ℝ) : star (symbol (-z)) = symbol z := by simp [symbol]
  have hm' : length₁ (-k) ≤ N ∧ (-k ≠ 0 ∨ a j ≠ a i) ↔
      length₁ k ≤ N ∧ (k ≠ 0 ∨ a i ≠ a j) := by
    rw [show a j ≠ a i ↔ a i ≠ a j from ne_comm]
    simp [length₁]
  rw [dagger_entry,inverse_apply,lp.coeFn_neg,Pi.neg_apply,lp.coeFn_neg,Pi.neg_apply,inverse_apply]
  simp only [hm']
  split
  · rw [solve,solve,star_div₀,hd,hs,← he,neg_div]
  rw [star_zero,neg_zero]

theorem recover (h : ShiftGap g N ω a u) (x : W d) (k : Mode d) (i : Pair) :
    symbol (mode k ω + diff u i) * (h.inverse x k i) =
        (if length₁ k ≤ N then x k i else 0) - proj d a x k i := by
  rw [inverse_apply,proj_apply]
  by_cases he : k = 0 ∧ diff a i = 0
  · have hk : length₁ k ≤ N := by simpa [he.1,length₁] using h.cutoff
    have hi := sub_eq_zero.mp he.2
    rw [if_pos he,if_pos hk,sub_self,if_neg (by simp [he.1,hi]),mul_zero]
  rw [if_neg he,sub_zero]
  have htest : k ≠ 0 ∨ a i.1 ≠ a i.2 := by
    by_cases hk : k = 0
    · exact .inr fun h0 => he ⟨hk,sub_eq_zero.mpr h0⟩
    exact .inl hk
  by_cases hk : length₁ k ≤ N
  · rw [if_pos ⟨hk,htest⟩,if_pos hk]
    exact symbol_solve h.pos (h.gap k hk _ _ htest) _
  rw [if_neg (by simp [hk]),if_neg hk,mul_zero]

variable {a' u' : ℕ → ℝ} {ν : Frequency d} {D : ℝ}

/-- Frequency variation of each shifted denominator. -/
private theorem variation (hu : ∀ i, |u i - u' i| ≤ D) (k : Mode d) (hk : length₁ k ≤ N) (i : Pair) :
    |(mode k ω + diff u i) - (mode k ν + diff u' i)| ≤ N*‖ω-ν‖ + 2*D := by
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply add_le_add ((mode_sub_le k ω ν).trans (mul_le_mul_of_nonneg_right hk
    (norm_nonneg _)))
  rw [diff,diff,sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hu i.1) (hu i.2))

/-- Stability of every previously tested divisor, without restricting the
partition of the new shifted spectrum. -/
theorem move (h : ShiftGap g N ω a u) {g' : ℝ}
    (hu : ∀ i, |u i - u' i| ≤ D) (hg : 0 < g')
    (hs : g' + (N*‖ω-ν‖ + 2*D) ≤ g) : ShiftGap g' N ν a u' := by
  refine ⟨hg,h.cutoff,?_⟩
  intro k hk i j hij
  have hv := variation (ω:=ω) (ν:=ν) hu k hk (i,j)
  have ha := abs_sub_abs_le_abs_sub (mode k ω + diff u (i,j)) (mode k ν + diff u' (i,j))
  linarith only [hs,h.gap k hk i j hij,hv,ha]

/-- The inverse varies Lipschitz-continuously when the original zero-mode
partition is fixed. The shifted partition can vary freely within each shell. -/
theorem inverse_lip (h : ShiftGap g N ω a u) (h' : ShiftGap g N ν a' u')
    (he : ∀ i j, a i = a j ↔ a' i = a' j) (hu : ∀ i, |u i - u' i| ≤ D) :
    ‖h.inverse - h'.inverse‖ ≤ (g⁻¹)^2*(N*‖ω-ν‖ + 2*D) := by
  have hD := (abs_nonneg _).trans (hu 0)
  have hN := h.cutoff
  have hc : 0 ≤ (g⁻¹)^2*(N*‖ω-ν‖ + 2*D) := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  apply entry_bound hc
  intro k i
  rw [sub_apply,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_sub,Pi.sub_apply,
    h.inverse_apply,h'.inverse_apply]
  have hm : k ≠ 0 ∨ a i.1 ≠ a i.2 ↔ k ≠ 0 ∨ a' i.1 ≠ a' i.2 := by simp only [ne_eq,he]
  by_cases hk : length₁ k ≤ N ∧ (k ≠ 0 ∨ a i.1 ≠ a i.2)
  · have hk' := hm.mp hk.2
    rw [if_pos hk,if_pos ⟨hk.1,hk'⟩]
    apply (reduced_divisor_sub h.pos (.inr (h.gap k hk.1 _ _ hk.2))
      (.inr (h'.gap k hk.1 _ _ hk')) (x k i)).trans
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (variation (ω:=ω) (ν:=ν) hu k hk.1 i)
      (norm_nonneg _)) (sq_nonneg _)).trans_eq ?_
    rw [inv_pow,div_eq_mul_inv]
    ring
  rw [if_neg hk,if_neg (fun hh => hk ⟨hh.1,hm.mpr hh.2⟩),sub_zero,norm_zero]
  exact mul_nonneg hc (norm_nonneg _)

end ShiftGap

/-- With a diagonal skew drift there is no smallness requirement on the
drift itself. Only the shifted divisors of active entries are tested. -/
theorem retuned_resolves
    (hoff : ∀ i j, i ≠ j → B (i,j) = 0) (hsk : ∀ i j, star (B (j,i)) = -B (i,j))
    (h : ShiftGap g N ω a (retuneBlock a B)) : Resolves g N ω a B := by
  have hd (i : ℕ) : B (i,i) = symbol (B (i,i)).im := by
    have hi := congrArg Complex.re (hsk i i)
    simp at hi
    apply Complex.ext <;> simp [symbol]
    linarith
  have hc (X : HS) (i j : ℕ) :
      (mm B X - mm X B) (i,j) = symbol (B (i,i)).im * X (i,j) - X (i,j) * symbol (B (j,j)).im := by
    rw [← hd i,← hd j,lp.coeFn_sub,Pi.sub_apply,mm_entry,mm_entry]
    congr 1
    · rw [tsum_eq_single i]
      exact fun k hk => by rw [hoff _ _ (Ne.symm hk),zero_mul]
    rw [tsum_eq_single j]
    exact fun k hk => by rw [hoff _ _ hk,mul_zero]
  refine ⟨⟨h.inverse,h.inverse_bound,h.inverse_skew,?_⟩⟩
  rintro x k ⟨i,j⟩
  rw [← h.recover x k (i,j),hc]
  simp only [symbol,retuneBlock,diff,Complex.ofReal_add,Complex.ofReal_sub]
  ring

end KAMDrift.MatrixNF

end
end

/- KAMAuto.Charge -/
section

/-! Frequency exclusion with branch windows that grow at different rates.
When branch offsets are common to all shells, one diagonal pair suffices
for each ordered pair of branches, even with no spatial decay. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {D t γ u v : ℝ} {Ω : Set (Frequency (n+1))}

/-- Independently truncated branch indices, with no truncation in the shell indices. -/
def Screen18 (b : Mode d → ℕ → Frequency d → ℕ → ℝ) (γ τ u v : ℝ) (x : Frequency d) : Prop :=
  ∀ k : Mode d, k ≠ 0 → ∀ l r : ℕ, (l:ℝ) ≤ length₁ k ^ u → (r:ℝ) ≤ length₁ k ^ v →
    ∀ i j, γ ≤ |mode k x + (b k l x i - b k r x j)| * length₁ k ^ τ

theorem closed_screen18 {b : Mode d → ℕ → Frequency d → ℕ → ℝ}
    (hb : ∀ k l, KAMDrift.Regular (b k l)) (γ τ u v : ℝ) :
    IsClosed {x | Screen18 b γ τ u v x} := by
  simp only [Screen18,Set.ofPred_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun l =>
    isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have h : Continuous (mode k) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  exact isClosed_le continuous_const
    ((h.add (split_slow (hb k l) (hb k r) i j).continuous).abs.mul continuous_const)

/-- Two different branches can use the same slab count as one branch
if their difference does not depend on the common shell index. -/
theorem offset_pair18 {a b : Frequency d → ℕ → ℝ} (ha : Regular a) (hb : Regular b)
    (hd : ∀ x i, a x i - b x i = a x 0 - b x 0) :
    PairControl (fun x ij => a x ij.1 - b x ij.2) := by
  refine ⟨fun ij => split_slow ha hb ij.1 ij.2,?_⟩
  intro ω i j
  change a ω i - b ω j = a ω 0 - b ω 0 ∨ _ ≤ |a ω i - b ω j| + 1/2
  have h {f g : Frequency d → ℕ → ℝ} (hf : Regular f) (hg : Regular g)
      (r s : ℕ) (hrs : s < r) : (r:ℝ)+1 ≤ |f ω r - g ω s| + 1/2 := by
    have he : (s:ℝ)+1 ≤ r := by exact_mod_cast hrs
    have hl := (abs_le.mp (hf.near ω r)).1
    have hu := (abs_le.mp (hg.near ω s)).2
    nlinarith [le_abs_self (f ω r - g ω s),sq_le_sq' (by linarith : -(r:ℝ) ≤ s+1) he]
  rcases lt_trichotomy i j with hij|hij|hij
  · right; rw [max_eq_right hij.le,abs_sub_comm]; exact h hb ha j i hij
  · subst j; exact Or.inl (hd ω i)
  · right; rw [max_eq_left hij.le]; exact h ha hb i j hij

private def window18 (k : Mode d) (u v : ℝ) : Finset (ℕ × ℕ) :=
  Finset.range ⌊2 * length₁ k ^ u⌋₊ ×ˢ Finset.range ⌊2 * length₁ k ^ v⌋₊

private theorem window_mem18 {k : Mode d} (hk : k ≠ 0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {l r : ℕ} (hl : (l:ℝ) ≤ length₁ k ^ u) (hr : (r:ℝ) ≤ length₁ k ^ v) :
    (l,r) ∈ window18 k u v := by
  have index {w : ℝ} (hw : 0 ≤ w) (j : ℕ) (hj : (j:ℝ) ≤ length₁ k ^ w) :
      j < ⌊2 * length₁ k ^ w⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [hj,Real.one_le_rpow (length_one hk) hw]
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (index hu l hl),
    Finset.mem_range.mpr (index hv r hr)⟩

private theorem window_card18 {k : Mode d} (hk : k ≠ 0) (u v : ℝ) :
    ((window18 k u v).card : ℝ) ≤ 4 * length₁ k ^ (u+v) := by
  have hL := zero_lt_one.trans_le (length_one hk)
  rw [window18,Finset.card_product,Finset.card_range,Finset.card_range,Nat.cast_mul,
    Real.rpow_add hL,show 4 * (length₁ k ^ u * length₁ k ^ v) =
      (2 * length₁ k ^ u) * (2 * length₁ k ^ v) by ring]
  exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (Nat.cast_nonneg _) (by positivity)

variable {b : Mode (n+1) → ℕ → Frequency (n+1) → ℕ → ℝ}

private theorem weighted_slab18 (hb : ∀ k l, KAMDrift.Regular (b k l))
    (hd : ∀ k l r x i, b k l x i - b k r x i = b k l x 0 - b k r x 0)
    (hD : 0 ≤ D) (ht : 0 ≤ t) (hg : 0 < γ) (h1 : γ ≤ 1)
    (hΩ : ∀ x ∈ Ω, ∀ j, |x j| ≤ D) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (k : Mode (n+1)) (hk : k ≠ 0) :
    volume {x ∈ Ω | ∃ l r : ℕ, (l:ℝ) ≤ length₁ k ^ u ∧ (r:ℝ) ≤ length₁ k ^ v ∧
      ∃ i j, |mode k x + (b k l x i - b k r x j)| * length₁ k ^ (t+u+v) < γ} ≤
    ENNReal.ofReal ((D+2)^2 * rayCost n D * (4*γ) * length₁ k ^ (-(t-1))) := by
  let E (p : ℕ × ℕ) := {x ∈ Metric.closedBall (0 : Frequency (n+1)) D | ∃ ij : ℕ × ℕ,
      |mode k x + (b k p.1 x ij.1 - b k p.2 x ij.2)| * length₁ k ^ (t+u+v) < γ}
  have hL := zero_lt_one.trans_le (length_one hk)
  have hC : 0 ≤ rayCost n D := by unfold rayCost; positivity
  let c := (D+2)^2 * rayCost n D * γ * length₁ k ^ (-(t+u+v-1))
  have hc : 0 ≤ c := by unfold c; positivity
  have hs (p : ℕ × ℕ) : volume (E p) ≤ ENNReal.ofReal c :=
    pair_slab (offset_pair18 (hb k p.1) (hb k p.2) (hd k p.1 p.2))
      hD (add_nonneg (add_nonneg ht hu) hv) hg h1 k hk
  have sub : {x ∈ Ω | ∃ l r : ℕ, (l:ℝ) ≤ length₁ k ^ u ∧ (r:ℝ) ≤ length₁ k ^ v ∧
      ∃ i j, |mode k x + (b k l x i - b k r x j)| * length₁ k ^ (t+u+v) < γ} ⊆
      ⋃ p ∈ window18 k u v, E p := by
    rintro x ⟨hx,l,r,hl,hr,i,j,hij⟩
    refine Set.mem_iUnion₂.mpr ⟨(l,r),window_mem18 hk hu hv hl hr,?_,(i,j),hij⟩
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hD]
    intro s
    simpa using hΩ x hx s
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ E).trans ?_)
  refine (Finset.sum_le_sum (fun p _ => hs p)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul' hc]
  refine ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right (window_card18 hk u v) hc).trans_eq ?_)
  have hpow : length₁ k ^ (u+v) * length₁ k ^ (-(t+u+v-1)) = length₁ k ^ (-(t-1)) := by
    rw [← Real.rpow_add hL]
    ring_nf
  unfold c
  rw [← hpow]
  ring

/-- The larger allowed number of ordered branch pairs costs u+v powers
of Fourier length. The remaining exponent t suffices to sum over the lattice. -/
theorem weighted_loss18 (hb : ∀ k l, KAMDrift.Regular (b k l))
    (hd : ∀ k l r x i, b k l x i - b k r x i = b k l x 0 - b k r x 0)
    (hD : 0 ≤ D) (ht : (n:ℝ)+2 < t) (hg : 0 < γ) (h1 : γ ≤ 1)
    (hΩ : ∀ x ∈ Ω, ∀ j, |x j| ≤ D) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    volume {x ∈ Ω | ¬ Screen18 b γ (t+u+v) u v x} ≤ ENNReal.ofReal (4*pairCost n D t * γ) := by
  have ht' : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : Summable (fun k : Mode (n+1) => (length₁ k)^(-(t-1))) := by
    have h := Resonance.lattice_summable (Nat.succ_pos n) (τ := t-1-1)
      (by push_cast; linarith)
    simpa only [sub_add_cancel] using h
  let E (k : Mode (n+1)) := {x ∈ Ω | k ≠ 0 ∧
    ∃ l r : ℕ, (l:ℝ) ≤ length₁ k ^ u ∧ (r:ℝ) ≤ length₁ k ^ v ∧
      ∃ i j, |mode k x + (b k l x i - b k r x j)| * length₁ k ^ (t+u+v) < γ}
  have sub : {x ∈ Ω | ¬ Screen18 b γ (t+u+v) u v x} ⊆ ⋃ k, E k := by
    rintro x ⟨hx,hn⟩
    unfold Screen18 at hn
    push Not at hn
    obtain ⟨k,hk,hl⟩ := hn
    exact Set.mem_iUnion.mpr ⟨k,hx,hk,hl⟩
  let c := (D+2)^2*rayCost n D*(4*γ)
  have hc : 0 ≤ c := by unfold c rayCost; positivity
  rw [show 4 * pairCost n D t * γ = pairCost n D t * (4*γ) by ring]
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
    refine (measure_mono ?_).trans (weighted_slab18 hb hd hD ht' hg h1 hΩ hu hv k hk)
    exact fun _ h => ⟨h.1,h.2.2⟩

end KAMDrift.MatrixNF

end
end

/- KAMAuto.Screens -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Divisor MeasureTheory

/-- Two coarse scales and a fine scale for the common list of all block shifts. -/
structure Screens18 {d : ℕ} (b : Mode d → ℕ → Frequency d → ℕ → ℝ)
    (γ t : ℝ) (x : Frequency d) : Prop where
  both : Screen18 b (5*γ) t 0 0 x
  left : Screen18 b (5*γ) (3*t) (2*t) 0 x
  right : Screen18 b (5*γ) (3*t) 0 (2*t) x
  fine : Screen18 b (5*γ) (13*t) (6*t) (6*t) x

end KAMDrift.MatrixNF

end
end

/- KAMAuto.EdgeBasic -/
section

/-! Variational edges. The bounds do not involve a gap between
eigenvalues, the multiplicities or the variation of an eigenbasis. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

def values18 (A : HS) : Set ℝ :=
  {t | ∃ v : V, ‖v‖ = 1 ∧ (⟪v,mv A v⟫_ℂ).im = t}

def upper18 (A : HS) : ℝ := sSup (values18 A)
def lower18 (A : HS) : ℝ := sInf (values18 A)

theorem unit18 (i : ℕ) : ‖(lp.single 2 i 1 : V)‖ = 1 := by
  rw [lp.norm_single (by norm_num : (0:ENNReal) < 2),norm_one]

theorem values18_nonempty (A : HS) : (values18 A).Nonempty :=
  ⟨_,_,unit18 0,rfl⟩

private theorem im_norm (v w : V) (hv : ‖v‖ = 1) : |(⟪v,w⟫_ℂ).im| ≤ ‖w‖ :=
  (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm v w).trans_eq (by rw [hv,one_mul]))

private theorem ray_bound (A : HS) (v : V) (hv : ‖v‖ = 1) :
    |(⟪v,mv A v⟫_ℂ).im| ≤ ‖A‖ :=
  (im_norm v _ hv).trans ((mv_bound A v).trans_eq (by rw [hv,mul_one]))

private theorem ray_dist (A B : HS) (v : V) (hv : ‖v‖ = 1) :
    |(⟪v,mv A v⟫_ℂ).im - (⟪v,mv B v⟫_ℂ).im| ≤ ‖A-B‖ := by
  simpa only [map_sub,sub_apply,inner_sub_right,Complex.sub_im]
    using ray_bound (A-B) v hv

private theorem values18_bounds (A : HS) : BddBelow (values18 A) ∧ BddAbove (values18 A) := by
  constructor
  · refine ⟨-‖A‖,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact (abs_le.mp (ray_bound A v hv)).1
  refine ⟨‖A‖,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (abs_le.mp (ray_bound A v hv)).2

theorem values18_between {A : HS} {t : ℝ} (ht : t ∈ values18 A) :
    lower18 A ≤ t ∧ t ≤ upper18 A :=
  ⟨csInf_le (values18_bounds A).1 ht, le_csSup (values18_bounds A).2 ht⟩

theorem edge18_order (A : HS) : lower18 A ≤ upper18 A := by
  obtain ⟨_,ht⟩ := values18_nonempty A
  exact (values18_between ht).1.trans (values18_between ht).2

private theorem edge18_bounds (A : HS) : -‖A‖ ≤ lower18 A ∧ upper18 A ≤ ‖A‖ := by
  constructor
  · apply le_csInf (values18_nonempty A)
    rintro _ ⟨v,hv,rfl⟩
    exact (abs_le.mp (ray_bound A v hv)).1
  apply csSup_le (values18_nonempty A)
  rintro _ ⟨v,hv,rfl⟩
  exact (abs_le.mp (ray_bound A v hv)).2

theorem lower18_bound (A : HS) : |lower18 A| ≤ ‖A‖ :=
  abs_le.mpr ⟨(edge18_bounds A).1,(edge18_order A).trans (edge18_bounds A).2⟩

theorem upper18_bound (A : HS) : |upper18 A| ≤ ‖A‖ :=
  abs_le.mpr ⟨(edge18_bounds A).1.trans (edge18_order A),(edge18_bounds A).2⟩

private theorem edge18_shift (A B : HS) :
    upper18 A ≤ upper18 B + ‖A-B‖ ∧ lower18 A - ‖A-B‖ ≤ lower18 B := by
  constructor
  · apply csSup_le (values18_nonempty A)
    rintro _ ⟨v,hv,rfl⟩
    have h := values18_between (A:=B) ⟨v,hv,rfl⟩
    linarith only [h.2,(abs_le.mp (ray_dist A B v hv)).2]
  apply le_csInf (values18_nonempty B)
  rintro _ ⟨v,hv,rfl⟩
  have h := values18_between (A:=A) ⟨v,hv,rfl⟩
  linarith only [h.1,(abs_le.mp (ray_dist A B v hv)).2]

theorem upper18_lip (A B : HS) : |upper18 A - upper18 B| ≤ ‖A-B‖ := by
  have h := (edge18_shift B A).1
  rw [norm_sub_rev B A] at h
  exact abs_le.mpr (by constructor <;> linarith only [h,(edge18_shift A B).1])

theorem lower18_lip (A B : HS) : |lower18 A - lower18 B| ≤ ‖A-B‖ := by
  have h := (edge18_shift B A).2
  rw [norm_sub_rev B A] at h
  exact abs_le.mpr (by constructor <;> linarith only [h,(edge18_shift A B).2])

theorem edge18_eigen {A : HS} {v : V} {t : ℝ} (hv : ‖v‖ = 1)
    (h : mv A v = symbol t • v) : lower18 A ≤ t ∧ t ≤ upper18 A := by
  refine values18_between ⟨v,hv,?_⟩
  rw [h,inner_smul_right,inner_self_eq_norm_sq_to_K,hv]
  simp [symbol]

end KAMDrift.MatrixNF

end
end

/- KAMAuto.EdgeBasis -/
section

/-! An orthonormal basis computes the variational endpoints. The same
midpoint estimate also applies when some coordinates are suppressed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {A : HS} (E : V ≃ₗᵢ[ℂ] V) (d : ℕ → ℝ)
  (h : ∀ i, mv A (E (lp.single 2 i 1)) = symbol (d i) • E (lp.single 2 i 1))

include h

theorem edge18_coordinates (x : V) (i : ℕ) :
    E.symm (mv A x) i = symbol (d i) * E.symm x i := by
  let S := E.toContinuousLinearEquiv.toContinuousLinearMap
  let T := E.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L := ((atSite i).comp T).comp ((mv A).comp S)
  let R := symbol (d i) • atSite i
  have hh : L = R := by
    apply lp.ext_continuousLinearMap (by norm_num)
    intro j
    apply ContinuousLinearMap.ext
    intro z
    change E.symm (mv A (E (lp.single 2 j z))) i = symbol (d i) * (lp.single 2 j z : V) i
    have hz : (lp.single 2 j z : V) = z • (lp.single 2 j 1 : V) := by
      rw [← lp.single_smul,smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,h,map_smul,map_smul,E.symm_apply_apply]
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    by_cases hj : i = j
    · subst j
      ring
    rw [lp.single_apply_ne _ _ _ hj]
    ring
  have hx := DFunLike.congr_fun hh (E.symm x)
  change E.symm (mv A (E (E.symm x))) i = symbol (d i) * E.symm x i at hx
  rwa [E.apply_symm_apply] at hx

theorem edge18_basis (i : ℕ) : lower18 A ≤ d i ∧ d i ≤ upper18 A :=
  edge18_eigen ((E.norm_map _).trans (unit18 i)) (h i)

theorem edge18_basis_bound (i : ℕ) : |d i| ≤ ‖A‖ :=
  abs_le.mpr ⟨(abs_le.mp (lower18_bound A)).1.trans (edge18_basis E d h i).1,
    (edge18_basis E d h i).2.trans (abs_le.mp (upper18_bound A)).2⟩

theorem edge18_interval {a b : ℝ} (hab : a ≤ b) (v : V) (hv : ‖v‖ = 1)
    (hd : ∀ i, E.symm v i ≠ 0 → a ≤ d i ∧ d i ≤ b) :
    a ≤ (⟪v,mv A v⟫_ℂ).im ∧ (⟪v,mv A v⟫_ℂ).im ≤ b := by
  let c := (a+b)/2
  let r := (b-a)/2
  have hr : 0 ≤ r := by unfold r; linarith
  have hn : ‖E.symm (mv A v - symbol c • v)‖ ≤ r * ‖E.symm v‖ := by
    apply norm_bound hr
    intro i
    rw [map_sub,map_smul,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,edge18_coordinates E d h,← sub_mul,
      show symbol (d i)-symbol c = symbol (d i-c) by simp [symbol,mul_sub],norm_mul,norm_symbol]
    by_cases hz : E.symm v i = 0
    · simp [hz]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [abs_le]
    unfold c r
    constructor <;> linarith [(hd i hz).1,(hd i hz).2]
  rw [E.symm.norm_map,E.symm.norm_map,hv,mul_one] at hn
  have hray := ((Complex.abs_im_le_norm _).trans
    (norm_inner_le_norm (𝕜:=ℂ) v (mv A v - symbol c • v)))
  rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hv,one_mul] at hray
  have ht : |(⟪v,mv A v⟫_ℂ).im - c| ≤ r := by simpa [symbol] using hray.trans hn
  unfold c r at ht
  constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]

theorem edge18_min (i : ℕ) (hm : ∀ j, d i ≤ d j) : d i = lower18 A := by
  refine le_antisymm (le_csInf (values18_nonempty A) ?_) (edge18_basis E d h i).1
  rintro _ ⟨v,hv,rfl⟩
  exact (edge18_interval E d h (abs_le.mp (edge18_basis_bound E d h i)).2 v hv
    (fun j _ => ⟨hm j,(abs_le.mp (edge18_basis_bound E d h j)).2⟩)).1

theorem edge18_max (i : ℕ) (hm : ∀ j, d j ≤ d i) : d i = upper18 A := by
  refine le_antisymm (edge18_basis E d h i).2 (csSup_le (values18_nonempty A) ?_)
  rintro _ ⟨v,hv,rfl⟩
  exact (edge18_interval E d h (abs_le.mp (edge18_basis_bound E d h i)).1 v hv
    (fun j _ => ⟨(abs_le.mp (edge18_basis_bound E d h j)).1,hm j⟩)).2

theorem edge18_two {a b : ℝ} (hd : ∀ i, d i = a ∨ d i = b) (i : ℕ) :
    d i = lower18 A ∨ d i = upper18 A := by
  by_cases hm : ∀ j, d i ≤ d j
  · exact .inl (edge18_min E d h i hm)
  push Not at hm
  obtain ⟨k,hk⟩ := hm
  right
  apply edge18_max E d h
  intro j
  rcases hd i with hi|hi <;> rcases hd j with hj|hj <;> rcases hd k with hl|hl <;> linarith

theorem edge18_signed {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hd : ∀ i, d i = a ∨ d i = 0 ∨ d i = b) (i : ℕ) :
    d i = lower18 A ∨ d i = 0 ∨ d i = upper18 A := by
  rcases hd i with hi|hi|hi
  · left
    apply edge18_min E d h
    intro j
    rcases hd j with hj|hj|hj <;> linarith
  · exact .inr (.inl hi)
  right; right
  apply edge18_max E d h
  intro j
  rcases hd j with hj|hj|hj <;> linarith

end KAMDrift.MatrixNF

end
end

/- KAMAuto.EdgeRank -/
section

/-! Variational positive labels with multiplicity. Witnesses at rank n test
the Rayleigh quotient on a subspace of dimension n+1. Adding zero avoids
any convention about unused positive labels or attainment of a supremum. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

def scores18 (A : HS) (n : ℕ) : Set ℝ :=
  {r | r = 0 ∨ ∃ (s : Finset ℕ) (_ : s.card = n+1) (F : (s → ℂ) →ₗ[ℂ] V),
    Function.Injective F ∧ ∀ x, ‖F x‖ = 1 → r ≤ (⟪F x,mv A (F x)⟫_ℂ).im}

def edgeRank18 (A : HS) (n : ℕ) : ℝ := sSup (scores18 A n)

variable {A B : HS} {n : ℕ}

/-- A rank n test has a null direction on any subspace of dimension n+1. -/
theorem edge18_hit {s t : Finset ℕ} (hlt : t.card < s.card)
    {F : (s → ℂ) →ₗ[ℂ] V} (hi : Function.Injective F)
    (G : V →ₗ[ℂ] (t → ℂ)) : ∃ x, ‖F x‖ = 1 ∧ G (F x) = 0 := by
  have hk : LinearMap.ker (G.comp F) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simpa only [Module.finrank_pi,Fintype.card_coe] using hlt
  obtain ⟨x,hx,hx'⟩ := (Submodule.ne_bot_iff _).mp hk
  have hz : G (F x) = 0 := LinearMap.mem_ker.mp hx
  have hy : F x ≠ 0 := fun he => hx' (hi (he.trans (map_zero F).symm))
  refine ⟨(‖F x‖ : ℂ)⁻¹ • x,?_,?_⟩
  · rw [map_smul]
    exact norm_smul_inv_norm (𝕜:=ℂ) hy
  rw [map_smul,map_smul,hz,smul_zero]

theorem scores18_nonempty (A : HS) (n : ℕ) : (scores18 A n).Nonempty := ⟨0,.inl rfl⟩

theorem edge18_rank_test {r : ℝ} (hr : 0 ≤ r) {t : Finset ℕ} (ht : t.card ≤ n)
    (G : V →ₗ[ℂ] (t → ℂ))
    (ha : ∀ v : V, ‖v‖ = 1 → G v = 0 → (⟪v,mv A v⟫_ℂ).im ≤ r) :
    ∀ b ∈ scores18 A n, b ≤ r := by
  rintro b (rfl|⟨s,hs,F,hF,h⟩)
  · exact hr
  obtain ⟨x,hx,hg⟩ := edge18_hit (show t.card < s.card by omega) hF G
  exact (h x hx).trans (ha (F x) hx hg)

private theorem score18_bounded (A : HS) (n : ℕ) : ∀ b ∈ scores18 A n, b ≤ ‖A‖ := by
  apply edge18_rank_test (norm_nonneg A) (t:=∅) (by simp) 0
  intro v hv _
  exact (values18_between (A:=A) ⟨v,hv,rfl⟩).2.trans (abs_le.mp (upper18_bound A)).2

theorem score18_le {b : ℝ} (hb : b ∈ scores18 A n) : b ≤ edgeRank18 A n :=
  le_csSup ⟨‖A‖,score18_bounded A n⟩ hb

theorem edgeRank18_nonneg (A : HS) (n : ℕ) : 0 ≤ edgeRank18 A n := score18_le (.inl rfl)

theorem edgeRank18_bound (A : HS) (n : ℕ) : edgeRank18 A n ≤ ‖A‖ :=
  csSup_le (scores18_nonempty A n) (score18_bounded A n)

theorem edge18_ray_diff (A B : HS) {v : V} (hv : ‖v‖ = 1) :
    |(⟪v,mv A v⟫_ℂ).im - (⟪v,mv B v⟫_ℂ).im| ≤ ‖mv A-mv B‖ := by
  have hh := (Complex.abs_im_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) v ((mv A-mv B) v))
  rw [hv,one_mul] at hh
  have hh' := hh.trans ((mv A-mv B).le_opNorm _)
  simpa only [sub_apply,inner_sub_right,Complex.sub_im,hv,mul_one] using hh'

private theorem edge18_rank_shift (A B : HS) (n : ℕ) :
    edgeRank18 A n ≤ edgeRank18 B n + ‖mv A-mv B‖ := by
  apply csSup_le (scores18_nonempty A n)
  rintro r (rfl|⟨s,hs,F,hF,h⟩)
  · exact add_nonneg (edgeRank18_nonneg B n) (norm_nonneg _)
  apply (sub_le_iff_le_add).mp
  apply score18_le
  refine .inr ⟨s,hs,F,hF,?_⟩
  intro x hx
  linarith only [(abs_le.mp (edge18_ray_diff A B hx)).2,h x hx]

theorem edgeRank18_op_lip (A B : HS) (n : ℕ) :
    |edgeRank18 A n - edgeRank18 B n| ≤ ‖mv A-mv B‖ := by
  have h := edge18_rank_shift B A n
  rw [norm_sub_rev] at h
  exact abs_le.mpr (by constructor <;> linarith only [h,edge18_rank_shift A B n])

theorem edgeRank18_lip (A B : HS) (n : ℕ) :
    |edgeRank18 A n - edgeRank18 B n| ≤ ‖A-B‖ := by
  apply (edgeRank18_op_lip A B n).trans
  rw [← map_sub]
  exact (mv (A-B)).opNorm_le_bound (norm_nonneg _) (mv_bound _)

end KAMDrift.MatrixNF

end
end

/- KAMAuto.EdgeFrame -/
section

/-! Coordinate subspaces and finite superlevel sets. For an arbitrary
unitary eigenbasis, Bessel-type bounds follow from the row norms of the
column-transformed Hilbert–Schmidt matrix. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

private def inject18 (s : Finset ℕ) : (s → ℂ) →ₗ[ℂ] V :=
  ∑ j : s, (lp.lsingle (𝕜:=ℂ) (E:=fun _ : ℕ => ℂ) 2 j.val).comp (LinearMap.proj j)

private theorem inject18_apply (s : Finset ℕ) (x : s → ℂ) (i : s) :
    inject18 s x i = x i := by
  rw [inject18,LinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    exact lp.single_apply_ne _ _ _ (fun he => hj (Subtype.ext he.symm))
  simp

private theorem inject18_off (s : Finset ℕ) (x : s → ℂ) (i : ℕ) (hi : i ∉ s) :
    inject18 s x i = 0 := by
  rw [inject18,LinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  exact lp.single_apply_ne _ _ _ (fun he => hi (he.symm ▸ j.property))

private theorem inject18_inj (s : Finset ℕ) : Function.Injective (inject18 s) := by
  intro x y h
  funext i
  rw [← inject18_apply s x i,h,inject18_apply]

def project18 (E : V ≃ₗᵢ[ℂ] V) (s : Finset ℕ) : V →ₗ[ℂ] (s → ℂ) :=
  LinearMap.pi fun i : s => (atSite i.val).toLinearMap.comp E.symm.toLinearEquiv.toLinearMap

theorem project18_apply (E : V ≃ₗᵢ[ℂ] V) (s : Finset ℕ) (v : V) (i : s) :
    project18 E s v i = E.symm v i.val := rfl

variable {A : HS} (E : V ≃ₗᵢ[ℂ] V) (d : ℕ → ℝ)
  (h : ∀ i, mv A (E (lp.single 2 i 1)) = symbol (d i) • E (lp.single 2 i 1))

include h

theorem edge18_row_bound (i : ℕ) : |d i| ≤ ‖rowSize (Chart.columns E.symm A) i‖ := by
  let e : V := lp.single 2 i 1
  have hb : ‖mv (Chart.columns E.symm A) (E e) i‖ ≤
      ‖E e‖ * ‖rowSize (Chart.columns E.symm A) i‖ :=
    row_bound _ _ _
  have he : mv (Chart.columns E.symm A) (E e) = E.symm (mv A (E e)) :=
    leftHS_apply E.symm.toContinuousLinearEquiv.toContinuousLinearMap A (E e)
  rw [he,edge18_coordinates E d h,E.symm_apply_apply,E.norm_map,unit18 i,one_mul] at hb
  simpa only [e,lp.single_apply_self,mul_one,norm_symbol] using hb

theorem edge18_superlevel {t : ℝ} (ht : 0 < t) : {i | t < |d i|}.Finite := by
  let z := rowSize (Chart.columns E.symm A)
  have hp : 0 < (2:ENNReal).toReal := by norm_num
  have he := ((lp.memℓp z).summable hp).tendsto_cofinite_zero.eventually_lt_const
    (Real.rpow_pos_of_pos ht (2:ENNReal).toReal)
  apply (Filter.eventually_cofinite.mp he).subset
  intro i hi
  change ¬ ‖z i‖ ^ (2:ENNReal).toReal < _
  exact not_lt.mpr (Real.rpow_le_rpow ht.le ((le_of_lt hi).trans (edge18_row_bound E d h i)) hp.le)

theorem edge18_lower_certificate {n : ℕ} {a : ℝ} {s : Finset ℕ} (hs : s.card = n+1)
    (hl : ∀ i ∈ s, a ≤ d i) : a ≤ edgeRank18 A n := by
  apply score18_le
  let F := E.toLinearEquiv.toLinearMap.comp (inject18 s)
  refine .inr ⟨s,hs,F,E.injective.comp (inject18_inj s),?_⟩
  intro x hx
  have hb (j : ℕ) := (abs_le.mp (edge18_basis_bound E d h j)).2
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  apply (edge18_interval E d h ((hl k hk).trans (hb k)) (F x) hx ?_).1
  intro j hj
  refine ⟨hl j ?_,hb j⟩
  by_contra hn
  apply hj
  change E.symm (E (inject18 s x)) j = 0
  rw [E.symm_apply_apply,inject18_off s x j hn]

theorem edge18_upper_certificate {n : ℕ} {a : ℝ} {s : Finset ℕ} (hs : s.card ≤ n)
    (ha : 0 ≤ a) (hu : ∀ i ∉ s, d i ≤ a) : edgeRank18 A n ≤ a := by
  apply csSup_le (scores18_nonempty A n)
  apply edge18_rank_test ha hs (project18 E s)
  intro v hv he
  apply (edge18_interval E d h ((neg_nonpos.mpr (norm_nonneg A)).trans ha) v hv ?_).2
  intro j hj
  refine ⟨(abs_le.mp (edge18_basis_bound E d h j)).1,hu j ?_⟩
  intro hjs
  apply hj
  exact congrFun he ⟨j,hjs⟩

theorem edge18_positive (i : ℕ) (hi : 0 < d i) : ∃ n, edgeRank18 A n = d i := by
  have hf : {j | d i < d j}.Finite :=
    (edge18_superlevel E d h hi).subset fun j hj => (show d i < d j from hj).trans_le (le_abs_self (d j))
  let s := hf.toFinset
  have he (j : ℕ) : j ∈ s ↔ d i < d j := hf.mem_toFinset
  refine ⟨s.card,le_antisymm
    (edge18_upper_certificate E d h (s:=s) le_rfl hi.le fun j hj => le_of_not_gt (mt (he j).mpr hj))
    (edge18_lower_certificate E d h (s:=insert i s) (Finset.card_insert_of_notMem
      (mt (he i).mp (lt_irrefl _))) ?_)⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|hm
  · exact le_rfl
  exact ((he j).mp hm).le

end KAMDrift.MatrixNF

end
end

/- KAMAuto.EdgeList -/
section

/-! A fixed list of all eigenvalues. Label 0 denotes the centre. Odd
labels count positive values, even nonzero labels count negative values.
No eigenbasis is used in the definition of the labels. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite

def edgeList18 (A : HS) : ℕ → ℝ
  | 0 => 0
  | l+1 => if l%2 = 0 then edgeRank18 A (l/2) else -edgeRank18 (-A) (l/2)

@[simp] theorem edgeList18_zero (A : HS) : edgeList18 A 0 = 0 := rfl

theorem edgeList18_odd (A : HS) (n : ℕ) : edgeList18 A (2*n+1) = edgeRank18 A n := by
  rw [edgeList18,if_pos (by omega),show 2*n/2 = n by omega]

theorem edgeList18_even (A : HS) (n : ℕ) : edgeList18 A (2*n+2) = -edgeRank18 (-A) n := by
  rw [edgeList18,if_neg (by omega),show (2*n+1)/2 = n by omega]

theorem edgeList18_bound (A : HS) (l : ℕ) : |edgeList18 A l| ≤ ‖A‖ := by
  cases l with
  | zero => simp
  | succ j =>
    rw [edgeList18]
    split
    · rw [abs_of_nonneg (edgeRank18_nonneg _ _)]
      exact edgeRank18_bound _ _
    rw [abs_neg,abs_of_nonneg (edgeRank18_nonneg _ _)]
    exact (edgeRank18_bound _ _).trans_eq (norm_neg A)

theorem edgeList18_op_lip (A B : HS) (l : ℕ) :
    |edgeList18 A l - edgeList18 B l| ≤ ‖mv A-mv B‖ := by
  cases l with
  | zero => simp
  | succ j =>
    rw [edgeList18,edgeList18]
    split
    · exact edgeRank18_op_lip _ _ _
    rw [neg_sub_neg,abs_sub_comm]
    apply (edgeRank18_op_lip _ _ _).trans_eq
    rw [map_neg,map_neg,neg_sub_neg,norm_sub_rev]

theorem edgeList18_lip (A B : HS) (l : ℕ) :
    |edgeList18 A l - edgeList18 B l| ≤ ‖A-B‖ := by
  apply (edgeList18_op_lip A B l).trans
  rw [← map_sub]
  exact (mv (A-B)).opNorm_le_bound (norm_nonneg _) (mv_bound _)

theorem edgeList18_covers {A : HS} (E : V ≃ₗᵢ[ℂ] V) (d : ℕ → ℝ)
    (h : ∀ i, mv A (E (lp.single 2 i 1)) = symbol (d i) • E (lp.single 2 i 1)) :
    ∃ l : ℕ → ℕ, ∀ i, edgeList18 A (l i) = d i := by
  have each (i : ℕ) : ∃ l, edgeList18 A l = d i := by
    rcases lt_trichotomy 0 (d i) with hi|hi|hi
    · obtain ⟨n,hn⟩ := edge18_positive E d h i hi
      exact ⟨2*n+1,(edgeList18_odd _ n).trans hn⟩
    · exact ⟨0,hi⟩
    have hn (j : ℕ) : mv (-A) (E (lp.single 2 j 1)) = symbol (-d j) • E (lp.single 2 j 1) := by
      rw [map_neg,neg_apply,h,show symbol (-d j) = -symbol (d j) by simp [symbol],neg_smul]
    obtain ⟨n,he⟩ := edge18_positive E (fun j => -d j) hn i (neg_pos.mpr hi)
    exact ⟨2*n+2,by rw [edgeList18_even,he,neg_neg]⟩
  exact Classical.axiomOfChoice each

end KAMDrift.MatrixNF

end
end
