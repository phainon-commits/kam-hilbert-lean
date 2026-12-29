import Base32.Part12

/- KAMAuto.Edge -/
section

/-! An approximation bound of codimension n controls both signed labels
of rank n. Only the original action on the kernel of a test map is used. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

def TailRank18 (A : HS) (n : ℕ) (r : ℝ) : Prop :=
  ∃ t : Finset ℕ, t.card ≤ n ∧ ∃ G : V →ₗ[ℂ] (t → ℂ),
    ∀ v : V, ‖v‖ = 1 → G v = 0 → ‖mv A v‖ ≤ r

variable {A : HS} {n : ℕ} {r γ τ : ℝ}

theorem TailRank18.neg (h : TailRank18 A n r) : TailRank18 (-A) n r := by
  obtain ⟨t,ht,G,hG⟩ := h
  refine ⟨t,ht,G,fun v hv hg => ?_⟩
  rw [map_neg,neg_apply,norm_neg]
  exact hG v hv hg

theorem TailRank18.bound (h : TailRank18 A n r) (hr : 0 ≤ r) : edgeRank18 A n ≤ r := by
  obtain ⟨t,ht,G,hG⟩ := h
  apply csSup_le (scores18_nonempty A n)
  apply edge18_rank_test hr ht G
  intro v hv he
  refine (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans
    ((norm_inner_le_norm v _).trans ?_))
  rw [hv,one_mul]
  exact hG v hv he

theorem TailRank18.approx {t : Finset ℕ} (ht : t.card ≤ n)
    (G : V →ₗ[ℂ] (t → ℂ)) (R : V →L[ℂ] V) (hR : ∀ v, G v = 0 → R v = 0)
    (hd : ‖mv A-R‖ ≤ r) : TailRank18 A n r := by
  refine ⟨t,ht,G,fun v hv hz => ?_⟩
  have hb := (mv A-R).le_opNorm v
  rw [sub_apply,hR v hz,sub_zero,hv,mul_one] at hb
  exact hb.trans hd

theorem edgeList18_tail (hg : 0 < γ) (ht : 0 ≤ τ)
    (h : ∀ n : ℕ, TailRank18 A n (γ/((2*(n:ℝ)+3)^τ))) (l : ℕ) :
    |edgeList18 A l| * ((l:ℝ)+1)^τ ≤ γ := by
  cases l with
  | zero => simpa using hg.le
  | succ j =>
    let n := j/2
    let D := (2*(n:ℝ)+3)^τ
    have hd : 0 < D := by unfold D; positivity
    have hu : ((↑(j+1:ℕ):ℝ)+1)^τ ≤ D := by
      apply Real.rpow_le_rpow (by positivity) _ ht
      have hn : j+1+1 ≤ 2*n+3 := by unfold n; omega
      exact_mod_cast hn
    apply le_trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
    rw [← le_div_iff₀ hd,edgeList18]
    split
    · rw [abs_of_nonneg (edgeRank18_nonneg _ _)]
      exact (h n).bound (div_pos hg hd).le
    rw [abs_neg,abs_of_nonneg (edgeRank18_nonneg _ _)]
    exact (h n).neg.bound (div_pos hg hd).le

end KAMDrift.MatrixNF

end
end

/- KAMAuto.Weak -/
section

/-! Counting the signed labels by Hilbert–Schmidt mass alone. Finite
sums suffice, so there is no choice of a parameter-dependent ordering
of eigenvectors and no gap between consecutive eigenvalues is needed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite

variable {A : HS} (E : V ≃ₗᵢ[ℂ] V) (d : ℕ → ℝ)
    (h : ∀ i, mv A (E (lp.single 2 i 1)) = symbol (d i) • E (lp.single 2 i 1))

include h

theorem weak18_sum (s : Finset ℕ) : ∑ i ∈ s, |d i|^2 ≤ ‖A‖^2 := by
  let z := rowSize (Chart.columns E.symm A)
  have hp : 0 < (2:ENNReal).toReal := by norm_num
  have hsum := ((lp.memℓp z).summable hp).sum_le_tsum s
    (fun i _ => Real.rpow_nonneg (norm_nonneg (z i)) _)
  rw [← lp.norm_rpow_eq_tsum hp] at hsum
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_ofNat] at hsum
  have hz : ‖z‖ = ‖A‖ := (rowSize_eq _).trans ((Chart.columns E.symm).norm_map A)
  rw [hz] at hsum
  exact (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (abs_nonneg _) (edge18_row_bound E d h i) 2).trans hsum

/-- A strict superlevel set has at most n elements at the threshold
corresponding to n+1 directions of equal mass. -/
theorem weak18_card {r : ℝ} {n : ℕ} (hr : 0 < r)
    (hb : ‖A‖^2 ≤ ((n:ℝ)+1)*r^2) :
    (edge18_superlevel E d h hr).toFinset.card ≤ n := by
  let s := (edge18_superlevel E d h hr).toFinset
  change s.card ≤ n
  by_contra hn
  have hcard : (n:ℝ)+1 ≤ s.card := by exact_mod_cast (show n+1 ≤ s.card by omega)
  have hlt : ∑ _i ∈ s, r^2 < ∑ i ∈ s, |d i|^2 := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
    intro i hi
    have hri : r < |d i| := (edge18_superlevel E d h hr).mem_toFinset.mp hi
    nlinarith only [hr,hri]
  rw [Finset.sum_const,nsmul_eq_mul] at hlt
  exact (not_lt_of_ge ((weak18_sum E d h s).trans
    (hb.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))))) hlt

theorem weak18_rank (n : ℕ) : (edgeRank18 A n)^2 * ((n:ℝ)+1) ≤ ‖A‖^2 := by
  by_cases hz : ‖A‖ = 0
  · rw [le_antisymm ((edgeRank18_bound A n).trans_eq hz) (edgeRank18_nonneg A n)]
    simp
  have hn : 0 < (n:ℝ)+1 := by positivity
  let r := Real.sqrt (‖A‖^2/((n:ℝ)+1))
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos (sq_pos_of_ne_zero hz) hn)
  have he : r^2 = ‖A‖^2/((n:ℝ)+1) := Real.sq_sqrt (by positivity)
  have hc := weak18_card E d h (n:=n) hr
    (by rw [he,mul_div_cancel₀ _ hn.ne'])
  have hbound : edgeRank18 A n ≤ r := by
    apply edge18_upper_certificate E d h hc hr.le
    intro i hi
    refine (le_abs_self _).trans (le_of_not_gt ?_)
    exact fun hh => hi ((edge18_superlevel E d h hr).mem_toFinset.mpr hh)
  apply (le_div_iff₀ hn).mp
  exact (pow_le_pow_left₀ (edgeRank18_nonneg _ _) hbound 2).trans_eq he

/-- Interlacing the two signs costs a factor of at most three, including
the extra zero at the head of the list. -/
theorem weak18_sharp (l : ℕ) : |edgeList18 A l|^2 * ((l:ℝ)+1) ≤ 3*‖A‖^2 := by
  cases l with
  | zero => simp
  | succ j =>
    have hn : ((↑(j+1:ℕ):ℝ)+1) ≤ 3*((↑(j/2:ℕ):ℝ)+1) := by
      exact_mod_cast (show j+1+1 ≤ 3*(j/2+1) by omega)
    apply (mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans
    rw [edgeList18]
    split
    · rw [sq_abs]
      linarith only [weak18_rank E d h (j/2)]
    have hneg (i : ℕ) : mv (-A) (E (lp.single 2 i 1)) =
        symbol (-d i) • E (lp.single 2 i 1) := by
      rw [map_neg,neg_apply,h,show symbol (-d i) = -symbol (d i) by simp [symbol],neg_smul]
    have he := weak18_rank E (fun i => -d i) hneg (j/2)
    rw [norm_neg] at he
    rw [abs_neg,sq_abs]
    linarith only [he]

theorem weak18 (l : ℕ) : |edgeList18 A l|^2 * ((l:ℝ)+1) ≤ 4*‖A‖^2 :=
  (weak18_sharp E d h l).trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem weak18_tail {γ t L : ℝ} (hg : 0 < γ) (hm : 2*‖A‖ ≤ γ) (hL : 1 ≤ L)
    (l : ℕ) (hl : L^(2*t) < (l:ℝ)) : |edgeList18 A l| * L^t ≤ γ := by
  have hL' := zero_le_one.trans hL
  have he : (L^t)^2 = L^(2*t) := by
    rw [← Real.rpow_mul_natCast hL',Nat.cast_ofNat,mul_comm t]
  have hs : (|edgeList18 A l| * L^t)^2 ≤ γ^2 := by
    rw [mul_pow,he]
    apply (mul_le_mul_of_nonneg_left (hl.le.trans (le_add_of_nonneg_right zero_le_one))
      (sq_nonneg _)).trans
    apply (weak18 E d h l).trans
    calc
      4*‖A‖^2 = (2*‖A‖)^2 := by ring
      _ ≤ γ^2 := pow_le_pow_left₀ (by positivity) hm _
  exact le_of_sq_le_sq hs hg.le

end KAMDrift.MatrixNF

end
end

/- KAMAuto.Restore -/
section

/-! Recover every pair of labels from the tests at the three scales.
At any one scale the loss from discarding two tails is at most 2γ. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Divisor KAMInfinite

private theorem restore18_compare {L s τ γ z a b u v u' v' : ℝ}
    (hL : 1 ≤ L) (hs : s ≤ τ)
    (hscreen : 5*γ ≤ |z + ((a+u') - (b+v'))| * L^s)
    (hu : |u-u'| * L^s ≤ γ) (hv : |v-v'| * L^s ≤ γ) :
    3*γ ≤ |z + ((a+u) - (b+v))| * L^τ := by
  have hx : |z + ((a+u') - (b+v'))| ≤
      |z + ((a+u) - (b+v))| + (|u-u'| + |v-v'|) := by
    rw [show z + ((a+u') - (b+v')) = z + ((a+u) - (b+v)) - ((u-u')-(v-v')) by ring]
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))
  have hy := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (zero_le_one.trans hL) s)
  simp only [add_mul] at hy
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hs)
    (abs_nonneg _))
  linarith only [hy,hscreen,hu,hv]

variable {d : ℕ}

theorem Screens18.restore {b : Mode d → ℕ → Frequency d → ℕ → ℝ}
    {γ t τ : ℝ} {x : Frequency d} {k : Mode d} {a : ℕ → ℝ} {A : HS}
    (h : Screens18 b γ t x) (ht : 0 ≤ t) (hτ : 13*t ≤ τ) (hg : 0 < γ)
    (hk : k ≠ 0) (E : V ≃ₗᵢ[ℂ] V) (w : ℕ → ℝ)
    (he : ∀ i, mv A (E (lp.single 2 i 1)) = symbol (w i) • E (lp.single 2 i 1))
    (hm : 2*‖A‖ ≤ γ) (hb : ∀ l i, b k l x i = a i + edgeList18 A l)
    (l r i j : ℕ) :
    3*γ ≤ |mode k x + ((a i + edgeList18 A l) - (a j + edgeList18 A r))| * length₁ k ^ τ := by
  have hL := length_one hk
  have hz : ((0 : ℕ) : ℝ) ≤ length₁ k ^ (0:ℝ) := by simp
  have hw : length₁ k ^ (2*t) ≤ length₁ k ^ (6*t) :=
    Real.rpow_le_rpow_of_exponent_le hL (by linarith only [ht])
  have tail (n : ℕ) (hn : length₁ k ^ (6*t) < (n:ℝ)) :
      |edgeList18 A n| * length₁ k ^ (3*t) ≤ γ :=
    weak18_tail E w he hg hm hL n (by rw [show 2*(3*t) = 6*t by ring]; exact hn)
  have fine (hl : (l:ℝ) ≤ length₁ k ^ (6*t)) (hr : (r:ℝ) ≤ length₁ k ^ (6*t)) :
      3*γ ≤ |mode k x + ((a i + edgeList18 A l) - (a j + edgeList18 A r))| *
        length₁ k ^ τ := by
    have H := h.fine k hk l r hl hr i j
    rw [hb,hb] at H
    exact restore18_compare hL hτ H (by simpa using hg.le) (by simpa using hg.le)
  rcases le_or_gt (l:ℝ) (length₁ k ^ (2*t)) with hl|hl
  · rcases le_or_gt (r:ℝ) (length₁ k ^ (6*t)) with hr|hr
    · exact fine (hl.trans hw) hr
    have H := h.left k hk l 0 hl hz i j
    rw [hb,hb] at H
    exact restore18_compare hL (by linarith only [ht,hτ]) H (by simpa using hg.le)
      (by simpa using tail r hr)
  rcases le_or_gt (r:ℝ) (length₁ k ^ (2*t)) with hr|hr
  · rcases le_or_gt (l:ℝ) (length₁ k ^ (6*t)) with hl'|hl'
    · exact fine hl' (hr.trans hw)
    have H := h.right k hk 0 r hz hr i j
    rw [hb,hb] at H
    exact restore18_compare hL (by linarith only [ht,hτ]) H (by simpa using tail l hl')
      (by simpa using hg.le)
  have H := h.both k hk 0 0 hz hz i j
  rw [hb,hb] at H
  exact restore18_compare hL (by linarith only [ht,hτ]) H
    (by simpa using weak18_tail E w he hg hm hL l hl)
    (by simpa using weak18_tail E w he hg hm hL r hr)

end KAMDrift.MatrixNF

end
end

/- KAMAuto.Large -/
section

/-! A common compact survivor set for all four branch windows. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {D t γ : ℝ} {Ω : Set (Frequency (n+1))}

theorem closed_screens18 {b : Mode d → ℕ → Frequency d → ℕ → ℝ}
    (hb : ∀ k l, KAMDrift.Regular (b k l)) (γ t : ℝ) :
    IsClosed {x | Screens18 b γ t x} := by
  let S (τ u v : ℝ) := {x | Screen18 b (5*γ) τ u v x}
  have hS (τ u v : ℝ) : IsClosed (S τ u v) := closed_screen18 hb _ _ _ _
  have he : {x | Screens18 b γ t x} =
      (S t 0 0 ∩ S (3*t) (2*t) 0) ∩ (S (3*t) 0 (2*t) ∩ S (13*t) (6*t) (6*t)) := by
    ext x
    exact ⟨fun h => ⟨⟨h.both,h.left⟩,h.right,h.fine⟩,fun h =>
      ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩⟩
  rw [he]
  exact ((hS _ _ _).inter (hS _ _ _)).inter ((hS _ _ _).inter (hS _ _ _))

variable {b : Mode (n+1) → ℕ → Frequency (n+1) → ℕ → ℝ}

theorem screens_loss18 (hb : ∀ k l, KAMDrift.Regular (b k l))
    (hd : ∀ k l r x i, b k l x i - b k r x i = b k l x 0 - b k r x 0)
    (hD : 0 ≤ D) (ht : (n:ℝ)+2 < t) (hg : 0 < γ) (h1 : γ ≤ 1/5)
    (hΩ : ∀ x ∈ Ω, ∀ j, |x j| ≤ D) :
    volume {x ∈ Ω | ¬ Screens18 b γ t x} ≤ ENNReal.ofReal (80*pairCost n D t * γ) := by
  let E (τ u v : ℝ) := {x ∈ Ω | ¬ Screen18 b (5*γ) τ u v x}
  let c := 4*pairCost n D t * (5*γ)
  have ht' : 0 ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hc : 0 ≤ c := by
    have h := pairCost_nonneg n hD t
    unfold c
    positivity
  have hw {τ u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : τ = t+u+v) :
      volume (E τ u v) ≤ ENNReal.ofReal c := by
    rw [he]
    exact weighted_loss18 hb hd hD ht (by positivity) (by linarith only [h1]) hΩ hu hv
  have sub : {x ∈ Ω | ¬ Screens18 b γ t x} ⊆
      (E t 0 0 ∪ E (3*t) (2*t) 0) ∪ (E (3*t) 0 (2*t) ∪ E (13*t) (6*t) (6*t)) := by
    rintro x ⟨hx,hn⟩
    by_contra h
    exact hn ⟨Classical.byContradiction fun e => h (.inl (.inl ⟨hx,e⟩)),
              Classical.byContradiction fun e => h (.inl (.inr ⟨hx,e⟩)),
              Classical.byContradiction fun e => h (.inr (.inl ⟨hx,e⟩)),
              Classical.byContradiction fun e => h (.inr (.inr ⟨hx,e⟩))⟩
  refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
  rw [show 80*pairCost n D t * γ = (c+c)+(c+c) by unfold c; ring,
    ENNReal.ofReal_add (add_nonneg hc hc) (add_nonneg hc hc),ENNReal.ofReal_add hc hc]
  exact add_le_add
    ((measure_union_le _ _).trans (add_le_add
      (hw le_rfl le_rfl (by ring)) (hw (by positivity) le_rfl (by ring))))
    ((measure_union_le _ _).trans (add_le_add
      (hw le_rfl (by positivity) (by ring)) (hw (by positivity) (by positivity) (by ring))))

theorem large18 (hb : ∀ k l, KAMDrift.Regular (b k l))
    (hd : ∀ k l r x i, b k l x i - b k r x i = b k l x 0 - b k r x 0)
    (hD : 0 ≤ D) (ht : (n:ℝ)+2 < t) (hg : 0 < γ) (h1 : γ ≤ 1/5) (hc : IsCompact Ω)
    (hΩ : ∀ x ∈ Ω, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (80*pairCost n D t * γ) < volume Ω) :
    ∃ S, Large Ω S (80*pairCost n D t * γ) ∧ ∀ x ∈ S, Screens18 b γ t x := by
  have hl := screens_loss18 hb hd hD ht hg h1 hΩ
  refine ⟨{x ∈ Ω | Screens18 b γ t x},⟨fun _ h => h.1,hc.inter_right (closed_screens18 hb γ t),
    positive_survivors (hl.trans_lt hv),(measure_mono ?_).trans hl⟩,fun _ h => h.2⟩
  exact fun _ h => ⟨h.1,fun e => h.2 ⟨h.1,e⟩⟩

end KAMDrift.MatrixNF

end
end

/- KAMAuto.StepTail -/
section

/-! Retain the coefficient equation of a moving-step remainder. The two
weighted inputs are left explicit, so the same estimate applies when the
linear inverse is taken at different shifted spectra. -/

noncomputable section
namespace KAMDrift.MatrixNF.StepTail
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay

variable {d : ℕ} {a : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s M q : ℝ} {F R R' : MatrixData d}
variable {e e' x x' : W d}
variable [DecidablePred b]

private def halfGen_StepTail (hb : Tail b ρ s q) (x : W d) : W d :=
  (2:ℂ)⁻¹ • encode ((raw_wiener ρ x).restrict hb.le)

private def tailData (hb : Tail b ρ s q) (x : W d) : W d :=
  encode (((raw_wiener ρ x).sub (hb.filt (raw_wiener ρ x))).restrict hb.le)

def Solved (M : ℝ) (hb : Tail b ρ s q) (hs : 0 ≤ s) (e x : W d) (R : MatrixData d) : Prop :=
  ∃ u : W d, R = raw s u ∧ ‖u‖ ≤ 4*q*M ∧
    u - op hs (halfGen_StepTail hb x) u = tailData hb e

theorem solve
    (hbe : ∀ k, b (-k) ↔ b k) (hb : Tail b ρ s q)
    (hs : 0 ≤ s) (ht : dagger e = -e) (ha : dagger x = -x)
    (hbound : ‖e‖ ≤ 2*M) (hsize : size ρ (raw ρ x) ≤ 1/4)
    (hid : ∀ z ∈ strip d ρ, let y := (2:ℂ)⁻¹ • synth (raw ρ x) z
           synth (raw ρ e) z = synth F z + action y (center a ρ e) - action (-y) (synth F z)) :
    ∃ R : MatrixData d, Wiener s R ∧ Anti R ∧ size s R ≤ 4*q*M ∧ Solved M hb hs e x R ∧
      ∀ z ∈ strip d s,
        let y := (2:ℂ)⁻¹ • synth (raw ρ x) z
        synth R z - action y (synth R z) =
          synth F z - synth (filterModes b (raw ρ e)) z + action y (center a ρ e)
            - action (-y) (synth F z) := by
  have he := raw_wiener ρ e
  have hc := hb.filt he
  have hw := (he.sub hc).restrict hb.le
  have hx := raw_wiener ρ x
  have hv := hx.restrict hb.le
  let y := (2:ℂ)⁻¹ • encode hv
  have hy : dagger y = -y := by
    unfold y
    rw [dagger_half,(anti_raw ρ ha).encode_skew,smul_neg]
  have hy' : ‖y‖ ≤ (1/4:ℝ)/2 := by
    unfold y
    rw [half_bound,norm_encode]
    exact div_le_div_of_nonneg_right ((size_restrict_le hx hb.le).trans hsize) (by norm_num)
  have hwt := (skew_tail hbe (anti_raw ρ ht)).encode_skew hw
  obtain ⟨u,hu,hu',hu''⟩ := tail_solution hs hwt hy hy'
  have hb' : ‖u‖ ≤ 4*q*M := by
    have hh := hb.small he
    rw [raw_size] at hh
    rw [norm_encode] at hu''
    linarith [mul_le_mul_of_nonneg_left hbound hb.nonneg]
  refine ⟨raw s u,raw_wiener _ _,anti_raw _ hu',(raw_size s u).trans_le hb',⟨u,rfl,hb',hu⟩,?_⟩
  intro z hz
  have id := hid z (mem_larger hz hb.le)
  have hw' : evalW hz (encode hw) =
      synth (raw ρ e) z - synth (filterModes b (raw ρ e)) z := by
    rw [read_encode,(he.restrict hb.le).synth_sub (hc.restrict hb.le) hz]
  have hr := congrArg (evalW hz) hu
  dsimp only [y] at hr
  rw [map_sub,read_op,map_smul,read_encode,hw',evalW_apply] at hr
  dsimp only at id ⊢
  rw [hr,id]
  abel

private theorem raw_sub_StepTail (ρ : ℝ) (x y : W d) : raw ρ (x-y) = raw ρ x - raw ρ y := by
  funext k
  simp only [raw,lp.coeFn_sub,Pi.sub_apply,smul_sub]

private theorem tail_dist (hb : Tail b ρ s q) (x y : W d) :
    ‖tailData hb x-tailData hb y‖ ≤ q*‖x-y‖ := by
  have h := hb.small (raw_wiener ρ (x-y))
  rw [raw_size,raw_sub_StepTail] at h
  have he : filterModes b (raw ρ x - raw ρ y) =
      filterModes b (raw ρ x) - filterModes b (raw ρ y) := by
    funext k
    simp only [filterModes,Pi.sub_apply]
    split <;> simp
  rw [he,sub_sub_sub_comm] at h
  rwa [tailData,tailData,encode_dist]

private theorem half_dist_StepTail (hb : Tail b ρ s q) (x y : W d) :
    ‖halfGen_StepTail hb x-halfGen_StepTail hb y‖ ≤ ‖x-y‖/2 := by
  rw [halfGen_StepTail,halfGen_StepTail,← smul_sub,half_bound,encode_dist,← raw_sub_StepTail]
  exact div_le_div_of_nonneg_right
    ((size_restrict_le (raw_wiener ρ (x-y)) hb.le).trans_eq (raw_size _ _)) (by norm_num)

private theorem half_small (hb : Tail b ρ s q) (x : W d)
    (hx : size ρ (raw ρ x) ≤ 1/4) : ‖halfGen_StepTail hb x‖ ≤ (1/4:ℝ)/2 := by
  rw [halfGen_StepTail,half_bound,norm_encode]
  exact div_le_div_of_nonneg_right
    ((size_restrict_le (raw_wiener ρ x) hb.le).trans hx) (by norm_num)

private theorem solved_dist {u u' y y' w w' : W d} {hs : 0 ≤ s}
    (hu : u - op hs y u = w) (hu' : u' - op hs y' u' = w')
    (hy : ‖y‖ ≤ (1/4:ℝ)/2) (hy' : ‖y'‖ ≤ (1/4:ℝ)/2)
    (hb : ‖u'‖ ≤ 4*q*M) :
    ‖u-u'‖ ≤ 2*‖w-w'‖ + 24*q*M*‖y-y'‖ := by
  have he : (u-u') - op hs y (u-u') = w-w' + (op hs y-op hs y') u' := by
    rw [map_sub,sub_apply,← hu,← hu']; abel
  have ha := ((op hs y).le_opNorm (u-u')).trans
    (mul_le_mul_of_nonneg_right (op_small hs hy le_rfl) (norm_nonneg _))
  have hc := op_change hs (y:=y) (v:=y') (by linarith) (by linarith)
  have hd := ((op hs y-op hs y').le_opNorm u').trans
    (mul_le_mul hc hb (norm_nonneg _) (by positivity))
  have hn := norm_le_norm_sub_add (u-u') (op hs y (u-u'))
  rw [he] at hn
  linarith only [hn,ha,hd,norm_add_le (w-w') ((op hs y-op hs y') u')]

theorem compare {hb : Tail b ρ s q} {hs : 0 ≤ s} (hm : 0 ≤ M)
    (hx : size ρ (raw ρ x) ≤ 1/4) (hx' : size ρ (raw ρ x') ≤ 1/4)
    (hr : Solved M hb hs e x R) (hr' : Solved M hb hs e' x' R') :
    size s (R-R') ≤ 2*q*‖e-e'‖ + 12*q*M*‖x-x'‖ := by
  obtain ⟨u,rfl,_,hu⟩ := hr
  obtain ⟨u',rfl,hb',hu'⟩ := hr'
  rw [← raw_sub_StepTail,raw_size]
  have H := solved_dist hu hu' (half_small hb x hx) (half_small hb x' hx') hb'
  have hq := hb.nonneg
  linarith only [H,tail_dist hb e e',mul_le_mul_of_nonneg_left
    (half_dist_StepTail hb x x') (show 0 ≤ q*M by positivity)]

end KAMDrift.MatrixNF.StepTail

end
end

/- KAMAuto.StepRaw -/
section

/-! A moving step retaining both nonlinear coefficient equations. The
inverse may be any bounded solution operator for the current block. -/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ s M g N U V : ℝ} {F R F' R' : MatrixData d}
variable {B C B' C' : HS} {H H' : Point d → HS}
variable {L L' : W d →L[ℂ] W d}

/-- A single choice of coefficients simultaneously gives the actual change
of variables and the data needed to compare at distinct parameters. -/
structure RawStep (L : W d →L[ℂ] W d) (g N : ℝ) (ω : Frequency d) (a : ℕ → ℝ)
    (B : HS) (F : MatrixData d) (ρ s M : ℝ) (C : HS) (H : Point d → HS)
    (R : MatrixData d) : Prop where
  step : Moving ω a B F ρ s M g N C H R
  pos : 0 < g
  opBound : ‖L‖ ≤ g⁻¹
  tail : Tail (fun k : Mode d => length₁ k ≤ N) ρ s (Real.exp (-(ρ-s)*N))
  witness : ∃ e : W d, ‖e‖ ≤ 2*M ∧
    e = update (step.positive.le.trans step.width) L (proj d a) (encode step.input) e ∧
    C = center a ρ e ∧ H = gauge ρ (raw ρ (L e)) ∧ size ρ (raw ρ (L e)) ≤ 1/4 ∧
    StepTail.Solved M tail step.positive.le e (L e) R

theorem raw_step (hL : ‖L‖ ≤ g⁻¹) (hsk : ∀ e, dagger e = -e → dagger (L e) = -(L e))
    (hrec : ∀ (e : W d) (k : Mode d) (i : ℕ × ℕ), symbol (mode k ω + diff a i) * (L e k i) =
      (if length₁ k ≤ N then e k i else 0) - proj d a e k i + (mm B (L e k) - mm (L e k) B) i)
    (hg : 0 < g) (hs : 0 < s) (hw : s < ρ) (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M)
    (hsmall : g⁻¹*M ≤ 1/32) : ∃ C H R, RawStep L g N ω a B F ρ s M C H R := by
  have hρ := hs.le.trans hw.le
  have hp := (norm_encode hf).trans_le hm
  obtain ⟨e,he,hb',ht,_⟩ := fixed_iterates hρ hL (proj_norm d a) hp hsmall
    (ha.encode_skew hf) hsk (fun _ => proj_skew a)
  have hdist := fixed_quadratic hρ hL (proj_norm d a) hp hsmall hb' he
  have first : ‖center a ρ e - block (diff a) F‖ ≤ 9*g⁻¹*M^2 := by
    have h1 := (center_dist a ρ e (encode hf)).trans hdist
    rwa [center,center,raw_encode] at h1
  let X := raw ρ (L e)
  have hx : Wiener ρ X := raw_wiener _ _
  have ax : Anti X := anti_raw ρ (hsk _ ht)
  have gen : size ρ X ≤ 2*(g⁻¹*M) := by
    rw [show X = raw ρ (L e) by rfl,raw_size]
    apply (L.le_opNorm _).trans
    exact (mul_le_mul hL hb' (norm_nonneg _) (inv_nonneg.mpr hg.le)).trans_eq (by ring)
  have sx : size ρ X ≤ 1/4 := gen.trans (by linarith)
  have hid (z) (hz : z ∈ strip d ρ) :
      let y := (2:ℂ)⁻¹ • synth X z
      synth (raw ρ e) z = synth F z + action y (center a ρ e) - action (-y) (synth F z) := by
    have h1 := congrArg (evalW hz) he
    rw [update,map_sub,map_add,read_op,read_op,map_neg,map_smul,proj_eq a e ρ,read_block,
      read_encode] at h1
    exact h1
  have tail := tail_cut d N ρ (sub_pos.mpr hw)
  rw [sub_sub_cancel] at tail
  have even : ∀ k : Mode d, length₁ (-k) ≤ N ↔ length₁ k ≤ N := by
    intro k
    simp [length₁]
  obtain ⟨R,hR,hA,hB,htail,hi⟩ := StepTail.solve even tail hs.le ht (hsk _ ht) hb' sx hid
  have sg := gauge_spec hρ hx sx
  have sz (z) (hz : z ∈ strip d ρ) := (hx.norm_synth hz).trans sx
  have close (z) (hz : z ∈ strip d ρ) : ‖gauge ρ X z‖ ≤ 4*(g⁻¹*M) := by
    apply (gauge_bound (sg.2 z hz) (sz z hz)).trans
    linarith [(hx.norm_synth hz).trans gen]
  have hzθ (θ : Frequency d) := (real_lift θ).mem (hs.trans hw)
  refine ⟨center a ρ e,gauge ρ X,R,⟨⟨hs,hw.le,hf,ha,hm,fun i j => center_off a ρ e,
    center_skew a ρ ht,(norm_block_le _ (raw_wiener ρ e)).trans
      ((raw_size ρ e).trans_le hb'),first,sg.1,close,
    fun θ v => cayley_isometry hx ax θ (hzθ θ) _ (sg.2 _ (hzθ θ)) (sz _ (hzθ θ)) v,
    hR,hA,hB,?_⟩,hg,hL,tail,⟨e,hb',he,rfl,rfl,sx,htail⟩⟩⟩
  intro r hr hsr
  have hr' := hsr.trans hw
  have hzr := fun {z} (hz : z ∈ strip d r) => mem_larger hz hr'.le
  have hc := moving_recovered e (L e) (hrec e) hr'
  have cont := ((wiener_cont (cut_wiener N (raw_wiener ρ e)).1 hr').sub
    (continuousOn_const (c := center a ρ e))).add
      ((adBlock B).continuous.comp_continuousOn (wiener_cont hx hr'))
  obtain ⟨D,hD,hed⟩ := cayley_covariant hc cont (sg.1 r hr hr')
    (fun z hz => sg.2 z (hzr hz)) (fun z hz => sz _ (hzr hz))
  refine ⟨⟨hD.1,?_⟩,gauge_period _ _,fun z hz => close z (hzr hz),
    fun z hz => invert_gauge ((close z (hzr hz)).trans (by linarith))⟩
  intro z hz i
  rw [hD.2 z hz i,moving_algebra B (synth F z) (synth (cut N (raw ρ e)) z)
    (center a ρ e) (synth R z) _ _ _ (sz z (hzr hz)) (sg.2 z (hzr hz))
    (hed z hz) (hi z (mem_larger hz hsr.le))]
  rfl

/-- The same inverse estimate controls drift, remainder and change of variables. -/
theorem RawStep.variation (t : RawStep L g N ω a B F ρ s M C H R)
    (t' : RawStep L' g N ν a' B' F' ρ s M C' H' R')
    (mask : ∀ i j, a i = a j ↔ a' i = a' j) (hsmall : g⁻¹*M ≤ 1/32)
    (hv : size ρ (F-F') ≤ V) (hl : ‖L-L'‖ ≤ U) :
    let q := Real.exp (-(ρ-s)*N)
    ‖C-C'‖ ≤ moveE M V U ∧ size s (R-R') ≤ 2*q*moveE M V U + 12*q*M*moveX g M V U ∧
    ∀ z ∈ strip d ρ, ‖H z-H' z‖ ≤ 4*moveX g M V U := by
  obtain ⟨e,he,fe,ce,ge,se,te⟩ := t.witness
  obtain ⟨f,hf,ff,cf,gf,sf,tf⟩ := t'.witness
  have hρ := t.step.positive.le.trans t.step.width
  rw [← proj_same d mask] at ff
  have hh := fixed_lip hρ t.opBound t'.opBound (proj_norm d a)
    ((norm_encode t'.step.input).trans_le t'.step.sizeBound) hsmall he hf fe ff
  rw [encode_dist] at hh
  have he' : ‖e-f‖ ≤ moveE M V U :=
    hh.trans (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num))
      (mul_le_mul_of_nonneg_left hl (by positivity)))
  have hx : ‖L e-L' f‖ ≤ moveX g M V U := by
    rw [show L e-L' f = L (e-f) + (L-L') f by rw [map_sub,sub_apply]; abel]
    exact (norm_add_le _ _).trans (add_le_add
      ((L.le_opNorm _).trans (mul_le_mul t.opBound he' (norm_nonneg _)
        (inv_nonneg.mpr t.pos.le)))
      (((L-L').le_opNorm _).trans (mul_le_mul hl hf (norm_nonneg _)
        ((norm_nonneg _).trans hl))))
  have hc : center a ρ f = center a' ρ f := by
    apply lp.ext
    funext i
    simp only [center,block_apply,diff,sub_eq_zero,mask]
  have hm : 0 ≤ M := by linarith only [he,norm_nonneg e]
  refine ⟨?_,?_,?_⟩
  · rw [ce,cf,← hc]
    exact (center_dist _ _ _ _).trans he'
  · apply (StepTail.compare hm se sf te tf).trans
    exact add_le_add (mul_le_mul_of_nonneg_left he' (by positivity))
      (mul_le_mul_of_nonneg_left hx (by positivity))
  · intro z hz
    rw [ge,gf]
    have hw := raw_wiener ρ (L e)
    have hw' := raw_wiener ρ (L' f)
    apply (gauge_distance ((gauge_spec hρ hw se).2 z hz) ((gauge_spec hρ hw' sf).2 z hz)
      ((hw.norm_synth hz).trans se) ((hw'.norm_synth hz).trans sf)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    change ‖evalW hz (L e) - evalW hz (L' f)‖ ≤ _
    rw [← map_sub]
    exact (raw_bound hz _).trans hx

theorem RawStep.compare (t : RawStep L g N ω a B F ρ s M C H R)
    (t' : RawStep L' g N ν a' B' F' ρ s M C' H' R')
    (mask : ∀ i j, a i = a j ↔ a' i = a' j) (hsmall : g⁻¹*M ≤ 1/32)
    (hv : size ρ (F-F') ≤ V) (hl : ‖L-L'‖ ≤ U) :
    let q := Real.exp (-(ρ-s)*N)
    ‖C-C'‖ ≤ moveE M V U ∧ size s (R-R') ≤ 2*q*moveE M V U + 12*q*M*moveX g M V U := by
  have h := t.variation t' mask hsmall hv hl
  exact ⟨h.1,h.2.1⟩

end KAMDrift.MatrixNF

end
end

/- KAMAuto.Path -/
section

/-! The equation of each transformation is kept with its actual coefficients. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}

abbrev Select18 (d : ℕ) := ℕ → Frequency d → HS → (W d →L[ℂ] W d) → Prop
variable {G : Select18 d}

def Transition18 (G : Select18 d) (u : Round p ω a F n) (v : Round p ω a F (n+1)) :=
  ∃ L C H, G n ω u.target L ∧
    RawStep L (p.gap n) (p.cutAt n) ω a u.target u.rem
      (p.width n) (p.width (n+1)) (p.cap n) C H v.rem ∧
    v.target = u.target+C ∧ v.source = u.source ∧ Hop u v

inductive Prefix18 (G : Select18 d) (p : Ladder ρ γ τ M) (ω : Frequency d)
    (a : ℕ → ℝ) (F : MatrixData d) : (n : ℕ) → Round p ω a F n → Prop
  | start (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M) :
      Prefix18 G p ω a F 0 (initial p ω a hf ha hm)
  | next {n : ℕ} {u : Round p ω a F n} {v : Round p ω a F (n+1)}
      (old : Prefix18 G p ω a F n u) (step : Transition18 G u v) :
      Prefix18 G p ω a F (n+1) v

theorem record_move (u : Round p ω a F n) {L : W d →L[ℂ] W d}
    {C : HS} {H : Point d → HS} {R : MatrixData d} (h : G n ω u.target L)
    (j' : RawStep L (p.gap n) (p.cutAt n) ω a u.target u.rem
      (p.width n) (p.width (n+1)) (p.cap n) C H R) :
    ∃ v : Round p ω a F (n+1), Transition18 G u v := by
  have j := j'.step
  have c := j.conjugacy _ (half_pos p.hr) (p.room _)
  let v : Round p ω a F (n+1) :=
    ⟨u.source,u.target+C,R,Function.update u.hist n H,u.left,u.right.add ⟨j.off,j.skew⟩,
      j.residual,j.residualAnti,j.small.trans (p.next n),by
        rw [chain_push]
        exact u.law.step c (continuousOn_const.add (wiener_cont u.hw (p.room _)))
          (continuousOn_const.add (wiener_cont j.residual (p.room _)))⟩
  refine ⟨v,L,C,H,h,j',rfl,rfl,?_⟩
  constructor
  · exact fun _ h0 => Function.update_of_ne h0.ne _ _
  · simp only [v,sub_self,norm_zero]; exact mul_nonneg zero_le_two (p.pos _)
  · simpa only [v,add_sub_cancel_left] using j.bound
  · simpa only [v,Function.update_self] using c.equation.1
  · simpa only [v,Function.update_self] using c.periodic
  · simpa only [v,Function.update_self] using j.unitary
  · simp only [v,Function.update_self]; exact c.close

theorem Prefix18.bound {u : Round p ω a F n}
    (h : Prefix18 G p ω a F n u) : ‖u.target‖ ≤ 4*M := by
  suffices ‖u.target‖ ≤ 2*∑ j ∈ Finset.range n, p.cap j by
    have hh := (p.sums.sum_le_tsum (Finset.range n) (fun i _ => p.pos i)).trans p.total
    linarith
  induction h with
  | start => simp [initial]
  | @next n u v _ t ih =>
    obtain ⟨_,_,_,_,_,_,_,hop⟩ := t
    rw [Finset.sum_range_succ]
    linarith only [ih,hop.right,norm_le_norm_sub_add v.target u.target]

def Ends18 (G : Select18 d) (p : Ladder ρ γ τ M) (ω : Frequency d)
    (a : ℕ → ℝ) (F : MatrixData d) (B : HS) :=
  ∃ v : ∀ n, Round p ω a F n, (∀ n, Prefix18 G p ω a F n (v n)) ∧
    Tendsto (fun n => (v n).target) atTop (𝓝 B)

theorem close18 (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M)
    (step : ∀ n u, Prefix18 G p ω a F n u →
      ∃ v : Round p ω a F (n+1), Transition18 G u v) :
    ∃ B T, Ends18 G p ω a F B ∧ Kept a B ∧ ‖B‖ ≤ 4*M ∧
      BlockFlow ω a (synth F) B T (ρ/2) (16*p.fee 0) := by
  let u := initial p ω a hf ha hm
  obtain ⟨v,hv,hp,hj⟩ := run_rounds (Prefix18 G p ω a F) (fun _ => Transition18 G)
    u (.start hf ha hm) (by
      intro n w hw
      obtain ⟨y,hy⟩ := step n w hw
      exact ⟨y,hw.next hy,hy⟩)
  have hip (n : ℕ) : Hop (v n) (v (n+1)) ∧ (v (n+1)).source = (v n).source := by
    obtain ⟨_,_,_,_,_,_,he,hh⟩ := hj n
    exact ⟨hh,he⟩
  obtain ⟨A,B,T,hA,hB,_,hb,_,hM,_,hT⟩ := product_limit hf v (by rw [hv];rfl)
    (by rw [hv];rfl) (fun n => (hip n).1)
  have he (n : ℕ) : (v n).source = 0 := by
    induction n with
    | zero => rw [hv]; rfl
    | succ n ih => exact (hip n).2.trans ih
  have hz : A = 0 := tendsto_nhds_unique hA
    (tendsto_const_nhds.congr (fun n => (he n).symm))
  simp only [hz,sub_zero] at hT
  exact ⟨B,T,⟨v,hp,hB⟩,hb,hM,hT⟩



end KAMDrift.MatrixNF

end
end

/- KAMAuto.Budget -/
section

/-! Summable estimates for the dependence of a moving step on frequency.
The derivative of the divisor costs two powers of the inverse gap and
one factor of the cutoff. Doubling the shifted cutoff offsets one, but
only one, of the two geometric factors from the fee. -/
noncomputable section
namespace KAMDrift.MatrixNF

def rate18 (n : ℕ) : ℝ := (1/1024:ℝ)*(1/2:ℝ)^n

theorem rate18_pos (n : ℕ) : 0 < rate18 n := by
  unfold rate18
  positivity

theorem rate18_step (n : ℕ) : rate18 (n+1) = rate18 n / 2 := by
  unfold rate18
  rw [pow_succ]
  ring

/-- A single scale estimate for an arbitrary current Lipschitz budget.
The hypotheses allow vanishing input norm, budget, or parameter distance. -/
theorem parameter_budget_rate {g M N q δ r : ℝ}
    (hg : 0 < g) (_hm : 0 ≤ M) (hn : 0 ≤ N) (hq : 0 ≤ q) (hq' : q ≤ 1/128)
    (hd : 0 ≤ δ) (hr : 0 ≤ r) (hs : g⁻¹*M ≤ 1/2048) (hf : (g⁻¹*M)^2*(N+1) ≤ r / 32) :
    let V := r*δ
    let L := (g⁻¹)^2*(N*δ+2*(1/4*δ))
    moveE M V L ≤ 5*r*δ ∧ 2*q*moveE M V L+12*q*M*moveX g M V L ≤ r/2*δ := by
  intro V L
  have hV : 0 ≤ V := mul_nonneg hr hd
  have hL : 0 ≤ L := by unfold L; positivity
  have hc : M^2*L ≤ V/32 := by
    calc
      M^2*L = (g⁻¹*M)^2*(N*δ+2*(1/4*δ)) := by unfold L; ring
      _ ≤ (g⁻¹*M)^2*((N+1)*δ) :=
        mul_le_mul_of_nonneg_left (by linarith only [hd]) (sq_nonneg _)
      _ ≤ V/32 := by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hf hd).trans_eq (by unfold V; ring)
  have he : moveE M V L ≤ 5*V := by
    unfold moveE
    linarith only [hc]
  have hx : M*moveX g M V L ≤ V := by
    have h0 : 0 ≤ moveE M V L := by unfold moveE; positivity
    have hb := mul_le_mul hs he h0 (by norm_num)
    unfold moveX
    linarith only [hb,hc,hV]
  refine ⟨he.trans_eq (by unfold V; ring),?_⟩
  have hb := mul_le_mul_of_nonneg_left he hq
  have hb' := mul_le_mul_of_nonneg_left hx hq
  have ht := mul_le_mul_of_nonneg_right hq' hV
  calc
    _ ≤ V/2 := by linarith only [hb,hb',ht,hV]
    _ = r/2*δ := by unfold V; ring

theorem parameter_budget {g M N q δ : ℝ} {n : ℕ}
    (hg : 0 < g) (hm : 0 ≤ M) (hn : 0 ≤ N) (hq : 0 ≤ q) (hq' : q ≤ 1/128)
    (hd : 0 ≤ δ) (hs : g⁻¹*M ≤ 1/2048) (hf : (g⁻¹*M)^2*(N+1) ≤ rate18 n / 32) :
    let V := rate18 n*δ
    let L := (g⁻¹)^2*(N*δ+2*(1/4*δ))
    moveE M V L ≤ 5*rate18 n*δ ∧
      2*q*moveE M V L+12*q*M*moveX g M V L ≤ rate18 (n+1)*δ := by
  rw [rate18_step]
  exact parameter_budget_rate hg hm hn hq hq' hd (rate18_pos n).le hs hf

variable {ρ γ τ M : ℝ} {p : Ladder ρ γ τ M}

theorem fee_budget_rate {r : ℝ}
    (hN : ∀ n, p.cutAt n + 1 = (p.cutAt 0 + 1)*2^n)
    (hs : (p.fee 0)^2*(p.cutAt 0+1) ≤ r/32) (n : ℕ) :
    (p.fee n)^2*(p.cutAt n+1) ≤ r*(1/2:ℝ)^n / 32 := by
  have h : (1/2:ℝ)^n*2^n = 1 := by rw [← mul_pow]; norm_num
  rw [p.fee_eq n,hN n]
  calc
    _ = (p.fee 0)^2*(p.cutAt 0+1)*(1/2:ℝ)^n*((1/2:ℝ)^n*2^n) := by ring
    _ ≤ r*(1/2:ℝ)^n / 32 := by
      rw [h,mul_one]
      exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (1/2:ℝ)^n)).trans_eq (by ring)

theorem fee_budget
    (hN : ∀ n, p.cutAt n + 1 = (p.cutAt 0 + 1)*2^n)
    (hs : (p.fee 0)^2*(p.cutAt 0+1) ≤ 1/32768) (n : ℕ) :
    (p.fee n)^2*(p.cutAt n+1) ≤ rate18 n / 32 :=
  fee_budget_rate (r:=1/1024) hN (hs.trans_eq (by norm_num)) n

end KAMDrift.MatrixNF

end
end

/- KAMAuto.Doubling -/
section

/-! A choice of scales for which the inverse-gap loss and the factor
from differentiating a Fourier mode have summable combined cost. -/
noncomputable section
namespace KAMDrift.MatrixNF.Ladder
open Filter Topology

variable {ρ γ τ M : ℝ}

def autoCut (ρ τ : ℝ) := 512*(2:ℝ)^τ/ρ
def autoCost (ρ γ τ M : ℝ) := (1+autoCut ρ τ)^τ*M/γ

theorem autoCut_pos (hr : 0 < ρ) (τ : ℝ) : 0 < autoCut ρ τ := by
  unfold autoCut
  positivity

/-- The shifted cutoff doubles at each step. The analytic tail contracts
uniformly, even though the width loss is halved at each step. -/
theorem doubling (hr : 0 < ρ) (hg : 0 < γ) (ht : 0 ≤ τ) (hm : 0 ≤ M)
    (hs : autoCost ρ γ τ M ≤ 1/2048) :
    ∃ p : Ladder ρ γ τ M, p.cutAt 0 = autoCut ρ τ ∧ p.fee 0 = autoCost ρ γ τ M ∧
      Monotone p.cutAt ∧ (∀ n, p.cutAt n + 1 = (p.cutAt 0 + 1)*2^n) ∧
      ∀ n, Real.exp (-(p.width n - p.width (n+1))*p.cutAt n) ≤ 1/128 := by
  let K := autoCut ρ τ
  let J := (2:ℝ)^τ
  let w := fun n : ℕ => ρ/2 + ρ/2*(1/2:ℝ)^n
  let N := fun n : ℕ => (1+K)*2^n-1
  let b := fun n : ℕ => M*(1/2:ℝ)^n/J^n
  have hk : 0 < K := autoCut_pos hr τ
  have hj : 1 ≤ J := Real.one_le_rpow (by norm_num) ht
  have hj' : 0 < J := by linarith
  have hn0 : N 0 = K := by simp [N]
  have hN (n : ℕ) : K*2^n ≤ N n := by
    unfold N
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=n)]
  have hd (n : ℕ) : w n - w (n+1) = ρ/4*(1/2:ℝ)^n := by
    simp only [w,pow_succ]; ring
  have hq (n : ℕ) : Real.exp (-(w n-w (n+1))*N n) ≤ 1/(128*J) := by
    have he : 128*J ≤ (w n-w (n+1))*N n := by
      rw [hd]
      apply le_trans _ (mul_le_mul_of_nonneg_left (hN n) (by positivity :
        0 ≤ ρ/4*(1/2:ℝ)^n))
      have hh : (1/2:ℝ)^n * 2^n = 1 := by rw [← mul_pow]; norm_num
      rw [show ρ/4*(1/2:ℝ)^n*(K*2^n) = ρ/4*K*((1/2:ℝ)^n*2^n) by ring,hh,mul_one]
      change 128*J ≤ ρ/4*(512*J/ρ)
      field_simp
      norm_num
    rw [neg_mul,Real.exp_neg,← one_div (Real.exp _)]
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [he,Real.add_one_le_exp ((w n-w (n+1))*N n)]
  have hb (n : ℕ) : 0 ≤ b n := by unfold b; positivity
  have hu (n : ℕ) : b n ≤ M*(1/2:ℝ)^n :=
    div_le_self (by positivity) (one_le_pow₀ hj)
  have sum := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left M
  have sm : Summable b := sum.of_nonneg_of_le hb hu
  have h0 : (γ/(1+N 0)^τ)⁻¹*M ≤ 1/2048 := by
    rw [hn0,inv_div,div_mul_eq_mul_div]
    exact hs
  refine ⟨⟨w,N,b,hr,hg,by simp [w],by simp [b],fun n =>
    lt_add_of_pos_right _ (by positivity),fun n => sub_pos.mp ((hd n).symm ▸
      (show 0 < ρ/4*(1/2:ℝ)^n by positivity)), fun n => (by positivity : 0 ≤ K*2^n).trans
      (hN n),?_,hb,?_,sm,?_,?_,h0⟩,hn0,?_,?_,?_,?_⟩
  · exact tendsto_atTop_mono hN ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ)<2)).const_mul_atTop hk)
  · intro n
    have hq' := (hq n).trans (one_div_le_one_div_of_le (by positivity : 0 < 8*J)
      (by linarith))
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq'
        (by norm_num : (0:ℝ) ≤ 4)) (hb n)) _
    unfold b
    rw [pow_succ,pow_succ]
    field_simp
    ring_nf
    exact le_rfl
  · apply (sm.tsum_le_tsum hu sum).trans_eq
    have geo : (∑' n : ℕ, (1/2:ℝ)^n) = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
      norm_num
    rw [tsum_mul_left,geo,mul_comm]
  · intro n
    have hh : (1+N n)^τ = (1+K)^τ * J^n := by
      rw [show 1+N n = (1+K)*2^n by unfold N; ring,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (n:ℝ),
        Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    rw [hh,hn0,inv_div,inv_div]
    unfold b
    field_simp
  · change (γ/(1+N 0)^τ)⁻¹*b 0 = _
    rw [hn0,show b 0 = M by simp [b],inv_div,div_mul_eq_mul_div]
    rfl
  · exact fun i j hij => sub_le_sub (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 2) hij) (by positivity : 0 ≤ 1+K)) (le_refl 1)
  · intro n
    change N n + 1 = (N 0+1)*2^n
    rw [hn0]
    unfold N
    ring
  · exact fun n => (hq n).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))

end KAMDrift.MatrixNF.Ladder

end
end

/- KAMAuto.Control -/
section

/-! Uniform parameter estimates on the part of frequency space where
a prescribed finite number of real steps has succeeded. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

def quota (r : ℝ) (n : ℕ) := r*(1/2:ℝ)^n

structure Paced (p : Ladder ρ γ τ M) (r : ℝ) : Prop where
  mono : Monotone p.cutAt
  growth : ∀ n, p.cutAt n + 1 = (p.cutAt 0 + 1)*2^n
  tail : ∀ n, Real.exp (-(p.width n - p.width (n+1))*p.cutAt n) ≤ 1/128
  initial : (p.fee 0)^2*(p.cutAt 0+1) ≤ r/32
  nonneg : 0 ≤ r
  small : r ≤ 1/1024

/-- Explicit assumptions at the input scale. -/
structure AutoSize (ρ γ τ M r : ℝ) : Prop where
  width : 0 < ρ
  positive : 0 < γ
  gap : γ ≤ 1/3
  exponent : 0 ≤ τ
  mass : 0 ≤ M
  cost : Ladder.autoCost ρ γ τ M ≤ 1/2048
  budget : (Ladder.autoCost ρ γ τ M)^2*(Ladder.autoCut ρ τ+1) ≤ r/32
  rate : 0 ≤ r
  small : r ≤ 1/1024

theorem AutoSize.create (h : AutoSize ρ γ τ M r) :
    ∃ p : Ladder ρ γ τ M, Paced p r ∧ p.fee 0 = Ladder.autoCost ρ γ τ M := by
  obtain ⟨p,h0,hf,hm,hd,ht⟩ := Ladder.doubling h.width h.positive h.exponent h.mass h.cost
  exact ⟨p,⟨hm,hd,ht,by rw [hf,h0]; exact h.budget,h.rate,h.small⟩,hf⟩

theorem AutoSize.reserve (h : AutoSize ρ γ τ M r) : 4*M ≤ 1/8 := by
  have hk := Ladder.autoCut_pos h.width τ
  have hb := h.cost
  rw [Ladder.autoCost,div_le_iff₀ h.positive] at hb
  have h1 := Real.one_le_rpow (by linarith : 1 ≤ 1 + Ladder.autoCut ρ τ) h.exponent
  linarith only [hb,h.gap,mul_le_mul_of_nonneg_right h1 h.mass]

def Stable18 (p : Ladder ρ γ τ M) (Ω : Set (Frequency d)) (G : Select18 d) :=
  ∀ n ω, ω ∈ Ω → ∀ ν, ν ∈ Ω → ∀ B B' L L', G n ω B L → G n ν B' L' →
    ‖B-B'‖ ≤ 1/8*‖ω-ν‖ →
    ‖L-L'‖ ≤ ((p.gap n)⁻¹)^2*(p.cutAt n*‖ω-ν‖+2*(1/4*‖ω-ν‖))

theorem quota_step (r : ℝ) (n : ℕ) : quota r (n+1) = quota r n/2 := by
  unfold quota
  rw [pow_succ]
  ring

theorem Paced.slow (h : Paced p r) (n : ℕ) : 10*r - 10*quota r n ≤ 1/8 := by
  have hp : 0 ≤ quota r n := mul_nonneg h.nonneg (by positivity)
  linarith [h.small]

theorem Prefix18.compare {F' : MatrixData d} (hp : Paced p r)
    (hg : Stable18 p Ω G) (hx : ω ∈ Ω) (hy : ν ∈ Ω)
    (mask : ∀ i j, a i = a j ↔ a' i = a' j) (hf : size ρ (F-F') ≤ r*‖ω-ν‖)
    {u : Round p ω a F n} {v : Round p ν a' F' n}
    (hu : Prefix18 G p ω a F n u) (hv : Prefix18 G p ν a' F' n v) :
    ‖u.target-v.target‖ ≤ (10*r-10*quota r n)*‖ω-ν‖ ∧
    size (p.width n) (u.rem-v.rem) ≤ quota r n*‖ω-ν‖ := by
  induction hu with
  | start =>
    cases hv
    simp only [initial,sub_self,norm_zero,p.start,quota,pow_zero,mul_one,zero_mul,le_refl,
      true_and]
    exact hf
  | @next n u w _ h ih =>
    cases hv with
    | @next _ v z vv t =>
      obtain ⟨hB,hR⟩ := ih vv
      obtain ⟨L,C,H,hL,hj,he,_⟩ := h
      obtain ⟨L',C',H',hL',hj',he',_⟩ := t
      have hl := hg n ω hx ν hy _ _ _ _ hL hL'
        (hB.trans (mul_le_mul_of_nonneg_right (hp.slow n) (norm_nonneg _)))
      have hec := hj.compare hj' mask ((p.fee_bound n).trans (by norm_num)) hR hl
      have hq : 0 ≤ quota r n := mul_nonneg hp.nonneg (by positivity)
      have ht := parameter_budget_rate (p.gap_pos n) (p.pos n) (p.nn n)
        (Real.exp_pos _).le (hp.tail n) (norm_nonneg (ω-ν)) hq
        (p.fee_bound n) (fee_budget_rate hp.growth hp.initial n)
      refine ⟨?_,?_⟩
      · rw [he,he',add_sub_add_comm,quota_step]
        exact (norm_add_le _ _).trans ((add_le_add hB (hec.1.trans ht.1)).trans_eq (by ring))
      · rw [quota_step]
        exact hec.2.trans ht.2

theorem Ends18.compare {F' : MatrixData d} {B B' : HS} (hp : Paced p r)
    (hg : Stable18 p Ω G) (hx : ω ∈ Ω) (hy : ν ∈ Ω)
    (mask : ∀ i j, a i = a j ↔ a' i = a' j) (hf : size ρ (F-F') ≤ r*‖ω-ν‖)
    (hu : Ends18 G p ω a F B) (hv : Ends18 G p ν a' F' B') :
    ‖B-B'‖ ≤ 10*r*‖ω-ν‖ := by
  obtain ⟨u,hu,ht⟩ := hu
  obtain ⟨v,hv,hs⟩ := hv
  apply le_of_tendsto ((ht.sub hs).norm)
  exact Eventually.of_forall fun n =>
    ((hu n).compare hp hg hx hy mask hf (hv n)).1.trans
      (mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg (by norm_num)
        (mul_nonneg hp.nonneg (by positivity)))) (norm_nonneg _))


end KAMDrift.MatrixNF

end
end

/- KAMAuto.Family -/
section

/-! The paths need not be unique. Their blocks agree by the zero-distance estimate. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

structure Seed18 (Ω : Set (Frequency d)) (A : Frequency d → ℕ → ℝ)
    (f : Frequency d → MatrixData d) (ρ M r : ℝ) : Prop where
  near : ∀ ω ∈ Ω, ∀ i, |A ω i - ((i:ℝ)+1)^2| ≤ 1/8
  slow : ∀ ω ∈ Ω, ∀ ν ∈ Ω, ∀ i, |A ω i-A ν i| ≤ 1/8*‖ω-ν‖
  input : ∀ ω ∈ Ω, Wiener ρ (f ω) ∧ Anti (f ω) ∧ size ρ (f ω) ≤ M
  variation : ∀ ω ∈ Ω, ∀ ν ∈ Ω, size ρ (f ω - f ν) ≤ r*‖ω-ν‖

theorem Seed18.distinct (h : Seed18 Ω A f ρ M r) (hx : ω ∈ Ω) : Near (A ω) :=
  fun i => (h.near ω hx i).trans (by norm_num)

theorem Seed18.mask (h : Seed18 Ω A f ρ M r) (hx : ω ∈ Ω) (hy : ν ∈ Ω)
    (φ : ℕ → ℕ) (i j : ℕ) :
    (A ω ∘ φ) i = (A ω ∘ φ) j ↔ (A ν ∘ φ) i = (A ν ∘ φ) j := by
  simp only [Function.comp_apply,(h.distinct hx).no_collision.eq_iff,
    (h.distinct hy).no_collision.eq_iff]

def obtainAt (G : Select18 d) (p : Ladder ρ γ τ M) (A : Frequency d → ℕ → ℝ)
    (φ : ℕ → ℕ) (f : Frequency d → MatrixData d) (n : ℕ) (ω : Frequency d) (B : HS) :=
  ∃ u, Prefix18 G p ω (A ω ∘ φ) (f ω) n u ∧ B = u.target

def region18 (G : Select18 d) (p : Ladder ρ γ τ M) (Ω : Set (Frequency d))
    (A : Frequency d → ℕ → ℝ) (φ : ℕ → ℕ) (f : Frequency d → MatrixData d) (n : ℕ) :=
  {ω ∈ Ω | ∃ B, obtainAt G p A φ f n ω B}

def current18 (G : Select18 d) (p : Ladder ρ γ τ M) (A : Frequency d → ℕ → ℝ)
    (φ : ℕ → ℕ) (f : Frequency d → MatrixData d) (n : ℕ) (ω : Frequency d) : HS := by
  classical
  exact if h : ∃ B, obtainAt G p A φ f n ω B then h.choose else 0

theorem current18_spec (hx : ω ∈ region18 G p Ω A φ f n) :
    obtainAt G p A φ f n ω (current18 G p A φ f n ω) := by
  unfold current18
  rw [dif_pos hx.2]
  exact hx.2.choose_spec

theorem Prefix18.member {u : Round p ω (A ω ∘ φ) (f ω) n}
    (h : Prefix18 G p ω (A ω ∘ φ) (f ω) n u) (hx : ω ∈ Ω) :
    ω ∈ region18 G p Ω A φ f n := ⟨hx,_,u,h,rfl⟩

theorem Prefix18.current (h : Seed18 Ω A f ρ M r) (hp : Paced p r)
    (hg : Stable18 p Ω G) (hx : ω ∈ Ω) {u : Round p ω (A ω ∘ φ) (f ω) n}
    (hu : Prefix18 G p ω (A ω ∘ φ) (f ω) n u) :
    current18 G p A φ f n ω = u.target := by
  obtain ⟨v,hv,eq⟩ := current18_spec (hu.member hx)
  have hl := (hv.compare hp hg hx hx (h.mask hx hx φ) (h.variation _ hx _ hx) hu).1
  rw [sub_self,norm_zero,mul_zero] at hl
  exact eq.trans (sub_eq_zero.mp (norm_le_zero_iff.mp hl))

theorem current18_lip (h : Seed18 Ω A f ρ M r) (hp : Paced p r)
    (hg : Stable18 p Ω G) (hx : ω ∈ region18 G p Ω A φ f n)
    (hy : ν ∈ region18 G p Ω A φ f n) :
    ‖current18 G p A φ f n ω - current18 G p A φ f n ν‖ ≤ 1/8*‖ω-ν‖ := by
  obtain ⟨u,hu,e⟩ := current18_spec hx
  obtain ⟨v,hv,e'⟩ := current18_spec hy
  rw [e,e']
  exact (hu.compare hp hg hx.1 hy.1 (h.mask hx.1 hy.1 φ)
    (h.variation _ hx.1 _ hy.1) hv).1.trans
    (mul_le_mul_of_nonneg_right (hp.slow n) (norm_nonneg _))


end KAMDrift.MatrixNF

end
end

/- KAMAuto.Read -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

/-- A scalar spectral observable, 1-Lipschitz in the matrix parameter. -/
structure Reading (b : ℕ → HS → ℝ) : Prop where
  bound : ∀ i B, |b i B| ≤ ‖B‖
  lip : ∀ i B C, |b i B - b i C| ≤ ‖B-C‖

def branch18 (G : Select18 d) (p : Ladder ρ γ τ M) (A : Frequency d → ℕ → ℝ)
    (φ : ℕ → ℕ) (f : Frequency d → MatrixData d) (b : ℕ → HS → ℝ)
    (n : ℕ) (ω : Frequency d) (i : ℕ) := A ω i + b i (current18 G p A φ f n ω)

theorem branch18_regular (s : AutoSize ρ γ τ M r) (h : Seed18 Ω A f ρ M r)
    (hp : Paced p r) (hg : Stable18 p Ω G) (φ : ℕ → ℕ) {b : ℕ → HS → ℝ}
    (hb : Reading b) (n : ℕ) :
    RegularOn (region18 G p Ω A φ f n) (branch18 G p A φ f b n) := by
  constructor
  · intro x hx i
    obtain ⟨u,hu,e⟩ := current18_spec hx
    rw [branch18,e,add_sub_right_comm]
    exact (abs_add_le _ _).trans ((add_le_add (h.near x hx.1 i)
      ((hb.bound _ _).trans (hu.bound.trans s.reserve))).trans_eq (by norm_num))
  intro x hx y hy i
  rw [branch18,branch18,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (h.slow _ hx.1 _ hy.1 i)
    ((hb.lip _ _ _).trans (current18_lip h hp hg hx hy))).trans_eq (by ring))

/-- The final normal blocks themselves form a Lipschitz family on S.
The witnessing gauges are only required pointwise in frequency. -/
def AutoFamily (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ)
    (f : Frequency d → MatrixData d) (ρ γ τ M r : ℝ) :=
  ∃ B : Frequency d → HS,
    (∀ x ∈ S, Kept (A x) (B x) ∧ ‖B x‖ ≤ 4*M ∧
      ∃ T, BlockFlow x (A x) (synth (f x)) (B x) T (ρ/2)
        (16*Ladder.autoCost ρ γ τ M)) ∧
    ∀ x ∈ S, ∀ y ∈ S, ‖B x-B y‖ ≤ 10*r*‖x-y‖

theorem assemble18 {S : Set (Frequency d)}
    (h : Seed18 Ω A f ρ M r) (hp : Paced p r)
    (hg : Stable18 p Ω G) (he : p.fee 0 = Ladder.autoCost ρ γ τ M)
    (hs : S ⊆ Ω) (φ : ℕ → ℕ)
    (step : ∀ x ∈ S, ∀ n u, Prefix18 G p x (A x ∘ φ) (f x) n u →
      ∃ v, Transition18 G u v) :
    AutoFamily S (fun x => A x ∘ φ) f ρ γ τ M r := by
  classical
  have ex (x) (hx : x ∈ S) := close18 (h.input x (hs hx)).1
    (h.input x (hs hx)).2.1 (h.input x (hs hx)).2.2 (step x hx)
  choose! B T ht using ex
  refine ⟨B,fun x hx => ⟨(ht x hx).2.1,(ht x hx).2.2.1,T x,?_⟩,?_⟩
  · rw [← he]
    exact (ht x hx).2.2.2
  intro x hx y hy
  exact (ht x hx).1.compare hp hg (hs hx) (hs hy) (h.mask (hs hx) (hs hy) φ)
    (h.variation x (hs hx) y (hs hy)) (ht y hy).1

end KAMDrift.MatrixNF

end
end

/- KAMAuto.Band -/
section

/-! A prescribed response on all activated rectangular blocks.
It depends only on the actual background and its current normal block. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

def matrices18 (p : Ladder ρ γ τ M) (A : Frequency d → ℕ → ℝ) (φ : ℕ → ℕ) :
    Select18 d := fun n x B L =>
  ∃ R, ∃ h : BandSolution (p.margin n) (p.cutAt n) x (A x) (shifted φ B) R, L = h.assemble

theorem matrices_stable (p : Ladder ρ γ τ M) (h : Seed18 Ω A f ρ M r) (φ : ℕ → ℕ) :
    Stable18 p Ω (matrices18 p A φ) := by
  rintro n x hx y hy B C L L' ⟨_,l,rfl⟩ ⟨_,l',rfl⟩ hb
  have hs : 2/p.margin n ≤ (p.gap n)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (p.margin_pos n) (p.gap_pos n),one_mul]
    exact (p.margin_bounds n).1
  apply (l.assemble_difference l' (p.nn n) (by positivity) (h.slow x hx y hy)).trans
  have h0 := p.margin_pos n
  have hn := p.nn n
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hs 2)
    (by linarith only [hb]) (by positivity) (sq_nonneg _)

def BandFirst18 (p : Ladder ρ γ τ M) (A : Frequency d → ℕ → ℝ)
    (φ : ℕ → ℕ) (f : Frequency d → MatrixData d) (ω : Frequency d) : Prop :=
  ∀ n u, Prefix18 (matrices18 p A φ) p ω (A ω ∘ φ) (f ω) n u →
    ∀ k : Mode d, k ≠ 0 → Enters p n k →
    ∀ i j, ∃ L, SylvesterInverse (p.margin n) (offset ω (A ω) k i j)
      (shifted φ u.target i) (shifted φ u.target j) L

theorem BandFirst18.band (h : BandFirst18 p A φ f ω) (ht : 0 ≤ τ)
    (hm : Monotone p.cutAt) (hp : ∀ i j, i ≠ j → 3*γ ≤ |A ω i - A ω j|)
    {u : Round p ω (A ω ∘ φ) (f ω) n}
    (hv : Prefix18 (matrices18 p A φ) p ω (A ω ∘ φ) (f ω) n u) :
    ∃ T, BandSolution (p.margin n) (p.cutAt n) ω (A ω) (shifted φ u.target) T := by
  classical
  induction hv with
  | start hf ha hs =>
    let U := initial p ω (A ω ∘ φ) hf ha hs
    have ex (k : Mode d) (i j : ℕ) :
        ∃ L : HS →L[ℂ] HS,
          (activeBlock (p.cutAt 0) k i j → SylvesterInverse (p.margin 0) (offset ω (A ω) k i j)
            (shifted φ U.target i) (shifted φ U.target j) L) ∧
          (¬activeBlock (p.cutAt 0) k i j → L = 0) := by
      by_cases hk : activeBlock (p.cutAt 0) k i j
      · suffices ∃ L, SylvesterInverse (p.margin 0) (offset ω (A ω) k i j)
            (shifted φ U.target i) (shifted φ U.target j) L by
          obtain ⟨L,hL⟩ := this
          exact ⟨L,fun _ => hL,fun hn => (hn hk).elim⟩
        by_cases he : k = 0
        · subst k
          have hij := hk.2.resolve_left (not_not.mpr rfl)
          apply sylvester_inverse (p.margin_pos 0)
          · simpa [offset,mode] using (p.margin_le ht 0).trans (hp i j hij)
          have h0 (l : ℕ) : ‖shifted φ U.target l‖ ≤ 0 := by
            rw [shifted,norm_neg]
            exact (compress_bound _ _ _ _).trans_eq (norm_zero)
          linarith [h0 i,h0 j,p.margin_pos 0]
        exact h 0 U (.start hf ha hs) k he ⟨hk.1,fun _ hl => (Nat.not_lt_zero _ hl).elim⟩ i j
      exact ⟨0,fun he => (hk he).elim,fun _ => rfl⟩
    choose T hT using ex
    exact ⟨T,p.margin_pos 0,fun k i j => (hT k i j).1,fun k i j => (hT k i j).2⟩
  | @next n u v old pass ih =>
    obtain ⟨_,hT⟩ := ih
    apply hT.extend_shifted (p.margin_pos _)
    · have hd : ‖v.target-u.target‖ ≤ 2*p.cap n :=
        by obtain ⟨_,_,_,_,_,_,_,H⟩ := pass; exact H.right
      rw [norm_sub_rev]
      linarith [p.margin_step ht hm n]
    intro k i j hk hn
    have hnz : k ≠ 0 := by
      intro he
      subst k
      simp [length₁] at hn
      exact (not_lt.mpr (p.nn _)) hn
    exact h _ _ (old.next pass) k hnz ⟨hk.1,fun m he =>
      (hm (Nat.le_of_lt_succ he)).trans_lt hn⟩ i j



theorem BandFirst18.next (s : AutoSize ρ γ τ M r) (hp : Paced p r) (ha : Near (A ω))
    (h : BandFirst18 p A φ f ω) {u : Round p ω (A ω ∘ φ) (f ω) n}
    (hu : Prefix18 (matrices18 p A φ) p ω (A ω ∘ φ) (f ω) n u) :
    ∃ v, Transition18 (matrices18 p A φ) u v := by
  have hi := ha.no_collision
  have sep (i j : ℕ) (hne : i ≠ j) : 3*γ ≤ |A ω i - A ω j| :=
    ha.separated (by linarith [s.gap] : 3*γ ≤ 2) (i,j) (sub_ne_zero.mpr (hi.ne hne))
  obtain ⟨R,t⟩ := h.band s.exponent hp.mono sep hu
  have hb (i j : ℕ) (ne : φ i ≠ φ j) := u.right.off i j (fun e => ne (hi e))
  have hs : 2/p.margin n ≤ (p.gap n)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (p.margin_pos n) (p.gap_pos n),one_mul]
    exact (p.margin_bounds n).1
  obtain ⟨C,H,Y,hY⟩ := raw_step (t.assemble_bound.trans hs) (t.assemble_skew u.right.skew)
    (fun e k i => t.assemble_equation hi hb (p.nn n) e k i.1 i.2) (p.gap_pos n)
    (p.width_pos _) (p.drop n) u.hw u.ha u.hm ((p.fee_bound n).trans (by norm_num))
  exact record_move u (G:=matrices18 p A φ) ⟨R,t,rfl⟩ hY

end KAMDrift.MatrixNF

end
end

/- KAMAuto.EdgeCompact -/
section

/-! Compactness follows by approximating each Hilbert–Schmidt matrix
with finite sums of single matrix entries in operator norm. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

private theorem single18_compact (i j : ℕ) (z : ℂ) :
    IsCompactOperator (mv (lp.single 2 (i,j) z)) := by
  let B := lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 i
  let C := z • atSite j
  have he : mv (lp.single 2 (i,j) z) = B.comp C := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext k
    rw [mv_apply,tsum_eq_single j]
    · change (lp.single 2 (i,j) z : HS) (k,j) * x j =
        (lp.single 2 i (z * x j) : V) k
      by_cases hk : k = i
      · subst k
        simp
      rw [lp.single_apply_ne _ _ _ (by simp [hk]),lp.single_apply_ne _ _ _ hk,zero_mul]
    intro l hl
    rw [lp.single_apply_ne _ _ _ (by simp [hl]),zero_mul]
  have hi : IsCompactOperator (id : ℂ → ℂ) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜:=ℂ)).mpr inferInstance
  rw [he]
  exact (hi.comp_clm C).clm_comp B

theorem edge18_compact (A : HS) : IsCompactOperator (mv A) := by
  have closed : IsClosed {T : V →L[ℂ] V | IsCompactOperator T} :=
    isClosed_setOfPred_isCompactOperator
  have hs := (lp.hasSum_single (by norm_num : (2:ENNReal) ≠ ⊤) A).mapL mv
  apply closed.mem_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro s
  apply (compactOperator (RingHom.id ℂ) V V).sum_mem
  rintro ⟨i,j⟩ _
  exact single18_compact i j _

def realPart18 (A : HS) : V →L[ℂ] V := (-Complex.I) • mv A

theorem realPart18_symmetric {A : HS} (ha : ∀ i j, star (A (j,i)) = -A (i,j)) :
    (realPart18 A).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪-Complex.I • mv A x,y⟫_ℂ = ⟪x,-Complex.I • mv A y⟫_ℂ
  rw [inner_smul_left,inner_smul_right,mv_skew_inner ha x y]
  simp

theorem realPart18_compact (A : HS) : IsCompactOperator (realPart18 A) :=
  (edge18_compact A).smul (-Complex.I)

end KAMDrift.MatrixNF

end
end

/- KAMAuto.EdgeNumber -/
section

/-! Every orthonormal basis of complex square-summable sequences is
countably infinite. This fact permits a single fixed index space even
for a basis assembled from the eigenspaces of a varying operator. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

theorem edge18_number {ι : Type} (b : HilbertBasis ι ℂ V) : Nonempty (ℕ ≃ ι) := by
  classical
  have count : Countable ι := by
    let u (j : ℕ) : V := lp.single 2 j 1
    let S (j : ℕ) := Function.support (fun i => ‖b.repr (u j) i‖ ^ (2:ENNReal).toReal)
    have hc (j : ℕ) : (S j).Countable :=
      ((lp.memℓp (b.repr (u j))).summable (by norm_num : 0 < (2:ENNReal).toReal)).countable_support
    apply Set.countable_univ_iff.mp
    apply (Set.countable_iUnion hc).mono
    intro i _
    by_contra hn
    have hz : b i = 0 := by
      apply lp.ext
      funext j
      by_contra h
      apply hn
      refine Set.mem_iUnion.mpr ⟨j,?_⟩
      change ‖b.repr (u j) i‖ ^ (2:ENNReal).toReal ≠ 0
      apply (Real.rpow_pos_of_pos (norm_pos_iff.mpr ?_) _).ne'
      rw [HilbertBasis.repr_apply_apply,lp.inner_single_right]
      change 1 * star (b i j) ≠ (0:ℂ)
      change b i j ≠ 0 at h
      simpa using h
    exact (b.orthonormal.ne_zero i) hz
  have inf : Infinite ι := by
    by_contra! h
    let := Fintype.ofFinite ι
    have : FiniteDimensional ℂ V := b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
    let c : HilbertBasis ℕ ℂ V := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ V)
    have : Finite ℕ := c.orthonormal.linearIndependent.finite
    exact not_finite ℕ
  exact nonempty_equiv_of_countable

theorem edge18_reindex {ι : Type} (v : ι → V) (hv : Orthonormal ℂ v)
    (hd : (Submodule.span ℂ (Set.range v))ᗮ = ⊥) :
    ∃ (E : V ≃ₗᵢ[ℂ] V) (p : ℕ ≃ ι), ∀ i, E (lp.single 2 i 1) = v (p i) := by
  obtain ⟨p⟩ := edge18_number (HilbertBasis.mkOfOrthogonalEqBot hv hd)
  have hd' : (Submodule.span ℂ (Set.range (v ∘ p)))ᗮ = ⊥ := by
    rwa [p.surjective.range_comp]
  let b := HilbertBasis.mkOfOrthogonalEqBot (hv.comp p p.injective) hd'
  refine ⟨b.repr.symm,p,fun i => ?_⟩
  rw [b.repr_symm_single]
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (hv.comp p p.injective) hd') i

end KAMDrift.MatrixNF

end
end

/- KAMAuto.EdgeJoin -/
section

/-! Join separate orthonormal bases of the eigenspaces. Completeness
uses the spectral theorem for compact self-adjoint operators. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite Module.End
open scoped InnerProductSpace

theorem edge18_join (T : V →L[ℂ] V) (hc : IsCompactOperator T)
    (hs : T.toLinearMap.IsSymmetric) :
    ∃ (ι : Type) (v : ι → V) (d : ι → ℝ), Orthonormal ℂ v ∧
      (Submodule.span ℂ (Set.range v))ᗮ = ⊥ ∧ ∀ i, T (v i) = (d i : ℂ) • v i := by
  classical
  let U (μ : ℂ) : Submodule ℂ V := eigenspace T.toLinearMap μ
  have ex (μ : ℂ) : ∃ s : Set (U μ), Nonempty (HilbertBasis s ℂ (U μ)) := by
    have : CompleteSpace (U μ) := (T.isClosed_eigenspace μ).completeSpace_coe
    obtain ⟨s,b,_⟩ := exists_hilbertBasis ℂ (U μ)
    exact ⟨s,⟨b⟩⟩
  choose s hsb using ex
  let b (μ : ℂ) : HilbertBasis (s μ) ℂ (U μ) := (hsb μ).some
  let ι := (μ : ℂ) × ↥(s μ)
  let v : ι → V := fun i => (U i.1).subtypeₗᵢ (b i.1 i.2)
  have hv : Orthonormal ℂ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (v_family:=fun μ => ⇑(b μ)) (fun μ => (b μ).orthonormal)
  refine ⟨ι,v,fun i => i.1.re,hv,?_,?_⟩
  · apply eq_bot_iff.mpr
    intro x hx
    have hx' := (Submodule.mem_orthogonal' _ x).mp hx
    let L := innerSL ℂ x
    have hker : (⨆ μ, U μ) ≤ LinearMap.ker L.toLinearMap := by
      apply iSup_le
      intro μ y hy
      let y' : U μ := ⟨y,hy⟩
      let J := L.comp (U μ).subtypeL
      change J y' = 0
      have hj (i : s μ) : J (b μ i) = 0 :=
        hx' (v ⟨μ,i⟩) (Submodule.subset_span (Set.mem_range_self _))
      apply ((b μ).hasSum_repr y' |>.mapL J).unique
      simpa only [map_smul,hj,smul_zero] using
        (hasSum_zero (α:=ℂ) (β:=↥(s μ)))
    have hmem : x ∈ (⨆ μ, U μ)ᗮ := (Submodule.mem_orthogonal' _ x).mpr
      (fun _ hy => LinearMap.mem_ker.mp (hker hy))
    have he : (⨆ μ, U μ)ᗮ = ⊥ :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs
    rw [he] at hmem
    exact hmem
  intro i
  have hm : v i ∈ eigenspace T.toLinearMap i.1 := (b i.1 i.2).property
  have hn : (i.1.re : ℂ) = i.1 := by
    have hh := hs.conj_eigenvalue_eq_self (hasEigenvalue_of_hasEigenvector ⟨hm,hv.ne_zero i⟩)
    exact Complex.ext rfl (by rw [Complex.ofReal_im,Complex.conj_eq_iff_im.mp hh])
  rw [hn]
  exact mem_eigenspace_iff.mp hm

end KAMDrift.MatrixNF

end
end

/- KAMAuto.EdgeSpectrum -/
section

/-! Spectral completeness for every skew Hilbert–Schmidt block.
No a priori hypothesis on eigenvectors, multiplicities or labels. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite

variable {A B : HS}

theorem edge18_eigenbasis (ha : ∀ i j, star (A (j,i)) = -A (i,j)) :
    ∃ (E : V ≃ₗᵢ[ℂ] V) (d : ℕ → ℝ), ∀ i,
      mv A (E (lp.single 2 i 1)) = symbol (d i) • E (lp.single 2 i 1) := by
  obtain ⟨ι,v,d,hv,hb,hd⟩ := edge18_join (realPart18 A)
    (realPart18_compact A) (realPart18_symmetric ha)
  obtain ⟨E,p,hE⟩ := edge18_reindex v hv hb
  refine ⟨E,d ∘ p,fun i => ?_⟩
  rw [hE,Function.comp_apply,symbol,mul_smul,← hd]
  change mv A (v (p i)) = Complex.I • (-Complex.I) • mv A (v (p i))
  rw [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

theorem edge18_spectrum (ha : ∀ i j, star (A (j,i)) = -A (i,j)) :
    ∃ (E : V ≃ₗᵢ[ℂ] V) (l : ℕ → ℕ), ∀ i,
      mv A (E (lp.single 2 i 1)) = symbol (edgeList18 A (l i)) • E (lp.single 2 i 1) := by
  obtain ⟨E,d,hd⟩ := edge18_eigenbasis ha
  obtain ⟨l,hl⟩ := edgeList18_covers E d hd
  exact ⟨E,l,fun i => by rw [hl]; exact hd i⟩

theorem edge18_chart (a b : ℝ) (ha : ∀ i j, star (A (j,i)) = -A (i,j))
    (hb : ∀ i j, star (B (j,i)) = -B (i,j)) :
    Chart a b A B (fun l => a + edgeList18 A l) (fun l => b + edgeList18 B l) := by
  obtain ⟨E,l,hl⟩ := edge18_spectrum ha
  obtain ⟨F,r,hr⟩ := edge18_spectrum hb
  apply Chart.of_eigenbases E F l r _ _ hb
  · intro i
    rw [add_sub_cancel_left]
    exact hl i
  intro j
  rw [add_sub_cancel_left]
  exact hr j

end KAMDrift.MatrixNF

end
end

/- KAMAuto.Common -/
section

/-! Extend base frequencies and the shared ordered offset list separately.
This preserves identical diagonal differences in every shell on the
whole parameter space, even after real Lipschitz extension. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

theorem extend_eighth {w : Frequency d → ℝ} {c : ℝ}
    (hn : ∀ x ∈ Ω, |w x - c| ≤ 1/8)
    (hl : ∀ x ∈ Ω, ∀ y ∈ Ω, |w x - w y| ≤ 1/8*‖x-y‖) :
    ∃ u : Frequency d → ℝ, (∀ x, |u x-c| ≤ 1/8) ∧
      (∀ x y, |u x-u y| ≤ 1/8*‖x-y‖) ∧ Set.EqOn w u Ω := by
  have hL : LipschitzOnWith (1/8) w Ω := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,dist_eq_norm]
    simpa using hl x hx y hy
  obtain ⟨g,hg,he⟩ := hL.extend_real
  let u (x : Frequency d) := min (max (g x) (c-1/8)) (c+1/8)
  refine ⟨u,?_,?_,?_⟩
  · intro x
    have hu : u x ≤ c+1/8 := min_le_right _ _
    have hd : c-1/8 ≤ u x := le_min (le_max_right _ _) (by linarith)
    rw [abs_le]; constructor <;> linarith
  · intro x y
    have hh : LipschitzWith (1/8) u := (hg.max_const _).min_const _
    simpa only [dist_eq_norm,Real.norm_eq_abs,NNReal.coe_div,NNReal.coe_one,
      NNReal.coe_ofNat] using hh.dist_le_mul x y
  · intro x hx
    have hh := abs_le.mp (hn x hx)
    unfold u
    rw [← he hx,max_eq_left (by linarith : c-1/8 ≤ w x),
      min_eq_left (by linarith : w x ≤ c+1/8)]

theorem AutoSize.spectral_mass (s : AutoSize ρ γ τ M r) : 8*M ≤ γ := by
  have hk := Ladder.autoCut_pos s.width τ
  have hb := s.cost
  rw [Ladder.autoCost,div_le_iff₀ s.positive] at hb
  have h1 := Real.one_le_rpow (by linarith : 1 ≤ 1 + Ladder.autoCut ρ τ) s.exponent
  linarith only [hb,s.positive,mul_le_mul_of_nonneg_right h1 s.mass]

theorem common_list (s : AutoSize ρ γ τ M r) (h : Seed18 Ω A f ρ M r) (hp : Paced p r)
    (φ : ℕ → ℕ) :
    ∃ b : Mode d → ℕ → Frequency d → ℕ → ℝ,
      (∀ k l, KAMDrift.Regular (b k l)) ∧
      (∀ k l m x i, b k l x i - b k m x i = b k l x 0 - b k m x 0) ∧
      ∀ x ∈ Ω, ∀ n u, Prefix18 (matrices18 p A φ) p x (A x ∘ φ) (f x) n u →
        ∀ k : Mode d, Enters p n k → ∀ l i, b k l x i = A x i + edgeList18 (-u.target) l := by
  choose a ha ha' ae using fun i =>
    extend_eighth (w:=fun x => A x i) (fun x hx => h.near x hx i)
      (fun x hx y hy => h.slow x hx y hy i)
  obtain ⟨idx,hi⟩ := choose_entry (d:=d) p
  let U := matrices18 p A φ
  have hg : Stable18 p Ω U := matrices_stable p h φ
  let Wₙ := region18 U p Ω A φ f
  let w (n l : ℕ) (x : Frequency d) := edgeList18 (-(current18 U p A φ f n x)) l
  have size' (n l) (x) (hx : x ∈ Wₙ n) : |w n l x - 0| ≤ 1/8 := by
    obtain ⟨u,hu,he⟩ := current18_spec hx
    unfold w
    rw [sub_zero,he]
    exact (edgeList18_bound _ _).trans ((norm_neg _).trans_le (hu.bound.trans s.reserve))
  have lip (n l) (x) (hx : x ∈ Wₙ n) (y) (hy : y ∈ Wₙ n) :
      |w n l x - w n l y| ≤ 1/8*‖x-y‖ := by
    apply (edgeList18_lip _ _ _).trans
    rw [neg_sub_neg,norm_sub_rev]
    exact current18_lip h hp hg hx hy
  choose z hz hz' ze using fun n l => extend_eighth (size' n l) (lip n l)
  refine ⟨fun k l x i => a i x + z (idx k) l x,?_,?_,?_⟩
  · intro k l
    constructor
    · intro x i
      dsimp only
      rw [add_sub_right_comm]
      exact (abs_add_le _ _).trans ((add_le_add (ha i x)
        (by simpa only [sub_zero] using hz (idx k) l x : |z (idx k) l x| ≤ 1/8)).trans_eq
          (by norm_num))
    intro x y i
    dsimp only
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (ha' i x y) (hz' (idx k) l x y)).trans_eq (by ring))
  · intro k l m x i
    dsimp only
    ring
  intro x hx n u hu k hk l i
  have Hx : x ∈ Wₙ n := hu.member hx
  dsimp only
  rw [(hi k).unique hk,← ae i hx,← ze n l Hx]
  unfold w
  rw [hu.current h hp hg hx]

end KAMDrift.MatrixNF

end
end

/- KAMAuto.Lift -/
section

/-! One global family of variational labels covers every compressed
block. A nonzero eigenvalue of the compression lifts to the full space
because the block partition is invariant. Label zero covers padding. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite

variable {A B : HS} {φ : ℕ → ℕ}

theorem edge18_contains (ha : ∀ i j, star (A (j,i)) = -A (i,j))
    {v : V} (hv : v ≠ 0) {t : ℝ} (h : mv A v = symbol t • v) :
    ∃ n, edgeList18 A n = t := by
  obtain ⟨E,l,hE⟩ := edge18_spectrum ha
  have he : ∃ i, E.symm v i ≠ 0 := by
    by_contra! hz
    apply hv
    apply E.symm.injective
    rw [map_zero]
    exact lp.ext (funext hz)
  obtain ⟨i,hi⟩ := he
  have he := edge18_coordinates E (fun j => edgeList18 A (l j)) hE v i
  rw [h,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul] at he
  have hh := congrArg Complex.im (mul_right_cancel₀ hi he.symm)
  exact ⟨l i,by simpa [symbol] using hh⟩

theorem lifted18_eigen (hB : ∀ i j, φ i ≠ φ j → B (i,j) = 0)
    {i : ℕ} {v : V} {t : ℝ} (ht : t ≠ 0) (h : mv (shifted φ B i) v = symbol t • v) :
    mv (-B) v = symbol t • v := by
  have ho (k : ℕ) (hk : φ k ≠ i) : v k = 0 := by
    have he := congrArg (fun y : V => y k) h
    change mv (shifted φ B i) v k = (symbol t • v : V) k at he
    rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mv_apply] at he
    have hz : symbol t * v k = 0 := by
      rw [← he]
      simp [shifted,compress_apply,hk]
    exact (mul_eq_zero.mp hz).resolve_left (symbol_ne_zero (abs_pos.mpr ht) le_rfl)
  rw [← h]
  apply lp.ext
  funext k
  rw [mv_apply,mv_apply]
  apply tsum_congr
  intro j
  by_cases hj : φ j = i
  · by_cases hk : φ k = i
    · simp [shifted,compress_apply,hk,hj]
    have hh : φ k ≠ φ j := hj.symm ▸ hk
    simp [shifted,compress_apply,hk,hB k j hh]
  simp [ho j hj]

private theorem shifted18_skew (hsk : ∀ i j, star (B (j,i)) = -B (i,j))
    (φ : ℕ → ℕ) (i j k : ℕ) : star (shifted φ B i (k,j)) = -shifted φ B i (j,k) := by
  by_cases hj : φ j = i <;> by_cases hk : φ k = i <;>
    simp [shifted,compress_apply,hj,hk,hsk]

theorem global18_basis (hB : ∀ i j, φ i ≠ φ j → B (i,j) = 0)
    (hsk : ∀ i j, star (B (j,i)) = -B (i,j)) (i : ℕ) :
    ∃ (E : V ≃ₗᵢ[ℂ] V) (l : ℕ → ℕ), ∀ k,
      mv (shifted φ B i) (E (lp.single 2 k 1)) =
        symbol (edgeList18 (-B) (l k)) • E (lp.single 2 k 1) := by
  obtain ⟨E,d,hd⟩ := edge18_eigenbasis (shifted18_skew hsk φ i)
  have hn (j k : ℕ) : star ((-B) (k,j)) = -(-B) (j,k) := by simp [hsk]
  have hh (k : ℕ) : ∃ n, edgeList18 (-B) n = d k := by
    by_cases h : d k = 0
    · exact ⟨0,h.symm⟩
    have hv : E (lp.single 2 k 1) ≠ 0 := by
      rw [← norm_ne_zero_iff,E.norm_map,unit18]
      exact one_ne_zero
    exact edge18_contains hn hv (lifted18_eigen hB h (hd k))
  choose l hl using hh
  exact ⟨E,l,fun k => by rw [hl]; exact hd k⟩

theorem global18_chart (a b : ℝ)
    (hB : ∀ i j, φ i ≠ φ j → B (i,j) = 0)
    (hsk : ∀ i j, star (B (j,i)) = -B (i,j)) (i j : ℕ) :
    Chart a b (shifted φ B i) (shifted φ B j)
      (fun l => a + edgeList18 (-B) l) (fun l => b + edgeList18 (-B) l) := by
  obtain ⟨E,l,hl⟩ := global18_basis hB hsk i
  obtain ⟨F,r,hr⟩ := global18_basis hB hsk j
  apply Chart.of_eigenbases E F l r _ _ (shifted18_skew hsk φ j)
  · intro k
    rw [add_sub_cancel_left]
    exact hl k
  intro k
  rw [add_sub_cancel_left]
  exact hr k

end KAMDrift.MatrixNF

end
end
