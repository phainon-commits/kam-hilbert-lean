import Base32.Part10

/- KAMIter.Branches -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

open MeasureTheory
open scoped ENNReal

variable {m : ℕ} {p : Ladder ρ γ τ M} {φ : ℕ → ℕ}

/-- Only the branches at the first test of k are used. The isometries in
Chart need no differentiable or measurable dependence on parameters. -/
def SpectralData (p : Ladder ρ γ τ M) (ω : Frequency d) (a : ℕ → ℝ)
    (φ : ℕ → ℕ) (F : MatrixData d) (b : Mode d → Fin m → ℕ → ℝ) : Prop :=
  ∀ n u, Visit p ω (a ∘ φ) F n u → ∀ k : Mode d, k ≠ 0 → Enters p n k →
    ∀ i j, Chart (a i) (a j) (shifted φ u.target i) (shifted φ u.target j)
      (fun l => b k l i) (fun l => b k l j)

theorem SpectralData.incoming {b : Mode d → Fin m → ℕ → ℝ}
    (h : SpectralData p ω a φ F b) (ht : 0 ≤ τ)
    (hg : ∀ (l : Fin m × Fin m) (k : Mode d), k ≠ 0 → ∀ (ij : ℕ × ℕ),
      3*γ ≤ |mode k ω + (b k l.1 ij.1 - b k l.2 ij.2)| * length₁ k ^ τ) :
    Incoming p ω a φ F := by
  intro n u hu k hk he i j
  apply (h n u hu k hk he i j).solve (p.margin_pos n)
  intro l r
  apply (p.margin_bounds n).2.trans
  rw [Ladder.gap,← mul_div_assoc]
  have hd : 0 < (1+p.cutAt n)^τ :=
    Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (p.nn n)) _
  apply (div_le_iff₀ hd).mpr
  exact (hg (l,r) k hk (i,j)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (he.1.trans (by linarith)) ht) (abs_nonneg _))

variable {n : ℕ} {D : ℝ} {Ω : Set (Frequency (n+1))}
    {b₀ : Mode (n+1) → Fin m → Frequency (n+1) → ℕ → ℝ}

/-- A finite number of spectral branches, including repeated branches. -/
def splitCost (m n : ℕ) (D τ : ℝ) := 6*(m:ℝ)^2*pairCost n D τ

theorem branch_set (hD : 0 ≤ D) (ht : (n:ℝ)+2 < τ) (hg : 0 < γ) (h1 : γ ≤ 1/6)
    (hc : IsCompact Ω) (hb : ∀ x ∈ Ω, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (splitCost m n D τ * γ) < volume Ω)
    (hr : ∀ k l, KAMDrift.Regular (b₀ k l))
    (hd : ∀ k l r, ∀ x ∈ Ω, ∀ i, |b₀ k l x i - b₀ k r x i| * ((i:ℝ)+1)^τ ≤ 3*γ) :
    ∃ S : Set (Frequency (n+1)), S ⊆ Ω ∧ IsCompact S ∧ 0 < volume S ∧
      volume (Ω \ S) ≤ ENNReal.ofReal (splitCost m n D τ * γ) ∧
      ∀ x ∈ S, ∀ l : Fin m × Fin m, Charged (3*γ) τ x
        (fun k y ij => b₀ k l.1 y ij.1 - b₀ k l.2 y ij.2) := by
  let H (l : Fin m × Fin m) (x : Frequency (n+1)) :=
    Charged (3*γ) τ x (fun k y ij => b₀ k l.1 y ij.1 - b₀ k l.2 y ij.2)
  have HL (l : Fin m × Fin m) :
      volume {x ∈ Ω | ¬ H l x} ≤ ENNReal.ofReal (2*pairCost n D τ*(3*γ)) :=
    split_charged_loss_on (fun k => hr k l.1) (fun k => hr k l.2) hD ht
      (by positivity) (by linarith) hb (fun k => hd k l.1 l.2)
  have he : volume {x ∈ Ω | ¬ ∀ l, H l x} ≤ ENNReal.ofReal (splitCost m n D τ * γ) := by
    have hs : {x ∈ Ω | ¬ ∀ l, H l x} ⊆ ⋃ l, {x ∈ Ω | ¬ H l x} := by
      intro x hx
      obtain ⟨l,h⟩ := not_forall.mp hx.2
      exact Set.mem_iUnion.mpr ⟨l,hx.1,h⟩
    apply ((measure_mono hs).trans ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum HL))).trans_eq
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    unfold splitCost
    ring
  have hclosed : IsClosed {x | ∀ l, H l x} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun l =>
      closed_split_charged (fun k => hr k l.1) (fun k => hr k l.2) _ _
  refine ⟨{x ∈ Ω | ∀ l, H l x},fun _ h => h.1,hc.inter_right hclosed,
    positive_survivors (he.trans_lt hv),(measure_mono ?_).trans he,fun _ h => h.2⟩
  exact fun _ h => ⟨h.1,fun e => h.2 ⟨h.1,e⟩⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.CounterFixed -/
section

/-! A counterterm in the original frame, pulled back before solving the homological equation. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMInfinite Cay
open scoped NNReal
open Filter Topology

variable {d : ℕ} {ρ K M : ℝ} {p e e' : W d} {L D Q : W d →L[ℂ] W d}

/-- Fixed point map with a pulled-back block counterterm. The inverse and
the block projection act on the same unknown in the original strip. -/
def counterMap (hr : 0 ≤ ρ) (L D Q : W d →L[ℂ] W d) (p e : W d) :=
  p - (Q-1) (D e) - op hr (-((2:ℂ)⁻¹ • L e)) (p - Q (D e))

private theorem counter_apply_bound (hL : ‖L‖ ≤ K) (he : ‖e‖ ≤ M) : ‖L e‖ ≤ K*M :=
  (L.le_opNorm _).trans (mul_le_mul hL he (norm_nonneg _) ((norm_nonneg _).trans hL))

private theorem counter_op_le (hr : 0 ≤ ρ) {y : W d} (hy : ‖y‖ ≤ 1/32) :
    ‖op hr y‖ ≤ 3/32 := by
  exact (op_bound hr (b:=1/16) (by linarith) (by norm_num)).trans (by norm_num)

private theorem counter_pair_bound (hr : 0 ≤ ρ) {x x' y y' : W d}
    (hy : ‖y‖ ≤ 1/32) (hy' : ‖y'‖ ≤ 1/32)
    {C B J : ℝ} (hx' : ‖x'‖ ≤ C) (hx : ‖x-x'‖ ≤ B) (h : ‖y-y'‖ ≤ J) :
    ‖op hr y x - op hr y' x'‖ ≤ 3/32 * B + (3*J)*C := by
  have hl : ‖op hr y - op hr y'‖ ≤ 3 * J :=
    (op_change hr (by linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_left h (by norm_num))
  rw [show op hr y x - op hr y' x' = op hr y (x-x') + (op hr y - op hr y') x' by
    rw [map_sub,sub_apply]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    (counter_apply_bound (counter_op_le hr hy) hx) (counter_apply_bound hl hx'))

theorem counter_contract (hr : 0 ≤ ρ) (hL : ‖L‖ ≤ K) (hD : ‖D‖ ≤ 1)
    (hQ : ‖Q-1‖ ≤ 1/16) (hp : ‖p‖ ≤ M) (hb : K*M ≤ 1/256)
    (he : ‖e‖ ≤ 2*M) (he' : ‖e'‖ ≤ 2*M) :
    ‖counterMap hr L D Q p e - counterMap hr L D Q p e'‖ ≤ (1/2)*‖e-e'‖ := by
  have h1 : ‖(1:W d →L[ℂ] W d)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by rw [one_mul]; exact le_rfl)
  have hq : ‖Q‖ ≤ 2 := by linarith only [norm_le_norm_sub_add Q 1,hQ,h1]
  let Y := fun x => -((2:ℂ)⁻¹ • L x)
  have hy (x : W d) (hx : ‖x‖ ≤ 2*M) : ‖Y x‖ ≤ 1/32 := by
    unfold Y
    rw [norm_neg,half_bound]
    linarith only [counter_apply_bound hL hx,hb]
  have hy' : ‖Y e - Y e'‖ ≤ K*‖e-e'‖/2 := by
    unfold Y
    rw [neg_sub_neg,norm_sub_rev,← smul_sub,half_bound,← map_sub]
    exact div_le_div_of_nonneg_right (counter_apply_bound hL le_rfl) (by norm_num)
  have hd : ‖D (e-e')‖ ≤ ‖e-e'‖ := (counter_apply_bound hD le_rfl).trans_eq (one_mul _)
  have hx : ‖p-Q (D e')‖ ≤ 5*M := by
    have h := counter_apply_bound hq (counter_apply_bound hD he')
    linarith only [h,hp,norm_sub_le p (Q (D e'))]
  have hx' : ‖(p-Q (D e))-(p-Q (D e'))‖ ≤ 2*‖e-e'‖ := by
    rw [sub_sub_sub_cancel_left,norm_sub_rev,← map_sub,← map_sub]
    exact counter_apply_bound hq hd
  have hu : ‖p-(Q-1) (D e) - (p-(Q-1) (D e'))‖ ≤ 1/16*‖e-e'‖ := by
    rw [sub_sub_sub_cancel_left,norm_sub_rev,← map_sub,← map_sub]
    exact counter_apply_bound hQ hd
  have hv := counter_pair_bound hr (hy e he) (hy e' he') hx hx' hy'
  unfold counterMap
  rw [sub_sub_sub_comm]
  apply ((norm_sub_le _ _).trans (add_le_add hu hv)).trans
  linarith only [mul_le_mul_of_nonneg_right hb (norm_nonneg (e-e')),norm_nonneg (e-e')]

theorem counter_skew (hr : 0 ≤ ρ) (ap : dagger p = -p)
    (aL : ∀ x, dagger x = -x → dagger (L x) = -L x)
    (aD : ∀ x, dagger x = -x → dagger (D x) = -D x)
    (aQ : ∀ x, dagger x = -x → dagger (Q x) = -Q x) (ae : dagger e = -e) :
    dagger (counterMap hr L D Q p e) = - counterMap hr L D Q p e := by
  have hn : dagger (-((2:ℂ)⁻¹ • L e)) = -(-((2:ℂ)⁻¹ • L e)) := by
    rw [dagger_neg,dagger_half,aL _ ae,smul_neg]
  have hd : (Q-1) (D e) = Q (D e) - D e := rfl
  have hp : dagger (p-Q (D e)) = -(p-Q (D e)) := by
    rw [dagger_sub,ap,aQ _ (aD _ ae)]; abel
  unfold counterMap
  rw [hd,dagger_sub,dagger_op hr hn,hp,map_neg,dagger_sub,dagger_sub,
      aQ _ (aD _ ae),aD _ ae,ap]
  abel

theorem counter_ball (hr : 0 ≤ ρ) (hL : ‖L‖ ≤ K) (hD : ‖D‖ ≤ 1)
    (hQ : ‖Q-1‖ ≤ 1/16) (hp : ‖p‖ ≤ M) (hb : K*M ≤ 1/256) (he : ‖e‖ ≤ 2*M) :
    ‖counterMap hr L D Q p e‖ ≤ 2*M := by
  have hm := (norm_nonneg _).trans hp
  have hv : counterMap hr L D Q p 0 = p := by simp [counterMap,op_apply]
  have H := counter_contract (e':=0) hr hL hD hQ hp hb he (by rw [norm_zero]; positivity)
  rw [hv,sub_zero] at H
  linarith only [H,he,hm,hp,norm_le_norm_sub_add (counterMap hr L D Q p e) p]

/-- The Picard iteration starts with zero, stays in the skew-adjoint
ball and converges in the weighted norm of that same strip. -/
theorem counter_fixed (hr : 0 ≤ ρ) (hL : ‖L‖ ≤ K) (hD : ‖D‖ ≤ 1)
    (hQ : ‖Q-1‖ ≤ 1/16) (hp : ‖p‖ ≤ M) (hb : K*M ≤ 1/256) (ap : dagger p = -p)
    (aL : ∀ x, dagger x = -x → dagger (L x) = -L x)
    (aD : ∀ x, dagger x = -x → dagger (D x) = -D x)
    (aQ : ∀ x, dagger x = -x → dagger (Q x) = -Q x) :
    ∃ e, e = counterMap hr L D Q p e ∧ ‖e‖ ≤ 2*M ∧ dagger e = -e ∧
      Tendsto (fun n : ℕ => (counterMap hr L D Q p)^[n] 0) atTop (𝓝 e) := by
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
  let f := counterMap hr L D Q p
  have hf : Set.MapsTo f S S := fun _ hx =>
    ⟨counter_ball hr hL hD hQ hp hb hx.1, counter_skew hr ap aL aD aQ hx.2⟩
  have hc : ContractingWith (⟨1/2,by norm_num⟩ : ℝ≥0) (hf.restrict f S S) := by
    refine ⟨by change (1/2:ℝ) < 1; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x.val) (f y.val) ≤ (1/2 : ℝ) * dist x.val y.val
    rw [dist_eq_norm,dist_eq_norm]
    exact counter_contract hr hL hD hQ hp hb x.property.1 y.property.1
  obtain ⟨e,he,h,H,_⟩ := ContractingWith.exists_fixedPoint' hS hf hc hz (edist_ne_top _ _)
  exact ⟨e,h.symm,he.1,he.2,H⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.Counter -/
section

/-! A finite-band step which cancels a block in the original coordinates. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

open Cay

/-- The change removes the pulled-back counterterm, leaving only
the small Fourier remainder. The spectral labels remain unchanged. -/
structure Counter (ω : Frequency d) (a : ℕ → ℝ) (F : MatrixData d)
    (Q : W d →L[ℂ] W d) (ρ s M g q : ℝ) (C : HS) (H : Point d → HS)
    (R : MatrixData d) : Prop where
  positive : 0 < s
  width : s ≤ ρ
  input : Wiener ρ F
  anti : Anti F
  sizeBound : size ρ F ≤ M
  off : ∀ i j, a i ≠ a j → C (i,j) = 0
  skew : ∀ i j, star (C (j,i)) = -C (i,j)
  bound : ‖C‖ ≤ 2*M
  gen : ∃ X : MatrixData d, Wiener ρ X ∧ Anti X ∧ size ρ X ≤ 2*(g⁻¹*M) ∧ H = Cay.gauge ρ X
  hol : ∀ r : ℝ, 0 < r → r < ρ → DifferentiableOn ℂ H (strip d r)
  close : ∀ z ∈ strip d ρ, ‖H z‖ ≤ 4*(g⁻¹*M)
  unitary : ∀ θ : Frequency d, ∀ v : V, ‖Gauge (H (lift θ)) v‖ = ‖v‖
  residual : Wiener s R
  residualAnti : Anti R
  small : size s R ≤ 4*q*M
  conjugacy : ∀ r : ℝ, 0 < r → r < s →
    Change ω a (fun z => synth F z - synth (raw ρ (Q (lp.single 1 0 C))) z)
      H (synth R) r (4*(g⁻¹*M))

variable {h : Active g ω a b} {hρ : 0 ≤ ρ} {hf : Wiener ρ F} {e : W d}
variable {Q : W d →L[ℂ] W d}

structure CounterTransport (h : Active g ω a b) (hρ : 0 ≤ ρ) (hf : Wiener ρ F)
    (Q : W d →L[ℂ] W d) (M : ℝ) (e : W d) : Prop where
  bound : ‖e‖ ≤ 2*M
  skew : dagger e = -e
  fixed : e = counterMap hρ h.inv (proj d a) Q (encode hf) e

theorem CounterTransport.gen_size (t : CounterTransport h hρ hf Q M e) :
    size ρ (generator h ρ e) ≤ 2*(g⁻¹*M) := by
  rw [generator,raw_size]
  apply (h.inv.le_opNorm _).trans
  exact (mul_le_mul h.inv_norm t.bound (norm_nonneg _) (inv_nonneg.mpr h.pos.le)).trans_eq
    (by ring)

theorem CounterTransport.identity (t : CounterTransport h hρ hf Q M e)
    (hz : z ∈ strip d ρ) :
    let y := (2:ℂ)⁻¹ • synth (generator h ρ e) z
    let P := synth F z - synth (raw ρ (Q (lp.single 1 0 (center a ρ e)))) z
    synth (raw ρ e) z = P + center a ρ e - action (-y) P := by
  have hd : (Q-1) (proj d a e) = Q (proj d a e) - proj d a e := rfl
  have ht := congrArg (evalW hz) t.fixed
  rw [counterMap,hd,map_sub,map_sub,map_sub,read_op,map_neg,map_smul,map_sub,
    proj_eq a e ρ,read_block,read_encode,show ∀ a b c : HS, a-(b-c) = a-b+c by intros; abel] at ht
  exact ht

/-- In the covariant derivative the retained block is already subtracted.
No constant term is added back to the output perturbation. -/
theorem CounterTransport.residual [DecidablePred b] (t : CounterTransport h hρ hf Q M e)
    (hb : Tail b ρ s q) (hs : 0 ≤ s) (hsmall : g⁻¹*M ≤ 1/256) :
    ∃ R : MatrixData d, Wiener s R ∧ Anti R ∧ size s R ≤ 4*q*M ∧
      ∀ z ∈ strip d s,
        let y := (2:ℂ)⁻¹ • synth (generator h ρ e) z
        let P := synth F z - synth (raw ρ (Q (lp.single 1 0 (center a ρ e)))) z
        synth R z - action y (synth R z) =
          P - (synth (filterModes b (raw ρ e)) z - center a ρ e) - action (-y) P := by
  have he := raw_wiener ρ e
  have hc := hb.filt he
  have hw := (he.sub hc).restrict hb.le
  have hx : Wiener ρ (generator h ρ e) := raw_wiener ρ (h.inv e)
  have hv := hx.restrict hb.le
  have ha : Anti (generator h ρ e) := anti_raw ρ (h.inv_skew t.skew)
  let y := (2:ℂ)⁻¹ • encode hv
  have hy : dagger y = -y := by
    unfold y
    rw [dagger_half,ha.encode_skew,smul_neg]
  have hy' : ‖y‖ ≤ (1/4:ℝ)/2 := by
    unfold y
    rw [half_bound,norm_encode]
    exact div_le_div_of_nonneg_right
      ((size_restrict_le hx hb.le).trans (t.gen_size.trans (by linarith))) (by norm_num)
  have hwt := (skew_tail h.even (anti_raw ρ t.skew)).encode_skew hw
  obtain ⟨u,hu,hu',hu''⟩ := tail_solution hs hwt hy hy'
  refine ⟨raw s u,raw_wiener _ _,anti_raw _ hu',?_,?_⟩
  · rw [raw_size]
    have hh := hb.small he
    rw [raw_size] at hh
    rw [norm_encode] at hu''
    linarith [mul_le_mul_of_nonneg_left t.bound hb.nonneg]
  intro z hz
  have hz' := mem_larger hz hb.le
  have id := t.identity hz'
  have hw' : evalW hz (encode hw) =
      synth (raw ρ e) z - synth (filterModes b (raw ρ e)) z := by
    rw [read_encode,(he.restrict hb.le).synth_sub (hc.restrict hb.le) hz]
  have hr := congrArg (evalW hz) hu
  dsimp only [y] at hr
  rw [map_sub,read_op,map_smul,read_encode,hw',evalW_apply] at hr
  dsimp only at id ⊢
  rw [hr,id]
  abel

theorem CounterTransport.realize [DecidablePred b] (t : CounterTransport h hρ hf Q M e)
    (ht : Tail b ρ s q) (hs : 0 < s) (ha : Anti F) (hm : size ρ F ≤ M)
    (hsmall : g⁻¹*M ≤ 1/256) :
    ∃ R, Counter ω a F Q ρ s M g q (center a ρ e) (turn h ρ e) R := by
  obtain ⟨R,hR,hA,hB,hi⟩ := t.residual ht hs.le hsmall
  let X := generator h ρ e
  have hx : Wiener ρ X := raw_wiener _ _
  have ax : Anti X := anti_raw ρ (h.inv_skew t.skew)
  have sx : size ρ X ≤ 1/4 := t.gen_size.trans (by linarith)
  have sg := gauge_spec hρ hx sx
  have sz (z) (hz : z ∈ strip d ρ) := (hx.norm_synth hz).trans sx
  have close (z) (hz : z ∈ strip d ρ) : ‖turn h ρ e z‖ ≤ 4*(g⁻¹*M) := by
    apply (gauge_bound (sg.2 z hz) (sz z hz)).trans
    linarith [(hx.norm_synth hz).trans t.gen_size]
  have hzθ (θ : Frequency d) := (real_lift θ).mem (hs.trans_le ht.le)
  refine ⟨R,hs,ht.le,hf,ha,hm,fun i j => center_off a ρ e,
    center_skew a ρ t.skew,(norm_block_le _ (raw_wiener ρ e)).trans
      ((raw_size ρ e).trans_le t.bound),⟨X,hx,ax,t.gen_size,rfl⟩,sg.1,close,
    fun θ v => cayley_isometry hx ax θ (hzθ θ) _ (sg.2 _ (hzθ θ)) (sz _ (hzθ θ)) v,
    hR,hA,hB,?_⟩
  intro r hr hsr
  have hr' := hsr.trans_le ht.le
  have hzr := fun {z} (hz : z ∈ strip d r) => mem_larger hz hr'.le
  have hc := h.recovered e ht hr'
  have cont := (wiener_cont (ht.filt (raw_wiener ρ e)) hr').sub
    (continuousOn_const (c := center a ρ e))
  obtain ⟨D,hD,he⟩ := cayley_covariant hc cont (sg.1 r hr hr')
    (fun z hz => sg.2 z (hzr hz)) (fun z hz => sz _ (hzr hz))
  refine ⟨⟨hD.1,?_⟩,gauge_period _ _,fun z hz => close z (hzr hz),
    fun z hz => invert_gauge ((close z (hzr hz)).trans (by linarith))⟩
  intro z hz i
  unfold turn
  let P := synth F z - synth (raw ρ (Q (lp.single 1 0 (center a ρ e)))) z
  let G := synth (filterModes b (raw ρ e)) z - center a ρ e
  have hd := algebra P G 0 (synth R z) _ _ (D z) (sz z (hzr hz)) (sg.2 z (hzr hz))
    (by rw [sub_zero]; exact he z hz)
    (by rw [show action ((2:ℂ)⁻¹ • synth X z) 0 = 0 by simp [action],add_zero]
        exact hi z (mem_larger hz hsr.le))
  rw [zero_add] at hd
  rw [hD.2 z hz i,hd]
  rfl

theorem counter_step [DecidablePred b] (h : Active g ω a b) (ht : Tail b ρ s q)
    (hs : 0 < s) (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M)
    (hsmall : g⁻¹*M ≤ 1/256) (hQ : ‖Q-1‖ ≤ 1/16)
    (aQ : ∀ x, dagger x = -x → dagger (Q x) = - Q x) :
    ∃ C H R, Counter ω a F Q ρ s M g q C H R := by
  have hp := (norm_encode hf).trans_le hm
  have hr := hs.le.trans ht.le
  obtain ⟨e,he,hb,ae,_⟩ := counter_fixed hr h.inv_norm (proj_norm d a) hQ hp hsmall
    (ha.encode_skew hf) (fun _ => h.inv_skew) (fun _ => proj_skew a) aQ
  have t : CounterTransport h hr hf Q M e := ⟨hb,ae,he⟩
  exact ⟨_,_,t.realize ht hs ha hm hsmall⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.Pull -/
section

/-! Pullback of a Wiener operator by finite products of Cayley gauges.
The conjugated operator is found by solving the linear Cayley balance
with zero resonant term, so no identities for a formal unit are needed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay

variable {d : ℕ} {s ρ b : ℝ} {X : MatrixData d}

private theorem pull_balance (hs : 0 ≤ s) {y : W d} (hy : dagger y = -y)
    (hsize : ‖y‖ ≤ b/2) (hu : b ≤ 1/4) :
    ∃ Q : W d →L[ℂ] W d, ‖Q-1‖ ≤ 6*b ∧
      (∀ p, dagger p = -p → dagger (Q p) = -(Q p)) ∧
      ∀ p, Q p - op hs y (Q p) = p - op hs (-y) p := by
  obtain ⟨U,hU,hI⟩ := small_inverse _ (op_small hs hsize hu)
  let Q : W d →L[ℂ] W d := 1 + U * (op hs y - op hs (-y))
  have he (p : W d) : Q p - op hs y (Q p) = p - op hs (-y) p := by
    change p + U (op hs y p - op hs (-y) p) -
      op hs y (p + U (op hs y p - op hs (-y) p)) = _
    rw [map_add,add_sub_add_comm,(hI _).2]
    abel
  refine ⟨Q,?_,?_,he⟩
  · have ha := op_bound hs hsize hu
    have hb := op_bound hs (y := -y) (by rwa [norm_neg]) hu
    rw [show Q-1 = U * (op hs y - op hs (-y)) by unfold Q; abel]
    apply (norm_mul_le _ _).trans
    apply (mul_le_mul_of_nonneg_right hU (norm_nonneg _)).trans
    linarith only [ha,hb,norm_sub_le (op hs y) (op hs (-y))]
  · intro p hp
    have h0 : dagger (0 : W d) = -0 := by
      rw [← sub_self p,dagger_sub,sub_self,sub_self,neg_zero]
    have hb : Balance hs p 0 p y (Q p) := by
      rw [Balance,map_zero,add_zero,he]
    exact hb.skew hp h0 hp hy hsize hu

/-- On any narrower strip the entire pullback is a linear operator on
the Wiener space. Its value at complex angles intertwines the gauges. -/
theorem pull_one (hs : 0 ≤ s) (hw : s ≤ ρ) (hx : Wiener ρ X) (ha : Anti X)
    (hb : size ρ X ≤ b) (hu : b ≤ 1/4) :
    ∃ Q : W d →L[ℂ] W d, ‖Q-1‖ ≤ 6*b ∧
      (∀ p, dagger p = -p → dagger (Q p) = -(Q p)) ∧
      ∀ (z : Point d) (hz : z ∈ strip d s) (p : W d) (x : V),
        Gauge (gauge ρ X z) (mv (evalW hz (Q p)) x) =
          mv (evalW hz p) (Gauge (gauge ρ X z) x) := by
  have hv := hx.restrict hw
  let y := (2:ℂ)⁻¹ • encode hv
  have hy : dagger y = -y := by
    unfold y
    rw [dagger_half,ha.encode_skew,smul_neg]
  have hy' : ‖y‖ ≤ b/2 := by
    unfold y
    rw [half_bound,norm_encode]
    exact div_le_div_of_nonneg_right ((size_restrict_le hx hw).trans hb) zero_le_two
  obtain ⟨Q,hQ,hsk,hbal⟩ := pull_balance hs hy hy' hu
  refine ⟨Q,hQ,hsk,?_⟩
  intro z hz p x
  have he := congrArg (evalW hz) (hbal p)
  unfold y at he
  rw [map_sub,map_sub,read_op,read_op,map_neg,map_smul,read_encode] at he
  have hz' := mem_larger hz hw
  have hg := (gauge_spec (hs.trans hw) hx (hb.trans hu)).2 z hz'
  have ht := (hx.norm_synth hz').trans (hb.trans hu)
  have hm := algebra (evalW hz p) 0 0 (evalW hz (Q p)) (gauge ρ X z) (synth X z) 0
    ht hg (by simp) (by simpa [action] using he)
  rw [zero_add,sub_sub] at hm
  have hmq := (sub_eq_zero.mp hm.symm).symm
  have hmv := congrArg (fun A => mv A x) hmq
  simp only [map_add,add_apply,mm_apply] at hmv
  rw [Gauge,Gauge,map_add]
  exact hmv

theorem pull_chain_sum {n : ℕ} {Y : ℕ → Point d → HS} {b : ℕ → ℝ}
    (hs : 0 ≤ s)
    (hY : ∀ j < n, ∃ ρ : ℝ, ∃ X : MatrixData d,
      s ≤ ρ ∧ Wiener ρ X ∧ Anti X ∧ size ρ X ≤ b j ∧ Y j = gauge ρ X)
    (hB : ∑ j ∈ Finset.range n, b j ≤ 1/512) :
    ∃ Q : W d →L[ℂ] W d, ‖Q-1‖ ≤ 12*(∑ j ∈ Finset.range n, b j) ∧
      (∀ p, dagger p = -p → dagger (Q p) = -(Q p)) ∧
      ∀ (z : Point d) (hz : z ∈ strip d s) (p : W d) (x : V),
        chain Y n z (mv (evalW hz (Q p)) x) =
          mv (evalW hz p) (chain Y n z x) := by
  induction n with
  | zero =>
    exact ⟨1,by simp,fun _ h => h,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ρ,X,hw,hx,ha,hb,he⟩ := hY n (Nat.lt_succ_self n)
    have hn := (nonneg_size _ _).trans hb
    have hsum : 0 ≤ ∑ j ∈ Finset.range n, b j := by
      apply Finset.sum_nonneg
      intro j hj
      obtain ⟨_,_,_,_,_,h,_⟩ := hY j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
      exact (nonneg_size _ _).trans h
    rw [Finset.sum_range_succ] at hB
    obtain ⟨P,hP,hPsk,hPv⟩ :=
      ih (fun j hj => hY j (Nat.lt_succ_of_lt hj)) (by linarith)
    obtain ⟨R,hR,hRsk,hRv⟩ := pull_one hs hw hx ha hb (by linarith)
    refine ⟨R*P,?_,fun p hp => hRsk _ (hPsk p hp),?_⟩
    · have h1 : ‖(1 : W d →L[ℂ] W d)‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
        intro p
        rw [one_apply_eq_self,one_mul]
      have hP' : ‖P‖ ≤ 2 := by linarith [norm_sub_norm_le P 1]
      rw [Finset.sum_range_succ,show R*P-1 = (R-1)*P+(P-1) by rw [sub_mul,one_mul]; abel]
      refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
        (mul_le_mul hR hP' (norm_nonneg _) (by positivity))) hP).trans_eq ?_)
      ring
    · intro z hz p x
      change chain Y (n+1) z (mv (evalW hz (R (P p))) x) = _
      rw [chain_succ_apply,chain_succ_apply,he,hRv,hPv]

theorem pull_chain {n : ℕ} {Y : ℕ → Point d → HS} {b : ℕ → ℝ}
    (hs : 0 ≤ s)
    (hY : ∀ j < n, ∃ ρ : ℝ, ∃ X : MatrixData d,
      s ≤ ρ ∧ Wiener ρ X ∧ Anti X ∧ size ρ X ≤ b j ∧ Y j = gauge ρ X)
    (hB : ∑ j ∈ Finset.range n, b j ≤ 1/512) :
    ∃ Q : W d →L[ℂ] W d, ‖Q-1‖ ≤ 1/16 ∧
      (∀ p, dagger p = -p → dagger (Q p) = -(Q p)) ∧
      ∀ (z : Point d) (hz : z ∈ strip d s) (p : W d) (x : V),
        chain Y n z (mv (evalW hz (Q p)) x) =
          mv (evalW hz p) (chain Y n z x) := by
  obtain ⟨Q,hQ,hS,h⟩ := pull_chain_sum hs hY hB
  exact ⟨Q,by linarith,hS,h⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.Modify -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

variable {p : Ladder ρ γ τ M} {n : ℕ}

def Predicted (u : Round p ω a F n) : Prop :=
  u.target = 0 ∧ ∀ j < n, ∃ X : MatrixData d, Wiener (p.width j) X ∧
    Anti X ∧ size (p.width j) X ≤ 2*p.fee j ∧ u.hist j = gauge (p.width j) X

theorem Predicted.step (h : Gap γ τ ω (diff a)) (hp : Separated γ (diff a)) (ht : 0 ≤ τ)
    (u : Round p ω a F n) (hu : Predicted u) :
    ∃ v : Round p ω a F (n+1), Predicted v ∧ Hop u v := by
  have hf (j : ℕ) : 0 ≤ 2*p.fee j := mul_nonneg zero_le_two (p.fee_nn _)
  have hh : ∑ j ∈ Finset.range n, 2*p.fee j ≤ 1/512 := by
    apply ((p.fee_sum.mul_left 2).sum_le_tsum _ (fun j _ => hf j)).trans
    rw [tsum_mul_left,p.fee_total]
    linarith [p.fee_bound 0]
  have hm : Antitone p.width := antitone_nat_of_succ_le (fun i => (p.drop i).le)
  obtain ⟨Q,hQ,aQ,iQ⟩ := pull_chain (Y := u.hist) (b:=fun j => 2*p.fee j)
    (p.width_pos n).le (fun j hj => ⟨p.width j,(hu.2 j hj).choose,hm hj.le,
      (hu.2 j hj).choose_spec⟩) hh
  have act := active_band (KAMDrift.Gap.upto h (p.cutAt n)) hp p.hg ht (p.nn n)
  have tail := tail_cut d (p.cutAt n) (p.width n) (sub_pos.mpr (p.drop n))
  rw [sub_sub_cancel] at tail
  obtain ⟨C,H,R,j⟩ := counter_step act tail (p.width_pos (n+1)) u.hw u.ha u.hm
    ((p.fee_bound n).trans (by norm_num)) hQ aQ
  have c := j.conjugacy _ (half_pos p.hr) (p.room _)
  let D := synth (raw (p.width n) (Q (lp.single 1 0 C)))
  have hd : ContinuousOn D (strip d (ρ/2)) := wiener_cont (raw_wiener _ _) (p.room n)
  have hq (z) (hz : z ∈ strip d (ρ/2)) (x) :
      chain u.hist n z (mv (D z) x) = mv C (chain u.hist n z x) := by
    have H := iQ z (mem_larger hz (p.room n).le) (lp.single 1 0 C) x
    rw [read_block,evalW_apply] at H
    exact H
  have old := u.law
  simp only [hu.1,zero_add] at old
  have carry := (old.subtract hd hq).step c
    ((wiener_cont u.hw (p.room n)).sub hd) (wiener_cont j.residual (p.room _))
  let v : Round p ω a F (n+1) :=
    ⟨u.source+C,0,R,Function.update u.hist n H,u.left.add ⟨j.off,j.skew⟩,
      Kept.zero a,j.residual,j.residualAnti,j.small.trans (p.next n),by
        simp only [chain_push,zero_add,← sub_sub]
        exact carry⟩
  refine ⟨v,⟨rfl,?_⟩,?_⟩
  · intro i hi
    change ∃ X : MatrixData d, _ ∧ _ ∧ _ ∧ Function.update u.hist n H i = _
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h0 | rfl
    · rw [Function.update_of_ne h0.ne]
      exact hu.2 i h0
    rw [Function.update_self]
    exact j.gen
  · constructor
    · exact fun _ h0 => Function.update_of_ne h0.ne _ _
    · simpa only [v,add_sub_cancel_left] using j.bound
    · simp only [v,hu.1,sub_zero,norm_zero]; exact mul_nonneg zero_le_two (p.pos _)
    · simpa only [v,Function.update_self] using c.equation.1
    · simpa only [v,Function.update_self] using c.periodic
    · simpa only [v,Function.update_self] using j.unitary
    · simp only [v,Function.update_self]; exact c.close

/-- A modifying term in the original coordinates. No intermediate objects
or successive gap hypotheses occur among the inputs. -/
theorem counter_kam (h : Gap γ τ ω (diff a)) (hp : Separated γ (diff a))
    (hr : 0 < ρ) (hg : 0 < γ) (ht : 0 ≤ τ) (hf : Wiener ρ F) (ha : Anti F)
    (hm : size ρ F ≤ M) (hs : Ladder.cost ρ γ τ M ≤ 1/2048) :
    ∃ C T, Kept a C ∧ ‖C‖ ≤ 4*M ∧
      BlockFlow ω a (fun z => synth F z - C) 0 T (ρ/2) (16*Ladder.cost ρ γ τ M) := by
  obtain ⟨p,h0⟩ := Ladder.build hr hg ht
    ((norm_nonneg _).trans ((norm_encode hf).trans_le hm)) hs
  let u := initial p ω a hf ha hm
  have hu : Predicted u := ⟨rfl,fun j hj => by omega⟩
  obtain ⟨v,hv,hi,hj⟩ := run_rounds (fun _ => Predicted) (fun _ => Hop) u hu
    (fun _ v => Predicted.step h hp ht v)
  obtain ⟨C,B,T,_,hb,hc,_,hM,_,_,hT⟩ := product_limit hf v (by rw [hv];rfl)
    (by rw [hv];rfl) hj
  have hz : B = 0 := tendsto_nhds_unique hb
    (tendsto_const_nhds.congr (fun n => (hi n).1.symm))
  rw [hz,p.initial_cost h0] at hT
  exact ⟨C,T,hc,hM,hT⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.Main -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

open MeasureTheory
open scoped ENNReal

variable {m n : ℕ} {D : ℝ} {Ω : Set (Frequency (n+1))}
    {b₀ : Mode (n+1) → Fin m → Frequency (n+1) → ℕ → ℝ}
    {a₀ : Frequency (n+1) → ℕ → ℝ}
    {f : Frequency (n+1) → MatrixData (n+1)}

structure Large (Ω S : Set (Frequency d)) (c : ℝ) : Prop where
  sub : S ⊆ Ω
  compact : IsCompact S
  positive : 0 < volume S
  loss : volume (Ω \ S) ≤ ENNReal.ofReal c

/-- The unmodified equation. The chart hypotheses refer only to finite
prefixes, at first entry. The smallness threshold and ladder are fixed
before the family and branches are supplied. -/
theorem matrix_kam (hD : 0 ≤ D) (ht : (n:ℝ)+2 < τ) (hg : 0 < γ) (hu : γ ≤ 1/6)
    (hc : IsCompact Ω) (hb : ∀ x ∈ Ω, ∀ j, |x j| ≤ D)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : Ladder.cost ρ γ τ M ≤ 1/2048) :
    ∃ p : Ladder ρ γ τ M, p.cutAt 0 = Ladder.startCut ρ τ ∧ Monotone p.cutAt ∧
      ∀ (m : ℕ) (φ : ℕ → ℕ) (a₀ : Frequency (n+1) → ℕ → ℝ)
        (f : Frequency (n+1) → MatrixData (n+1))
        (b₀ : Mode (n+1) → Fin m → Frequency (n+1) → ℕ → ℝ),
        ENNReal.ofReal (splitCost m n D τ * γ) < volume Ω →
        (∀ x ∈ Ω, Near (a₀ x)) →
        (∀ x ∈ Ω, Wiener ρ (f x) ∧ Anti (f x) ∧ size ρ (f x) ≤ M) →
        (∀ k l, KAMDrift.Regular (b₀ k l)) →
        (∀ k l r, ∀ x ∈ Ω, ∀ i, |b₀ k l x i - b₀ k r x i| * ((i:ℝ)+1)^τ ≤ 3*γ) →
        (∀ x ∈ Ω, SpectralData p x (a₀ x) φ (f x) (fun k l => b₀ k l x)) →
        ∃ S, Large Ω S (splitCost m n D τ * γ) ∧
          ∀ x ∈ S, ExactBlocks x (a₀ x ∘ φ) (f x) ρ M (16*Ladder.cost ρ γ τ M) := by
  have ht' : 0 ≤ τ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨p,h0,hp⟩ := Ladder.build_mono hr hg ht' hm hs
  refine ⟨p,h0,hp,?_⟩
  intro m φ a₀ f b₀ hvol haa hf hreg htail hspec
  obtain ⟨S,hsub,hsC,hpos,hbad,had⟩ :=
    branch_set hD ht hg hu hc hb hvol hreg htail
  refine ⟨S,⟨hsub,hsC,hpos,hbad⟩,fun x hx => ?_⟩
  have hnear := haa x (hsub hx)
  have hi := hnear.no_collision
  have hsep (i j : ℕ) (hne : i ≠ j) : 3*γ ≤ |a₀ x i - a₀ x j| :=
    hnear.separated (by linarith : 3*γ ≤ 2) (i,j) (sub_ne_zero.mpr (hi.ne hne))
  have hin := (hspec x (hsub hx)).incoming ht' (had x hx)
  obtain ⟨hw,ha,hsm⟩ := hf x (hsub hx)
  rw [← p.initial_cost h0]
  exact incoming_kam hin ht' hp hi hsep hw ha hsm

/-- Exact reducibility with a constant modifying term for arbitrary
multiplicities. The same set works for all inputs in the norm ball. -/
theorem counter_large (hu : KAMDrift.Regular a₀) (hD : 0 ≤ D) (ht : (n:ℝ)+2 < τ)
    (hg : 0 < γ) (h1 : γ ≤ 1) (hc : IsCompact Ω) (hb : ∀ x ∈ Ω, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (pairCost n D τ * γ) < volume Ω) :
    ∃ S, Large Ω S (pairCost n D τ * γ) ∧
      ∀ x ∈ S, ∀ (φ : ℕ → ℕ) (ρ M : ℝ) (F : MatrixData (n+1)),
        0 < ρ → Ladder.cost ρ γ τ M ≤ 1/2048 →
        Wiener ρ F → Anti F → size ρ F ≤ M →
        ∃ C T, Kept (a₀ x ∘ φ) C ∧ ‖C‖ ≤ 4*M ∧
          BlockFlow x (a₀ x ∘ φ) (fun z => synth F z - C) 0 T
            (ρ/2) (16*Ladder.cost ρ γ τ M) := by
  obtain ⟨S,hsub,hsC,hpos,hbad,hgap,_⟩ := on_large_set hu hD ht hg h1 hc hb hv
  refine ⟨S,⟨hsub,hsC,hpos,hbad⟩,?_⟩
  intro x hx φ ρ M F hr hs hf ha hm
  exact counter_kam (shells_gap φ (hgap x hx)) (shells_separated φ (hu.near x)
    (by linarith)) hr hg (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hf ha hm hs

end KAMDrift.MatrixNF

end
end

/- KAMIter.Local -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

variable {m : ℕ} {D : ℝ}

/-- Extend a finite cluster from one common domain. Truncate all extensions
above their pointwise minimum plus the allowed diameter. -/
theorem extend_branches {S : Set (Frequency d)} {v : Fin m → Frequency d → ℕ → ℝ}
    (hm : 0 < m) (hr : ∀ l, RegularOn S (v l)) (hg : 0 < γ)
    (hs : ∀ l r, ∀ x ∈ S, ∀ i, |v l x i - v r x i| * ((i:ℝ)+1)^τ ≤ γ) :
    ∃ w : Fin m → Frequency d → ℕ → ℝ,
      (∀ l, KAMDrift.Regular (w l)) ∧
      (∀ l, Set.EqOn (v l) (w l) S) ∧
      ∀ l r x i, |w l x i - w r x i| * ((i:ℝ)+1)^τ ≤ γ := by
  choose f hf he using fun l => (hr l).extend
  have hn : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  have ex (x : Frequency d) (i : ℕ) : ∃ j, ∀ l, f j x i ≤ f l x i := by
    obtain ⟨j,_,h⟩ := Finset.exists_min_image Finset.univ (fun j => f j x i) hn
    exact ⟨j,fun l => h l (Finset.mem_univ _)⟩
  choose j hj using ex
  let δ (i : ℕ) := γ/((i:ℝ)+1)^τ
  have hd (i : ℕ) : 0 < ((i:ℝ)+1)^τ := Real.rpow_pos_of_pos (by positivity) _
  have hd' (i : ℕ) : 0 ≤ δ i := div_nonneg hg.le (hd i).le
  let b (x : Frequency d) (i : ℕ) := f (j x i) x i
  let w (l : Fin m) (x : Frequency d) (i : ℕ) := min (f l x i) (b x i + δ i)
  have low (l : Fin m) (x) (i) : b x i ≤ w l x i :=
    le_min (hj _ _ _) (le_add_of_nonneg_right (hd' i))
  have high (l : Fin m) (x) (i) : w l x i ≤ b x i + δ i := min_le_right _ _
  have lip (l : Fin m) (x y) (i) : w l x i - w l y i ≤ 1/4 * ‖x-y‖ := by
    have h1 := (abs_le.mp ((hf l).slow x y i)).2
    have h2 := (abs_le.mp ((hf (j y i)).slow x y i)).2
    have h3 : b x i - b y i ≤ 1/4 * ‖x-y‖ := by
      unfold b
      linarith [hj x i (j y i)]
    apply sub_le_iff_le_add.mpr
    unfold w
    rw [add_min]
    exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans
      (by linarith))
  refine ⟨w,fun l => ⟨?_,?_⟩,?_,?_⟩
  · intro x i
    have h1 : w l x i ≤ f l x i := min_le_left _ _
    have h2 : f (j x i) x i ≤ w l x i := low l x i
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ((hf (j x i)).near x i)).1],
      by linarith [(abs_le.mp ((hf l).near x i)).2]⟩
  · intro x y i
    have H := lip l y x i
    rw [norm_sub_rev y x] at H
    exact abs_le.mpr ⟨by linarith,lip l x y i⟩
  · intro l x hx
    funext i
    have h1 : |v l x i - v (j x i) x i| ≤ δ i :=
      (le_div_iff₀ (hd i)).mpr (hs l _ x hx i)
    unfold w b
    rw [← he l hx,← he (j x i) hx]
    exact (min_eq_left (by linarith [(abs_le.mp h1).2])).symm
  intro l r x i
  apply (le_div_iff₀ (hd i)).mp
  change |w l x i - w r x i| ≤ δ i
  rw [abs_le]
  constructor <;> linarith [low l x i,low r x i,high l x i,high r x i]

theorem choose_entry (p : Ladder ρ γ τ M) :
    ∃ idx : Mode d → ℕ, ∀ k, Enters p (idx k) k := by
  classical
  have ex (k : Mode d) : ∃ n, length₁ k ≤ p.cutAt n :=
    (p.cofinal.eventually (eventually_ge_atTop _)).exists
  exact ⟨fun k => Nat.find (ex k),fun k => ⟨Nat.find_spec (ex k),
    fun _ hm => lt_of_not_ge (Nat.find_min (ex k) hm)⟩⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.Staged -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

open MeasureTheory

variable {m n : ℕ} {D : ℝ} {Ω : Set (Frequency d)}
    {p : Ladder ρ γ τ M} {φ : ℕ → ℕ} {u : Frequency d → ℕ → ℝ}
    {f : Frequency d → MatrixData d}
    {b₀ : ℕ → Fin m → Frequency d → ℕ → ℝ}

def reached (p : Ladder ρ γ τ M) (Ω : Set (Frequency d))
    (u : Frequency d → ℕ → ℝ) (φ : ℕ → ℕ) (f : Frequency d → MatrixData d)
    (j : ℕ) : Set (Frequency d) :=
  {x ∈ Ω | ∃ v, Visit p x (u x ∘ φ) (f x) j v}

/-- Eigenvectors need not vary regularly, and an eigenvalue may be
repeated infinitely often. The label count bounds distinct branches. -/
structure LocalSpectra (p : Ladder ρ γ τ M) (Ω : Set (Frequency d))
    (u : Frequency d → ℕ → ℝ) (φ : ℕ → ℕ) (f : Frequency d → MatrixData d)
    (b₀ : ℕ → Fin m → Frequency d → ℕ → ℝ) : Prop where
  regular : ∀ j l, RegularOn (reached p Ω u φ f j) (b₀ j l)
  split : ∀ j l r, ∀ x ∈ reached p Ω u φ f j, ∀ i,
    |b₀ j l x i - b₀ j r x i| *((i:ℝ)+1)^τ ≤ 3*γ
  basis : ∀ x ∈ Ω, ∀ j v, Visit p x (u x ∘ φ) (f x) j v → ∀ i,
    ∃ (E : V ≃ₗᵢ[ℂ] V) (l : ℕ → Fin m), ∀ t,
      mv (shifted φ v.target i) (E (lp.single 2 t 1)) =
        symbol (b₀ j (l t) x i - u x i) • E (lp.single 2 t 1)

theorem LocalSpectra.charts (h : LocalSpectra p Ω u φ f b₀) (hm : 0 < m) :
    ∃ b : Mode d → Fin m → Frequency d → ℕ → ℝ,
      (∀ k l, KAMDrift.Regular (b k l)) ∧
      (∀ k l r, ∀ x ∈ Ω, ∀ i, |b k l x i - b k r x i| * ((i:ℝ)+1)^τ ≤ 3*γ) ∧
      ∀ x ∈ Ω, SpectralData p x (u x) φ (f x) (fun k l => b k l x) := by
  choose w hw he hs using fun j => extend_branches hm (h.regular j)
    (mul_pos (by norm_num : (0:ℝ)<3) p.hg) (h.split j)
  obtain ⟨idx,hidx⟩ := choose_entry (d:=d) p
  refine ⟨fun k => w (idx k),fun k => hw _,fun k l r x _ => hs _ l r x,?_⟩
  intro x hx j v hv k _ hk i t
  have heq := (hidx k).unique hk
  have hx' : x ∈ reached p Ω u φ f j := ⟨hx,v,hv⟩
  obtain ⟨E,L,hL⟩ := h.basis x hx j v hv i
  obtain ⟨G,R,hR⟩ := h.basis x hx j v hv t
  apply Chart.of_eigenbases E G L R
  · intro q
    dsimp only
    rw [heq,← he j (L q) hx']
    exact hL q
  · intro q
    dsimp only
    rw [heq,← he j (R q) hx']
    exact hR q
  intro i l
  exact congrArg (fun z : HS => z (i,l)) (shifted_anti φ v.right.skew t)

variable {Ω' : Set (Frequency (n+1))}

/-- Conditional exact theorem, with branch information only where a round
is actually reached. No inverse or residual sequence is assumed. -/
theorem local_matrix_kam (hD : 0 ≤ D) (ht : (n:ℝ)+2 < τ) (hg : 0 < γ) (hu : γ ≤ 1/6)
    (hc : IsCompact Ω') (hb : ∀ x ∈ Ω', ∀ j, |x j| ≤ D)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : Ladder.cost ρ γ τ M ≤ 1/2048) :
    ∃ p : Ladder ρ γ τ M, p.cutAt 0 = Ladder.startCut ρ τ ∧ Monotone p.cutAt ∧
      ∀ (m : ℕ) (_ : 0 < m) (φ : ℕ → ℕ) (a₀ : Frequency (n+1) → ℕ → ℝ)
        (f : Frequency (n+1) → MatrixData (n+1))
        (b₀ : ℕ → Fin m → Frequency (n+1) → ℕ → ℝ),
        ENNReal.ofReal (splitCost m n D τ * γ) < volume Ω' →
        (∀ x ∈ Ω', Near (a₀ x)) →
        (∀ x ∈ Ω', Wiener ρ (f x) ∧ Anti (f x) ∧ size ρ (f x) ≤ M) →
        LocalSpectra p Ω' a₀ φ f b₀ →
        ∃ S, Large Ω' S (splitCost m n D τ * γ) ∧
          ∀ x ∈ S, ExactBlocks x (a₀ x ∘ φ) (f x) ρ M (16*Ladder.cost ρ γ τ M) := by
  obtain ⟨p,h0,hp,h⟩ := matrix_kam hD ht hg hu hc hb hr hm hs
  refine ⟨p,h0,hp,?_⟩
  intro m hm' φ a₀ f b₀ hvol haa hf hloc
  obtain ⟨b,hreg,htail,hspec⟩ := hloc.charts hm'
  exact h m φ a₀ f b hvol haa hf hreg htail hspec

end KAMDrift.MatrixNF

end
end

/- KAMIter.Listed -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

variable {S Ω : Set (Frequency d)} {p : Ladder ρ γ τ M} {φ : ℕ → ℕ}
    {b₀ : ℕ → ℕ → Frequency d → ℕ → ℝ}
    {u : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}

/-- Countable lists may have repetitions. The reference is entry zero.
The two tail estimates are separate rather than a product decay. -/
structure Listed (p : Ladder ρ γ τ M) (Ω : Set (Frequency d))
    (u : Frequency d → ℕ → ℝ) (φ : ℕ → ℕ) (f : Frequency d → MatrixData d)
    (b₀ : ℕ → ℕ → Frequency d → ℕ → ℝ) : Prop where
  regular : ∀ j l, RegularOn (reached p Ω u φ f j) (b₀ j l)
  shell : ∀ j l, ∀ x ∈ reached p Ω u φ f j, ∀ i,
    |b₀ j l x i - b₀ j 0 x i| * ((i:ℝ)+1)^τ ≤ 2*γ
  branch : ∀ j l, ∀ x ∈ reached p Ω u φ f j, ∀ i,
    |b₀ j l x i - b₀ j 0 x i| * ((l:ℝ)+1)^τ ≤ γ
  basis : ∀ x ∈ Ω, ∀ j v, Visit p x (u x ∘ φ) (f x) j v → ∀ i,
    ∃ (E : V ≃ₗᵢ[ℂ] V) (l : ℕ → ℕ), ∀ t,
      mv (shifted φ v.target i) (E (lp.single 2 t 1)) =
        symbol (b₀ j (l t) x i - u x i) • E (lp.single 2 t 1)

/-- Extend a whole list preserving its common bound relative to entry zero. -/
theorem extend_list {v : ℕ → Frequency d → ℕ → ℝ}
    (hr : ∀ l, RegularOn S (v l)) (hg : 0 < γ)
    (hs : ∀ l, ∀ x ∈ S, ∀ i, |v l x i - v 0 x i| * ((i:ℝ)+1)^τ ≤ 2*γ) :
    ∃ w : ℕ → Frequency d → ℕ → ℝ,
      (∀ l, KAMDrift.Regular (w l)) ∧ (∀ l, Set.EqOn (v l) (w l) S) ∧
      ∀ l r x i, |w l x i - w r x i| * ((i:ℝ)+1)^τ ≤ 5*γ := by
  choose f hf he using fun l => (hr l).extend
  let δ (i : ℕ) := 2*γ/((i:ℝ)+1)^τ
  have hd (i : ℕ) : 0 < ((i:ℝ)+1)^τ := Real.rpow_pos_of_pos (by positivity) _
  have hd' (i : ℕ) : 0 ≤ δ i := div_nonneg (by positivity) (hd i).le
  let w (l : ℕ) (x : Frequency d) (i : ℕ) :=
    min (max (f l x i) (f 0 x i - δ i)) (f 0 x i + δ i)
  have low (l : ℕ) (x) (i) : f 0 x i - δ i ≤ w l x i :=
    le_min (le_max_right _ _) (by linarith [hd' i])
  have high (l : ℕ) (x) (i) : w l x i ≤ f 0 x i + δ i := min_le_right _ _
  have lip (l : ℕ) (x y) (i) : w l x i - w l y i ≤ 1/4 * ‖x-y‖ := by
    have h1 := (abs_le.mp ((hf l).slow x y i)).2
    have h2 := (abs_le.mp ((hf 0).slow x y i)).2
    apply sub_le_iff_le_add.mpr
    unfold w
    rw [add_min,add_max]
    exact min_le_min (max_le_max (by linarith) (by linarith)) (by linarith)
  refine ⟨w,fun l => ⟨?_,?_⟩,?_,?_⟩
  · intro x i
    obtain ⟨h1,h2⟩ := abs_le.mp ((hf l).near x i)
    obtain ⟨h3,h4⟩ := abs_le.mp ((hf 0).near x i)
    rw [abs_le]
    unfold w
    constructor
    · apply le_sub_iff_add_le.mpr
      exact le_min (le_max_of_le_left (by linarith)) (by linarith [hd' i])
    · apply sub_le_iff_le_add.mpr
      exact min_le_of_left_le (max_le (by linarith) (by linarith [hd' i]))
  · intro x y i
    have H := lip l y x i
    rw [norm_sub_rev y x] at H
    exact abs_le.mpr ⟨by linarith,lip l x y i⟩
  · intro l x hx
    funext i
    have h1 : |v l x i - v 0 x i| ≤ δ i := (le_div_iff₀ (hd i)).mpr (hs _ x hx i)
    obtain ⟨hl,hr'⟩ := abs_le.mp h1
    unfold w
    rw [← he l hx,← he 0 hx,max_eq_left (by linarith),min_eq_left (by linarith)]
  intro l r x i
  have H : |w l x i - w r x i| ≤ 2 * δ i := by
    rw [abs_le]
    constructor <;> linarith [low l x i,high l x i,low r x i,high r x i]
  apply (mul_le_mul_of_nonneg_right H (hd i).le).trans
  unfold δ
  rw [mul_assoc,div_mul_cancel₀ _ (hd i).ne']
  linarith

theorem truncate_branch {v : ℕ → ℝ} {L : ℝ} (hl : 0 ≤ L)
    (ht : 0 ≤ τ) (hg : 0 < γ)
    (hv : ∀ k, |v k - v 0| * ((k:ℝ)+1)^τ ≤ γ) (j : ℕ) :
    ∃ l : ℕ, (l:ℝ) ≤ L ∧ |v j-v l| * L^τ ≤ γ := by
  by_cases hj : (j:ℝ) ≤ L
  · exact ⟨j,hj,by simpa using hg.le⟩
  exact ⟨0,by simpa using hl,(mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hl (by linarith : L ≤ (j:ℝ)+1) ht) (abs_nonneg _)).trans (hv j)⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.Restore -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

variable {S Ω : Set (Frequency d)} {p : Ladder ρ γ τ M} {φ : ℕ → ℕ}
    {b₀ : ℕ → ℕ → Frequency d → ℕ → ℝ}
    {u : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}

theorem branch_restore {s : ℝ} {v w : ℕ → ℝ} {t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ τ)
    (hg : 0 < γ) (hv : ∀ l, |v l-v 0| * ((l:ℝ)+1)^τ ≤ γ)
    (hw : ∀ l, |w l-w 0| * ((l:ℝ)+1)^τ ≤ γ)
    (ha : ∀ i j : ℕ, (i:ℝ) ≤ s → (j:ℝ) ≤ s → 5*γ ≤ |t + (v i - w j)| *s^τ)
    (l r : ℕ) : 3*γ ≤ |t + (v l - w r)| *s^τ := by
  obtain ⟨i,hi,hv'⟩ := truncate_branch hs ht hg hv l
  obtain ⟨j,hj,hw'⟩ := truncate_branch hs ht hg hw r
  have hx : |t + (v i - w j)| ≤ |t + (v l - w r)| + (|v l-v i| + |w r-w j|) := by
    rw [show t+(v i-w j) = t+(v l-w r)-((v l-v i)-(w r-w j)) by ring]
    exact (abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))
  have hy := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hs τ)
  simp only [add_mul] at hy
  linarith [ha i j hi hj]

def Cloud (b : Mode d → ℕ → Frequency d → ℕ → ℝ) (γ τ : ℝ) (x : Frequency d) :=
  ∀ k : Mode d, k ≠ 0 → ∀ l r : ℕ, (l:ℝ) ≤ length₁ k → (r:ℝ) ≤ length₁ k →
    ∀ i j, γ ≤ |mode k x + (b k l x i - b k r x j)| * length₁ k ^ τ

theorem Listed.sufficient (h : Listed p Ω u φ f b₀) (ht : 0 ≤ τ) :
    ∃ b : Mode d → ℕ → Frequency d → ℕ → ℝ,
      (∀ k l, KAMDrift.Regular (b k l)) ∧
      (∀ k l r, ∀ x ∈ Ω, ∀ i, |b k l x i - b k r x i| * ((i:ℝ)+1)^τ ≤ 5*γ) ∧
      ∀ x ∈ Ω, Cloud b (5*γ) τ x → Incoming p x (u x) φ (f x) := by
  choose w hw he hs using fun j => extend_list (h.regular j) p.hg (h.shell j)
  obtain ⟨idx,hidx⟩ := choose_entry (d:=d) p
  refine ⟨fun k => w (idx k),fun k => hw _,fun k l r x _ => hs _ l r x,?_⟩
  intro x hx jgood n v hv k hk hkn i j
  have heq := (hidx k).unique hkn
  have hx' : x ∈ reached p Ω u φ f n := ⟨hx,v,hv⟩
  obtain ⟨E,L,hL⟩ := h.basis x hx n v hv i
  obtain ⟨G,R,hR⟩ := h.basis x hx n v hv j
  have hc : Chart (u x i) (u x j) (shifted φ v.target i) (shifted φ v.target j)
      (fun l => b₀ n l x i) (fun l => b₀ n l x j) :=
    Chart.of_eigenbases E G L R hL hR (fun i' j' =>
      congrArg (fun z : HS => z (i',j')) (shifted_anti φ v.right.skew j))
  have hlen : 0 ≤ length₁ k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have htest := branch_restore (v:=fun l => b₀ n l x i) (w:=fun l => b₀ n l x j)
    (t:=mode k x) hlen ht p.hg (fun l => h.branch n l x hx' i)
    (fun l => h.branch n l x hx' j) (by
      intro l r hl hr
      have H := jgood k hk l r hl hr i j
      dsimp only at H
      rw [heq,← he n l hx',← he n r hx'] at H
      exact H)
  apply hc.solve (p.margin_pos n)
  intro l r
  apply (p.margin_bounds n).2.trans
  rw [Ladder.gap,← mul_div_assoc]
  have hd : 0 < (1+p.cutAt n)^τ :=
    Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (p.nn n)) _
  apply (div_le_iff₀ hd).mpr
  exact (htest l r).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hlen (hkn.1.trans (by linarith)) ht) (abs_nonneg _))

end KAMDrift.MatrixNF

end
end

/- KAMIter.CloudLoss -/
section

/-! Countably many spectral branches. A mode of length L tests at most
(L+1)² ordered branch pairs, in addition to the shell indices. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {n : ℕ} {D τ γ : ℝ} {Ω : Set (Frequency (n+1))}
    {b : Mode (n+1) → ℕ → Frequency (n+1) → ℕ → ℝ}

private theorem cloud_slab (hb : ∀ k l, Regular (b k l)) (hD : 0 ≤ D)
    (ht : 0 ≤ τ) (hg : 0 < γ) (h1 : γ ≤ 1/2)
    (hw : ∀ x ∈ Ω, ∀ j, |x j| ≤ D)
    (hdec : ∀ k l r, ∀ x ∈ Ω, ∀ i, |b k l x i - b k r x i| * ((i:ℝ)+1)^τ ≤ γ)
    (k : Mode (n+1)) (hk : k ≠ 0) :
    volume {ω ∈ Ω | ∃ l r : ℕ, (l:ℝ) ≤ length₁ k ∧ (r:ℝ) ≤ length₁ k ∧
      ∃ i j, |mode k ω + (b k l ω i - b k r ω j)| * length₁ k ^ τ < γ} ≤
    ENNReal.ofReal ((D+2)^2 * rayCost n D * (8*γ) * length₁ k ^ (-(τ-2-1))) := by
  let E (p : ℕ × ℕ) := {ω ∈ Ω | ∃ i j,
      |mode k ω + (b k p.1 ω i - b k p.2 ω j)| * length₁ k ^ τ < γ}
  have hL := zero_lt_one.trans_le (length_one hk)
  have hC : 0 ≤ rayCost n D := by unfold rayCost; positivity
  let c := (D+2)^2 * rayCost n D * (2*γ) * length₁ k ^ (-(τ-1))
  have hc : 0 ≤ c := by unfold c; positivity
  have hs (p : ℕ × ℕ) : volume (E p) ≤ ENNReal.ofReal c :=
    split_slab (hb k p.1) (hb k p.2) hD ht hg h1 hw (hdec k p.1 p.2) k hk
  have index (l : ℕ) (hl : (l:ℝ) ≤ length₁ k) : l < ⌊(0+2)*length₁ k⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [hl,length_one hk]
  have sub : {ω ∈ Ω | ∃ l r : ℕ, (l:ℝ) ≤ length₁ k ∧ (r:ℝ) ≤ length₁ k ∧
      ∃ i j, |mode k ω + (b k l ω i - b k r ω j)| * length₁ k ^ τ < γ} ⊆
      ⋃ p ∈ pairs 0 k, E p := by
    rintro ω ⟨hω,l,r,hl,hr,hp⟩
    refine Set.mem_iUnion₂.mpr ⟨(l,r),?_,hω,hp⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (index l hl),
      Finset.mem_range.mpr (index r hr)⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ E).trans ?_)
  refine (Finset.sum_le_sum (fun p _ => hs p)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul' hc]
  refine ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right (card_pairs le_rfl hk) hc).trans_eq ?_)
  have hpow : length₁ k ^ (2 : ℕ) * length₁ k ^ (-(τ-1)) = length₁ k ^ (-(τ-2-1)) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hL]
    push_cast
    ring_nf
  unfold c
  rw [← hpow]
  ring

/-- Two powers of Fourier length cover the tested branch pairs.
The estimate is independent of the total number of branches. -/
theorem cloud_loss (hb : ∀ k l, Regular (b k l)) (hD : 0 ≤ D)
    (ht : (n:ℝ)+4 < τ) (hg : 0 < γ) (h1 : γ ≤ 1/2)
    (hw : ∀ x ∈ Ω, ∀ j, |x j| ≤ D)
    (hdec : ∀ k l r, ∀ x ∈ Ω, ∀ i, |b k l x i - b k r x i| * ((i:ℝ)+1)^τ ≤ γ) :
    volume {ω ∈ Ω | ¬ ∀ k : Mode (n+1), k ≠ 0 → ∀ l r : ℕ,
      (l:ℝ) ≤ length₁ k → (r:ℝ) ≤ length₁ k → ∀ i j,
        γ ≤ |mode k ω + (b k l ω i - b k r ω j)| * length₁ k ^ τ} ≤
      ENNReal.ofReal (8 * pairCost n D (τ-2) * γ) := by
  have ht' : 0 ≤ τ := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : Summable (fun k : Mode (n+1) => (length₁ k)^(-(τ-2-1))) := by
    have h := Resonance.lattice_summable (Nat.succ_pos n) (τ := τ-2-1-1)
      (by push_cast; linarith)
    simpa only [sub_add_cancel] using h
  let E (k : Mode (n+1)) := {ω ∈ Ω | k ≠ 0 ∧
    ∃ l r : ℕ, (l:ℝ) ≤ length₁ k ∧ (r:ℝ) ≤ length₁ k ∧
      ∃ i j, |mode k ω + (b k l ω i - b k r ω j)| * length₁ k ^ τ < γ}
  have sub : {ω ∈ Ω | ¬ ∀ k : Mode (n+1), k ≠ 0 → ∀ l r : ℕ,
      (l:ℝ) ≤ length₁ k → (r:ℝ) ≤ length₁ k → ∀ i j,
        γ ≤ |mode k ω + (b k l ω i - b k r ω j)| * length₁ k ^ τ} ⊆ ⋃ k, E k := by
    rintro ω ⟨hω,hn⟩
    push Not at hn
    obtain ⟨k,hk,hl⟩ := hn
    exact Set.mem_iUnion.mpr ⟨k,hω,hk,hl⟩
  let c := (D+2)^2*rayCost n D*(8*γ)
  have hc : 0 ≤ c := by unfold c rayCost; positivity
  rw [show 8 * pairCost n D (τ-2) * γ = pairCost n D (τ-2) * (8*γ) by ring]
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
    refine (measure_mono ?_).trans (cloud_slab hb hD ht' hg h1 hw hdec k hk)
    exact fun _ h => ⟨h.1,h.2.2⟩

theorem closed_cloud (hb : ∀ k l, Regular (b k l)) (γ τ : ℝ) :
    IsClosed {ω | ∀ k : Mode (n+1), k ≠ 0 → ∀ l r : ℕ,
      (l:ℝ) ≤ length₁ k → (r:ℝ) ≤ length₁ k → ∀ i j,
        γ ≤ |mode k ω + (b k l ω i - b k r ω j)| * length₁ k ^ τ} := by
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun l =>
    isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have h : Continuous (mode k) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  exact isClosed_le continuous_const
    ((h.add (split_slow (hb k l) (hb k r) i j).continuous).abs.mul continuous_const)

end KAMDrift.MatrixNF

end
end

/- KAMIter.Countable -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

open MeasureTheory
open scoped ENNReal

variable {n : ℕ} {D : ℝ} {Ω : Set (Frequency (n+1))}

def listCost (n : ℕ) (D τ : ℝ) := 40*pairCost n D (τ-2)

/-- Arbitrarily many moving branches per shell, with quantitative control
of both tails. The initial data are not modified. -/
theorem countable_kam (hD : 0 ≤ D) (ht : (n:ℝ)+4 < τ) (hg : 0 < γ) (hu : γ ≤ 1/10)
    (hc : IsCompact Ω) (hb : ∀ x ∈ Ω, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (listCost n D τ * γ) < volume Ω)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : Ladder.cost ρ γ τ M ≤ 1/2048) :
    ∃ p : Ladder ρ γ τ M, p.cutAt 0 = Ladder.startCut ρ τ ∧ Monotone p.cutAt ∧
      ∀ (φ : ℕ → ℕ) (u : Frequency (n+1) → ℕ → ℝ)
        (f : Frequency (n+1) → MatrixData (n+1))
        (b : ℕ → ℕ → Frequency (n+1) → ℕ → ℝ),
        (∀ x ∈ Ω, Near (u x)) →
        (∀ x ∈ Ω, Wiener ρ (f x) ∧ Anti (f x) ∧ size ρ (f x) ≤ M) →
        Listed p Ω u φ f b →
        ∃ S, Large Ω S (listCost n D τ * γ) ∧
          ∀ x ∈ S, ExactBlocks x (u x ∘ φ) (f x) ρ M (16*Ladder.cost ρ γ τ M) := by
  have ht' : 0 ≤ τ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨p,h0,hp⟩ := Ladder.build_mono hr hg ht' hm hs
  refine ⟨p,h0,hp,?_⟩
  intro φ u f b haa hf hlist
  obtain ⟨w,hw,hdec,hin⟩ := hlist.sufficient ht'
  have hl : volume {x ∈ Ω | ¬ Cloud w (5*γ) τ x} ≤ ENNReal.ofReal (listCost n D τ * γ) := by
    rw [show listCost n D τ * γ = 8 * pairCost n D (τ-2) * (5*γ) by unfold listCost;ring]
    exact cloud_loss hw hD ht (by positivity) (by linarith) hb hdec
  have hsC : IsClosed {x | Cloud w (5*γ) τ x} := closed_cloud hw _ _
  let S := {x ∈ Ω | Cloud w (5*γ) τ x}
  refine ⟨S,⟨fun _ h => h.1,hc.inter_right hsC,positive_survivors (hl.trans_lt hv),
    (measure_mono ?_).trans hl⟩,?_⟩
  · exact fun _ h => ⟨h.1,fun e => h.2 ⟨h.1,e⟩⟩
  intro x hx
  have hnear := haa x hx.1
  have hi := hnear.no_collision
  have hsep (i j : ℕ) (hne : i ≠ j) : 3*γ ≤ |u x i - u x j| :=
    hnear.separated (by linarith : 3*γ ≤ 2) (i,j) (sub_ne_zero.mpr (hi.ne hne))
  obtain ⟨hW,hA,hM⟩ := hf x hx.1
  rw [← p.initial_cost h0]
  exact incoming_kam (hin x hx.1 hx.2) ht' hp hi hsep hW hA hM

end KAMDrift.MatrixNF

end
end

/- KAMIter.Model -/
section

/-! Two independent_Model external harmonics acting on a weighted shift.
Both modes have infinite rank. Their relative amplitudes guarantee that
every real slice has infinite rank as well. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory

variable {ρ ε γ τ : ℝ}

def axis (j : Fin 2) : Mode 2 := Pi.single j 1

def forcing (ε : ℝ) : MatrixData 2 :=
  shiftPair (axis 0) ε - shiftPair (axis 1) (ε/2)

def mass (ρ ε : ℝ) := 4*Real.exp ρ*ε

private theorem axis_ne (j : Fin 2) : axis j ≠ 0 := by
  intro h
  have hh := congrFun h j
  simp [axis] at hh

private theorem axis_weight (ρ : ℝ) (j : Fin 2) :
    stripWeight ρ (axis j) = Real.exp ρ := by
  fin_cases j <;> norm_num [stripWeight,length₁,axis,Fin.sum_univ_two,Pi.single_apply]

private theorem axis_plane (θ : Frequency 2) (j : Fin 2) :
    plane (axis j) (lift θ) = Complex.exp (θ j * Complex.I) := by
  fin_cases j <;> simp [plane,phase_lift,symbol,mode,axis,Pi.single_apply,mul_comm]

private theorem shift_bound (ρ : ℝ) (hε : 0 < ε) (j : Fin 2) :
    size ρ (shiftPair (axis j) ε) ≤ 8/3*Real.exp ρ*ε := by
  apply shiftPair_size_le (axis_ne j)
  rw [axis_weight,abs_of_pos hε,le_div_iff₀ (by positivity)]
  exact le_of_eq (by ring)

theorem small (ρ : ℝ) (hε : 0 < ε) :
    Wiener ρ (forcing ε) ∧ Anti (forcing ε) ∧ size ρ (forcing ε) ≤ mass ρ ε := by
  have h1 := shiftPair_wiener (axis 0) ε ρ
  have h2 := shiftPair_wiener (axis 1) (ε/2) ρ
  refine ⟨h1.sub h2,?_,?_⟩
  · intro k i j
    rw [forcing,Pi.sub_apply,Pi.sub_apply,lp.coeFn_sub,lp.coeFn_sub,
      Pi.sub_apply,Pi.sub_apply,star_sub,shiftPair_anti _ _ k i j,shiftPair_anti _ _ k i j]
    abel
  have h : encode h1 - encode h2 = encode (h1.sub h2) := by
    apply lp.ext
    funext k
    rw [lp.coeFn_sub]
    exact (smul_sub (stripWeight ρ k : ℂ) _ _).symm
  have hn := norm_sub_le (encode h1) (encode h2)
  rw [h,norm_encode,norm_encode,norm_encode] at hn
  unfold forcing mass
  exact hn.trans (by linarith only [shift_bound ρ hε 0,shift_bound ρ (half_pos hε) 1])

private theorem expansion (ε : ℝ) (θ : Frequency 2) :
    synth (forcing ε) (lift θ) = synth (shiftPair (axis 0) ε) (lift θ) -
      synth (shiftPair (axis 1) (ε/2)) (lift θ) := by
  exact (shiftPair_wiener _ _ 1).synth_sub (shiftPair_wiener _ _ 1)
    ((real_lift θ).mem zero_lt_one)

def amplitude (ε : ℝ) (θ : Frequency 2) : ℂ :=
  plane (axis 0) (lift θ) * ε - plane (axis 1) (lift θ) * (ε/2 : ℝ)

theorem amplitude_ne (hε : 0 < ε) (θ : Frequency 2) : amplitude ε θ ≠ 0 := by
  unfold amplitude
  apply sub_ne_zero.mpr
  intro he
  have h := congrArg norm he
  have hu (j : Fin 2) : ‖plane (axis j) (lift θ)‖ = 1 := by
    rw [axis_plane,Complex.norm_exp]
    simp
  rw [norm_mul,norm_mul,hu,hu,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hε,abs_of_pos (half_pos hε)] at h
  linarith

theorem entry (ε : ℝ) (θ : Frequency 2) (j : ℕ) :
    synth (forcing ε) (lift θ) (j+1,j) = amplitude ε θ * shiftHS (j+1,j) := by
  rw [expansion,shiftPair,shiftPair,adjointPair_synth,adjointPair_synth]
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      lp.star_apply,transHS_apply,shiftHS_zero (show j ≠ j+1+1 by omega),mul_zero,star_zero,
      sub_zero,amplitude,sub_mul,mul_assoc]

private theorem independent_Model {A : HS} (hn : ∀ j, A (j+1,j) ≠ 0)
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


theorem rank (hε : 0 < ε) (θ : Frequency 2) :
    ¬ Module.Finite ℂ (LinearMap.range (mv (synth (forcing ε) (lift θ))).toLinearMap) := by
  apply IndependentColumns.infinite_rank
  apply independent_Model
  · intro j
    rw [entry]
    exact mul_ne_zero (amplitude_ne hε θ) (shiftHS_ne j)
  intro i j hi
  rw [expansion,shiftPair,shiftPair,adjointPair_synth,adjointPair_synth]
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    lp.star_apply,transHS_apply,shiftHS_zero (show j+1 ≠ i+1 by omega),
    shiftHS_zero (show i ≠ j+1+1 by omega)]
  simp

/-- Changing just one angle by π changes the matrix at every base point. -/
theorem changes (hε : 0 < ε) (θ : Frequency 2) (i : Fin 2) :
    synth (forcing ε) (lift θ) ≠ synth (forcing ε) (lift (θ + Pi.single i Real.pi)) := by
  intro h
  have he := congrArg (fun X : HS => X (1,0)) h
  dsimp only at he
  rw [entry ε θ 0,entry ε _ 0] at he
  have ha := mul_right_cancel₀ (shiftHS_ne 0) he
  have hp (j : Fin 2) :
      plane (axis j) (lift (θ + Pi.single i Real.pi)) =
        if j = i then -plane (axis j) (lift θ) else plane (axis j) (lift θ) := by
    by_cases hj : j = i
    · simp [axis_plane,hj,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
    simp [axis_plane,hj]
  unfold amplitude at ha
  rw [hp,hp] at ha
  fin_cases i
  · norm_num at ha
    exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hε.ne')
      (neg_eq_self.mp ha.symm)
  · norm_num at ha
    rw [sub_eq_add_neg,add_right_inj] at ha
    apply mul_ne_zero (show plane (axis 1) (lift θ) ≠ 0 from Complex.exp_ne_zero _)
      (Complex.ofReal_ne_zero.mpr (half_pos hε).ne')
    push_cast
    exact neg_eq_self.mp ha

private theorem other_zero (i j : Fin 2) (hne : i ≠ j) (ε : ℝ) :
    shiftPair (axis j) ε (axis i) = 0 := by
  have hne' : axis i ≠ axis j := by
    intro he
    have hp := congrFun he i
    simp [axis,hne] at hp
  have hneg : axis i ≠ -axis j := by
    intro he
    have hp := congrFun he i
    simp [axis,hne] at hp
  simp [shiftPair,adjointPair,hne',hneg]

theorem first_mode (ε : ℝ) : forcing ε (axis 0) = shiftPair (axis 0) ε (axis 0) := by
  rw [forcing,Pi.sub_apply,other_zero 0 1 (by decide),sub_zero]

theorem second_mode (ε : ℝ) : forcing ε (axis 1) = -shiftPair (axis 1) (ε/2) (axis 1) := by
  rw [forcing,Pi.sub_apply,other_zero 1 0 (by decide),zero_sub]

theorem modes (hε : 0 < ε) (j : Fin 2) : IndependentColumns (forcing ε (axis j)) := by
  fin_cases j
  · change IndependentColumns (forcing ε (axis 0))
    rw [first_mode]
    exact shiftPair_independent (axis_ne 0) hε.ne'
  change IndependentColumns (forcing ε (axis 1))
  rw [second_mode]
  unfold IndependentColumns
  simp only [map_neg,neg_apply]
  exact (shiftPair_independent (axis_ne 1) (half_pos hε).ne').neg

theorem asymmetric (hε : 0 < ε) (θ : Frequency 2) :
    ¬ Reversible (angleShift θ (forcing ε)) := by
  intro hr
  apply shiftPair_no_phase (axis_ne 0) hε.ne' (plane (axis 0) (lift θ)) (Complex.exp_ne_zero _)
  intro i
  rw [← first_mode]
  exact hr _ i

def squares (j : ℕ) := ((j:ℝ)+1)^2

def box := Metric.closedBall (0 : Frequency 2) 1

def maxGap (τ : ℝ) := (1 + pairCost 1 1 τ)⁻¹

def maxAmplitude (ρ γ τ : ℝ) := γ / (8192 * Ladder.threshold ρ τ * Real.exp ρ)

theorem maxGap_pos (τ : ℝ) : 0 < maxGap τ :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (pairCost_nonneg 1 zero_le_one τ))

theorem maxAmplitude_pos (hr : 0 < ρ) (hg : 0 < γ) (τ : ℝ) : 0 < maxAmplitude ρ γ τ := by
  have hp := Ladder.threshold_pos hr τ
  unfold maxAmplitude
  positivity

private theorem available (hg : 0 < γ) (hγ : γ ≤ maxGap τ) :
    γ ≤ 1 ∧ ENNReal.ofReal (pairCost 1 1 τ * γ) < volume box := by
  have hc := pairCost_nonneg 1 zero_le_one τ
  rw [maxGap,← one_div,le_div_iff₀ (by positivity)] at hγ
  constructor
  · nlinarith
  rw [box,Real.volume_pi_closedBall _ zero_le_one,Fintype.card_fin,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  nlinarith

private theorem cost (hr : 0 < ρ) (hg : 0 < γ) (hs : ε ≤ maxAmplitude ρ γ τ) :
    Ladder.cost ρ γ τ (mass ρ ε) ≤ 1/2048 := by
  have hp := Ladder.threshold_pos hr τ
  rw [maxAmplitude,le_div_iff₀ (by positivity)] at hs
  rw [Ladder.cost,mass,div_le_iff₀ hg]
  linarith


def Incommensurate (ω : Frequency 2) : Prop := ∀ k : Mode 2, k ≠ 0 → mode k ω ≠ 0

private theorem frequency_gap {ω : Frequency 2} (hg : 0 < γ)
    (h : Gap γ τ ω (diff squares)) : Incommensurate ω := by
  intro k hk he
  have hz := h k hk (0,0)
  simp [he,diff] at hz
  linarith

private def wave (ω : Frequency 2) (j : Fin 2) (t : ℝ) :=
  Complex.exp (((t * ω j : ℝ) : ℂ) * Complex.I)

private theorem no_joint {ω : Frequency 2} (h : Incommensurate ω) {t : ℝ} (ht : t ≠ 0)
    (h0 : wave ω 0 t = 1) (h1 : wave ω 1 t = 1) : False := by
  have hw (j : Fin 2) (hj : wave ω j t = 1) :
      ∃ n : ℤ, t * ω j = (n:ℝ)*(2*Real.pi) := by
    obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp hj
    exact ⟨n,by simpa [Complex.mul_im,Complex.mul_re] using congrArg Complex.im hn⟩
  obtain ⟨m,hm⟩ := hw 0 h0
  obtain ⟨n,hn⟩ := hw 1 h1
  have hm0 : m ≠ 0 := by
    intro he
    have hu := h (axis 0) (axis_ne 0)
    simp [axis,mode] at hu
    apply mul_ne_zero ht hu
    simp [hm,he]
  have hk : (![n,-m] : Mode 2) ≠ 0 := by
    intro he
    simpa [hm0] using congrFun he 1
  apply h _ hk
  apply mul_left_cancel₀ ht
  simp only [mode,Fin.sum_univ_two,mul_zero, Matrix.cons_val_zero, Matrix.cons_val_one,Int.cast_neg]
  linear_combination (n:ℝ)*hm - (m:ℝ)*hn

private theorem waves_distinct {ω : Frequency 2} (h : Incommensurate ω) :
    ∃ t : ℝ, wave ω 0 t ≠ wave ω 1 t := by
  have hw : ω 0 - ω 1 ≠ 0 := by
    have h' := h ![1,-1] (by intro he; simpa using congrFun he 0)
    simpa [mode,Fin.sum_univ_two,sub_eq_add_neg] using h'
  let t := Real.pi/(ω 0 - ω 1)
  refine ⟨t,?_⟩
  have he : t*ω 0 = Real.pi + t*ω 1 := by
    have hh : t * (ω 0 - ω 1) = Real.pi := div_mul_cancel₀ _ hw
    linarith
  unfold wave
  rw [he,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul]
  exact fun e => Complex.exp_ne_zero _ (neg_eq_self.mp e)


private theorem compose (θ ω : Frequency 2) (j : Fin 2) (t T : ℝ) :
    plane (axis j) (lift (θ + (t + T) • ω)) =
      plane (axis j) (lift θ) * wave ω j t * wave ω j T := by
  rw [axis_plane,axis_plane,wave,wave,← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  push_cast
  ring

/-- No nonzero time period survives, even after any constant modification. -/
theorem no_period {ω : Frequency 2} (h : Incommensurate ω)
    (hε : 0 < ε) (θ : Frequency 2) (C : HS) {T : ℝ} (hT : T ≠ 0) :
    ¬ Function.Periodic (fun t : ℝ => synth (forcing ε) (lift (θ + t • ω)) - C) T := by
  intro hp
  let A := plane (axis 0) (lift θ) * (ε : ℂ) * (wave ω 0 T - 1)
  let B := plane (axis 1) (lift θ) * ((ε/2 : ℝ) : ℂ) * (wave ω 1 T - 1)
  have hw (t : ℝ) : A * wave ω 0 t = B * wave ω 1 t := by
    have he := congrArg (fun X : HS => X (1,0)) (sub_left_inj.mp (hp t))
    dsimp only at he
    rw [entry ε _ 0,entry ε _ 0] at he
    have hh := mul_right_cancel₀ (shiftHS_ne 0) he
    unfold amplitude at hh
    have h0 (j : Fin 2) : plane (axis j) (lift (θ+t • ω)) =
        plane (axis j) (lift θ) * wave ω j t := by
      simpa [wave] using compose θ ω j t 0
    rw [compose,compose,h0,h0] at hh
    unfold A B
    linear_combination hh
  have he : A = B := by simpa [wave] using hw 0
  obtain ⟨s,hs⟩ := waves_distinct h
  have ha : A = 0 := by
    by_contra hn
    apply hs
    apply mul_left_cancel₀ hn
    exact (hw s).trans (congrArg (· * wave ω 1 s) he.symm)
  have hb : B = 0 := he ▸ ha
  apply no_joint h hT
  · exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hε.ne')))
  exact sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left
      (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (half_pos hε).ne')))

/-- A single positive-measure compact set works for every multiplicity
map and every amplitude in the explicit interval. There are no hypotheses
on intermediate steps or on divisors of the chosen frequency. -/
theorem counter_model (ht : 3 < τ) (hg : 0 < γ) (hγ : γ ≤ maxGap τ) :
    ∃ S : Set (Frequency 2), S ⊆ box ∧ IsCompact S ∧ 0 < volume S ∧
      volume (box \ S) ≤ ENNReal.ofReal (pairCost 1 1 τ * γ) ∧
      (∀ ω ∈ S, Incommensurate ω) ∧
      ∀ (ρ ε : ℝ), 0 < ρ → 0 < ε → ε ≤ maxAmplitude ρ γ τ →
      (∀ j, IndependentColumns (forcing ε (axis j))) ∧
      (∀ θ, ¬ Reversible (angleShift θ (forcing ε))) ∧
      (∀ θ, ¬ Module.Finite ℂ (LinearMap.range (mv (synth (forcing ε) (lift θ))).toLinearMap)) ∧
      (∀ θ i, synth (forcing ε) (lift θ) ≠
        synth (forcing ε) (lift (θ + Pi.single i Real.pi))) ∧
      ∀ (φ : ℕ → ℕ) (ω : Frequency 2), ω ∈ S →
        ∃ C T, Kept (squares ∘ φ) C ∧ ‖C‖ ≤ 4*mass ρ ε ∧
          BlockFlow ω (squares ∘ φ) (fun z => synth (forcing ε) z - C) 0 T
            (ρ/2) (16*Ladder.cost ρ γ τ (mass ρ ε)) ∧
          ∀ θ : Frequency 2, ∀ t : ℝ, t ≠ 0 →
            ¬ Function.Periodic (fun s : ℝ => synth (forcing ε) (lift (θ + s • ω)) - C) t := by
  have ha : Near squares := by intro i; simp [squares]
  obtain ⟨h1,hv⟩ := available hg hγ
  have hb (x : Frequency 2) (hx : x ∈ box) (j : Fin 2) : |x j| ≤ 1 := by
    rw [box,Metric.mem_closedBall,dist_zero_right] at hx
    exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x j).trans hx)
  obtain ⟨S,hS,hc,hp,hl,had,_⟩ := on_large_set (n:=1) (regular_const ha) zero_le_one
    (by norm_num; exact ht) hg h1 (isCompact_closedBall _ _) hb hv
  refine ⟨S,hS,hc,hp,hl,fun ω hω => frequency_gap hg (had ω hω),fun ρ ε hr he hs =>
    ⟨modes he,asymmetric he,rank he,changes he,?_⟩⟩
  intro φ ω hω
  obtain ⟨hf,hA,hM⟩ := small ρ he
  obtain ⟨C,T,hC,hB,hT⟩ := counter_kam (shells_gap φ (had ω hω))
    (shells_separated φ ha (by linarith)) hr hg (by linarith) hf hA hM (cost hr hg hs)
  exact ⟨C,T,hC,hB,hT,fun θ _ ht => no_period (frequency_gap hg (had ω hω)) he θ C ht⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMIter.Pattern -/
section

/-! A joint Fourier and matrix support. No finiteness is required. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology

variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ}
variable {ρ r M g : ℝ} {F : MatrixData d} {P : Mode d → ℕ × ℕ → Prop}

/-- Whenever a Fourier matrix entry is nonzero, its indices belong to the pattern. -/
def Pattern (P : Mode d → ℕ × ℕ → Prop) (F : MatrixData d) : Prop :=
  ∀ k i, F k i ≠ 0 → P k i

end KAMDrift.MatrixNF

end
end

/- KAMIter.PatternInv -/
section

/-! A reduced inverse extended by zero outside the joint support.
The norm is tested only on actively inverted entries. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology

variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ}
variable {ρ r M g : ℝ} {F : MatrixData d} {P : Mode d → ℕ × ℕ → Prop}


structure PatternGap (P : Mode d → Pair → Prop) (g : ℝ) (ω : Frequency d)
    (a : ℕ → ℝ) : Prop where
  pos : 0 < g
  symm : ∀ k i j, P (-k) (j,i) ↔ P k (i,j)
  gap : ∀ k i j, P k (i,j) → k ≠ 0 ∨ a i ≠ a j → g ≤ |mode k ω + diff a (i,j)|

namespace PatternGap

open scoped Classical

private def coeff (P : Mode d → Pair → Prop) (g : ℝ) (ω : Frequency d) (a : ℕ → ℝ)
    (k : Mode d) (i : Pair) : ℂ :=
  if P k i then solve (mode k ω + diff a i) g else 0

private theorem coeff_bound (h : PatternGap P g ω a) (k : Mode d) (i : Pair) :
    ‖coeff P g ω a k i‖ ≤ 1 := by
  unfold coeff
  split
  · rename_i hk
    by_cases he : k ≠ 0 ∨ a i.1 ≠ a i.2
    · have hh := norm_solve h.pos (h.gap k _ _ hk he) (g:ℂ)
      simpa [Complex.norm_real,Real.norm_of_nonneg h.pos.le,h.pos.ne'] using hh
    push Not at he
    simp [he.1,he.2,diff,mode,solve,symbol]
  simp

def inverse (h : PatternGap P g ω a) : W d →L[ℂ] W d :=
  (g:ℂ)⁻¹ • multiplier _ h.coeff_bound

theorem bound (h : PatternGap P g ω a) : ‖h.inverse‖ ≤ g⁻¹ := by
  apply h.inverse.opNorm_le_bound (inv_nonneg.mpr h.pos.le)
  intro x
  change ‖(g:ℂ)⁻¹ • transform _ h.coeff_bound x‖ ≤ _
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg h.pos.le]
  exact mul_le_mul_of_nonneg_left (transform_bound _ _ _) (inv_nonneg.mpr h.pos.le)

theorem inverse_apply (h : PatternGap P g ω a) (x : W d) (k : Mode d) (i : Pair) :
    h.inverse x k i = if P k i then solve (mode k ω + diff a i) (x k i) else 0 := by
  change (g:ℂ)⁻¹ * (coeff P g ω a k i * x k i) = _
  rw [coeff]
  split
  · have hn := Complex.ofReal_ne_zero.mpr h.pos.ne'
    rw [solve,solve,div_mul_eq_mul_div,← mul_div_assoc,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  simp

theorem skew (h : PatternGap P g ω a) (x : W d) (hx : dagger x = -x) :
    dagger (h.inverse x) = -(h.inverse x) := by
  apply lp.ext
  funext k
  apply lp.ext
  funext ⟨i,j⟩
  have he := dagger_entry x k i j
  simp only [hx,lp.coeFn_neg,Pi.neg_apply] at he
  have hm : mode (-k) ω = - mode k ω := by simp [mode,Finset.sum_neg_distrib]
  have hd : mode (-k) ω + diff a (j,i) = -(mode k ω + diff a (i,j)) := by
    rw [hm]
    simp only [diff]
    ring
  have hs (z : ℝ) : star (symbol (-z)) = symbol z := by simp [symbol]
  rw [dagger_entry,h.inverse_apply,lp.coeFn_neg,Pi.neg_apply,lp.coeFn_neg,Pi.neg_apply,h.inverse_apply]
  by_cases hb : P k (i,j)
  · rw [if_pos ((h.symm k i j).mpr hb),if_pos hb,solve,solve,star_div₀,hd,hs,← he,neg_div]
  rw [if_neg (mt (h.symm k i j).mp hb),if_neg hb,star_zero,neg_zero]

theorem supported (h : PatternGap P g ω a) (x : W d) : Pattern P (h.inverse x) := by
  intro k i hne
  by_contra hn
  exact hne ((h.inverse_apply _ _ _).trans (if_neg hn))

/-- On a supported forcing the zero extension solves the unmodified equation. -/
theorem recover (h : PatternGap P g ω a) {x : W d} (hx : Pattern P x)
    (ρ : ℝ) (k : Mode d) (i : Pair) :
    symbol (mode k ω + diff a i) * raw ρ (h.inverse x) k i =
      raw ρ x k i - (if k = 0 then block (diff a) (raw ρ x) i else 0) := by
  have he : raw ρ (h.inverse x) k i = solve (mode k ω + diff a i) (raw ρ x k i) := by
    simp only [raw,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,h.inverse_apply]
    split
    · simp [solve,mul_div_assoc]
    rename_i hp
    have hz := not_not.mp (mt (hx k i) hp)
    simp [hz,solve]
  rw [he]
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl,block_apply]
    split
    · rename_i e
      simp [e,symbol,mode]
    rename_i e
    rw [sub_zero]
    by_cases hx' : x 0 i = 0
    · simp [raw,hx',solve]
    exact symbol_solve h.pos (h.gap 0 _ _ (hx _ _ hx') (.inr (sub_ne_zero.mp e))) _
  rw [if_neg hk,sub_zero]
  by_cases hx' : x k i = 0
  · simp [raw,hx',solve]
  exact symbol_solve h.pos (h.gap k _ _ (hx _ _ hx') (.inl hk)) _

theorem recovered (h : PatternGap P g ω a) {x : W d} (hx : Pattern P x)
    (hr : r < ρ) :
    Covariant ω a (synth (raw ρ (h.inverse x)))
      (fun z => synth (raw ρ x) z - center a ρ x) r := by
  have hu := raw_wiener ρ (h.inverse x)
  have hd : 0 < ρ-r := sub_pos.mpr hr
  constructor
  · intro z hz
    exact (hu.derivative hd (show z ∈ strip d (ρ-(ρ-r)) by
      rwa [sub_sub_cancel])).differentiableAt.differentiableWithinAt
  intro z hz i
  exact real_balance (raw_wiener ρ x) hu (h.recover hx ρ) hd
    (show z ∈ strip d (ρ-(ρ-r)) by rwa [sub_sub_cancel]) (mem_larger hz hr.le) i

end PatternGap
end KAMDrift.MatrixNF

end
end
