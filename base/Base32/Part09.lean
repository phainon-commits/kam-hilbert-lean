import Base32.Part08

/- KAMBlocks.TailLip -/
section
/-! Stability of the exponentially small residual in the weighted Wiener norm. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s M g q : ℝ} {F F' R R' : MatrixData d}
variable [DecidablePred b]
variable {h : Active g ω a b} {h' : Active g ν a' b} {hρ : 0 ≤ ρ}
    {hf : Wiener ρ F} {hf' : Wiener ρ F'} {e e' : W d}

private def halfGen_TailLip (hb : Tail b ρ s q) (x : W d) : W d :=
  (2:ℂ)⁻¹ • encode ((raw_wiener ρ x).restrict hb.le)

private def tailData (hb : Tail b ρ s q) (x : W d) : W d :=
  encode (((raw_wiener ρ x).sub (hb.filt (raw_wiener ρ x))).restrict hb.le)

/-- The coefficient equation determines the residual on the smaller strip. -/
def TailWitness (h : Active g ω a b) (hb : Tail b ρ s q) (hs : 0 ≤ s) (e : W d)
    (R : MatrixData d) : Prop :=
  ∃ u : W d, R = raw s u ∧ ‖u‖ ≤ 2*‖tailData hb e‖ ∧
    u - op hs (halfGen_TailLip hb (h.inv e)) u = tailData hb e

private theorem Transport.coeff_residual (t : Transport h hρ hf M e) (hb : Tail b ρ s q)
    (hs : 0 ≤ s) (hsmall : g⁻¹*M ≤ 1/32) :
    ∃ R : MatrixData d, Wiener s R ∧ Anti R ∧ size s R ≤ 4*q*M ∧ TailWitness h hb hs e R ∧
      ∀ z ∈ strip d s,
        let y := (2:ℂ)⁻¹ • synth (generator h ρ e) z
        synth R z - action y (synth R z) =
          synth F z - synth (filterModes b (raw ρ e)) z + action y (center a ρ e)
            - action (-y) (synth F z) := by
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
  refine ⟨raw s u,raw_wiener _ _,anti_raw _ hu',?_,⟨u,rfl,hu'',hu⟩,?_⟩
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

theorem Transport.realize_witness (t : Transport h hρ hf M e)
    (ht : Tail b ρ s q) (hs : 0 < s) (ha : Anti F) (hm : size ρ F ≤ M)
    (hsmall : g⁻¹*M ≤ 1/32) :
    ∃ R, Form ω a F ρ s M g q (center a ρ e) (turn h ρ e) R ∧ TailWitness h ht hs.le e R := by
  obtain ⟨R,hR,hA,hB,hW,hi⟩ := t.coeff_residual ht hs.le hsmall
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
  refine ⟨R,⟨hs,ht.le,hf,ha,hm,fun i j => center_off a ρ e,
    center_skew a ρ t.skew,(norm_block_le _ (raw_wiener ρ e)).trans
      ((raw_size ρ e).trans_le t.bound),t.first_order,sg.1,close,
    fun θ v => cayley_isometry hx ax θ (hzθ θ) _ (sg.2 _ (hzθ θ)) (sz _ (hzθ θ)) v,
    hR,hA,hB,?_⟩,hW⟩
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
  rw [hD.2 z hz i, algebra _ _ _ _ _ _ _ (sz z (hzr hz)) (sg.2 z (hzr hz))
    (he z hz) (hi z (mem_larger hz hsr.le))]
  rfl

private theorem raw_sub_TailLip (ρ : ℝ) (x y : W d) : raw ρ (x-y) = raw ρ x - raw ρ y := by
  funext k
  simp only [raw,lp.coeFn_sub,Pi.sub_apply,smul_sub]

private theorem diff_norm {U V : MatrixData d} (hu : Wiener s U) (hv : Wiener s V) :
    ‖encode hu - encode hv‖ = size s (U-V) := by
  suffices encode hu - encode hv = encode (hu.sub hv) by rw [this,norm_encode]
  apply lp.ext
  funext k
  rw [lp.coeFn_sub]
  exact (smul_sub (stripWeight s k : ℂ) (U k) (V k)).symm

private theorem tail_dist (hb : Tail b ρ s q) (x y : W d) :
    ‖tailData hb x-tailData hb y‖ ≤ q*‖x-y‖ := by
  have h := hb.small (raw_wiener ρ (x-y))
  rw [raw_size,raw_sub_TailLip] at h
  have he : filterModes b (raw ρ x - raw ρ y) =
      filterModes b (raw ρ x) - filterModes b (raw ρ y) := by
    funext k
    simp only [filterModes,Pi.sub_apply]
    split <;> simp
  rw [he,sub_sub_sub_comm] at h
  rwa [tailData,tailData,diff_norm]

private theorem half_dist_TailLip (hb : Tail b ρ s q) (x y : W d) :
    ‖halfGen_TailLip hb x-halfGen_TailLip hb y‖ ≤ ‖x-y‖/2 := by
  rw [halfGen_TailLip,halfGen_TailLip,← smul_sub,half_bound,diff_norm,← raw_sub_TailLip]
  exact div_le_div_of_nonneg_right
    ((size_restrict_le (raw_wiener ρ (x-y)) hb.le).trans_eq (raw_size _ _)) (by norm_num)

private theorem Transport.half_small (t : Transport h hρ hf M e) (hb : Tail b ρ s q)
    (hsmall : g⁻¹*M ≤ 1/32) : ‖halfGen_TailLip hb (h.inv e)‖ ≤ (1/4:ℝ)/2 := by
  rw [halfGen_TailLip,half_bound,norm_encode]
  exact div_le_div_of_nonneg_right
    ((size_restrict_le (raw_wiener ρ (h.inv e)) hb.le).trans
      (t.gen_size.trans (by linarith))) (by norm_num)

private theorem Transport.tail_small (t : Transport h hρ hf M e) (hb : Tail b ρ s q) :
    2*‖tailData hb e‖ ≤ 4*q*M := by
  rw [tailData,norm_encode]
  have H := hb.small (raw_wiener ρ e)
  rw [raw_size] at H
  linarith only [H,mul_le_mul_of_nonneg_left t.bound hb.nonneg]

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

/-- Same exponential loss as for an individual remainder. Both weighted
sequences in the right-hand side are measured at the original width. -/
theorem tail_lip {hb : Tail b ρ s q} {hs : 0 ≤ s}
    (t : Transport h hρ hf M e) (t' : Transport h' hρ hf' M e')
    (hsmall : g⁻¹*M ≤ 1/32)
    (hr : TailWitness h hb hs e R) (hr' : TailWitness h' hb hs e' R') :
    size s (R-R') ≤ 2*q*‖e-e'‖ + 12*q*M*‖h.inv e-h'.inv e'‖ := by
  obtain ⟨u,rfl,_,hu⟩ := hr
  obtain ⟨u',rfl,hb',hu'⟩ := hr'
  rw [← raw_sub_TailLip,raw_size]
  have H := solved_dist hu hu' (t.half_small hb hsmall) (t'.half_small hb hsmall)
    (hb'.trans (t'.tail_small hb))
  have hm : 0 ≤ M := by linarith [t.bound,norm_nonneg e]
  have hq := hb.nonneg
  linarith only [H,tail_dist hb e e',mul_le_mul_of_nonneg_left
    (half_dist_TailLip hb (h.inv e) (h'.inv e')) (show 0 ≤ q*M by positivity)]

end KAMDrift.MatrixNF

end
end

/- KAMBlocks.Family -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

variable {S : Set (Frequency d)} {L : ℝ} {u : Frequency d → ℕ → ℝ}
    {P : Frequency d → MatrixData d}

def invCost (g N : ℝ) := (g⁻¹)^2 * (N + 1/2)

def Family (S : Set (Frequency d)) (a : Frequency d → ℕ → ℝ)
    (P : Frequency d → MatrixData d) (ρ M L g N : ℝ) : Prop :=
  let q := Real.exp (-(ρ/2)*N)
  let E := moveE M L (invCost g N)
  let X := moveX g M L (invCost g N)
  ∃ (B : S → HS) (H : S → Point d → HS) (R : S → MatrixData d),
    (∀ x : S, Form x.val (a x.val) (P x.val) ρ (ρ/2) M g q (B x) (H x) (R x)) ∧
    ∀ x y : S, ‖B x - B y‖ ≤ E * ‖x.val-y.val‖ ∧
      (∀ z ∈ strip d ρ, ‖H x z - H y z‖ ≤ 4*X * ‖x.val-y.val‖) ∧
      size (ρ/2) (R x - R y) ≤ (2*q*E + 12*q*M*X)*‖x.val-y.val‖

theorem uniform_band (φ : ℕ → ℕ) (hu : KAMDrift.Regular u)
    (hgap : ∀ x ∈ S, Gap γ τ x (diff (u x))) (hg : 0 < γ) (h1 : γ ≤ 1)
    (ht : 0 ≤ τ) (hn : 0 ≤ N) (hr : 0 < ρ)
    (hf : ∀ x ∈ S, Wiener ρ (P x)) (ha : ∀ x ∈ S, Anti (P x))
    (hm : ∀ x ∈ S, size ρ (P x) ≤ M)
    (hl : ∀ x ∈ S, ∀ y ∈ S, size ρ (P x-P y) ≤ L*‖x-y‖)
    (hsmall : (γ/(1+N)^τ)⁻¹*M ≤ 1/32) :
    Family S (fun x => u x ∘ φ) P ρ M L (γ/(1+N)^τ) N := by
  let g := γ/(1+N)^τ
  have act (x : S) : Active g x.val (u x.val ∘ φ) (fun k => length₁ k ≤ N) :=
    active_band (KAMDrift.Gap.upto (shells_gap φ (hgap x.val x.property)) N)
      (shells_separated φ (hu.near _) (by linarith)) hg ht hn
  choose e he using fun x : S => construct (act x) hr.le (hf x.val x.property)
    (ha x.val x.property) (hm x.val x.property) hsmall
  have hb := tail_cut d N ρ (half_pos hr)
  rw [sub_half] at hb
  choose R hR hw using fun x : S => (he x).realize_witness hb (half_pos hr)
    (ha x.val x.property) (hm x.val x.property) hsmall
  refine ⟨fun x => center (u x.val ∘ φ) ρ (e x),fun x => turn (act x) ρ (e x),R,hR,?_⟩
  intro x y
  have hmask : ∀ i j, (u x.val ∘ φ) i = (u x.val ∘ φ) j ↔
      (u y.val ∘ φ) i = (u y.val ∘ φ) j := by
    simp only [Function.comp_apply,(hu.near x.val).no_collision.eq_iff,
      (hu.near y.val).no_collision.eq_iff, implies_true]
  have hi : ‖(act x).inv - (act y).inv‖ ≤ invCost g N * ‖x.val-y.val‖ := by
    apply ((act x).band_lip (act y) hn (D := 1/4 * ‖x.val-y.val‖) (by positivity)
      (fun _ hk => hk) (fun i => hu.slow _ _ (φ i))).trans_eq
    unfold invCost
    ring
  obtain ⟨hE,hX,hB,hH⟩ := (he x).variation (he y) hmask (hm _ y.property) hsmall
    (hl _ x.property _ y.property) hi
  refine ⟨hB.trans_eq ?_,fun z hz => (hH z hz).trans_eq ?_,?_⟩
  · unfold moveE
    ring
  · unfold moveX moveE
    ring
  have hm0 := (norm_nonneg _).trans ((norm_encode (hf _ x.property)).trans_le (hm _ x.property))
  apply (tail_lip (he x) (he y) hsmall (hw x) (hw y)).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left hE (by positivity))
    (mul_le_mul_of_nonneg_left hX (by positivity))).trans_eq
  unfold moveX moveE
  ring

end KAMDrift.MatrixNF

end
end

/- KAMBlocks.Measure -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

open MeasureTheory

variable {n : ℕ} {D L : ℝ} {u : Frequency (n+1) → ℕ → ℝ}
    {Ω : Set (Frequency (n+1))}

/-- The set is selected before and independently of the multiplicity map,
the cutoff, and the forcing. Its defining gaps are preserved for reuse. -/
theorem on_large_set (hu : KAMDrift.Regular u) (hD : 0 ≤ D) (ht : (n:ℝ)+2 < τ)
    (hg : 0 < γ) (h1 : γ ≤ 1) (hc : IsCompact Ω) (hb : ∀ x ∈ Ω, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (pairCost n D τ * γ) < volume Ω) :
    ∃ S : Set (Frequency (n+1)), S ⊆ Ω ∧ IsCompact S ∧ 0 < volume S ∧
      volume (Ω \ S) ≤ ENNReal.ofReal (pairCost n D τ * γ) ∧
      (∀ x ∈ S, Gap γ τ x (diff (u x))) ∧
      ∀ (φ : ℕ → ℕ) (P : Frequency (n+1) → MatrixData (n+1)) (ρ M L : ℝ),
        0 < ρ → (∀ x ∈ S, Wiener ρ (P x)) → (∀ x ∈ S, Anti (P x)) →
        (∀ x ∈ S, size ρ (P x) ≤ M) →
        (∀ x ∈ S, ∀ y ∈ S, size ρ (P x-P y) ≤ L*‖x-y‖) →
        ∀ N : ℝ, 0 ≤ N → (γ/(1+N)^τ)⁻¹*M ≤ 1/32 →
          Family S (fun x => u x ∘ φ) P ρ M L (γ/(1+N)^τ) N := by
  have loss := pair_loss hu.difference hD ht hg h1 Ω hb
  let S := {x ∈ Ω | Gap γ τ x (diff (u x))}
  have had : ∀ x ∈ S, Gap γ τ x (diff (u x)) := fun _ h => h.2
  refine ⟨S,fun _ h => h.1,hc.inter_right (closed_pair_gap hu.difference γ τ),
    positive_survivors (loss.trans_lt hv), (measure_mono ?_).trans loss, had, ?_⟩
  · exact fun _ h => ⟨h.1,fun e => h.2 ⟨h.1,e⟩⟩
  intro φ P ρ M L hr hf ha hm hl N hn hs
  exact uniform_band φ hu had hg h1 (by linarith [Nat.cast_nonneg (α := ℝ) n])
    hn hr hf ha hm hl hs

/-- Classical smallness and a tunable cutoff on that same set. -/
theorem classical_family {S : Set (Frequency d)} {u : Frequency d → ℕ → ℝ}
    {P : Frequency d → MatrixData d} {ξ : ℝ}
    (φ : ℕ → ℕ) (hu : KAMDrift.Regular u) (hgap : ∀ x ∈ S, Gap γ τ x (diff (u x)))
    (hg : 0 < γ) (ht : 0 < τ) (hl : γ ≤ ξ) (hx : ξ ≤ 1/32) (hr : 0 < ρ)
    (hf : ∀ x ∈ S, Wiener ρ (P x)) (ha : ∀ x ∈ S, Anti (P x))
    (hm : ∀ x ∈ S, size ρ (P x) ≤ M)
    (hp : ∀ x ∈ S, ∀ y ∈ S, size ρ (P x-P y) ≤ L*‖x-y‖)
    (hγ : M ≤ γ^2) :
    Family S (fun x => u x ∘ φ) P ρ M L (32*γ*ξ) (budget τ ξ) := by
  obtain ⟨hn,he,hs,ht'⟩ := budget_spec hg ht hl hx hγ
  rw [← he]
  exact uniform_band φ hu hgap hg (by linarith) ht.le hn hr hf ha hm hp (hs.trans ht')

end KAMDrift.MatrixNF

end
end

/- KAMBlocks.Next -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

variable {B B' : HS} {H : Point d → HS} {φ : ℕ → ℕ} {σ : ℝ}
    {T T' : Mode d → ℕ → ℕ → HS →L[ℂ] HS}

/-- The sign moves the constant correction from the right of the equation
to the covariant derivative on the left. -/
def shifted (φ : ℕ → ℕ) (B : HS) (i : ℕ) := -compress φ i i B

theorem shifted_anti (φ : ℕ → ℕ) (hb : ∀ i j, star (B (j,i)) = -B (i,j)) (i : ℕ) :
    star (transHS (shifted φ B i)) = -shifted φ B i := by
  rw [shifted,← compress_neg,compress_adjoint]
  have hh : star (transHS (-B)) = -(-B) := by
    apply lp.ext
    funext ⟨l,m⟩
    change star (-(B (m,l))) = -(-B (l,m))
    rw [star_neg,hb]
  rw [hh,compress_neg]

/-- Feed the *actual* residual and the *actual* constant blocks into a
second homological equation. The second cutoff N can be larger. -/
theorem Form.restart (J : Form ω (a ∘ φ) F ρ s M g q B H R)
    (ha : Near a) (hp : UpTo γ τ N ω a) (hg : 0 < γ) (h1 : γ ≤ 1) (ht : 0 ≤ τ)
    (hm : 8*M ≤ bandFloor γ τ N) (hs : 0 < σ) :
    ∃ T, ∃ W : BandSolution (bandFloor γ τ N) N ω a (shifted φ B) T,
      let X := W.response (regroupSeries φ R)
      Wiener s X ∧ blockSkew X ∧
      size s X ≤ (2/bandFloor γ τ N) * (4*q*M) ∧
      BlockHomologicalSolution N (bandFloor γ τ N) s σ ω a (shifted φ B)
        (regroupSeries φ R) (synth X) := by
  have hA (i : ℕ) : ‖shifted φ B i‖ ≤ bandFloor γ τ N/4 := by
    rw [shifted,norm_neg]
    exact ((compress_bound _ _ _ _).trans J.bound).trans (by linarith)
  obtain ⟨T,W⟩ := moving_band hp ha.no_collision (ha.separated (by linarith)) hg ht hA
  have hw := regroup_wiener φ J.residual
  have hb : size s (regroupSeries φ R) ≤ 4*q*M := (regroup_size φ s R).trans_le J.small
  exact ⟨T,W,(W.wiener hw).1,W.skew (shifted_anti φ J.skew) (regroup_skew φ J.residualAnti),
    (W.wiener hw).2.trans (mul_le_mul_of_nonneg_left hb (div_nonneg zero_le_two W.pos.le)),
    W.analytic hw hs⟩

theorem restart_mixed {R' : MatrixData d} {α : ℝ}
    (W : BandSolution g N ω a (shifted φ B) T) (W' : BandSolution g N ν a' (shifted φ B') T')
    (hn : 0 ≤ N) (hα : 0 ≤ α) (ha : ∀ i, |a i-a' i| ≤ α)
    (hr : Wiener s R) (hr' : Wiener s R') :
    size s (W.response (regroupSeries φ R) - W'.response (regroupSeries φ R')) ≤
      2/g * size s (R-R') + (2/g)^2 * (N*‖ω-ν‖ + 2*α + 2*‖B-B'‖) * size s R' := by
  have hB (i : ℕ) : ‖shifted φ B i-shifted φ B' i‖ ≤ ‖B-B'‖ := by
    rw [shifted,shifted,neg_sub_neg,norm_sub_rev,← compress_sub]
    exact compress_bound _ _ _ _
  have H := W.mixed W' hn hα (norm_nonneg _) ha hB (regroup_wiener φ hr) (regroup_wiener φ hr')
  rw [← regroup_sub,regroup_size,regroup_size] at H
  exact H

theorem next_allowance (hg : 0 < γ) (hn : 0 ≤ N)
    (hs : (γ/(1+N)^τ)⁻¹*M ≤ 1/32) {K : ℝ}
    (hk : (max 1 K)^τ ≤ 4*(1+N)^τ) : 8*M ≤ bandFloor γ τ K := by
  have hd : 0 < (1+N)^τ := Real.rpow_pos_of_pos (by linarith) _
  rw [inv_mul_le_iff₀ (div_pos hg hd)] at hs
  have hs' : 8*M ≤ γ/(4*(1+N)^τ) := by
    have he : γ/(4*(1+N)^τ) = 8*(γ/(1+N)^τ*(1/32)) := by ring
    rw [he]
    linarith
  exact hs'.trans (div_le_div_of_nonneg_left hg.le (by positivity) hk)

end KAMDrift.MatrixNF

end
end

/- KAMBlocks.Compression -/
section

/-! A rectangular input block remains in the original row and column fibres
after solving the moving Sylvester equation on zero-padded matrices. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ω : Frequency d} {g N : ℝ} {a : ℕ → ℝ} {φ : ℕ → ℕ}
variable {B : HS} {R : Mode d → ℕ → ℕ → HS →L[ℂ] HS}

theorem compress_idem (φ : ℕ → ℕ) (i j : ℕ) (X : HS) :
    compress φ i j (compress φ i j X) = compress φ i j X := by
  apply lp.ext
  funext ⟨l,m⟩
  rw [compress_apply,compress_apply]
  split <;> rfl

private theorem compress_add (φ : ℕ → ℕ) (i j : ℕ) (X Y : HS) :
    compress φ i j (X+Y) = compress φ i j X + compress φ i j Y := by
  rw [← sub_neg_eq_add,compress_sub,compress_neg,sub_neg_eq_add]

private theorem compress_smul (φ : ℕ → ℕ) (i j : ℕ) (z : ℂ) (X : HS) :
    compress φ i j (z • X) = z • compress φ i j X := by
  apply lp.ext
  funext ⟨l,m⟩
  simp only [compress_apply,lp.coeFn_smul,Pi.smul_apply]
  split <;> simp

private theorem compress_left (φ : ℕ → ℕ) (i j : ℕ) (B X : HS) :
    compress φ i j (mm (compress φ i i B) X) = mm (compress φ i i B) (compress φ i j X) := by
  apply lp.ext
  funext ⟨l,m⟩
  rw [compress_apply,mm_entry,mm_entry]
  split
  · rename_i h
    apply tsum_congr
    intro p
    by_cases hk : φ p = i <;> simp [compress_apply,h.1,h.2,hk]
  · rename_i h
    have he (p : ℕ) : compress φ i i B (l,p) * compress φ i j X (p,m) = 0 := by
      by_cases hl : φ l = i
      · have hm : φ m ≠ j := fun e => h ⟨hl,e⟩
        simp [compress_apply,hm]
      simp [compress_apply,hl]
    simp [he]

private theorem compress_right (φ : ℕ → ℕ) (i j : ℕ) (B X : HS) :
    compress φ i j (mm X (compress φ j j B)) = mm (compress φ i j X) (compress φ j j B) := by
  apply lp.ext
  funext ⟨l,m⟩
  rw [compress_apply,mm_entry,mm_entry]
  split
  · rename_i h
    apply tsum_congr
    intro p
    by_cases hk : φ p = j <;> simp [compress_apply,h.1,h.2,hk]
  · rename_i h
    have he (p : ℕ) : compress φ i j X (l,p) * compress φ j j B (p,m) = 0 := by
      by_cases hl : φ l = i
      · have hm : φ m ≠ j := fun e => h ⟨hl,e⟩
        simp [compress_apply,hm]
      simp [compress_apply,hl]
    simp [he]

theorem compress_sylvester (φ : ℕ → ℕ) (i j : ℕ) (δ : ℝ) (B X : HS) :
    compress φ i j (sylvester δ (-compress φ i i B) (-compress φ j j B) X) =
      sylvester δ (-compress φ i i B) (-compress φ j j B) (compress φ i j X) := by
  simp only [sylvester_apply,map_neg,neg_apply,compress_sub,compress_add,compress_smul,
    compress_neg,compress_left,compress_right]

theorem BandSolution.response_compressed
    (h : BandSolution g N ω a (fun i => -compress φ i i B) R)
    (F : MatrixData d) (k : Mode d) (i j : ℕ) :
    compress φ i j (h.response (regroupSeries φ F) k (i,j)) =
      h.response (regroupSeries φ F) k (i,j) := by
  rw [h.response_apply,regroupSeries,regroup_apply]
  by_cases hk : activeBlock N k i j
  · have hs := h.active k i j hk
    have he := congrArg (compress φ i j) (hs.right (compress φ i j (F k)))
    rw [compress_sylvester,compress_idem] at he
    exact (hs.left _).symm.trans (congrArg (R k i j) he)
  rw [h.inactive k i j hk,zero_apply]
  apply lp.ext
  funext ⟨l,m⟩
  simp [compress_apply]

theorem BandSolution.response_support
    (h : BandSolution g N ω a (fun i => -compress φ i i B) R)
    (F : MatrixData d) (k : Mode d) (i j l m : ℕ) (hoff : φ l ≠ i ∨ φ m ≠ j) :
    h.response (regroupSeries φ F) k (i,j) (l,m) = 0 := by
  rw [← h.response_compressed F k i j,compress_apply,if_neg]
  exact fun he => hoff.elim (fun h => h he.1) (fun h => h he.2)

end KAMDrift.MatrixNF


end
end

/- KAMBlocks.Classical -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

/-- Same initial data, maximal cutoff in the elementary contraction budget,
and the sharper estimate in the physical strip. -/
theorem classical_shadow (h : Gap γ τ ω (diff a)) (hp : Separated γ (diff a))
    (hg : 0 < γ) (hc : γ ≤ 1/32) (ht : 0 < τ) (hr : 0 < ρ)
    (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M) (hγ : M ≤ γ^2) :
    let q := Real.exp (-(ρ/2)*budget τ γ)
    let C := 4*(1+loss τ (ρ/2))*γ
    ∃ B H R, Form ω a F ρ (ρ/2) M (32*γ^2) q B H R ∧
      (∀ z ∈ strip d (ρ/2), ‖H z‖ ≤ C) ∧
      ∀ (θ : Frequency d) (x : V), ∃ u, IsTrajectory ω a (synth F) (lift θ) u ∧ u 0 = x ∧
        ∀ t : ℝ, ‖u t - basisFlow a B x t‖ ≤ (2*C + 4*q*M*|t|)*‖x‖ := by
  obtain ⟨hn,he,hs,hl⟩ := budget_spec hg ht le_rfl hc hγ
  obtain ⟨B,H,R,J,hH⟩ := sharp_band (KAMDrift.Gap.upto h _) hp hg ht hn hr hf ha hm
    (hs.trans hl)
  rw [he,show 32*γ*γ = 32*γ^2 by ring] at J
  have hC (z : Point d) (hz : z ∈ strip d (ρ/2)) :
      ‖H z‖ ≤ 4*(1+loss τ (ρ/2))*γ := by
    apply (hH _ (half_pos hr) z (by rwa [sub_half])).trans
    apply (mul_le_mul_of_nonneg_left hγ (mul_nonneg (by norm_num : (0:ℝ) ≤ 4)
      (price_pos hg ht (half_pos hr)).le)).trans_eq
    unfold price
    field_simp
  exact ⟨B,H,R,J,hC,fun θ x => J.direct θ x hC⟩

end KAMDrift.MatrixNF

end
end

/- KAMBlocks.Exact -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

variable {B : HS} {H : Point d → HS}

structure ExactForm (ω : Frequency d) (a : ℕ → ℝ) (F : MatrixData d) (ρ M g : ℝ)
    (B : HS) (H : Point d → HS) : Prop extends Form ω a F ρ ρ M g 0 B H 0 where
  global : ∀ r : ℝ, 0 < r → r < ρ → AllTime ω a (synth F) H (fun _ => B) r (4*(g⁻¹*M)) (2*M)
  dynamics : ∀ θ : Frequency d, ∀ x : V, ∃ w : V, Gauge (H (lift θ)) w = x ∧ ‖w‖ = ‖x‖ ∧
      IsTrajectory ω a (synth F) (lift θ) (packet ω a B H θ w) ∧
      (∀ t, ‖packet ω a B H θ w t‖ = ‖x‖) ∧
      ∀ v, IsTrajectory ω a (synth F) (lift θ) v → v 0 = x → v = packet ω a B H θ w

theorem Form.exact (J : Form ω a F ρ ρ M g 0 B H R) : ExactForm ω a F ρ M g B H := by
  have nz := J.small
  rw [mul_zero,zero_mul] at nz
  have hz : R = 0 := by
    have hz : encode J.residual = 0 := norm_le_zero_iff.mp ((norm_encode J.residual).trans_le nz)
    rw [← raw_encode J.residual,hz]
    funext k
    simp [raw]
  refine ⟨hz ▸ J,?_,?_⟩
  · intro r hr hr'
    have he : (fun z => B + synth R z) = (fun _ : Point d => B) := by
      funext z
      simp [hz,synth]
    have hC := J.conjugacy r hr hr'
    rw [he] at hC
    have hN : Normalized ω a (synth F) H (fun _ => B) r (4*(g⁻¹*M)) (2*M) := by
      refine ⟨hC,⟨differentiableOn_const _,?_⟩,fun _ _ => J.bound,fun _ _ => rfl⟩
      intro z _ ⟨i,j⟩
      by_cases hij : a i = a j
      · simp [diff,hij,symbol]
      · simp [J.off i j hij]
    exact hN.global (wiener_cont J.input hr') (fun _ hy => J.input.norm_synth (mem_larger hy hr'.le))
  intro θ x
  obtain ⟨w,u,hw,hn,hu,_,he,ht⟩ := J.shadow θ x
  have hu' : u = packet ω a B H θ w := by
    funext t
    apply sub_eq_zero.mp
    exact norm_le_zero_iff.mp (by simpa only [mul_zero,zero_mul] using (ht t).2)
  exact ⟨w,hw,hn,hu' ▸ hu,fun t => hu' ▸ (ht t).1,fun v hv h0 => (he v hv h0).trans hu'⟩

theorem exact_reduction (h : Active g ω a (fun _ => True)) (hr : 0 < ρ)
    (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M) (hsmall : M ≤ g/32) :
    ∃ B H, ExactForm ω a F ρ M g B H := by
  have hs : g⁻¹*M ≤ 1/32 := (inv_mul_le_iff₀ h.pos).mpr (by linarith)
  obtain ⟨B,H,R,J⟩ := normal_form h (tail_full d ρ) hr hf ha hm hs
  exact ⟨_,_,J.exact⟩

theorem autonomous_reduction {ω : Frequency 0} {F : MatrixData 0}
    (hp : Separated g (diff a)) (hg : 0 < g) (hr : 0 < ρ)
    (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M) (hsmall : M ≤ g/32) :
    ∃ B H, ExactForm ω a F ρ M g B H :=
  exact_reduction (active_zero hp hg) hr hf ha hm hsmall

theorem periodic_reduction {ω : Frequency 1} {F : MatrixData 1} {D : ℝ}
    (hp : Separated g (diff a)) (hg : 0 < g)
    (hd : ∀ i j, |a i - a j| ≤ D) (hw : D + g ≤ |ω 0|) (hr : 0 < ρ)
    (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M) (hsmall : M ≤ g/32) :
    ∃ B H, ExactForm ω a F ρ M g B H :=
  exact_reduction (active_one hp hg hd hw) hr hf ha hm hsmall

end KAMDrift.MatrixNF

end
end

/- KAMBridge.Example -/
section

/-! Explicit reversible perturbations with no zero matrix entries. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ρ M : ℝ}

/-- A single harmonic with a real amplitude and a purely imaginary coefficient. -/
def tone (k : Mode d) (A : HS) (ε : ℝ) : MatrixData d :=
  fun l => if l = k then (Complex.I * (ε : ℂ)) • A else 0

theorem tone_wiener (k : Mode d) (A : HS) (ε ρ : ℝ) : Wiener ρ (tone k A ε) := by
  apply summable_of_ne_finset_zero (s := {k})
  intro m hm
  simp only [Finset.mem_singleton] at hm
  simp [tone,hm]

theorem tone_size (k : Mode d) (A : HS) (ε ρ : ℝ) :
    size ρ (tone k A ε) = stripWeight ρ k * (|ε| * ‖A‖) := by
  unfold size
  rw [tsum_eq_single k]
  · simp [tone,norm_smul]
  · intro m hm
    simp [tone,hm]

theorem tone_reversible (k : Mode d) (A : HS) (ha : ∀ i, (A i).im = 0) (ε : ℝ) :
    Reversible (tone k A ε) := by
  intro l i
  unfold tone
  split
  · simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    simp [Complex.mul_re,ha]
  · rfl

private theorem constant_small {F : MatrixData d} (Ω : Set (Frequency d)) (hf : Wiener ρ F)
    (ha : Reversible F) (h : size ρ F ≤ M) :
    SmallFamily Ω ρ M (fun _ => F) := by
  refine ⟨fun _ _ => hf,fun _ _ => ha,fun _ _ => h,?_⟩
  intro ω _ ν _
  rw [sub_self,show size ρ (0 : MatrixData d) = 0 by simp [size]]
  exact mul_nonneg ((nonneg_size _ _).trans h) (norm_nonneg _)

theorem tone_small (Ω : Set (Frequency d)) (k : Mode d) (A : HS)
    (ha : ∀ i, (A i).im = 0) (ε : ℝ)
    (h : stripWeight ρ k * (|ε| * ‖A‖) ≤ M) :
    SmallFamily Ω ρ M (fun _ => tone k A ε) :=
  constant_small Ω (tone_wiener k A ε ρ) (tone_reversible k A ha ε)
    ((tone_size k A ε ρ).trans_le h)

private def denseEntry (p : ℕ × ℕ) : ℂ :=
  ↑((1/2:ℝ)^p.1 * (1/2:ℝ)^p.2)

private theorem dense_sq (p : ℕ × ℕ) :
    ‖denseEntry p‖ ^ (2 : ENNReal).toReal =
      (1/4:ℝ)^p.1 * (1/4:ℝ)^p.2 := by
  unfold denseEntry
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_ofNat]
  rw [mul_pow,pow_right_comm (1/2:ℝ) p.1,pow_right_comm (1/2:ℝ) p.2]
  norm_num

private theorem dense_sum : HasSum
    (fun p : ℕ × ℕ => ‖denseEntry p‖ ^ (2 : ENNReal).toReal) ((4/3:ℝ)^2) := by
  have h : HasSum (fun i : ℕ => (1/4:ℝ)^i) (4/3:ℝ) := by
    convert! hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
      using 1
    norm_num
  have hp : ∀ i : ℕ, 0 ≤ (1/4:ℝ)^i := fun i => by positivity
  have ht := h.summable.mul_of_nonneg h.summable hp hp
  simp only [dense_sq]
  have he := ht.hasSum
  rw [ht.tsum_prod] at he
  simpa only [tsum_mul_left,tsum_mul_right,h.tsum_eq,sq] using he

/-- A square-summable doubly infinite array, with nonzero coupling in every direction. -/
def denseHS : HS := ⟨denseEntry,memℓp_gen dense_sum.summable⟩

theorem denseHS_norm : ‖denseHS‖ = 4/3 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  apply (Real.rpow_left_inj (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4/3) hp.ne').mp
  rw [lp.norm_rpow_eq_tsum hp]
  convert! dense_sum.tsum_eq using 1
  norm_num

theorem denseHS_real (p : ℕ × ℕ) : (denseHS p).im = 0 := rfl

theorem denseHS_entry (i j : ℕ) : denseHS (i,j) = ↑((1/2:ℝ)^(i+j)) := by
  rw [pow_add]
  rfl

theorem denseHS_ne (i j : ℕ) : denseHS (i,j) ≠ 0 := by
  rw [denseHS_entry]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-- A symmetric pair of harmonics. Both signs have the same matrix coefficient. -/
def densePair (k : Mode d) (ε : ℝ) : MatrixData d :=
  fun l => if l = k ∨ l = -k then (Complex.I * (ε : ℂ)) • denseHS else 0

theorem densePair_entry (k : Mode d) (ε : ℝ) {l : Mode d} (hl : l = k ∨ l = -k)
    (i j : ℕ) : densePair k ε l (i,j) = Complex.I * (ε : ℂ) * ↑((1/2:ℝ)^(i+j)) := by
  rw [densePair,if_pos hl,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,denseHS_entry]

theorem densePair_both (k : Mode d) {ε : ℝ} (he : ε ≠ 0) (i j : ℕ) :
    densePair k ε k (i,j) ≠ 0 ∧ densePair k ε (-k) (i,j) ≠ 0 := by
  rw [densePair_entry k ε (Or.inl rfl),densePair_entry k ε (Or.inr rfl)]
  have h := mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr he))
    (Complex.ofReal_ne_zero.mpr (by positivity : (1/2:ℝ)^(i+j) ≠ 0))
  exact ⟨h,h⟩

theorem densePair_reversible (k : Mode d) (ε : ℝ) : Reversible (densePair k ε) := by
  intro l i
  unfold densePair
  split
  · simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    simp [Complex.mul_re,denseHS_real]
  · rfl

private theorem opposite_ne {k : Mode d} (hk : k ≠ 0) : -k ≠ k := by
  intro he
  apply hk
  funext i
  have hi := congrFun he i
  simp only [Pi.neg_apply] at hi
  change k i = 0
  linarith

private theorem densePair_sum {k : Mode d} (hk : k ≠ 0) (ε ρ : ℝ) :
    HasSum (fun l => stripWeight ρ l * ‖densePair k ε l‖)
      (stripWeight ρ k * |ε| * (8/3)) := by
  let m := stripWeight ρ k * (|ε| * (4/3))
  have hh : stripWeight ρ (-k) = stripWeight ρ k := by
    simp [stripWeight,length₁]
  have h := (hasSum_ite_eq k m).add (hasSum_ite_eq (-k) m)
  rw [show stripWeight ρ k * |ε| * (8/3) = m + m by unfold m; ring]
  refine h.congr_fun ?_
  intro l
  by_cases ha : l = k
  · subst l
    simp [densePair,(opposite_ne hk).symm,norm_smul,denseHS_norm,m]
  by_cases hb : l = -k
  · subst l
    simp [densePair,ha,hh,norm_smul,denseHS_norm,m]
  simp [densePair,ha,hb]

theorem densePair_size {k : Mode d} (hk : k ≠ 0) (ε ρ : ℝ) :
    size ρ (densePair k ε) = stripWeight ρ k * |ε| * (8/3) :=
  (densePair_sum hk ε ρ).tsum_eq

theorem densePair_small (Ω : Set (Frequency d)) {k : Mode d} (hk : k ≠ 0)
    (ε : ℝ) (h : |ε| ≤ 3 * M / (8 * stripWeight ρ k)) :
    SmallFamily Ω ρ M (fun _ => densePair k ε) := by
  have hp : 0 < stripWeight ρ k := Real.exp_pos _
  have hb := (le_div_iff₀ (by positivity : 0 < 8 * stripWeight ρ k)).mp h
  apply constant_small Ω (densePair_sum hk ε ρ).summable (densePair_reversible k ε)
  rw [densePair_size hk]
  linarith

/-- Every positive size budget supports two nonzero harmonics, each with
nonzero coefficients at *all* ordered pairs of normal indices. -/
theorem densePair_exists (Ω : Set (Frequency d)) {k : Mode d} (hk : k ≠ 0)
    (ρ : ℝ) (hM : 0 < M) :
    ∃ ε : ℝ, 0 < ε ∧ SmallFamily Ω ρ M (fun _ => densePair k ε) ∧
      ∀ i j, densePair k ε k (i,j) ≠ 0 ∧ densePair k ε (-k) (i,j) ≠ 0 := by
  let ε := 3 * M / (8 * stripWeight ρ k)
  have hp : 0 < stripWeight ρ k := Real.exp_pos _
  have he : 0 < ε := by unfold ε; positivity
  exact ⟨ε,he,densePair_small Ω hk ε (abs_of_pos he).le,densePair_both k he.ne'⟩

/-- Evaluation on real angles gives the same symmetric matrix times
a purely imaginary cosine wave. -/
theorem densePair_synth {k : Mode d} (hk : k ≠ 0) (ε : ℝ) (θ : Frequency d) :
    synth (densePair k ε) (lift θ) =
      symbol (2 * ε * Real.cos (mode k θ)) • denseHS := by
  let m := Complex.I * (ε : ℂ)
  let z := lift θ
  have hsum : synth (densePair k ε) z =
      plane k z • m • denseHS + plane (-k) z • m • denseHS := by
    unfold synth
    apply HasSum.tsum_eq
    refine ((hasSum_ite_eq k (plane k z • m • denseHS)).add
      (hasSum_ite_eq (-k) (plane (-k) z • m • denseHS))).congr_fun ?_
    intro l
    by_cases h : l = k
    · subst l
      simp [densePair,(opposite_ne hk).symm,m]
    by_cases h' : l = -k
    · subst l
      simp [densePair,h,m]
    simp [densePair,h,h']
  rw [hsum,← add_smul,smul_smul]
  congr 1
  have he : mode (-k) θ = -(mode k θ) := by simp [mode,Finset.sum_neg_distrib]
  simp only [m,z,plane,phase_lift,he,symbol,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_ofNat,Complex.ofReal_cos,Complex.cos,
    mul_comm Complex.I (↑(mode k θ) : ℂ),mul_comm Complex.I (-(↑(mode k θ) : ℂ))]
  ring

theorem densePair_skew {k : Mode d} (hk : k ≠ 0) (ε : ℝ) (θ : Frequency d) (i j : ℕ) :
    star (synth (densePair k ε) (lift θ) (j,i)) =
      -(synth (densePair k ε) (lift θ) (i,j)) := by
  rw [densePair_synth hk]
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,denseHS_entry,Nat.add_comm j i,
    symbol,Complex.star_def,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul]

end KAMDrift


end
end

/- KAMUnit.Asymmetric -/
section

/-! An anti-Hermitian forcing for which no change of angular origin
can make every Fourier coefficient purely imaginary in the given basis. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ρ M : ℝ} {k : Mode d} {ε : ℝ}

/-- One coefficient and its reflected negative adjoint. -/
def adjointPair (k : Mode d) (B : HS) : MatrixData d :=
  fun l => (if l = k then B else 0) - (if l = -k then star (transHS B) else 0)

private theorem pair_opposite_ne (hk : k ≠ 0) : -k ≠ k := by
  intro h
  apply hk
  funext i
  have hi := congrFun h i
  simp only [Pi.neg_apply] at hi
  change k i = 0
  linarith

theorem adjointPair_pos (hk : k ≠ 0) (B : HS) : adjointPair k B k = B := by
  simp [adjointPair,(pair_opposite_ne hk).symm]

theorem adjointPair_neg (hk : k ≠ 0) (B : HS) :
    adjointPair k B (-k) = -star (transHS B) := by
  simp [adjointPair,pair_opposite_ne hk]

theorem adjointPair_anti (k : Mode d) (B : HS) : Anti (adjointPair k B) := by
  intro l i j
  simp only [adjointPair,neg_eq_iff_eq_neg,neg_neg]
  split_ifs <;>
    simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_zero,Pi.zero_apply,lp.star_apply,
      transHS_apply,star_sub,star_zero,star_star] <;> abel

theorem adjointPair_wiener (k : Mode d) (B : HS) (ρ : ℝ) :
    Wiener ρ (adjointPair k B) := by
  apply summable_of_ne_finset_zero (s := {k,-k})
  intro l hl
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hl
  simp [adjointPair,hl.1,hl.2]

theorem adjointPair_size (hk : k ≠ 0) (B : HS) (ρ : ℝ) :
    size ρ (adjointPair k B) = 2 * stripWeight ρ k * ‖B‖ := by
  let m := stripWeight ρ k * ‖B‖
  have hh : stripWeight ρ (-k) = stripWeight ρ k := by simp [stripWeight,length₁]
  have h := (hasSum_ite_eq k m).add (hasSum_ite_eq (-k) m)
  rw [show 2 * stripWeight ρ k * ‖B‖ = m + m by unfold m; ring]
  unfold size
  apply HasSum.tsum_eq
  refine h.congr_fun ?_
  intro l
  by_cases hp : l = k
  · subst l
    simp [adjointPair_pos hk,(pair_opposite_ne hk).symm,m]
  by_cases hm : l = -k
  · subst l
    simp [adjointPair_neg hk,hp,hh,transHS_norm,m]
  simp [adjointPair,hp,hm]

/-- The two entries differ in phase by a quarter turn. -/
def asymHS : HS :=
  lp.single 2 (0,1) (1 : ℂ) + lp.single 2 (1,0) Complex.I

theorem asymHS_01 : asymHS (0,1) = 1 := by
  rw [asymHS,lp.coeFn_add,Pi.add_apply,lp.single_apply_self,
    lp.single_apply_ne _ _ _ (by decide),add_zero]

theorem asymHS_10 : asymHS (1,0) = Complex.I := by
  rw [asymHS,lp.coeFn_add,Pi.add_apply,lp.single_apply_self,
    lp.single_apply_ne _ _ _ (by decide),zero_add]

theorem asymHS_other {i : ℕ × ℕ} (h : i ≠ (0,1)) (h' : i ≠ (1,0)) :
    asymHS i = 0 := by
  rw [asymHS,lp.coeFn_add,Pi.add_apply,lp.single_apply_ne _ _ _ h,
    lp.single_apply_ne _ _ _ h',add_zero]

theorem asymHS_norm : ‖asymHS‖ = Real.sqrt 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  apply (Real.rpow_left_inj (norm_nonneg _) (Real.sqrt_nonneg _) hp.ne').mp
  rw [lp.norm_rpow_eq_tsum hp]
  norm_num only [ENNReal.toReal_ofNat,Real.rpow_ofNat,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h := (hasSum_ite_eq ((0,1) : ℕ × ℕ) (1 : ℝ)).add
    (hasSum_ite_eq ((1,0) : ℕ × ℕ) (1 : ℝ))
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  apply HasSum.tsum_eq
  refine h.congr_fun ?_
  intro i
  by_cases h₁ : i = (0,1)
  · subst i
    simp [asymHS_01]
  by_cases h₂ : i = (1,0)
  · subst i
    simp [asymHS_10]
  simp [asymHS_other h₁ h₂,h₁,h₂]

def asymPair (k : Mode d) (ε : ℝ) : MatrixData d :=
  adjointPair k ((ε : ℂ) • asymHS)

theorem asymPair_pos (hk : k ≠ 0) (ε : ℝ) :
    asymPair k ε k = (ε : ℂ) • asymHS := adjointPair_pos hk _

theorem asymPair_neg (hk : k ≠ 0) (ε : ℝ) :
    asymPair k ε (-k) = -((ε : ℂ) • star (transHS asymHS)) := by
  rw [asymPair,adjointPair_neg hk]
  congr 1
  apply lp.ext
  funext ⟨i,j⟩
  simp only [lp.star_apply,transHS_apply,lp.coeFn_smul,Pi.smul_apply,star_smul,
    Complex.star_def,Complex.conj_ofReal]

theorem asymPair_anti (k : Mode d) (ε : ℝ) : Anti (asymPair k ε) := adjointPair_anti k _

theorem asymPair_wiener (k : Mode d) (ε ρ : ℝ) : Wiener ρ (asymPair k ε) :=
  adjointPair_wiener k _ ρ

theorem asymPair_size (hk : k ≠ 0) (ε ρ : ℝ) :
    size ρ (asymPair k ε) = 2 * stripWeight ρ k * Real.sqrt 2 * |ε| := by
  rw [asymPair,adjointPair_size hk,norm_smul,asymHS_norm,Complex.norm_real,Real.norm_eq_abs]
  ring

theorem asymPair_size_le (hk : k ≠ 0)
    (h : |ε| ≤ M / (2 * stripWeight ρ k * Real.sqrt 2)) : size ρ (asymPair k ε) ≤ M := by
  have hp : 0 < stripWeight ρ k := Real.exp_pos _
  rw [asymPair_size hk,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp h

theorem asymPair_small (hk : k ≠ 0) (ε : ℝ)
    (h : |ε| ≤ M / (2 * stripWeight ρ k * Real.sqrt 2)) :
    Wiener ρ (asymPair k ε) ∧ Anti (asymPair k ε) ∧ size ρ (asymPair k ε) ≤ M :=
  ⟨asymPair_wiener k ε ρ,asymPair_anti k ε,asymPair_size_le hk h⟩

/-- No single nonzero scalar can place both entries on the imaginary axis. -/
theorem asymPair_no_phase (hk : k ≠ 0) (he : ε ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    ¬ ∀ i, (c * asymPair k ε k i).re = 0 := by
  intro h
  have h₁ := h (0,1)
  have h₂ := h (1,0)
  rw [asymPair_pos hk,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,asymHS_01,mul_one] at h₁
  rw [asymPair_pos hk,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,asymHS_10,
    ← mul_assoc,Complex.mul_I_re,neg_eq_zero] at h₂
  exact mul_ne_zero hc (Complex.ofReal_ne_zero.mpr he) (Complex.ext h₁ h₂)

/-- Fourier representation of translating the angular origin. -/
def angleShift (θ : Frequency d) (F : MatrixData d) : MatrixData d :=
  fun l => plane l (lift θ) • F l

theorem angleShift_synth (θ : Frequency d) (F : MatrixData d) (z : Point d) :
    synth (angleShift θ F) z = synth F (z + lift θ) := by
  apply tsum_congr
  intro l
  rw [angleShift,smul_smul,plane,plane,plane,map_add,Complex.exp_add]

theorem asymPair_shift_not_reversible (hk : k ≠ 0) (he : ε ≠ 0) (θ : Frequency d) :
    ¬ Reversible (angleShift θ (asymPair k ε)) := by
  intro hr
  exact asymPair_no_phase hk he (plane k (lift θ)) (Complex.exp_ne_zero _) (hr k)

theorem asymPair_not_reversible (hk : k ≠ 0) (he : ε ≠ 0) :
    ¬ Reversible (asymPair k ε) := by
  intro hr
  apply asymPair_no_phase hk he 1 one_ne_zero
  simpa only [one_mul] using hr k

theorem asymPair_exists (hk : k ≠ 0) (ρ : ℝ) (hM : 0 < M) :
    ∃ ε : ℝ, 0 < ε ∧ Wiener ρ (asymPair k ε) ∧ Anti (asymPair k ε) ∧
      size ρ (asymPair k ε) ≤ M ∧ ∀ θ, ¬ Reversible (angleShift θ (asymPair k ε)) := by
  let ε := M / (2 * stripWeight ρ k * Real.sqrt 2)
  have hp : 0 < stripWeight ρ k := Real.exp_pos _
  have he : 0 < ε := by unfold ε; positivity
  exact ⟨ε,he,asymPair_wiener k ε ρ,asymPair_anti k ε,
    asymPair_size_le hk (abs_of_pos he).le,asymPair_shift_not_reversible hk he.ne'⟩

end KAMDrift


end
end

/- KAMUnit.InfiniteRank -/
section

/-! A geometric weighted shift with alternating phases. The synthesized
matrix has linearly independent columns even after adding the reverse shift. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ρ M : ℝ} {k : Mode d} {ε : ℝ}

private def shiftPhase (j : ℕ) : ℂ := if j % 2 = 0 then 1 else Complex.I

private theorem shiftPhase_norm (j : ℕ) : ‖shiftPhase j‖ = 1 := by
  unfold shiftPhase
  split <;> simp

private def shiftEntry (p : ℕ × ℕ) : ℂ :=
  if p.1 = p.2 + 1 then shiftPhase p.2 * denseHS p else 0

private theorem shiftEntry_le (p : ℕ × ℕ) : ‖shiftEntry p‖ ≤ 1 * ‖denseHS p‖ := by
  unfold shiftEntry
  split
  · rw [norm_mul,shiftPhase_norm]
  · simp

/-- Column j is supported at j+1 with weight of modulus 2^(-2j-1). -/
def shiftHS : HS := ⟨shiftEntry,mem_bound zero_le_one shiftEntry_le⟩

theorem shiftHS_norm_le : ‖shiftHS‖ ≤ 4/3 := by
  exact (norm_bound (x := denseHS) (y := shiftHS) zero_le_one shiftEntry_le).trans_eq
    (by rw [one_mul,denseHS_norm])

theorem shiftHS_ne (j : ℕ) : shiftHS (j+1,j) ≠ 0 := by
  change shiftEntry (j+1,j) ≠ 0
  rw [shiftEntry,if_pos rfl]
  exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [shiftPhase_norm]; norm_num)) (denseHS_ne _ _)

theorem shiftHS_zero {i j : ℕ} (h : i ≠ j + 1) : shiftHS (i,j) = 0 := if_neg h

/-- The columns are images of the canonical basis in the Hilbert space itself. -/
abbrev IndependentColumns (A : HS) : Prop :=
  LinearIndependent ℂ (fun j : ℕ => mv A (lp.single 2 j (1 : ℂ)))

theorem IndependentColumns.infinite_rank {A : HS} (h : IndependentColumns A) :
    ¬ Module.Finite ℂ (LinearMap.range (mv A).toLinearMap) := by
  intro hfin
  let L := (mv A).toLinearMap
  have h' : LinearIndependent ℂ (fun j : ℕ => L.rangeRestrict (lp.single 2 j (1 : ℂ))) :=
    LinearIndependent.of_comp L.range.subtype h
  exact Infinite.not_finite h'.finite

/-- In any finite relation, look one row past the largest active column. -/
private theorem independent_of_subdiag {A : HS} (hn : ∀ j, A (j+1,j) ≠ 0)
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

theorem shiftHS_independent : IndependentColumns shiftHS :=
  independent_of_subdiag shiftHS_ne (fun _ _ h => shiftHS_zero (by omega))

def shiftPair (k : Mode d) (ε : ℝ) : MatrixData d :=
  adjointPair k ((ε : ℂ) • shiftHS)

theorem shiftPair_anti (k : Mode d) (ε : ℝ) : Anti (shiftPair k ε) := adjointPair_anti k _

theorem shiftPair_wiener (k : Mode d) (ε ρ : ℝ) : Wiener ρ (shiftPair k ε) :=
  adjointPair_wiener k _ ρ

theorem shiftPair_size_le (hk : k ≠ 0) (h : |ε| ≤ 3 * M / (8 * stripWeight ρ k)) :
    size ρ (shiftPair k ε) ≤ M := by
  have hp : 0 < stripWeight ρ k := Real.exp_pos _
  have hb := (le_div_iff₀ (by positivity : 0 < 8 * stripWeight ρ k)).mp h
  rw [shiftPair,adjointPair_size hk,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have hm := mul_le_mul_of_nonneg_left shiftHS_norm_le
    (by positivity : 0 ≤ 2 * stripWeight ρ k * |ε|)
  linarith

theorem shiftPair_small (hk : k ≠ 0) (ε : ℝ) (h : |ε| ≤ 3 * M / (8 * stripWeight ρ k)) :
    Wiener ρ (shiftPair k ε) ∧ Anti (shiftPair k ε) ∧ size ρ (shiftPair k ε) ≤ M :=
  ⟨shiftPair_wiener k ε ρ,shiftPair_anti k ε,shiftPair_size_le hk h⟩

theorem shiftPair_independent (hk : k ≠ 0) (he : ε ≠ 0) :
    IndependentColumns (shiftPair k ε k) := by
  rw [shiftPair,adjointPair_pos hk]
  apply independent_of_subdiag
  · intro j
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr he) (shiftHS_ne j)
  · intro i j h
    rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,shiftHS_zero (by omega),mul_zero]

theorem shiftPair_no_phase (hk : k ≠ 0) (he : ε ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    ¬ ∀ i, (c * shiftPair k ε k i).re = 0 := by
  rw [shiftPair,adjointPair_pos hk]
  intro h
  have h1 : ((c * (ε : ℂ)) * shiftEntry (1,0)).re = 0 := by
    rw [mul_assoc]
    exact h (1,0)
  have h2 : ((c * (ε : ℂ)) * shiftEntry (2,1)).re = 0 := by
    rw [mul_assoc]
    exact h (2,1)
  set w := c * (ε : ℂ)
  have hw : w ≠ 0 := mul_ne_zero hc (Complex.ofReal_ne_zero.mpr he)
  norm_num [shiftEntry,shiftPhase,denseHS_entry,Complex.mul_re,Complex.mul_im] at h1 h2
  exact hw (Complex.ext (by simp; linarith) (by simp; linarith))

theorem shiftPair_shift_not_reversible (hk : k ≠ 0) (he : ε ≠ 0) (θ : Frequency d) :
    ¬ Reversible (angleShift θ (shiftPair k ε)) := by
  intro hr
  exact shiftPair_no_phase hk he (plane k (lift θ)) (Complex.exp_ne_zero _) (hr k)

theorem adjointPair_synth (k : Mode d) (B : HS) (z : Point d) :
    synth (adjointPair k B) z =
      plane k z • B - plane (-k) z • star (transHS B) := by
  unfold synth
  apply HasSum.tsum_eq
  refine ((hasSum_ite_eq k (plane k z • B)).sub
    (hasSum_ite_eq (-k) (plane (-k) z • star (transHS B)))).congr_fun ?_
  intro l
  simp only [adjointPair,smul_sub,smul_ite,smul_zero]
  congr 1 <;> split_ifs <;> first | rfl | subst l; rfl

/-- The reverse shift cannot cancel the leading entry of any column.
The assertion holds throughout the complex domain, including all real angles. -/
theorem shiftPair_synth_independent (k : Mode d) (he : ε ≠ 0) (z : Point d) :
    IndependentColumns (synth (shiftPair k ε) z) := by
  rw [shiftPair,adjointPair_synth]
  apply independent_of_subdiag
  · intro j
    simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      lp.star_apply,transHS_apply]
    rw [shiftHS_zero (show j ≠ j+1+1 by omega),mul_zero,star_zero,mul_zero,sub_zero]
    exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.ofReal_ne_zero.mpr he)
      (shiftHS_ne j))
  · intro i j h
    simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      lp.star_apply,transHS_apply]
    rw [shiftHS_zero (show j+1 ≠ i+1 by omega),shiftHS_zero (show i ≠ j+1+1 by omega)]
    simp

theorem shiftPair_synth_infinite_rank (k : Mode d) (he : ε ≠ 0) (z : Point d) :
    ¬ Module.Finite ℂ (LinearMap.range (mv (synth (shiftPair k ε) z)).toLinearMap) :=
  (shiftPair_synth_independent k he z).infinite_rank

/-- Arbitrarily small data with infinite rank at every angle and no reversible translate. -/
theorem shiftPair_exists (hk : k ≠ 0) (ρ : ℝ) (hM : 0 < M) :
    ∃ ε : ℝ, 0 < ε ∧ Wiener ρ (shiftPair k ε) ∧ Anti (shiftPair k ε) ∧
      size ρ (shiftPair k ε) ≤ M ∧ (∀ θ, ¬ Reversible (angleShift θ (shiftPair k ε))) ∧
      ∀ z, IndependentColumns (synth (shiftPair k ε) z) := by
  let ε := 3 * M / (8 * stripWeight ρ k)
  have hp : 0 < stripWeight ρ k := Real.exp_pos _
  have he : 0 < ε := by unfold ε; positivity
  exact ⟨ε,he,shiftPair_wiener k ε ρ,shiftPair_anti k ε,shiftPair_size_le hk
    (abs_of_pos he).le,shiftPair_shift_not_reversible hk he.ne',
    shiftPair_synth_independent k he.ne'⟩

end KAMDrift


end
end

/- KAMBlocks.Example -/
section

/-! A nonconstant periodic example.  The shift couples the two infinite
eigenspaces at infinitely many sites.  A constant rotation on coordinates
0 and 1 survives the nonlinear correction with its size controlled below. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {ρ ε : ℝ} {ω : Frequency 1} {B : HS} {H : Point 1 → HS}

/-- The two roots occur in the pattern 0,0,1,0,0,1,… . -/
def twoRoots (i : ℕ) : ℝ := if i % 3 = 2 then 1 else 0

def carrierScale (ρ ε : ℝ) := 3 * ε / (8 * stripWeight ρ (1 : Mode 1))

private def atom_Example (ε : ℝ) : HS := lp.single 2 (1,0) (ε : ℂ)

/-- The zero mode has entries (0,1)=ε and (1,0)=-ε. The nonzero modes
are a weighted unilateral shift and its negative adjoint. -/
def periodicForce (ρ ε : ℝ) : MatrixData 1 :=
  shiftPair 1 (carrierScale ρ ε) - adjointPair 0 (atom_Example ε)

private theorem scale_positive (ρ : ℝ) (hε : 0 < ε) : 0 < carrierScale ρ ε := by
  have hw : 0 < stripWeight ρ (1 : Mode 1) := Real.exp_pos _
  unfold carrierScale
  positivity

private theorem atom_miss {p : ℕ × ℕ} (h : p ≠ (1,0)) : atom_Example ε p = 0 :=
  lp.single_apply_ne _ _ _ h

private theorem atom_size (ρ : ℝ) (hε : 0 < ε) :
    size ρ (adjointPair (0 : Mode 1) (atom_Example ε)) ≤ 2*ε := by
  unfold size
  rw [tsum_eq_single (0 : Mode 1)]
  · simp only [adjointPair,neg_zero,if_true,stripWeight,length₁,Pi.zero_apply,
      Int.cast_zero,abs_zero,Finset.sum_const_zero,mul_zero,Real.exp_zero,one_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_star,transHS_norm,atom_Example,lp.norm_single (by norm_num : 0 < (2:ENNReal)),
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε,two_mul]
  · intro k hk
    simp [adjointPair,hk]

private theorem size_sub_bound {F G : MatrixData 1} (hf : Wiener ρ F) (hg : Wiener ρ G) :
    size ρ (F-G) ≤ size ρ F + size ρ G := by
  have h : encode hf - encode hg = encode (hf.sub hg) := by
    apply lp.ext
    funext k
    rw [lp.coeFn_sub]
    exact (smul_sub (stripWeight ρ k : ℂ) (F k) (G k)).symm
  have hn := norm_sub_le (encode hf) (encode hg)
  rwa [h,norm_encode,norm_encode,norm_encode] at hn

theorem periodicForce_small (ρ : ℝ) (hε : 0 < ε) :
    Wiener ρ (periodicForce ρ ε) ∧ Anti (periodicForce ρ ε) ∧
    size ρ (periodicForce ρ ε) ≤ 3*ε := by
  have h1 := shiftPair_wiener (1 : Mode 1) (carrierScale ρ ε) ρ
  have h2 := adjointPair_wiener (0 : Mode 1) (atom_Example ε) ρ
  refine ⟨h1.sub h2,?_,(size_sub_bound h1 h2).trans ?_⟩
  · intro k i j
    rw [periodicForce,Pi.sub_apply,Pi.sub_apply,lp.coeFn_sub,lp.coeFn_sub,
      Pi.sub_apply,Pi.sub_apply,star_sub,shiftPair_anti _ _ k i j,adjointPair_anti _ _ k i j]
    abel
  · have hs : size ρ (shiftPair 1 (carrierScale ρ ε)) ≤ ε :=
      shiftPair_size_le one_ne_zero (abs_of_pos (scale_positive ρ hε)).le
    linarith only [hs,atom_size ρ hε]

theorem periodicForce_entry (ρ ε : ℝ) : periodicForce ρ ε 0 (0,1) = (ε : ℂ) := by
  have h : (0:Mode 1) ≠ -1 := by simp
  simp only [periodicForce,Pi.sub_apply,shiftPair,adjointPair,neg_zero,h,zero_ne_one,
    if_false,if_true,sub_self,lp.coeFn_sub,lp.star_apply,transHS_apply,
    atom_miss (show (0,1) ≠ ((1,0):ℕ × ℕ) by decide)]
  rw [atom_Example,lp.single_apply_self]
  simp

private theorem synth_force (ρ ε : ℝ) (z : Point 1) :
    synth (periodicForce ρ ε) z = synth (shiftPair 1 (carrierScale ρ ε)) z -
      (atom_Example ε - star (transHS (atom_Example ε))) := by
  let w := |(z 0).im| + 1
  have hz : z ∈ strip 1 w := by
    intro i
    rw [Subsingleton.elim i 0]
    exact lt_add_one _
  rw [periodicForce,(shiftPair_wiener _ _ w).synth_sub (adjointPair_wiener _ _ w) hz,
    adjointPair_synth]
  simp [plane,phase_apply]


private theorem tail_entry (ρ ε : ℝ) (z : Point 1) (i j : ℕ) (h : 2 ≤ j) :
    synth (periodicForce ρ ε) z (i,j) = synth (shiftPair 1 (carrierScale ρ ε)) z (i,j) := by
  rw [synth_force,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_sub,Pi.sub_apply,
    lp.star_apply,transHS_apply,atom_miss (by simp; omega),atom_miss (by simp; omega)]
  simp

theorem periodicForce_rank (ρ : ℝ) (hε : 0 < ε) (z : Point 1) :
    ¬ Module.Finite ℂ (LinearMap.range (mv (synth (periodicForce ρ ε) z)).toLinearMap) := by
  let L := (mv (synth (periodicForce ρ ε) z)).toLinearMap
  let J := (mv (synth (shiftPair 1 (carrierScale ρ ε)) z)).toLinearMap
  let v := fun n : ℕ => (lp.single 2 (n+2) (1:ℂ) : V)
  have h : (fun n => L (v n)) = (fun n => J (v n)) := by
    funext n
    apply lp.ext
    funext i
    change mv _ (lp.single 2 (n+2) (1:ℂ)) i = mv _ (lp.single 2 (n+2) (1:ℂ)) i
    rw [mv_single,mv_single,tail_entry ρ ε z i (n+2) (by omega)]
  have hli : LinearIndependent ℂ (fun n => L (v n)) := by
    rw [h]
    exact (shiftPair_synth_independent 1 (scale_positive ρ hε).ne' z).comp
      (fun n => n+2) (by intro n m hnm; exact Nat.add_right_cancel hnm)
  intro hfin
  have hi : LinearIndependent ℂ (fun n : ℕ => L.rangeRestrict (v n)) :=
    LinearIndependent.of_comp L.range.subtype hli
  exact Infinite.not_finite hi.finite

theorem periodicForce_cross (ρ : ℝ) (hε : 0 < ε) (z : Point 1) (m : ℕ) :
    twoRoots (3*m+2) ≠ twoRoots (3*m+1) ∧
      synth (periodicForce ρ ε) z (3*m+2,3*m+1) =
        plane 1 z * ((carrierScale ρ ε : ℂ) * shiftHS (3*m+2,3*m+1)) ∧
      synth (periodicForce ρ ε) z (3*m+2,3*m+1) ≠ 0 := by
  have he : synth (periodicForce ρ ε) z (3*m+2,3*m+1) =
      plane 1 z * ((carrierScale ρ ε : ℂ) * shiftHS (3*m+2,3*m+1)) := by
    rw [synth_force,shiftPair,adjointPair_synth]
    simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      lp.star_apply,transHS_apply]
    rw [shiftHS_zero (show 3*m+1 ≠ 3*m+2+1 by omega),
      atom_miss (show (3*m+2,3*m+1) ≠ ((1,0):ℕ × ℕ) by simp),
      atom_miss (show (3*m+1,3*m+2) ≠ ((1,0):ℕ × ℕ) by simp)]
    simp
  refine ⟨?_,he,?_⟩
  · rw [twoRoots,twoRoots,if_pos (by omega),if_neg (by omega)]
    norm_num
  · rw [he]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (scale_positive ρ hε).ne') (shiftHS_ne (3*m+1)))

theorem periodicForce_changes (ρ : ℝ) (hε : 0 < ε) :
    synth (periodicForce ρ ε) (lift 0) ≠
      synth (periodicForce ρ ε) (lift (fun _ => Real.pi)) := by
  intro eq
  have a := periodicForce_cross ρ hε (lift 0) 0
  have b := periodicForce_cross ρ hε (lift (fun _ => Real.pi)) 0
  have h0 : plane (1 : Mode 1) (lift 0) = 1 := by simp [plane,phase_apply,lift]
  have hπ : plane (1 : Mode 1) (lift (fun _ => Real.pi)) = -1 := by
    simp [plane,phase_apply,lift]
    rw [mul_comm,Complex.exp_pi_mul_I]
  have H := a.2.1
  rw [h0,one_mul,eq,b.2.1,hπ,neg_one_mul] at H
  apply a.2.2
  rw [a.2.1,h0,one_mul]
  exact neg_eq_self.mp H


theorem periodicForce_retained (hε : 0 < ε) (hu : ε ≤ 1/200)
    (h : ExactForm ω twoRoots (periodicForce ρ ε) ρ (3*ε) 1 B H) :
    ‖B (0,1) - (ε : ℂ)‖ ≤ 81*ε^2 ∧ ε/2 < ‖B (0,1)‖ ∧ B (0,1) ≠ 0 := by
  have he := (small_coord (B - block (diff twoRoots) (periodicForce ρ ε)) (0,1)).trans h.expansion
  rw [lp.coeFn_sub,Pi.sub_apply,block_apply,if_pos (show diff twoRoots (0,1) = 0 by
    norm_num [diff,twoRoots]),periodicForce_entry,inv_one] at he
  have hb : ε/2 < ‖B (0,1)‖ := by
    have hn := norm_le_norm_sub_add (ε : ℂ) (B (0,1))
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε,norm_sub_rev] at hn
    nlinarith [mul_le_mul_of_nonneg_right hu hε.le]
  exact ⟨by linarith only [he],hb,norm_pos_iff.mp (lt_trans (by positivity) hb)⟩

/-- A genuinely periodic infinite-rank system, whose two infinite eigenspaces
are coupled at infinitely many sites, reduces to a nonscalar block. -/
theorem periodic_example (hw : 2 ≤ |ω 0|) (hr : 0 < ρ)
    (hε : 0 < ε) (hu : ε ≤ 1/200) :
    (∀ z, ¬ Module.Finite ℂ (LinearMap.range (mv (synth (periodicForce ρ ε) z)).toLinearMap)) ∧
    (synth (periodicForce ρ ε) (lift 0) ≠
      synth (periodicForce ρ ε) (lift (fun _ => Real.pi))) ∧
    (∀ z m, twoRoots (3*m+2) ≠ twoRoots (3*m+1) ∧
      synth (periodicForce ρ ε) z (3*m+2,3*m+1) ≠ 0) ∧
    (∃ B H, ExactForm ω twoRoots (periodicForce ρ ε) ρ (3*ε) 1 B H ∧
      twoRoots 0 = twoRoots 1 ∧ ε/2 < ‖B (0,1)‖ ∧ B (0,1) ≠ 0) := by
  have hp : Separated 1 (diff twoRoots) := by
    intro p
    unfold diff twoRoots
    split_ifs <;> norm_num
  have hd : ∀ i j, |twoRoots i - twoRoots j| ≤ 1 := by
    intro i j
    unfold twoRoots
    split_ifs <;> norm_num
  obtain ⟨hf,ha,hm⟩ := periodicForce_small ρ hε
  obtain ⟨B,H,h⟩ := periodic_reduction hp zero_lt_one hd
    (show 1+1 ≤ |ω 0| by linarith) hr hf ha hm (by linarith)
  exact ⟨periodicForce_rank ρ hε,periodicForce_changes ρ hε,
    fun z m => ⟨(periodicForce_cross ρ hε z m).1,(periodicForce_cross ρ hε z m).2.2⟩,
    B,H,h,by norm_num [twoRoots],(periodicForce_retained hε hu h).2⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.Scale -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

/-- Norms and widths are prescribed before constructing any of the steps. -/
structure Ladder (ρ γ τ M : ℝ) where
  width : ℕ → ℝ
  cutAt : ℕ → ℝ
  cap : ℕ → ℝ
  hr : 0 < ρ
  hg : 0 < γ
  start : width 0 = ρ
  first : cap 0 = M
  room : ∀ n, ρ/2 < width n
  drop : ∀ n, width (n+1) < width n
  nn : ∀ n, 0 ≤ cutAt n
  cofinal : Tendsto cutAt atTop atTop
  pos : ∀ n, 0 ≤ cap n
  next : ∀ n, 4*Real.exp (-(width n-width (n+1))*cutAt n)*cap n ≤ cap (n+1)
  sums : Summable cap
  total : ∑' n, cap n ≤ 2*M
  ratio : ∀ n, (γ/(1+cutAt n)^τ)⁻¹*cap n = (γ/(1+cutAt 0)^τ)⁻¹*M*(1/2:ℝ)^n
  small : (γ/(1+cutAt 0)^τ)⁻¹*M ≤ 1/2048

namespace Ladder

def startCut (ρ τ : ℝ) := 32*(4:ℝ)^τ/ρ
def threshold (ρ τ : ℝ) := (1+(startCut ρ τ))^τ
def cost (ρ γ τ M : ℝ) := threshold ρ τ * M / γ

theorem start_pos (hr : 0 < ρ) (τ : ℝ) : 0 < startCut ρ τ := by
  unfold startCut; positivity

theorem threshold_pos (hr : 0 < ρ) (τ : ℝ) : 0 < threshold ρ τ :=
  Real.rpow_pos_of_pos (add_pos zero_lt_one (start_pos hr τ)) _

private theorem geomSum : (∑' n : ℕ, (1/2:ℝ)^n) = 2 := by
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num

theorem build_mono (hr : 0 < ρ) (hg : 0 < γ) (ht : 0 ≤ τ) (hm : 0 ≤ M)
    (hM : cost ρ γ τ M ≤ 1/2048) :
    ∃ p : Ladder ρ γ τ M, p.cutAt 0 = startCut ρ τ ∧ Monotone p.cutAt := by
  let K := startCut ρ τ
  let J := (4:ℝ)^τ
  let w := fun n : ℕ => ρ/2 + ρ/2*(1/2:ℝ)^n
  let N := fun n : ℕ => (1+K)*4^n-1
  let b := fun n : ℕ => M*(1/2:ℝ)^n/J^n
  have hk : 0 < K := start_pos hr τ
  have hj : 1 ≤ J := Real.one_le_rpow (by norm_num) ht
  have hj' : 0 < J := by linarith
  have hn0 : N 0 = K := by simp [N]
  have hN (n : ℕ) : K*4^n ≤ N n := by
    unfold N
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=n)]
  have hd (n : ℕ) : w n - w (n+1) = ρ/4*(1/2:ℝ)^n := by
    simp only [w,pow_succ]; ring
  have hb (n : ℕ) : 0 ≤ b n := by unfold b; positivity
  have hu (n : ℕ) : b n ≤ M*(1/2:ℝ)^n :=
    div_le_self (by positivity) (one_le_pow₀ hj)
  have sum := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left M
  have sm : Summable b := sum.of_nonneg_of_le hb hu
  have h0 : (γ/(1+N 0)^τ)⁻¹*M ≤ 1/2048 := by
    rw [hn0,inv_div,div_mul_eq_mul_div]
    exact hM
  refine ⟨⟨w,N,b,hr,hg,by simp [w],by simp [b],fun n =>
    lt_add_of_pos_right _ (by positivity),fun n => sub_pos.mp ((hd n).symm ▸
      (show 0 < ρ/4*(1/2:ℝ)^n by positivity)), fun n => (by positivity : 0 ≤ K*4^n).trans
      (hN n),?_,hb,?_,sm,?_,?_,h0⟩,hn0,?_⟩
  · exact tendsto_atTop_mono hN ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ)<4)).const_mul_atTop hk)
  · intro n
    have he : 8*J ≤ (w n-w (n+1))*N n := by
      rw [hd]
      apply le_trans _ (mul_le_mul_of_nonneg_left (hN n) (by positivity :
        0 ≤ ρ/4*(1/2:ℝ)^n))
      rw [show ρ/4*(1/2:ℝ)^n*(K*4^n) = 8*J*2^n by
        have hh : (1/2:ℝ)^n*4^n = 2^n := by rw [← mul_pow]; norm_num
        rw [← hh]
        change ρ/4*(1/2:ℝ)^n*(32*J/ρ*4^n) = _
        field_simp; ring]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    rw [neg_mul,Real.exp_neg]
    rw [← one_div (Real.exp _)]
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (by positivity : 0 < 8*J)
        (he.trans (by linarith [Real.add_one_le_exp ((w n-w (n+1))*N n)])))
        (by norm_num : (0:ℝ) ≤ 4)) (hb n)) _ 
    unfold b
    rw [pow_succ,pow_succ]
    field_simp
    ring_nf
    exact le_rfl
  · apply (sm.tsum_le_tsum hu sum).trans_eq
    rw [tsum_mul_left,geomSum,mul_comm]
  · intro n
    have hh : (1+N n)^τ = (1+K)^τ * J^n := by
      rw [show 1+N n = (1+K)*4^n by unfold N; ring,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4),mul_comm (n:ℝ),
        Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)]
    rw [hh,hn0,inv_div,inv_div]
    unfold b
    field_simp

  · exact fun i j hij => sub_le_sub (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hij)
        (by positivity : 0 ≤ 1+K)) (le_refl 1)

theorem build (hr : 0 < ρ) (hg : 0 < γ) (ht : 0 ≤ τ) (hm : 0 ≤ M)
    (hM : cost ρ γ τ M ≤ 1/2048) :
    ∃ p : Ladder ρ γ τ M, p.cutAt 0 = startCut ρ τ := by
  obtain ⟨p,h,_⟩ := build_mono hr hg ht hm hM
  exact ⟨p,h⟩

variable (p : Ladder ρ γ τ M)

def gap (n : ℕ) := γ/(1+p.cutAt n)^τ
def fee (n : ℕ) := (p.gap n)⁻¹*p.cap n
theorem gap_pos (n : ℕ) : 0 < p.gap n :=
  div_pos p.hg (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (p.nn n)) _)
theorem fee_nn (n : ℕ) : 0 ≤ p.fee n :=
  mul_nonneg (inv_nonneg.mpr (p.gap_pos n).le) (p.pos n)
theorem fee_eq (n : ℕ) : p.fee n = p.fee 0 * (1/2:ℝ)^n := by
  rw [fee,gap,p.ratio,fee,gap,p.first]
theorem fee_bound (n : ℕ) : p.fee n ≤ 1/2048 := by
  rw [p.fee_eq]
  exact (mul_le_of_le_one_right (p.fee_nn 0)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (by rw [fee,gap,p.first];exact p.small)
theorem fee_sum : Summable p.fee := by
  rw [show p.fee = fun n => p.fee 0*(1/2:ℝ)^n from funext p.fee_eq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
theorem fee_total : ∑' n, p.fee n = p.fee 0*2 := by
  conv_lhs => rw [show p.fee = fun n => p.fee 0*(1/2:ℝ)^n from funext p.fee_eq]
  rw [tsum_mul_left,geomSum]
theorem width_pos (n : ℕ) : 0 < p.width n := (half_pos p.hr).trans (p.room n)
theorem initial_cost (h : p.cutAt 0 = startCut ρ τ) : p.fee 0 = cost ρ γ τ M := by
  rw [fee,gap,h,p.first,inv_div,div_mul_eq_mul_div]; rfl

end Ladder
end KAMDrift.MatrixNF

end
end

/- KAMIter.Links -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

def Carries (ω : Frequency d) (a : ℕ → ℝ) (r : ℝ) (P : Point d → HS)
    (T : Point d → V →L[ℂ] V) (Z : Point d → HS) : Prop :=
  ∀ z ∈ strip d r, ∀ u E : ℝ → V, Forced ω a Z z u E →
    Forced ω a P z (fun t => T (path ω z t) (u t)) (fun t => T (path ω z t) (E t))

theorem Carries.step {U : Point d → HS} {c : ℝ} (h : Carries ω a r P T Z)
    (j : Change ω a Z H U r c) (hz : ContinuousOn Z (strip d r))
    (hu : ContinuousOn U (strip d r)) :
    Carries ω a r P (fun z => T z * (1 + mv (H z))) U :=
  fun _ ht _ _ he => h _ ht _ _ (j.forced hz hu ht he)

theorem Carries.subtract (h : Carries ω a r P T Z) {D : Point d → HS}
    (hc : ContinuousOn D (strip d r))
    (he : ∀ z ∈ strip d r, ∀ x, T z (mv (D z) x) = mv C (T z x)) :
    Carries ω a r (fun z => P z - C) T (fun z => Z z - D z) := by
  intro z hz u E hv
  let e := fun t => E t - mv (D (path ω z t)) (u t)
  have h1 : Forced ω a Z z u e := by
    refine ⟨hv.cont,hv.source.sub ((mv.continuous.comp
      (hc.comp_continuous (path_cont _ _) (path_mem hz ω))).clm_apply hv.cont),fun t i => ?_⟩
    have h2 := hv.deriv t i
    simp only [map_sub,sub_apply] at h2
    unfold e
    rw [show ∀ x y w : V, x+(y-w)=x-w+y by intros; abel]
    exact h2
  have h2 := h z hz u e h1
  have eq : (fun t => T (path ω z t) (E t)) =
      (fun t => T (path ω z t) (e t)) + fun t => mv C (T (path ω z t) (u t)) := by
    funext t
    simp only [Pi.add_apply,e,map_sub,he _ (path_mem hz ω t),sub_add_cancel]
  refine ⟨h2.cont,?_,fun t i => ?_⟩
  · rw [eq]
    exact h2.source.add ((mv C).continuous.comp h2.cont)
  have h3 := h2.deriv t i
  simp only [e,map_sub,he _ (path_mem hz ω t)] at h3
  simp only [map_sub,sub_apply]
  rw [show ∀ x y w : V, x-w+y=x+(y-w) by intros; abel]
  exact h3

structure Kept (a : ℕ → ℝ) (C : HS) : Prop where
  off : ∀ i j, a i ≠ a j → C (i,j) = 0
  skew : ∀ i j, star (C (j,i)) = -C (i,j)

theorem Kept.zero (a : ℕ → ℝ) : Kept a 0 :=
  ⟨fun _ _ _ => rfl,fun _ _ => by simp⟩

theorem Kept.add (h : Kept a A) (j : Kept a B) : Kept a (A+B) := by
  constructor
  · intro i k ne
    change A (i,k) + B (i,k) = 0
    rw [h.off i k ne,j.off i k ne,zero_add]
  intro i k
  change star (A (k,i) + B (k,i)) = -(A (i,k) + B (i,k))
  rw [star_add,h.skew,j.skew,neg_add]

theorem Kept.limit {U : ℕ → HS} (h : ∀ n, Kept a (U n)) (hc : Tendsto U atTop (𝓝 B)) :
    Kept a B := by
  have ht (i j : ℕ) : Tendsto (fun n => U n (i,j)) atTop (𝓝 (B (i,j))) :=
    (atSite (i,j)).continuous.continuousAt.tendsto.comp hc
  exact ⟨fun i j he => tendsto_nhds_unique (ht i j)
    (tendsto_const_nhds.congr (fun n => ((h n).off _ _ he).symm)),
    fun i j => tendsto_nhds_unique (ht j i).star
      ((ht i j).neg.congr (fun n => ((h n).skew i j).symm))⟩

end KAMDrift.MatrixNF

end
end

/- KAMIter.Limit -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}
open Cay
variable {A B C : HS} {P Z H : Point d → HS} {T : Point d → V →L[ℂ] V}

variable {U : ℕ → HS} {Y : ℕ → Point d → HS} {p : Ladder ρ γ τ M}

theorem block_converges (hk : ∀ n, Kept a (U n)) (hi : U 0 = 0)
    (hj : ∀ n, ‖U (n+1) - U n‖ ≤ 2*p.cap n) :
    ∃ B : HS, Tendsto U atTop (𝓝 B) ∧ Kept a B ∧ ‖B‖ ≤ 4*M := by
  have he (n : ℕ) : dist (U n) (U n.succ) ≤ 2*p.cap n := by
    rw [dist_comm,dist_eq_norm]; exact hj n
  have h := p.sums.mul_left 2
  obtain ⟨B,hB⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (h.of_nonneg_of_le (fun _ => dist_nonneg) he))
  refine ⟨B,hB,Kept.limit hk hB,?_⟩
  have hb := dist_le_tsum_of_dist_le_of_tendsto _ he h hB 0
  simp only [hi,dist_zero_left,zero_add,tsum_mul_left] at hb
  linarith [p.total]

theorem Carries.approx (j : Carries ω a r (fun y => P y - A) T Z)
    (hZ : ContinuousOn Z (strip d r)) (hk : Kept a B)
    (hz : z ∈ strip d r) (w : V) (D : HS) :
    Forced ω a (fun y => P y - D) z (fun t => T (path ω z t) (basisFlow a B w t))
      (fun t => T (path ω z t) (mv (B - Z (path ω z t)) (basisFlow a B w t)) +
        mv (D-A) (T (path ω z t) (basisFlow a B w t))) := by
  have hv := basis_solution hk.off ω z w
  have hu : Forced ω a Z z (basisFlow a B w)
      (fun t => mv (B - Z (path ω z t)) (basisFlow a B w t)) := by
    refine ⟨hv.1,(mv.continuous.comp (continuous_const.sub (hZ.comp_continuous
      (path_cont _ _) (path_mem hz ω)))).clm_apply hv.1,fun t i => ?_⟩
    simp only [map_sub,sub_apply,add_sub_cancel]
    exact hv.2 t i
  have H := j z hz _ _ hu
  refine ⟨H.cont,H.source.add ((mv (D-A)).continuous.comp H.cont),fun t i => ?_⟩
  have he := H.deriv t i
  simp only [map_sub,sub_apply] at he ⊢
  rw [show ∀ x y z u : V, x-y+(z+(y-u))=x-u+z by intros; abel]
  exact he

theorem block_wave_limit (hG : TendstoUniformlyOn (chain Y) T atTop (strip d r))
    (hk : Kept a B) (hz : z ∈ strip d r) (ω : Frequency d) (w : V) :
    TendstoUniformly (fun n t => chain Y n (path ω z t) (basisFlow a B w t))
      (fun t => T (path ω z t) (basisFlow a B w t)) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hG (ε/(‖w‖+1)) (by positivity)]
    with n hn t
  rw [dist_eq_norm,← sub_apply]
  apply lt_of_le_of_lt (ContinuousLinearMap.le_opNorm _ _)
  rw [basis_norm hk.skew,← dist_eq_norm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    dist_nonneg) ((lt_div_iff₀ (by positivity : 0 < ‖w‖+1)).mp (hn _ (path_mem hz ω t)))

theorem carried_limit {D : ℕ → HS} {Rₙ : ℕ → MatrixData d}
    (hf : Wiener ρ F) (hr : 0 < ρ) (hk : Kept a B)
    (hU : Tendsto U atTop (𝓝 A)) (hD : Tendsto D atTop (𝓝 B))
    (hR : ∀ n, Wiener (p.width n) (Rₙ n))
    (hs : ∀ n, size (p.width n) (Rₙ n) ≤ p.cap n)
    (h : ∀ n, Carries ω a (ρ/2) (fun y => synth F y - U n) (chain Y n)
      (fun y => D n + synth (Rₙ n) y))
    (hg : TendstoUniformlyOn (chain Y) T atTop (strip d (ρ/2)))
    (hc : ∀ z ∈ strip d (ρ/2), ‖T z - 1‖ ≤ 1/2)
    (hz : z ∈ strip d (ρ/2)) (w : V) :
    IsTrajectory ω a (fun y => synth F y - A) z
      (fun t => T (path ω z t) (basisFlow a B w t)) := by
  have h0 : ∀ y ∈ strip d (ρ/2), ‖synth F y - A‖ ≤ size ρ F + ‖A‖ :=
    fun _ hv => (norm_sub_le _ _).trans (add_le_add (hf.norm_synth
      (mem_larger hv (half_lt_self hr).le)) le_rfl)
  apply forced_limit ((wiener_cont hf (half_lt_self hr)).sub continuousOn_const)
    h0 hz (fun n => (h n).approx (continuousOn_const.add (wiener_cont (hR n) (p.room n)))
      hk hz w A) (block_wave_limit hg hk hz ω w)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have h1 : Tendsto (fun n => ‖B-D n‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=B)).sub hD).norm
  have h2 : Tendsto (fun n => ‖A-U n‖) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=A)).sub hU).norm
  have h3 : Tendsto (fun n => 2*((‖B-D n‖+p.cap n)*‖w‖) + ‖A-U n‖*(2*‖w‖))
      atTop (𝓝 0) := by
    simpa using ((((h1.add p.sums.tendsto_atTop_zero).mul_const ‖w‖).const_mul 2).add
      (h2.mul_const (2*‖w‖)))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg (1/2) (by norm_num),
    h3.eventually (gt_mem_nhds hε)] with n hn hε' t
  have hy := path_mem hz ω t
  have hb : ‖chain Y n (path ω z t)‖ ≤ 2 := by
    have h1 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
      intro v
      rw [one_apply_eq_self,one_mul]
    have h2 := hn _ hy
    rw [dist_comm,dist_eq_norm] at h2
    linarith [norm_le_norm_sub_add (chain Y n (path ω z t)) (T (path ω z t)),
      norm_le_norm_sub_add (T (path ω z t)) (1 : V →L[ℂ] V), hc _ hy]
  have h4 : ‖B-(D n + synth (Rₙ n) (path ω z t))‖ ≤ ‖B-D n‖+p.cap n := by
    rw [← sub_sub]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl
      (((hR n).norm_synth (mem_larger hy (p.room n).le)).trans (hs n)))
  have hv (x : V) : ‖chain Y n (path ω z t) x‖ ≤ 2*‖x‖ :=
    ((chain Y n _).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [Pi.zero_apply,dist_zero_left]
  apply lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add (hv _) (mv_bound _ _))) _
  apply lt_of_le_of_lt _ hε'
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ zero_le_two
    exact (mv_bound _ _).trans (mul_le_mul h4 (basis_norm hk.skew _ _ _).le
      (norm_nonneg _) ((norm_nonneg _).trans h4))
  · exact mul_le_mul_of_nonneg_left ((hv _).trans_eq
      (by rw [basis_norm hk.skew])) (norm_nonneg _)

end KAMDrift.MatrixNF

end
end
