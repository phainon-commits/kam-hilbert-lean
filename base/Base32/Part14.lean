import Base32.Part13

/- KAMAuto.Step -/
section

/-! Quantitative variation of a genuine nonlinear moving step when the
current drift is diagonal. Only the original spectral partition must agree
at both parameters. -/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ s M g N D V : ℝ} {F R F' R' : MatrixData d}
variable {B C B' C' : HS} {H H' : Point d → HS}

structure TraceStep (g N : ℝ) (ω : Frequency d) (a : ℕ → ℝ)
    (B : HS) (F : MatrixData d) (ρ s M : ℝ) (C : HS) (H : Point d → HS)
    (R : MatrixData d) : Prop where
  gap : ShiftGap g N ω a (retuneBlock a B)
  trace : RawStep gap.inverse g N ω a B F ρ s M C H R

theorem TraceStep.step (t : TraceStep g N ω a B F ρ s M C H R) :
    Moving ω a B F ρ s M g N C H R := t.trace.step

theorem traced_step (h : ShiftGap g N ω a (retuneBlock a B))
    (hoff : ∀ i j, i ≠ j → B (i,j) = 0) (hsk : ∀ i j, star (B (j,i)) = -B (i,j))
    (hs : 0 < s) (hw : s < ρ) (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M)
    (hsmall : g⁻¹*M ≤ 1/32) : ∃ C H R, TraceStep g N ω a B F ρ s M C H R := by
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
  suffices ∃ C H R, RawStep h.inverse g N ω a B F ρ s M C H R by
    obtain ⟨C,H,R,hr⟩ := this
    exact ⟨C,H,R,h,hr⟩
  refine raw_step h.inverse_bound h.inverse_skew ?_ h.pos hs hw hf ha hm hsmall
  rintro x k ⟨i,j⟩
  rw [← h.recover x k (i,j),hc]
  simp only [symbol,retuneBlock,diff,Complex.ofReal_add,Complex.ofReal_sub]
  ring

theorem TraceStep.compare (t : TraceStep g N ω a B F ρ s M C H R)
    (t' : TraceStep g N ν a' B' F' ρ s M C' H' R')
    (mask : ∀ i j, a i = a j ↔ a' i = a' j) (hsmall : g⁻¹*M ≤ 1/32)
    (hv : size ρ (F-F') ≤ V) (hu : ∀ i, |retuneBlock a B i - retuneBlock a' B' i| ≤ D) :
    let L := (g⁻¹)^2*(N*‖ω-ν‖ + 2*D)
    let q := Real.exp (-(ρ-s)*N)
    ‖C-C'‖ ≤ moveE M V L ∧ size s (R-R') ≤ 2*q*moveE M V L + 12*q*M*moveX g M V L :=
  t.trace.compare t'.trace mask hsmall hv (t.gap.inverse_lip t'.gap mask hu)

theorem TraceStep.gauge_lip (t : TraceStep g N ω a B F ρ s M C H R)
    (t' : TraceStep g N ν a' B' F' ρ s M C' H' R')
    (mask : ∀ i j, a i = a j ↔ a' i = a' j) (hsmall : g⁻¹*M ≤ 1/32)
    (hv : size ρ (F-F') ≤ V) (hu : ∀ i, |retuneBlock a B i - retuneBlock a' B' i| ≤ D) :
    let L := (g⁻¹)^2*(N*‖ω-ν‖ + 2*D)
    ∀ z ∈ strip d ρ, ‖H z-H' z‖ ≤ 4*moveX g M V L :=
  (t.trace.variation t'.trace mask hsmall hv (t.gap.inverse_lip t'.gap mask hu)).2.2

end KAMDrift.MatrixNF

end
end

/- KAMAuto.Simple -/
section

/-! On the simple spectrum each retained matrix is diagonal. Read only
its actual diagonal entries, without the artificial eigenvalue introduced
by padding every one-dimensional block with zeros. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

def diag18 (i : ℕ) (B : HS) := -(B (i,i)).im

theorem diag_reading : Reading diag18 := by
  constructor
  · intro i B
    rw [diag18,abs_neg]
    exact (Complex.abs_im_le_norm _).trans (small_coord B _)
  intro i B C
  rw [diag18,diag18,neg_sub_neg,abs_sub_comm]
  simpa only [lp.coeFn_sub,Pi.sub_apply,Complex.sub_im] using
    (Complex.abs_im_le_norm _).trans (small_coord (B-C) (i,i))

theorem retune_lip {B C : HS} (a a' : ℕ → ℝ) (i : ℕ) :
    |retuneBlock a B i - retuneBlock a' C i| ≤ |a i - a' i| + ‖B-C‖ := by
  change |a i + diag18 i B - (a' i + diag18 i C)| ≤ _
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (diag_reading.lip _ _ _))

def simple18 (p : Ladder ρ γ τ M) (A : Frequency d → ℕ → ℝ) : Select18 d :=
  fun n x B L => ∃ h : ShiftGap (p.gap n) (p.cutAt n) x (A x) (retuneBlock (A x) B),
    L = h.inverse

theorem simple_stable (p : Ladder ρ γ τ M) (h : Seed18 Ω A f ρ M r) :
    Stable18 p Ω (simple18 p A) := by
  rintro n x hx y hy B C L L' ⟨l,rfl⟩ ⟨l',rfl⟩ hb
  refine l.inverse_lip l' (h.mask hx hy id) (fun i => ?_)
  exact (retune_lip _ _ i).trans ((add_le_add (h.slow x hx y hy i) hb).trans_eq (by ring))

abbrev SimplePrefix (p : Ladder ρ γ τ M) (A : Frequency d → ℕ → ℝ)
    (f : Frequency d → MatrixData d) (x : Frequency d) :=
  Prefix18 (simple18 p A) p x (A x) (f x)

def First18 (p : Ladder ρ γ τ M) (A : Frequency d → ℕ → ℝ)
    (f : Frequency d → MatrixData d) (x : Frequency d) :=
  ∀ n u, SimplePrefix p A f x n u → ∀ k, k ≠ 0 → Enters p n k →
    ∀ i j, 3*γ ≤ |mode k x + diff (retuneBlock (A x) u.target) (i,j)| * length₁ k^τ

theorem First18.persist (s : AutoSize ρ γ τ M r) (hp : Paced p r) (ha : Near (A ω))
    (h : First18 p A f ω) {u : Round p ω (A ω) (f ω) n} (hu : SimplePrefix p A f ω n u) :
    ShiftGap (p.margin n) (p.cutAt n) ω (A ω) (retuneBlock (A ω) u.target) := by
  have fresh (m v) (hv : SimplePrefix p A f ω m v)
      (k : Mode d) (hk : k ≠ 0) (he : Enters p m k) (i j : ℕ) :
      p.margin m ≤ |mode k ω + diff (retuneBlock (A ω) v.target) (i,j)| := by
    apply (p.margin_bounds m).2.trans
    rw [Ladder.gap,← mul_div_assoc]
    have hd : 0 < (1+p.cutAt m)^τ :=
      Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (p.nn m)) _
    apply (div_le_iff₀ hd).mpr
    exact (h m v hv k hk he i j).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (he.1.trans (by linarith)) s.exponent) (abs_nonneg _))
  induction hu with
  | start hf hx hm =>
    refine ⟨p.margin_pos 0,p.nn 0,?_⟩
    intro k hk i j hij
    by_cases hz : k = 0
    · subst k
      have sep := ha.separated (by linarith [s.gap] : 3*γ ≤ 2) (i,j)
        (sub_ne_zero.mpr (hij.resolve_left (not_not.mpr rfl)))
      simpa [mode,initial,retuneBlock,diff] using (p.margin_le s.exponent 0).trans sep
    exact fresh 0 _ (.start hf hx hm) k hz ⟨hk,fun _ hl => (Nat.not_lt_zero _ hl).elim⟩ i j
  | @next m v w old t ih =>
    have ht : SimplePrefix p A f ω (m+1) w := old.next t
    obtain ⟨_,_,_,_,_,_,_,hop⟩ := t
    have hd (i : ℕ) : |retuneBlock (A ω) v.target i - retuneBlock (A ω) w.target i| ≤
        2*p.cap m := by
      apply (retune_lip _ _ _).trans
      rw [sub_self,abs_zero,zero_add,norm_sub_rev]
      exact hop.right
    have prior := ih.move (ν:=ω) hd (p.margin_pos (m+1)) (by
      rw [sub_self,norm_zero,mul_zero]
      linarith [p.margin_step s.exponent hp.mono m,p.pos m])
    refine ⟨p.margin_pos _,p.nn _,?_⟩
    intro k hk i j hij
    rcases le_or_gt (length₁ k) (p.cutAt m) with hold|hn
    · exact prior.gap k hold i j hij
    have hnz : k ≠ 0 := by
      intro he
      subst k
      simp [length₁] at hn
      exact (not_lt.mpr (p.nn _)) hn
    exact fresh _ _ ht k hnz ⟨hk,fun l hl =>
      (hp.mono (Nat.le_of_lt_succ hl)).trans_lt hn⟩ i j

theorem First18.next (s : AutoSize ρ γ τ M r) (hp : Paced p r) (ha : Near (A ω))
    (h : First18 p A f ω) {u : Round p ω (A ω) (f ω) n} (hu : SimplePrefix p A f ω n u) :
    ∃ v, Transition18 (simple18 p A) u v := by
  have hd := h.persist s hp ha hu
  have hl : p.gap n ≤ p.margin n := by linarith [(p.margin_bounds n).1,p.gap_pos n]
  have h' : ShiftGap (p.gap n) (p.cutAt n) ω (A ω) (retuneBlock (A ω) u.target) :=
    ⟨p.gap_pos _,p.nn _,fun k hk i j he => hl.trans (hd.gap k hk i j he)⟩
  obtain ⟨C,H,R,t⟩ := traced_step h' (fun i j hij => u.right.off i j (ha.no_collision.ne hij))
    u.right.skew (p.width_pos _) (p.drop n) u.hw u.ha u.hm ((p.fee_bound n).trans (by norm_num))
  exact record_move u (G:=simple18 p A) ⟨t.gap,rfl⟩ t.trace

end KAMDrift.MatrixNF

end
end

/- KAMAuto.Small -/
section

/-! A positive mass threshold, with the dependence on the Diophantine
constant factored out. Rescaling by δ gives a quadratic budget in δ. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory

variable {ρ τ γ M δ ε : ℝ}

/-- Both restrictions on the initial fee enter the denominator. -/
def sizeConst18 (ρ τ : ℝ) :=
  1 / ((1+Ladder.autoCut ρ τ)^τ * max 2048 (Real.sqrt (32768*(Ladder.autoCut ρ τ+1))))

theorem sizeConst18_pos (hr : 0 < ρ) (τ : ℝ) : 0 < sizeConst18 ρ τ := by
  have hk := Ladder.autoCut_pos hr τ
  unfold sizeConst18
  positivity

theorem AutoSize.scaled (hr : 0 < ρ) (ht : 0 ≤ τ) (hg : 0 < γ) (hγ : γ ≤ 1/3)
    (hm : 0 ≤ M) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hs : M ≤ sizeConst18 ρ τ * γ * δ) :
    AutoSize ρ γ τ M (δ^2/1024) := by
  let K := Ladder.autoCut ρ τ
  let C := (1+K)^τ
  let L := max 2048 (Real.sqrt (32768*(K+1)))
  let A := Ladder.autoCost ρ γ τ M
  have hk : 0 < K := Ladder.autoCut_pos hr τ
  have hc : 0 < C := by unfold C; positivity
  have hl : 2048 ≤ L := le_max_left _ _
  have hp : 0 < L := by linarith only [hl]
  have ha : 0 ≤ A := by change 0 ≤ C*M/γ; positivity
  have he : A*L ≤ δ := by
    change C*M/γ*L ≤ δ
    rw [div_mul_eq_mul_div,div_le_iff₀ hg]
    have h := mul_le_mul_of_nonneg_left hs (mul_pos hc hp).le
    change C*L*M ≤ C*L*(1/(C*L)*γ*δ) at h
    rw [show C*L*(1/(C*L)*γ*δ) = δ*γ by field_simp] at h
    linarith only [h]
  have hcost : A ≤ 1/2048 := by
    linarith only [mul_le_mul_of_nonneg_left hl ha,he,hd']
  have hsq : 32768*(K+1) ≤ L^2 := by
    have hl' : Real.sqrt (32768*(K+1)) ≤ L := le_max_right _ _
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl' 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hb : A^2*(K+1) ≤ δ^2/1024/32 := by
    linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg A),
      pow_le_pow_left₀ (mul_nonneg ha hp.le) he 2]
  exact ⟨hr,hg,hγ,ht,hm,hcost,hb,by positivity,by
    linarith only [pow_le_pow_left₀ hd hd' 2]⟩

theorem AutoSize.linear (hr : 0 < ρ) (ht : 0 ≤ τ) (hg : 0 < γ) (hγ : γ ≤ 1/3)
    (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ τ * γ) :
    AutoSize ρ γ τ M (1/1024) := by
  simpa only [one_pow] using
    AutoSize.scaled hr ht hg hγ hm zero_le_one le_rfl (by rwa [mul_one])

namespace TwoAngles

def maxGap18 (τ : ℝ) := (3+3*pairCost 1 1 τ)⁻¹

theorem maxGap18_pos (τ : ℝ) : 0 < maxGap18 τ := by
  have hc := pairCost_nonneg 1 zero_le_one τ
  unfold maxGap18
  positivity

theorem available18 (hg : 0 < γ) (hγ : γ ≤ maxGap18 τ) :
    γ ≤ 1/3 ∧ ENNReal.ofReal (pairCost 1 1 τ * (3*γ)) < volume box := by
  have hc := pairCost_nonneg 1 zero_le_one τ
  rw [maxGap18,← one_div,le_div_iff₀ (by positivity)] at hγ
  constructor
  · linarith only [hγ,mul_nonneg hc hg.le]
  rw [box,Real.volume_pi_closedBall _ zero_le_one,Fintype.card_fin,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  linarith only [hγ,hg]

def maxAmplitude18 (ρ γ τ : ℝ) := sizeConst18 ρ τ * γ / (4 * Real.exp ρ)

theorem maxAmplitude18_pos (hr : 0 < ρ) (hg : 0 < γ) (τ : ℝ) :
    0 < maxAmplitude18 ρ γ τ := by
  have hc := sizeConst18_pos hr τ
  unfold maxAmplitude18
  positivity

theorem size18 (hr : 0 < ρ) (ht : 0 ≤ τ) (hg : 0 < γ) (hγ : γ ≤ 1/3)
    (he : 0 < ε) (hs : ε ≤ maxAmplitude18 ρ γ τ) :
    AutoSize ρ γ τ (mass ρ ε) (1/1024) := by
  apply AutoSize.linear hr ht hg hγ (by unfold mass; positivity)
  rw [maxAmplitude18,le_div_iff₀ (by positivity)] at hs
  rwa [mass,mul_comm (4*Real.exp ρ)]

theorem scaled18 (hr : 0 < ρ) (ht : 0 ≤ τ) (hg : 0 < γ) (hγ : γ ≤ 1/3)
    (he : 0 < ε) (hs : ε ≤ maxAmplitude18 ρ γ τ) :
    AutoSize ρ γ τ (mass ρ ε) ((ε / maxAmplitude18 ρ γ τ)^2/1024) := by
  have ha := maxAmplitude18_pos hr hg τ
  apply AutoSize.scaled hr ht hg hγ (by unfold mass; positivity)
    (div_nonneg he.le ha.le) ((div_le_one ha).mpr hs)
  have hc := sizeConst18_pos hr τ
  unfold mass maxAmplitude18
  field_simp
  exact le_rfl

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMAuto.Main -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

theorem simple_branches (s : AutoSize ρ γ τ M r) (h : Seed18 Ω A f ρ M r)
    (hp : Paced p r) :
    ∃ b : Mode d → Frequency d → ℕ → ℝ,
      (∀ k, KAMDrift.Regular (b k)) ∧
      ∀ x ∈ Ω, Charged (3*γ) τ x (fun k y => diff (b k y)) → First18 p A f x := by
  obtain ⟨idx,hi⟩ := choose_entry (d:=d) p
  have hs := simple_stable p h
  choose b hb he using fun k => (branch18_regular s h hp hs id diag_reading (idx k)).extend
  refine ⟨b,hb,?_⟩
  intro x hx hc n v hv k hk hen i j
  have hn : idx k = n := (hi k).unique hen
  have heq : b k x = retuneBlock (A x) v.target := by
    have hh := he k
    rw [hn] at hh
    rw [← hh (Prefix18.member (A:=A) (f:=f) (φ:=id) hv hx)]
    funext m
    rw [branch18,Prefix18.current (φ:=id) h hp hs hx hv]
    rfl
  have ht := hc k hk (i,j)
  simpa only [heq] using ht

open MeasureTheory
open scoped ENNReal
variable {D : ℝ} {W₀ : Set (Frequency (n+1))} {a₀ : Frequency (n+1) → ℕ → ℝ}
  {f₀ : Frequency (n+1) → MatrixData (n+1)}

def Free18 (x : Frequency d) (γ τ : ℝ) :=
  ∀ k, k ≠ 0 → 3*γ ≤ |mode k x| * length₁ k^τ

/-- Large-set reducibility of the actual equation, with regularity and
divisor hypotheses solely on the original input (no step hypotheses). -/
theorem automatic_kam (hD : 0 ≤ D) (ht : (n:ℝ)+2 < τ)
    (hc : IsCompact W₀) (hb : ∀ x ∈ W₀, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (pairCost n D τ * (3*γ)) < volume W₀)
    (s : AutoSize ρ γ τ M r) (h : Seed18 W₀ a₀ f₀ ρ M r) :
    ∃ S, Large W₀ S (pairCost n D τ * (3*γ)) ∧ (∀ x ∈ S, Free18 x γ τ) ∧
      AutoFamily S a₀ f₀ ρ γ τ M r := by
  obtain ⟨p,hp,he⟩ := s.create
  obtain ⟨b,hr,hb'⟩ := simple_branches s h hp
  let P := fun k x => diff (b k x)
  have hl := charged_loss (P:=P) (fun k => (hr k).difference) hD ht
    (by linarith [s.positive] : 0 < 3*γ) (by linarith [s.gap]) W₀ hb
  have hclosed : IsClosed {x | Charged (3*γ) τ x P} := closed_split_charged hr hr _ _
  let S := {x ∈ W₀ | Charged (3*γ) τ x P}
  have hsub : S ⊆ W₀ := fun _ hx => hx.1
  refine ⟨S,⟨hsub,hc.inter_right hclosed,positive_survivors (hl.trans_lt hv),
    (measure_mono ?_).trans hl⟩,?_,?_⟩
  · exact fun _ hx => ⟨hx.1,fun hgood => hx.2 ⟨hx.1,hgood⟩⟩
  · intro x hx k hk
    simpa [P,diff] using hx.2 k hk (0,0)
  apply assemble18 h hp (simple_stable p h) he hsub id
  intro x hx m u hu
  exact (hb' x hx.1 hx.2).next s hp (h.distinct hx.1) hu


end KAMDrift.MatrixNF

end
end

/- KAMAuto.Full -/
section

/-! Arbitrary multiplicities. The coarse and intermediate screens absorb
the weak square summability of the entire ordered list. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

variable {t : ℝ} {b : Mode d → ℕ → Frequency d → ℕ → ℝ}

theorem Screens18.free (h : Screens18 b γ t ω) (hg : 0 < γ) : Free18 ω γ t := by
  intro k hk
  have ht := h.both k hk 0 0 (by simp) (by simp) 0 0
  exact (by linarith : 3*γ ≤ 5*γ).trans (by simpa using ht)

theorem Screens18.band (s : AutoSize ρ γ τ M r) (ht : 0 ≤ t) (hτ : 13*t ≤ τ)
    (ha : Near (A ω)) (h : Screens18 b γ t ω)
    (he : ∀ n u, Prefix18 (matrices18 p A φ) p ω (A ω ∘ φ) (f ω) n u →
        ∀ k : Mode d, Enters p n k → ∀ l i, b k l ω i = A ω i + edgeList18 (-u.target) l) :
    BandFirst18 p A φ f ω := by
  intro n u hu k hk hen i j
  have hoff (i j : ℕ) (hne : φ i ≠ φ j) := u.right.off i j (fun e => hne (ha.no_collision e))
  have hh := global18_chart (A ω i) (A ω j) hoff u.right.skew i j
  have hneg (i j) : star ((-u.target) (j,i)) = -(-u.target) (i,j) := by
    simp only [lp.coeFn_neg,Pi.neg_apply,star_neg,u.right.skew]
  obtain ⟨E,w,hw⟩ := edge18_eigenbasis hneg
  have hmass : 2*‖-u.target‖ ≤ γ := by
    rw [norm_neg]
    linarith [hu.bound,s.spectral_mass]
  apply hh.solve (p.margin_pos n)
  intro l m
  have hs := h.restore ht hτ s.positive hk E w hw hmass (he n u hu k hen) l m i j
  apply (p.margin_bounds n).2.trans
  rw [Ladder.gap,← mul_div_assoc]
  have hd : 0 < (1+p.cutAt n)^τ :=
    Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (p.nn n)) _
  apply (div_le_iff₀ hd).mpr
  exact hs.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (hen.1.trans (by linarith)) s.exponent) (abs_nonneg _))

open MeasureTheory
open scoped ENNReal
variable {D : ℝ} {W₀ : Set (Frequency (n+1))} {a₀ : Frequency (n+1) → ℕ → ℝ}
  {f₀ : Frequency (n+1) → MatrixData (n+1)}

/-- Unmodified reducibility on a positive-measure compact set. No external
spectral branches, eigenbases, step tests or tail profiles are supplied. -/
theorem multiplicity_kam (hD : 0 ≤ D) (ht : (n:ℝ)+2 < t)
    (hτ : 13*t ≤ τ) (hγ : γ ≤ 1/5)
    (hc : IsCompact W₀) (hb : ∀ x ∈ W₀, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (80*pairCost n D t * γ) < volume W₀)
    (s : AutoSize ρ γ τ M r) (h : Seed18 W₀ a₀ f₀ ρ M r) (φ : ℕ → ℕ) :
    ∃ S, Large W₀ S (80*pairCost n D t * γ) ∧ (∀ x ∈ S, Free18 x γ t) ∧
      AutoFamily S (fun x => a₀ x ∘ φ) f₀ ρ γ τ M r := by
  obtain ⟨p,hp,he⟩ := s.create
  obtain ⟨b,hr,hd,heq⟩ := common_list s h hp φ
  obtain ⟨S,hS,hw⟩ := large18 hr hd hD ht s.positive hγ hc hb hv
  refine ⟨S,hS,fun x hx => (hw x hx).free s.positive,?_⟩
  apply assemble18 h hp (matrices_stable p h φ) he hS.sub φ
  intro x hx m u hu
  have hn := h.distinct (hS.sub hx)
  have hgood := (hw x hx).band s (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hτ hn
    (heq x (hS.sub hx))
  exact hgood.next s hp hn hu

theorem linear_multiplicity_kam (hD : 0 ≤ D) (ht : (n:ℝ)+2 < t)
    (hg : 0 < γ) (hγ : γ ≤ 1/5)
    (hc : IsCompact W₀) (hb : ∀ x ∈ W₀, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (80*pairCost n D t * γ) < volume W₀)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ (13*t) * γ)
    (h : Seed18 W₀ a₀ f₀ ρ M (1/1024)) (φ : ℕ → ℕ) :
    ∃ S, Large W₀ S (80*pairCost n D t * γ) ∧ (∀ x ∈ S, Free18 x γ t) ∧
      AutoFamily S (fun x => a₀ x ∘ φ) f₀ ρ γ (13*t) M (1/1024) :=
  multiplicity_kam hD ht le_rfl hγ hc hb hv
    (AutoSize.linear hr (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hg (by linarith) hm hs) h φ


end KAMDrift.MatrixNF

end
end

/- KAMAuto.Tail -/
section

/-! Quantitative tails at every finite prefix and nonresonance in the
limiting spectrum itself. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

variable {t : ℝ} {B : HS} {b : Mode d → ℕ → Frequency d → ℕ → ℝ}

theorem Ladder.cap_half (p : Ladder ρ γ τ M) (ht : 0 ≤ τ) (hm : Monotone p.cutAt) (n : ℕ) :
    2*p.cap (n+1) ≤ p.cap n := by
  have hg : p.gap (n+1) ≤ p.gap n := by
    exact div_le_div_of_nonneg_left p.hg.le
      (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (p.nn n)) _)
      (Real.rpow_le_rpow (by linarith [p.nn n]) (by linarith [hm (Nat.le_succ n)]) ht)
  have he : p.fee (n+1) = p.fee n * (1/2) := by
    rw [p.fee_eq,p.fee_eq n,pow_succ,mul_assoc]
  have hcap (j : ℕ) : p.gap j * p.fee j = p.cap j := by
    rw [fee,mul_inv_cancel_left₀ (p.gap_pos _).ne']
  have hc := mul_le_mul_of_nonneg_right hg (p.fee_nn (n+1))
  rw [hcap,he,← mul_assoc,hcap] at hc
  linarith

theorem Ends18.tail (s : AutoSize ρ γ τ M r) (h : Seed18 Ω A f ρ M r)
    (hp : Paced p r) (hg : Stable18 p Ω G) (hx : ω ∈ Ω)
    (he : Ends18 G p ω (A ω ∘ φ) (f ω) B)
    (v : ∀ j, Round p ω (A ω ∘ φ) (f ω) j)
    (hv : ∀ j, Prefix18 G p ω (A ω ∘ φ) (f ω) j (v j)) (n : ℕ) :
    ‖B - (v n).target‖ ≤ 4*p.cap n := by
  obtain ⟨u,hu,ht⟩ := he
  have eq (j) (w : Round p ω (A ω ∘ φ) (f ω) j)
      (hw : Prefix18 G p ω (A ω ∘ φ) (f ω) j w) :
      (u j).target = w.target := ((hu j).current h hp hg hx).symm.trans (hw.current h hp hg hx)
  have inc (j : ℕ) : ‖(u (j+1)).target-(u j).target‖ ≤ 2*p.cap j := by
    generalize ha : u (j+1) = w
    have hw : Prefix18 G p ω (A ω ∘ φ) (f ω) (j+1) w := ha ▸ hu (j+1)
    cases hw with
    | @next _ v' _ old tr =>
      obtain ⟨_,_,_,_,_,_,_,hh⟩ := tr
      rw [eq _ v' old]
      exact hh.right
  have bd (m : ℕ) (hm : n ≤ m) : ‖(u m).target-(v n).target‖ + 4*p.cap m ≤ 4*p.cap n := by
    induction m,hm using Nat.le_induction with
    | base => rw [eq _ _ (hv n),sub_self,norm_zero,zero_add]
    | succ m _ ih =>
      have hm := norm_sub_le_norm_sub_add_norm_sub (u (m+1)).target (u m).target (v n).target
      linarith only [p.cap_half s.exponent hp.mono m,hm,inc m,ih]
  apply le_of_tendsto ((ht.sub (tendsto_const_nhds (x:=(v n).target))).norm)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num) (p.pos m))).trans (bd m hm)

def SeparatedLimit (γ τ : ℝ) (x : Frequency d) (a : ℕ → ℝ) (B : HS) : Prop :=
  ∀ k, k ≠ 0 → ∀ l m i j,
    2*γ ≤ |mode k x + ((a i + edgeList18 (-B) l) - (a j + edgeList18 (-B) m))| * length₁ k ^ τ

theorem entry_loss (p : Ladder ρ γ τ M) (ht : 0 ≤ τ) {k : Mode d} (hk : Enters p n k) :
    8*p.cap n*length₁ k ^ τ ≤ γ := by
  have hc := p.fee_bound n
  rw [Ladder.fee,inv_mul_le_iff₀ (p.gap_pos n)] at hc
  have hm : 8*p.cap n ≤ p.gap n := by linarith [p.gap_pos n]
  rw [Ladder.gap,le_div_iff₀
    (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (p.nn n)) _)] at hm
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (hk.1.trans (by linarith)) ht) (mul_nonneg (by norm_num) (p.pos n))).trans hm

theorem offset_loss (a : ℕ → ℝ) {B C : HS} (l m i j : ℕ) (z : ℝ) :
    |z + ((a i + edgeList18 (-C) l) - (a j + edgeList18 (-C) m))| ≤
    |z + ((a i + edgeList18 (-B) l) - (a j + edgeList18 (-B) m))| + 2*‖B-C‖ := by
  have hs (l) := edgeList18_lip (-C) (-B) l
  simp only [neg_sub_neg] at hs
  have hc := abs_sub_abs_le_abs_sub
    (z + ((a i + edgeList18 (-C) l) - (a j + edgeList18 (-C) m)))
    (z + ((a i + edgeList18 (-B) l) - (a j + edgeList18 (-B) m)))
  rw [add_sub_add_left_eq_sub,sub_sub_sub_comm,add_sub_add_left_eq_sub,
    add_sub_add_left_eq_sub] at hc
  linarith only [hc,abs_sub (edgeList18 (-C) l - edgeList18 (-B) l)
    (edgeList18 (-C) m - edgeList18 (-B) m),hs l,hs m]


end KAMDrift.MatrixNF

end
end

/- KAMAuto.Limit -/
section
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

variable {t : ℝ} {B : HS} {b : Mode d → ℕ → Frequency d → ℕ → ℝ}

theorem Screens18.limit (s : AutoSize ρ γ τ M r) (ht : 0 ≤ t) (hτ : 13*t ≤ τ)
    (seed : Seed18 Ω A f ρ M r) (hp : Paced p r) (hx : ω ∈ Ω)
    (h : Screens18 b γ t ω)
    (he : ∀ n u, Prefix18 (matrices18 p A φ) p ω (A ω ∘ φ) (f ω) n u →
        ∀ k : Mode d, Enters p n k → ∀ l i, b k l ω i = A ω i + edgeList18 (-u.target) l)
    (hb : Ends18 (matrices18 p A φ) p ω (A ω ∘ φ) (f ω) B) :
    SeparatedLimit γ τ ω (A ω) B := by
  intro k hk l m i j
  obtain ⟨idx,hi⟩ := choose_entry (d:=d) p
  let n := idx k
  have hen : Enters p n k := hi k
  obtain ⟨v,hv,hc⟩ := hb
  have hd := Ends18.tail s seed hp (matrices_stable p seed φ) hx
    (B:=B) ⟨v,hv,hc⟩ v hv n
  have hneg (i j) : star ((-(v n).target) (j,i)) = -(-(v n).target) (i,j) := by
    simp only [lp.coeFn_neg,Pi.neg_apply,star_neg,(v n).right.skew]
  obtain ⟨E,w,hw⟩ := edge18_eigenbasis hneg
  have hmass : 2*‖-(v n).target‖ ≤ γ := by
    rw [norm_neg]
    linarith [(hv n).bound,s.spectral_mass]
  have hs := h.restore ht hτ s.positive hk E w hw hmass (he n (v n) (hv n) k hen) l m i j
  have hn : 0 ≤ length₁ k ^ τ := Real.rpow_nonneg (zero_le_one.trans (length_one hk)) _
  have hd' := (offset_loss (B:=B) (C:=(v n).target) (A ω) l m i j (mode k ω)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by norm_num)))
  linarith only [hs,mul_le_mul_of_nonneg_right hd' hn,entry_loss p s.exponent hen]

open MeasureTheory
open scoped ENNReal
variable {D : ℝ} {W₀ : Set (Frequency (n+1))} {a₀ : Frequency (n+1) → ℕ → ℝ}
  {f₀ : Frequency (n+1) → MatrixData (n+1)}

/-- The same B gives the exact solution, a Lipschitz family, and separation
for every nonzero external harmonic of the limiting frequencies. -/
theorem separated_kam (hD : 0 ≤ D) (ht : (n:ℝ)+2 < t)
    (hτ : 13*t ≤ τ) (hγ : γ ≤ 1/5)
    (hc : IsCompact W₀) (hb : ∀ x ∈ W₀, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (80*pairCost n D t * γ) < volume W₀)
    (s : AutoSize ρ γ τ M r) (h : Seed18 W₀ a₀ f₀ ρ M r) (φ : ℕ → ℕ) :
    ∃ S, Large W₀ S (80*pairCost n D t * γ) ∧ (∀ x ∈ S, Free18 x γ t) ∧
      ∃ B : Frequency (n+1) → HS,
        (∀ x ∈ S, Kept (a₀ x ∘ φ) (B x) ∧ ‖B x‖ ≤ 4*M ∧
          SeparatedLimit γ τ x (a₀ x) (B x) ∧
          ∃ T, BlockFlow x (a₀ x ∘ φ) (synth (f₀ x)) (B x) T (ρ/2)
            (16*Ladder.autoCost ρ γ τ M)) ∧
        ∀ x ∈ S, ∀ y ∈ S, ‖B x-B y‖ ≤ 10*r*‖x-y‖ := by
  classical
  have ht' : 0 ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨p,hp,he⟩ := s.create
  obtain ⟨b,hr,hd,heq⟩ := common_list s h hp φ
  obtain ⟨S,hS,hw⟩ := large18 hr hd hD ht s.positive hγ hc hb hv
  refine ⟨S,hS,fun x hx => (hw x hx).free s.positive,?_⟩
  have step (x) (hx : x ∈ S) := (hw x hx).band s ht' hτ
    (h.distinct (hS.sub hx)) (heq x (hS.sub hx))
  have ex (x) (hx : x ∈ S) := close18 (h.input x (hS.sub hx)).1
    (h.input x (hS.sub hx)).2.1 (h.input x (hS.sub hx)).2.2
    (G:=matrices18 p a₀ φ) (a:=a₀ x ∘ φ) (p:=p) (ω:=x)
    (fun _ _ hu => (step x hx).next s hp (h.distinct (hS.sub hx)) hu)
  choose! B T H using ex
  refine ⟨B,?_,?_⟩
  · intro x hx
    have hy := hS.sub hx
    obtain ⟨e,ke,bd,fl⟩ := H x hx
    rw [he] at fl
    exact ⟨ke,bd,(hw x hx).limit s ht' hτ h hp hy (heq x hy) e,T x,fl⟩
  intro x hx y hy
  exact (H x hx).1.compare hp (matrices_stable p h φ) (hS.sub hx) (hS.sub hy)
    (h.mask (hS.sub hx) (hS.sub hy) φ) (h.variation x (hS.sub hx) y (hS.sub hy)) (H y hy).1

end KAMDrift.MatrixNF

end
end

/- KAMAuto.Classical -/
section

/-! An input-only classical scaling. The same block appears in the
limit separation, the Lipschitz bound and the exact dynamical formula. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

theorem fee_scaled {δ : ℝ} (hr : 0 < ρ) (hg : 0 < γ) (hd : 0 ≤ δ)
    (hs : M ≤ sizeConst18 ρ τ * γ * δ) : 16*Ladder.autoCost ρ γ τ M ≤ δ/128 := by
  have hk := Ladder.autoCut_pos hr τ
  let K := Ladder.autoCut ρ τ
  let D := (1+K)^τ
  have hd' : 0 < D := by unfold D K; positivity
  have hc : sizeConst18 ρ τ ≤ 1/(D*2048) := by
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hd'.le)
  have hm : M ≤ 1/(D*2048)*γ*δ :=
    hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hg.le) hd)
  change 16*(D*M/γ) ≤ δ/128
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm hd'.le) hg.le) (by norm_num : (0:ℝ) ≤ 16))
  field_simp
  nlinarith

open MeasureTheory
open scoped ENNReal
variable {D t : ℝ} {W₀ : Set (Frequency (n+1))} {a₀ : Frequency (n+1) → ℕ → ℝ}
  {f₀ : Frequency (n+1) → MatrixData (n+1)}

theorem classical18 (hD : 0 ≤ D) (ht : (n:ℝ)+2 < t) (hτ : 13*t ≤ τ)
    (hg : 0 < γ) (hγ : γ ≤ 1/5)
    (hc : IsCompact W₀) (hb : ∀ x ∈ W₀, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (80*pairCost n D t * γ) < volume W₀)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ τ * γ^2)
    (h : Seed18 W₀ a₀ f₀ ρ M (γ^2/1024)) (φ : ℕ → ℕ) :
    ∃ S, Large W₀ S (80*pairCost n D t * γ) ∧ (∀ x ∈ S, Free18 x γ t) ∧
      ∃ B : Frequency (n+1) → HS,
        (∀ x ∈ S, Kept (a₀ x ∘ φ) (B x) ∧ ‖B x‖ ≤ 4*M ∧
          SeparatedLimit γ τ x (a₀ x) (B x) ∧
          ∃ T, BlockFlow x (a₀ x ∘ φ) (synth (f₀ x)) (B x) T (ρ/2) (γ/128)) ∧
        ∀ x ∈ S, ∀ y ∈ S, ‖B x-B y‖ ≤ 5*γ^2/512*‖x-y‖ := by
  rw [sq,← mul_assoc] at hs
  have s := AutoSize.scaled hr (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 0 ≤ τ)
    hg (by linarith) hm hg.le (by linarith) hs
  obtain ⟨S,hS,hx,B,H,hL⟩ := separated_kam hD ht hτ hγ hc hb hv s h φ
  refine ⟨S,hS,hx,B,?_,?_⟩
  · intro x hx
    obtain ⟨k,u,g,T,fl⟩ := H x hx
    refine ⟨k,u,g,T,{ fl with close := ?_ }⟩
    intro z hz
    exact (fl.close z hz).trans (fee_scaled hr hg hg.le hs)
  intro x hx y hy
  exact (hL x hx y hy).trans_eq (by ring)

end KAMDrift.MatrixNF

end
end

/- KAMAuto.Example -/
section

/-! Exact unmodified reducibility of the two-harmonic infinite-rank forcing.
The compact set is chosen after the amplitude and multiplicities are fixed. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory

variable {ρ ε γ t r : ℝ}

theorem free_incommensurate18 {ω : Frequency 2} (hg : 0 < γ) (h : Free18 ω γ t) :
    Incommensurate ω := by
  intro k hk he
  have hl := h k hk
  rw [he,abs_zero,zero_mul] at hl
  linarith only [hl,hg]

theorem aperiodic18 {ω : Frequency 2} (h : Incommensurate ω) (he : 0 < ε)
    (θ : Frequency 2) {T : ℝ} (hT : T ≠ 0) :
    ¬ Function.Periodic (fun s : ℝ => synth (forcing ε) (lift (θ + s • ω))) T := by
  simpa only [sub_zero] using no_period h he θ 0 hT

private theorem square_seed18 (ρ : ℝ) (he : 0 < ε) (hr : 0 ≤ r) :
    Seed18 box (fun _ => squares) (fun _ => forcing ε) ρ (mass ρ ε) r := by
  refine ⟨?_,?_,fun _ _ => small ρ he,?_⟩
  · intro _ _ i
    simp [squares]
  · intro _ _ _ _ _
    rw [sub_self,abs_zero]
    positivity
  · intro _ _ _ _
    rw [sub_self]
    simpa [size] using (mul_nonneg hr (norm_nonneg _))

private theorem box_bound18 (x : Frequency 2) (hx : x ∈ box) (j : Fin 2) : |x j| ≤ 1 := by
  rw [box,Metric.mem_closedBall,dist_zero_right] at hx
  exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x j).trans hx)

def maxGamma (t : ℝ) := (5+80*pairCost 1 1 t)⁻¹

theorem maxGamma_pos (t : ℝ) : 0 < maxGamma t := by
  have hc := pairCost_nonneg 1 zero_le_one t
  unfold maxGamma
  positivity

theorem box_reserve18 (hg : 0 < γ) (hγ : γ ≤ maxGamma t) :
    γ ≤ 1/5 ∧ ENNReal.ofReal (80*pairCost 1 1 t * γ) < volume box := by
  have hc := pairCost_nonneg 1 zero_le_one t
  rw [maxGamma,← one_div,le_div_iff₀ (by positivity)] at hγ
  constructor
  · linarith only [hγ,mul_nonneg hc hg.le]
  rw [box,Real.volume_pi_closedBall _ zero_le_one,Fintype.card_fin,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  linarith only [hγ,hg]

/-- Arbitrary multiplicities, with the original perturbation throughout.
The Lipschitz estimate for the retained block scales quadratically in ε. -/
theorem unmodified_model (ht : 3 < t) (hg : 0 < γ) (hγ : γ ≤ maxGamma t)
    (hr : 0 < ρ) (he : 0 < ε) (hs : ε ≤ maxAmplitude18 ρ γ (13*t)) (φ : ℕ → ℕ) :
    (∀ j, IndependentColumns (forcing ε (axis j))) ∧
    (∀ θ, ¬ Reversible (angleShift θ (forcing ε))) ∧
    (∀ θ, ¬ Module.Finite ℂ (LinearMap.range (mv (synth (forcing ε) (lift θ))).toLinearMap)) ∧
    (∀ θ i, synth (forcing ε) (lift θ) ≠
      synth (forcing ε) (lift (θ + Pi.single i Real.pi))) ∧
    ∃ S, Large box S (80*pairCost 1 1 t * γ) ∧
      (∀ ω ∈ S, Free18 ω γ t ∧ Incommensurate ω ∧ ∀ θ : Frequency 2, ∀ T : ℝ, T ≠ 0 →
        ¬ Function.Periodic (fun s : ℝ => synth (forcing ε) (lift (θ + s • ω))) T) ∧
      AutoFamily S (fun _ => squares ∘ φ) (fun _ => forcing ε) ρ γ (13*t) (mass ρ ε)
        ((ε / maxAmplitude18 ρ γ (13*t))^2/1024) := by
  obtain ⟨h1,hv⟩ := box_reserve18 hg hγ
  have h := scaled18 hr (by linarith : 0 ≤ 13*t) hg (by linarith) he hs
  obtain ⟨S,hS,hf,hA⟩ := multiplicity_kam (n:=1) zero_le_one
    (by norm_num; exact ht) le_rfl h1 (isCompact_closedBall _ _) box_bound18 hv
    h (square_seed18 ρ he h.rate) φ
  refine ⟨modes he,asymmetric he,rank he,changes he,S,hS,fun ω hω => ?_,hA⟩
  have hI := free_incommensurate18 hg (hf ω hω)
  exact ⟨hf ω hω,hI,fun θ _ hT => aperiodic18 hI he θ hT⟩

/-- For a simple spectrum of squares one can use exponent t in place of 13t
and pay for only one ordered branch pair per mode. -/
theorem simple_model (ht : 3 < t) (hg : 0 < γ) (hγ : γ ≤ maxGap18 t)
    (hr : 0 < ρ) (he : 0 < ε) (hs : ε ≤ maxAmplitude18 ρ γ t) :
    (∀ j, IndependentColumns (forcing ε (axis j))) ∧
    (∀ θ, ¬ Reversible (angleShift θ (forcing ε))) ∧
    (∀ θ, ¬ Module.Finite ℂ (LinearMap.range (mv (synth (forcing ε) (lift θ))).toLinearMap)) ∧
    (∀ θ i, synth (forcing ε) (lift θ) ≠
      synth (forcing ε) (lift (θ + Pi.single i Real.pi))) ∧
    ∃ S, Large box S (pairCost 1 1 t * (3*γ)) ∧
      (∀ ω ∈ S, Free18 ω γ t ∧ Incommensurate ω ∧ ∀ θ : Frequency 2, ∀ T : ℝ, T ≠ 0 →
        ¬ Function.Periodic (fun s : ℝ => synth (forcing ε) (lift (θ + s • ω))) T) ∧
      AutoFamily S (fun _ => squares) (fun _ => forcing ε) ρ γ t (mass ρ ε)
        ((ε / maxAmplitude18 ρ γ t)^2/1024) := by
  obtain ⟨h1,hv⟩ := available18 hg hγ
  have h := scaled18 hr (by linarith) hg h1 he hs
  obtain ⟨S,hS,hf,hA⟩ := automatic_kam (n:=1) zero_le_one (by norm_num; exact ht)
    (isCompact_closedBall _ _) box_bound18 hv h (square_seed18 ρ he h.rate)
  refine ⟨modes he,asymmetric he,rank he,changes he,S,hS,fun ω hω => ?_,hA⟩
  have hI := free_incommensurate18 hg (hf ω hω)
  exact ⟨hf ω hω,hI,fun θ _ hT => aperiodic18 hI he θ hT⟩

/-- The first coordinate of the pairing labels each level infinitely often. -/
def repeats18 (j : ℕ) := (Nat.unpair j).1

theorem infinite_fiber18 (i : ℕ) :
    Set.Infinite {j | (squares ∘ repeats18) j = squares i} := by
  have hi : Function.Injective (Nat.pair i) :=
    fun _ _ h => (Nat.pair_eq_pair.mp h).2
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨j,rfl⟩
  change squares (Nat.unpair (Nat.pair i j)).1 = squares i
  rw [Nat.unpair_pair]

theorem arbitrarily_high18 (R : ℝ) :
    ∃ a : ℝ, R < a ∧ Set.Infinite {j | (squares ∘ repeats18) j = a} := by
  obtain ⟨i,hi⟩ := exists_nat_gt R
  refine ⟨squares i,?_,infinite_fiber18 i⟩
  unfold squares
  nlinarith [Nat.cast_nonneg (α:=ℝ) i]

/-- An unbounded diagonal spectrum with infinite multiplicity at every level. -/
theorem infinite_model (ht : 3 < t) (hg : 0 < γ) (hγ : γ ≤ maxGamma t)
    (hr : 0 < ρ) (he : 0 < ε) (hs : ε ≤ maxAmplitude18 ρ γ (13*t)) :
    (∀ R : ℝ, ∃ a : ℝ, R < a ∧ Set.Infinite {j | (squares ∘ repeats18) j = a}) ∧
    (∀ i, Set.Infinite {j | (squares ∘ repeats18) j = squares i}) ∧
    (∀ θ, ¬ Module.Finite ℂ (LinearMap.range (mv (synth (forcing ε) (lift θ))).toLinearMap)) ∧
    ∃ S, Large box S (80*pairCost 1 1 t * γ) ∧
      (∀ ω ∈ S, Free18 ω γ t ∧ Incommensurate ω ∧ ∀ θ : Frequency 2, ∀ T : ℝ, T ≠ 0 →
        ¬ Function.Periodic (fun s : ℝ => synth (forcing ε) (lift (θ + s • ω))) T) ∧
      AutoFamily S (fun _ => squares ∘ repeats18) (fun _ => forcing ε)
        ρ γ (13*t) (mass ρ ε) ((ε / maxAmplitude18 ρ γ (13*t))^2/1024) := by
  obtain ⟨_,_,hrank,_,h⟩ := unmodified_model ht hg hγ hr he hs repeats18
  exact ⟨arbitrarily_high18,infinite_fiber18,hrank,h⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMLip.Radial -/
section

/-! A real radial phase commutes with the linear evolution. Even for weak
coordinate trajectories, a scalar primitive removes the extra term before
conservation of norm is known. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ} {P : Point d → HS}
variable {B : HS} {G : Point d → V →L[ℂ] V} {r c : ℝ} {z : Point d}
variable {f : ℝ → ℝ} {u : ℝ → V} {x : V}

/-- A real scalar function of the squared norm gives an extra angular velocity. -/
def IsSpin19 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (z : Point d) (f : ℝ → ℝ) (u : ℝ → V) : Prop :=
  Continuous u ∧ ∀ t i, HasDerivAt (fun s => u s i)
    (mv (P (path ω z t)) (u t) i - symbol (a i) * u t i +
      symbol (f (‖u t‖^2)) * u t i) t

/-- The cubic scalar term is i κ ‖u‖² u. -/
def IsRadial19 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (z : Point d) (κ : ℝ) (u : ℝ → V) : Prop :=
  Continuous u ∧ ∀ t i, HasDerivAt (fun s => u s i)
    (mv (P (path ω z t)) (u t) i - symbol (a i) * u t i +
      symbol (κ*‖u t‖^2) * u t i) t

theorem spin19_norm (s : ℝ) (v : V) : ‖Complex.exp (symbol s) • v‖ = ‖v‖ := by
  rw [norm_smul,symbol,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I,one_mul]

private theorem spin19_deriv {g : ℝ → ℝ} {t q : ℝ} (hg : HasDerivAt g q t) :
    HasDerivAt (fun s => Complex.exp (symbol (g s)))
      (Complex.exp (symbol (g t)) * symbol q) t :=
  (hg.ofReal_comp.const_mul Complex.I).cexp

theorem spin19_forward (hu : IsTrajectory ω a P z u) (h : ∀ t, ‖u t‖ = ‖x‖)
    (f : ℝ → ℝ) :
    IsSpin19 ω a P z f (fun t => Complex.exp (symbol (f (‖x‖^2)*t)) • u t) := by
  have hd (t : ℝ) : HasDerivAt (fun s => f (‖x‖^2)*s) (f (‖x‖^2)) t := by
    simpa using (hasDerivAt_id' t).const_mul (f (‖x‖^2))
  have hc : Continuous (fun s => Complex.exp (symbol (f (‖x‖^2)*s))) :=
    continuous_iff_continuousAt.mpr fun t => (spin19_deriv (hd t)).continuousAt
  refine ⟨hc.smul hu.1,fun t i => ?_⟩
  have hh := (spin19_deriv (hd t)).mul (hu.2 t i)
  simp only [spin19_norm,h,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  convert! hh using 1
  ring

/-- Removing an accumulated phase requires only continuity of the trajectory. -/
theorem IsSpin19.undo (hu : IsSpin19 ω a P z f u) (hf : Continuous f) :
    IsTrajectory ω a P z
      (fun t => Complex.exp (symbol (-(∫ s in (0:ℝ)..t, f (‖u s‖^2)))) • u t) := by
  have hc : Continuous (fun s => f (‖u s‖^2)) := hf.comp (hu.1.norm.pow 2)
  let g := fun t => -(∫ s in (0:ℝ)..t, f (‖u s‖^2))
  have hd (t : ℝ) : HasDerivAt g (-(f (‖u t‖^2))) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).neg
  have he : Continuous (fun s => Complex.exp (symbol (g s))) :=
    continuous_iff_continuousAt.mpr fun t => (spin19_deriv (hd t)).continuousAt
  refine ⟨he.smul hu.1,fun t i => ?_⟩
  have hh := (spin19_deriv (hd t)).mul (hu.2 t i)
  simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  convert! hh using 1
  simp only [g,symbol,Complex.ofReal_neg]
  ring

theorem BlockFlow.spin19 (H : BlockFlow ω a P B G r c) (hf : Continuous f)
    (θ : Frequency d) (x : V) :
    ∃ w : V, G (lift θ) w = x ∧ ‖w‖ = ‖x‖ ∧
      let u := fun t : ℝ => Complex.exp (symbol (f (‖x‖^2)*t)) •
        G (path ω (lift θ) t) (basisFlow a B w t)
      u 0 = x ∧ IsSpin19 ω a P (lift θ) f u ∧ (∀ t, ‖u t‖ = ‖x‖) ∧
      ∀ v, IsSpin19 ω a P (lift θ) f v → v 0 = x → v = u := by
  obtain ⟨w,hw,hn,hlin,hcons,huniq⟩ := H.real_dynamics θ x
  refine ⟨w,hw,hn,?_,spin19_forward hlin hcons f,?_,?_⟩
  · simp [symbol,path_zero,basisFlow,orbit_zero,rotateR_zero,hw]
  · exact fun t => (spin19_norm _ _).trans (hcons t)
  intro v hv h0
  have hu := huniq _ (hv.undo hf) (by simp [h0,symbol])
  have hnorm (t : ℝ) : ‖v t‖ = ‖x‖ := by
    have he := congrArg norm (congrFun hu t)
    rw [spin19_norm] at he
    exact he.trans (hcons t)
  funext t
  have hv' := congrFun hu t
  simp only [hnorm,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hv'
  rw [← hv',smul_smul,← Complex.exp_add]
  simp only [symbol,Complex.ofReal_neg,mul_neg,mul_comm t,add_neg_cancel,
    Complex.exp_zero,one_smul]

theorem BlockFlow.radial19 (H : BlockFlow ω a P B G r c) (κ : ℝ)
    (θ : Frequency d) (x : V) :
    ∃ w : V, G (lift θ) w = x ∧ ‖w‖ = ‖x‖ ∧
      let u := fun t : ℝ => Complex.exp (symbol (κ*‖x‖^2*t)) •
        G (path ω (lift θ) t) (basisFlow a B w t)
      u 0 = x ∧ IsRadial19 ω a P (lift θ) κ u ∧ (∀ t, ‖u t‖ = ‖x‖) ∧
      ∀ v, IsRadial19 ω a P (lift θ) κ v → v 0 = x → v = u :=
  H.spin19 (f:=fun s => κ*s) (continuous_const.mul continuous_id) θ x

end KAMDrift.MatrixNF

end
end

/- KAMLip.Phases -/
section

/-! Exact finite superpositions of block eigenvectors in the infinite
state space. Distinct external spectral labels yield orthogonal modes. -/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {m : ℕ} {a : ℕ → ℝ} {B : HS} {v : Fin m → V} {α β : Fin m → ℝ}

def phaseVec19 (v : Fin m → V) (u : Fin m → ℂ) : V := ∑ j, u j • v j

theorem orbit_phases19 (he : ∀ j, mv B (v j) = symbol (β j) • v j)
    (u : Fin m → ℂ) (t : ℝ) :
    orbit B (phaseVec19 v u) t =
      phaseVec19 v (fun j => Complex.exp (symbol (β j*t)) * u j) := by
  let c (j : Fin m) (s : ℝ) := Complex.exp (symbol (β j*s)) * u j
  let f := fun s => ∑ j, c j s • v j
  have h0 : f 0 = phaseVec19 v u := by simp [f,c,phaseVec19,symbol]
  have hd (s : ℝ) : HasDerivAt f (mv B (f s)) s := by
    unfold f
    rw [map_sum]
    refine HasDerivAt.fun_sum (A:=fun j y => c j y • v j) ?_
    intro j _
    have hr : HasDerivAt (fun y => β j*y) (β j) s := by
      simpa using (hasDerivAt_id' s).const_mul (β j)
    have hc : HasDerivAt (c j) (c j s * symbol (β j)) s := by
      have hh := (hr.ofReal_comp.const_mul Complex.I).cexp.mul_const (u j)
      convert! hh using 1
      unfold c symbol
      ring
    rw [map_smul,he,smul_smul]
    exact hc.smul_const (v j)
  exact (congrFun (orbit_unique B _ f h0 hd) t).symm

theorem basis_phases19 (hs : ∀ j k, a k ≠ α j → v j k = 0)
    (he : ∀ j, mv B (v j) = symbol (β j) • v j) (u : Fin m → ℂ) (t : ℝ) :
    basisFlow a B (phaseVec19 v u) t =
      phaseVec19 v (fun j => Complex.exp (symbol ((β j - α j)*t)) * u j) := by
  rw [basisFlow,orbit_phases19 he]
  apply lp.ext
  funext k
  simp only [rotateR_apply,phaseVec19,lp.coeFn_sum,Finset.sum_apply,
    lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases h : a k = α j
  · rw [h,← mul_assoc,← mul_assoc,← Complex.exp_add]
    simp only [symbol,Complex.ofReal_sub,Complex.ofReal_mul]
    ring_nf
  · rw [hs j k h,mul_zero,mul_zero,mul_zero]

theorem phaseVec19_orthonormal (hs : ∀ j k, a k ≠ α j → v j k = 0)
    (hn : ∀ j, ‖v j‖ = 1) (ha : Function.Injective α) : Orthonormal ℂ v := by
  refine ⟨hn,fun i j hij => ?_⟩
  change ⟪v i,v j⟫_ℂ = 0
  rw [lp.inner_eq_tsum]
  refine Eq.trans (tsum_congr (g:=fun _ : ℕ => (0:ℂ)) (fun k => ?_)) tsum_zero
  by_cases h : a k = α i
  · rw [hs j k (fun e => hij (ha (h.symm.trans e))),inner_zero_right]
  · rw [hs i k h,inner_zero_left]

theorem phaseVec19_inj (hs : ∀ j k, a k ≠ α j → v j k = 0)
    (hn : ∀ j, ‖v j‖ = 1) (ha : Function.Injective α) : Function.Injective (phaseVec19 v) := by
  have ho := phaseVec19_orthonormal hs hn ha
  intro u w huw
  funext j
  exact (ho.inner_right_fintype u j).symm.trans
    ((congrArg (fun y => ⟪v j,y⟫_ℂ) huw).trans (ho.inner_right_fintype w j))

theorem phaseVec19_norm (hs : ∀ j k, a k ≠ α j → v j k = 0)
    (hn : ∀ j, ‖v j‖ = 1) (ha : Function.Injective α) (u : Fin m → ℂ) :
    ‖phaseVec19 v u‖^2 = ∑ j, ‖u j‖^2 := by
  have ho := phaseVec19_orthonormal hs hn ha
  rw [@norm_sq_eq_re_inner ℂ,phaseVec19,ho.inner_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.conj_mul,← RCLike.ofReal_pow,RCLike.ofReal_re]

end KAMDrift.MatrixNF

end
end

/- KAMLip.Eigen -/
section

/-! A global eigenbasis can mix shells with coincident eigenvalues. Restriction
to a single invariant shell preserves its eigenvalue and gives a genuine mode
through every prescribed coordinate, even for infinite multiplicity. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite

variable {a : ℕ → ℝ} {B : HS}

private theorem hits19 (E : V ≃ₗᵢ[ℂ] V) (i : ℕ) :
    ∃ j : ℕ, E (lp.single 2 j 1) i ≠ 0 := by
  by_contra! h
  let L := (atSite i).comp E.toContinuousLinearEquiv.toContinuousLinearMap
  have hz : L = 0 := by
    apply lp.ext_continuousLinearMap (by norm_num)
    intro j
    apply ContinuousLinearMap.ext
    intro z
    change E (lp.single 2 j z) i = 0
    have hs : (lp.single 2 j z : V) = z • (lp.single 2 j 1 : V) := by
      rw [← lp.single_smul,smul_eq_mul,mul_one]
    rw [hs,map_smul,lp.coeFn_smul,Pi.smul_apply,h,smul_zero]
  have he := DFunLike.congr_fun hz (E.symm (lp.single 2 i 1))
  change E (E.symm (lp.single 2 i 1)) i = 0 at he
  rw [E.apply_symm_apply,lp.single_apply_self] at he
  exact one_ne_zero he

private def fibre19 (a : ℕ → ℝ) (i : ℕ) (u : V) : V :=
  ⟨fun j => if a j = a i then u j else 0, by
    apply (lp.memℓp u).mono'
    intro j
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _⟩

private theorem fibre19_apply (a : ℕ → ℝ) (i : ℕ) (u : V) (j : ℕ) :
    fibre19 a i u j = if a j = a i then u j else 0 := rfl

private theorem Kept.fibre_eigen19 (h : Kept a B) (i : ℕ) {u : V} {z : ℂ}
    (hu : mv B u = z • u) : mv B (fibre19 a i u) = z • fibre19 a i u := by
  apply lp.ext
  funext j
  rw [mv_apply,lp.coeFn_smul,Pi.smul_apply,fibre19_apply]
  by_cases hj : a j = a i
  · have hc := congrArg (fun v : V => v j) hu
    change mv B u j = (z • u : V) j at hc
    rw [mv_apply,lp.coeFn_smul,Pi.smul_apply] at hc
    rw [if_pos hj,← hc]
    apply tsum_congr
    intro k
    by_cases hk : a k = a i
    · rw [fibre19_apply,if_pos hk]
    rw [h.off j k (fun e => hk (e.symm.trans hj)),zero_mul,zero_mul]
  rw [if_neg hj,smul_zero]
  refine Eq.trans (tsum_congr ?_) (show (∑' _ : ℕ, (0:ℂ)) = 0 by simp)
  intro k
  by_cases hk : a k = a i
  · rw [h.off j k (fun e => hj (e.trans hk)),zero_mul]
  rw [fibre19_apply,if_neg hk,mul_zero]

theorem Kept.modeAt19 (h : Kept a B) (i : ℕ) :
    ∃ (v : V) (l : ℕ), ‖v‖ = 1 ∧ v i ≠ 0 ∧ (∀ j, a j ≠ a i → v j = 0) ∧
      mv B v = symbol (-(edgeList18 (-B) l)) • v := by
  have hn (j k : ℕ) : star ((-B) (k,j)) = -(-B) (j,k) := by simp [h.skew]
  obtain ⟨E,l,he⟩ := edge18_spectrum hn
  obtain ⟨m,hm⟩ := hits19 E i
  let u := E (lp.single 2 m 1)
  let w := fibre19 a i u
  have hi : w i ≠ 0 := by
    rw [show w = fibre19 a i u by rfl,fibre19_apply,if_pos rfl]
    exact hm
  have hw : w ≠ 0 := fun e => hi (congrArg (fun v : V => v i) e)
  have hu : mv B u = symbol (-(edgeList18 (-B) (l m))) • u := by
    have eq := he m
    rw [map_neg,neg_apply] at eq
    rw [symbol,Complex.ofReal_neg,mul_neg,neg_smul]
    apply neg_injective
    rw [neg_neg]
    exact eq
  refine ⟨(‖w‖ : ℂ)⁻¹ • w,l m,norm_smul_inv_norm (𝕜:=ℂ) hw,?_,?_,?_⟩
  · rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))) hi
  · intro j hj
    rw [lp.coeFn_smul,Pi.smul_apply,show w = fibre19 a i u by rfl,
      fibre19_apply,if_neg hj,smul_zero]
  rw [map_smul,show w = fibre19 a i u by rfl,h.fibre_eigen19 i hu,smul_comm]

theorem Kept.mode19 (h : Kept a B) (i : ℕ) :
    ∃ (v : V) (l : ℕ), ‖v‖ = 1 ∧ (∀ j, a j ≠ a i → v j = 0) ∧
      mv B v = symbol (-(edgeList18 (-B) l)) • v := by
  obtain ⟨v,l,hv,_,hs,he⟩ := h.modeAt19 i
  exact ⟨v,l,hv,hs,he⟩

end KAMDrift.MatrixNF

end
end

/- KAMLip.Circle -/
section

/-! The radial nonlinearity rotates every internal circle at the same
additional speed. Retain all initial phases, including the base angles. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {v : Fin m → V} {α β R : Fin m → ℝ}

abbrev Angles19 (m : ℕ) := Fin m → Circle

def amplitudes19 (R : Fin m → ℝ) (q : Angles19 m) (j : Fin m) : ℂ :=
  (R j : ℂ) * q j

def state19 (v : Fin m → V) (R : Fin m → ℝ) (q : Angles19 m) : V :=
  phaseVec19 v (amplitudes19 R q)

def energy19 (R : Fin m → ℝ) := ∑ j, (R j)^2

def rotate19 (ξ : Fin m → ℝ) (q : Angles19 m) (t : ℝ) : Angles19 m :=
  fun j => Circle.exp (ξ j*t) * q j

theorem continuous_state19 (v : Fin m → V) (R : Fin m → ℝ) :
    Continuous (state19 v R) := by
  unfold state19 phaseVec19 amplitudes19
  apply continuous_finsetSum
  intro j _
  have hc : Continuous (fun q : Angles19 m => (q j : ℂ)) := by fun_prop
  exact (continuous_const.mul hc).smul continuous_const

theorem state19_inj (hs : ∀ j k, a k ≠ α j → v j k = 0)
    (hn : ∀ j, ‖v j‖ = 1) (ha : Function.Injective α) (hr : ∀ j, 0 < R j) :
    Function.Injective (state19 v R) := by
  intro x y e
  have h := phaseVec19_inj hs hn ha e
  funext j
  exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hr j).ne') (congrFun h j))

theorem state19_norm (hs : ∀ j k, a k ≠ α j → v j k = 0)
    (hn : ∀ j, ‖v j‖ = 1) (ha : Function.Injective α) (q : Angles19 m) :
    ‖state19 v R q‖^2 = energy19 R := by
  rw [state19,phaseVec19_norm hs hn ha]
  simp only [amplitudes19,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,energy19]

theorem rotate_state19 (hs : ∀ j k, a k ≠ α j → v j k = 0)
    (he : ∀ j, mv B (v j) = symbol (β j) • v j)
    (q : Angles19 m) (t z : ℝ) :
    state19 v R (rotate19 (fun j => β j - α j + z) q t) =
      Complex.exp (symbol (z*t)) • basisFlow a B (state19 v R q) t := by
  rw [state19,state19,basis_phases19 hs he,phaseVec19,phaseVec19,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [amplitudes19,rotate19,Circle.coe_mul,Circle.coe_exp,smul_smul]
  rw [← mul_assoc (Complex.exp _) (Complex.exp _),← Complex.exp_add]
  simp only [symbol,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub]
  ring_nf

theorem BlockFlow.real_inj19 (h : BlockFlow ω a P B T r c) (θ : Frequency d) :
    Function.Injective (T (lift θ)) := by
  intro x y he
  obtain ⟨Q,_,hQ⟩ := h.inverse (lift θ) ((real_lift θ).mem h.positive)
  exact (hQ x).2.symm.trans ((congrArg Q he).trans (hQ y).2)

theorem BlockFlow.phase19 (h : BlockFlow ω a P B T r c)
    (hs : ∀ j k, a k ≠ α j → v j k = 0)
    (hn : ∀ j, ‖v j‖ = 1) (ha : Function.Injective α)
    (he : ∀ j, mv B (v j) = symbol (β j) • v j)
    {f : ℝ → ℝ} (hf : Continuous f) (R : Fin m → ℝ) (θ : Frequency d) (q : Angles19 m) :
    let x := T (lift θ) (state19 v R q)
    let u := fun t : ℝ => T (lift (θ + t • ω)) (state19 v R
      (rotate19 (fun j => β j - α j + f (energy19 R)) q t))
    u 0 = x ∧ IsSpin19 ω a P (lift θ) f u ∧
      ∀ y, IsSpin19 ω a P (lift θ) f y → y 0 = x → y = u := by
  intro x u
  obtain ⟨w,hw,_,h0,hu,_,huniq⟩ := h.spin19 hf θ x
  have ew : w = state19 v R q := h.real_inj19 θ hw
  subst w
  have hnorm : ‖x‖^2 = energy19 R := by
    rw [show x = _ from hw.symm,h.unitary]
    exact state19_norm hs hn ha q
  have eq : u = fun t : ℝ => Complex.exp (symbol (f (‖x‖^2)*t)) •
      T (path ω (lift θ) t) (basisFlow a B (state19 v R q) t) := by
    funext t
    have hp : path ω (lift θ) t = lift (θ+t • ω) := by
      funext i; simp [path,lift,Complex.real_smul]
    unfold u
    rw [rotate_state19 hs he,map_smul,hp,hnorm]
  rw [eq]
  exact ⟨h0,hu,huniq⟩

end KAMDrift.MatrixNF

end
end

/- KAMLip.Descend -/
section

/-! Operator-valued gauges on the real torus. Quotient continuity only uses
periodicity of the trace. It does not require global continuous arguments. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ}

def baseCircle19 (θ : Frequency d) : Fin d → Circle := fun i => Circle.exp (θ i)

theorem baseCircle19_add (θ ν : Frequency d) :
    baseCircle19 (θ+ν) = baseCircle19 θ * baseCircle19 ν := by
  funext i
  exact Circle.exp_add (θ i) (ν i)

theorem baseCircle19_quotient (d : ℕ) : IsOpenQuotientMap (@baseCircle19 d) :=
  IsOpenQuotientMap.piMap (f := fun _ : Fin d => fun t : ℝ => Circle.exp t)
    (fun _ => Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap)

theorem baseCircle19_surj (d : ℕ) : Function.Surjective (baseCircle19 (d:=d)) :=
  (baseCircle19_quotient d).surjective

theorem baseCircle19_fibre {θ ν : Frequency d} (h : baseCircle19 θ = baseCircle19 ν) :
    ∃ m : Mode d, θ = ν + (fun j => 2*Real.pi*(m j : ℝ)) := by
  have he (i : Fin d) : ∃ n : ℤ, θ i = ν i + 2*Real.pi*(n:ℝ) := by
    obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (show Circle.exp (θ i) = Circle.exp (ν i)
      from congrFun h i)
    exact ⟨n,by rw [mul_comm (2*Real.pi)]; exact hn⟩
  choose m hm using he
  exact ⟨m,funext hm⟩

theorem descendCircle19 {E : Type*} [TopologicalSpace E] {g : Frequency d → E}
    (hc : Continuous g) (hp : ∀ θ (m : Mode d), g (θ + (fun i => 2*Real.pi*(m i : ℝ))) = g θ) :
    ∃ U : (Fin d → Circle) → E, Continuous U ∧ ∀ θ, U (baseCircle19 θ) = g θ := by
  let U := g ∘ Function.surjInv (baseCircle19_surj d)
  have he (θ : Frequency d) : U (baseCircle19 θ) = g θ := by
    obtain ⟨m,hm⟩ := baseCircle19_fibre (Function.surjInv_eq (baseCircle19_surj d) (baseCircle19 θ))
    rw [show U (baseCircle19 θ) = g (Function.surjInv (baseCircle19_surj d) (baseCircle19 θ))
      by rfl, hm, hp]
  refine ⟨U,(baseCircle19_quotient d).continuous_comp_iff.mp ?_,he⟩
  rw [show U ∘ baseCircle19 = g from funext he]
  exact hc

variable {ω : Frequency d} {a : ℕ → ℝ} {P : Point d → HS}
  {B : HS} {G : Point d → V →L[ℂ] V} {r c : ℝ}

theorem BlockFlow.descend19 (h : BlockFlow ω a P B G r c) :
    ∃ U : (Fin d → Circle) → V →L[ℂ] V, Continuous U ∧
      ∀ θ, U (baseCircle19 θ) = G (lift θ) := by
  have hl : Continuous (@lift d) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  apply descendCircle19 (g := G ∘ lift)
    (h.hol.continuousOn.comp_continuous hl (fun θ => (real_lift θ).mem h.positive))
  intro θ m
  have he (η : Frequency d) : lift (θ + η) = lift θ + lift η := by
    funext i
    simp only [lift,Pi.add_apply,Complex.ofReal_add]
  rw [Function.comp_apply,he]
  exact h.periodic _ ((real_lift θ).mem h.positive) m

end KAMDrift.MatrixNF

end
end

/- KAMLip.Radii -/
section

/-! Non-resonance for one extra angle. Each integer relation involving
that angle excludes at most one positive radius for an injective speed law.
The external-only relations are already excluded by the linear theorem. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory

variable {d : ℕ} {ω : Frequency d} {γ t : ℝ}

def JointFree19 (ω : Frequency d) (ξ : ℝ) :=
  ∀ (k : Mode d) (l : ℤ), k ≠ 0 ∨ l ≠ 0 → mode k ω + (l:ℝ)*ξ ≠ 0

theorem countable_bad_speed19 (hg : 0 < γ) (h : Free18 ω γ t)
    {ξ : ℝ → ℝ} (hi : Set.InjOn ξ (Set.Ioi 0)) :
    {R : ℝ | 0 < R ∧ ¬ JointFree19 ω (ξ R)}.Countable := by
  let E (k : Mode d) (l : ℤ) :=
    {R : ℝ | 0 < R ∧ l ≠ 0 ∧ mode k ω + (l:ℝ)*ξ R = 0}
  have hc (k : Mode d) (l : ℤ) : (E k l).Countable := by
    apply Set.Subsingleton.countable
    rintro x ⟨hx,hl,he⟩ y ⟨hy,_,he'⟩
    have hl' : (l:ℝ) ≠ 0 := by exact_mod_cast hl
    exact hi hx hy (mul_left_cancel₀ hl' (add_left_cancel (he.trans he'.symm)))
  apply (Set.countable_iUnion (fun k => Set.countable_iUnion (hc k))).mono
  rintro R ⟨hr,hbad⟩
  unfold JointFree19 at hbad
  push Not at hbad
  obtain ⟨k,l,hkl,he⟩ := hbad
  refine Set.mem_iUnion₂.mpr ⟨k,l,hr,?_,he⟩
  intro hl
  have hgap := h k (hkl.resolve_right (not_not.mpr hl))
  simp only [hl,Int.cast_zero,zero_mul,add_zero] at he
  rw [he,abs_zero,zero_mul] at hgap
  linarith only [hgap,hg]

theorem countable_bad19 (hg : 0 < γ) (h : Free18 ω γ t) (β : ℝ) {κ : ℝ} (hk : κ ≠ 0) :
    {R : ℝ | 0 < R ∧ ¬ JointFree19 ω (β + κ*R^2)}.Countable := by
  apply countable_bad_speed19 hg h (ξ:=fun R => β + κ*R^2)
  intro x hx y hy he
  have hs : x^2 = y^2 := mul_left_cancel₀ hk (add_left_cancel he)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hxy | hxy
  · exact hxy
  · exact (ne_of_gt (lt_trans (neg_lt_zero.mpr hy) hx) hxy).elim

theorem null_bad19 (hg : 0 < γ) (h : Free18 ω γ t) (β : ℝ) {κ : ℝ} (hk : κ ≠ 0) :
    volume {R : ℝ | 0 < R ∧ ¬ JointFree19 ω (β + κ*R^2)} = 0 :=
  (countable_bad19 hg h β hk).measure_zero _

theorem dense_radii19 (hg : 0 < γ) (h : Free18 ω γ t) (β : ℝ) {κ : ℝ} (hk : κ ≠ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ R ∈ Set.Ioo a b, JointFree19 ω (β + κ*R^2) := by
  by_contra! hh
  have hs : Set.Ioo a b ⊆ {R : ℝ | 0 < R ∧ ¬ JointFree19 ω (β + κ*R^2)} :=
    fun R hR => ⟨ha.trans_lt hR.1,hh R hR⟩
  have hn := measure_mono (μ := volume) hs
  rw [Real.volume_Ioo,null_bad19 hg h β hk] at hn
  exact (not_lt_of_ge hn) (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))

end KAMDrift.MatrixNF

end
end

/- KAMLip.Torus -/
section

/-! Embedded tori in the forced phase space. The base is a product of
circles, rather than a choice of argument coordinates. The evolution is
specified for every representative of every starting base point. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {v : Fin m → V} {α β R : Fin m → ℝ}

structure Torus19 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS) (f : ℝ → ℝ)
    (R ξ : Fin m → ℝ) (Z : Angles19 d → Angles19 m → V) : Prop where
  embedding : IsClosedEmbedding (fun p : Angles19 d × Angles19 m => (p.1, Z p.1 p.2))
  energy : ∀ b q, ‖Z b q‖^2 = energy19 R
  motion : ∀ (θ : Frequency d) (q : Angles19 m),
    let x := Z (baseCircle19 θ) q
    let u := fun t : ℝ => Z (baseCircle19 (θ+t • ω)) (rotate19 ξ q t)
    u 0 = x ∧ IsSpin19 ω a P (lift θ) f u ∧
      ∀ y, IsSpin19 ω a P (lift θ) f y → y 0 = x → y = u

/-- Every chosen finite tuple of distinct occupied levels supplies a
single list of exact eigenvalues valid for all radii and spin laws. -/
theorem BlockFlow.tori19 (h : BlockFlow ω a P B T r c) (hb : Kept a B)
    (i : Fin m → ℕ) (hi : Function.Injective (a ∘ i)) :
    ∃ (l : Fin m → ℕ) (v : Fin m → V),
      (∀ j, ‖v j‖ = 1 ∧ v j (i j) ≠ 0) ∧
      ∀ R : Fin m → ℝ, (∀ j, 0 < R j) →
        ∃ Z, (∀ θ q, Z (baseCircle19 θ) q = T (lift θ) (state19 v R q)) ∧
          ∀ f : ℝ → ℝ, Continuous f →
            Torus19 ω a P f R
              (fun j => -edgeList18 (-B) (l j) - a (i j) + f (energy19 R)) Z := by
  classical
  choose v l hn hnz hs he using fun j => hb.modeAt19 (i j)
  refine ⟨l,v,fun j => ⟨hn j,hnz j⟩,?_⟩
  intro R hr
  obtain ⟨U,hU,hθ⟩ := h.descend19
  let Z := fun b q => U b (state19 v R q)
  have hz (θ q) : Z (baseCircle19 θ) q = T (lift θ) (state19 v R q) := by
    unfold Z
    rw [hθ]
  have hs' : ∀ j k, a k ≠ (a ∘ i) j → v j k = 0 := hs
  have hinj (b : Angles19 d) : Function.Injective (Z b) := by
    obtain ⟨θ,rfl⟩ := baseCircle19_surj d b
    intro x y e
    rw [hz,hz] at e
    exact state19_inj hs' hn hi hr (h.real_inj19 θ e)
  refine ⟨Z,hz,fun f hf => ⟨?_,?_,?_⟩⟩
  · have hc : Continuous (fun p : Angles19 d × Angles19 m => (p.1, Z p.1 p.2)) :=
      continuous_fst.prodMk ((hU.comp continuous_fst).clm_apply
        ((continuous_state19 v R).comp continuous_snd))
    apply hc.isClosedEmbedding
    rintro ⟨b,q⟩ ⟨b',q'⟩ hq
    change (b,Z b q) = (b',Z b' q') at hq
    obtain ⟨rfl,heq⟩ := Prod.mk.inj hq
    rw [hinj b heq]
  · intro b q
    obtain ⟨θ,rfl⟩ := baseCircle19_surj d b
    rw [hz,h.unitary]
    exact state19_norm hs' hn hi q
  intro θ q
  simp only [hz]
  exact h.phase19 hs' hn hi (β:=fun j => -edgeList18 (-B) (l j)) he hf R θ q

end KAMDrift.MatrixNF

end
end

/- KAMLip.Rate -/
section

/-! Second envelope for the same iteration. The mass loses two powers of the
shrinking factor, the parameter modulus loses one. All estimates include
the zero mass and zero parameter-distance endpoints. -/
noncomputable section
namespace KAMDrift.MatrixNF
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M}

def factor19 (τ : ℝ) (n : ℕ) : ℝ := (1/(2*(2:ℝ)^τ))^n
def mass19 (τ M : ℝ) (n : ℕ) := M * (factor19 τ n)^2
def rate19 (τ r : ℝ) (n : ℕ) := r * factor19 τ n

theorem factor19_pos (τ : ℝ) (n : ℕ) : 0 < factor19 τ n := by
  unfold factor19
  positivity

theorem factor19_small (ht : 0 ≤ τ) (n : ℕ) : factor19 τ n ≤ 1 := by
  have hj := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) ht
  exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

theorem factor19_cancel (τ : ℝ) (n : ℕ) :
    ((2:ℝ)^τ)^n * factor19 τ n = (1/2:ℝ)^n := by
  rw [factor19,← mul_pow]
  congr 1
  field_simp

theorem mass19_step {q : ℝ} (hm : 0 ≤ M)
    (hq : q ≤ 1/(128*((2:ℝ)^τ)^2)) (n : ℕ) :
    4*q*mass19 τ M n ≤ mass19 τ M (n+1) := by
  have he : 4*q ≤ (1/(2*(2:ℝ)^τ))^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 4))
    field_simp
    norm_num
  apply le_trans (mul_le_mul_of_nonneg_right he (mul_nonneg hm (sq_nonneg (factor19 τ n))))
  exact le_of_eq (by unfold mass19 factor19; rw [pow_succ]; ring)

theorem rate19_step (τ r : ℝ) (n : ℕ) :
    rate19 τ r (n+1) = rate19 τ r n / (2*(2:ℝ)^τ) := by
  unfold rate19 factor19
  rw [pow_succ]
  ring

def Tight19 (p : Ladder ρ γ τ M) :=
  ∀ n, Real.exp (-(p.width n-p.width (n+1))*p.cutAt n) ≤ 1/(128*((2:ℝ)^τ)^2)

theorem fast_budget19 {g m N q δ v : ℝ}
    (ht : 0 ≤ τ) (hg : 0 < g) (hm : 0 ≤ m) (hn : 0 ≤ N) (hq : 0 ≤ q)
    (hq' : q ≤ 1/(128*((2:ℝ)^τ)^2))
    (hd : 0 ≤ δ) (hv : 0 ≤ v) (hs : g⁻¹*m ≤ 1/2048)
    (hf : (g⁻¹*m)^2*(N+1) ≤ v/32) :
    let V := v*δ
    let L := (g⁻¹)^2*(N*δ+2*(1/4*δ))
    2*q*moveE m V L+12*q*m*moveX g m V L ≤ v/(2*(2:ℝ)^τ)*δ := by
  intro V L
  let J := (2:ℝ)^τ
  have hj : 1 ≤ J := Real.one_le_rpow (by norm_num) ht
  have hj' : 0 < J := by positivity
  have hqJ : q*J ≤ 1/128 := by
    apply le_trans (mul_le_mul_of_nonneg_right hq' hj'.le)
    change 1/(128*J^2)*J ≤ 1/128
    field_simp
    linarith
  have hx := (parameter_budget_rate hg hm hn (mul_nonneg hq hj'.le) hqJ hd hv hs hf).2
  apply le_of_mul_le_mul_right _ hj'
  calc
    _ = 2*(q*J)*moveE m V L+12*(q*J)*m*moveX g m V L := by ring
    _ ≤ v/2*δ := hx
    _ = v/(2*J)*δ*J := by field_simp

end KAMDrift.MatrixNF

end
end

/- KAMLip.Scale -/
section

/-! The original doubled cutoffs give a stronger tail estimate.
This absorbs two inverse-gap factors while keeping the input threshold. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology

variable {ρ γ τ M r : ℝ}

namespace Ladder

/-- The shifted cutoff doubles at each step. The analytic tail contracts
uniformly, even though the width loss is halved at each step. -/
private theorem fast_doubling19 (hr : 0 < ρ) (hg : 0 < γ) (ht : 0 ≤ τ) (hm : 0 ≤ M)
    (hs : autoCost ρ γ τ M ≤ 1/2048) :
    ∃ p : Ladder ρ γ τ M, p.cutAt 0 = autoCut ρ τ ∧ p.fee 0 = autoCost ρ γ τ M ∧
      Monotone p.cutAt ∧ (∀ n, p.cutAt n + 1 = (p.cutAt 0 + 1)*2^n) ∧
      ∀ n, Real.exp (-(p.width n - p.width (n+1))*p.cutAt n) ≤ 1/(128*((2:ℝ)^τ)^2) := by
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
  have hq (n : ℕ) : Real.exp (-(w n-w (n+1))*N n) ≤ 1/(128*J^2) := by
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
    let x := (w n-w (n+1))*N n
    have half : 64*J ≤ Real.exp (x/2) := by
      change 128*J ≤ x at he
      linarith only [he,Real.add_one_le_exp (x/2)]
    calc
      128*J^2 ≤ (64*J)^2 := by linarith only [sq_nonneg J]
      _ ≤ Real.exp (x/2)^2 := pow_le_pow_left₀ (by positivity) half 2
      _ = Real.exp x := by rw [sq,← Real.exp_add,add_halves]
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
      (by nlinarith only [hj]))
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
  · exact hq

end Ladder

theorem AutoSize.fast19 (h : AutoSize ρ γ τ M r) :
    ∃ p : Ladder ρ γ τ M, Paced p r ∧ p.fee 0 = Ladder.autoCost ρ γ τ M ∧
      p.cutAt 0 = Ladder.autoCut ρ τ ∧
      ∀ n, Real.exp (-(p.width n-p.width (n+1))*p.cutAt n) ≤ 1/(128*((2:ℝ)^τ)^2) := by
  obtain ⟨p,h0,hf,hm,hd,ht⟩ :=
    Ladder.fast_doubling19 h.width h.positive h.exponent h.mass h.cost
  refine ⟨p,⟨hm,hd,?_,by rw [hf,h0]; exact h.budget,h.rate,h.small⟩,hf,h0,ht⟩
  intro n
  apply (ht n).trans (one_div_le_one_div_of_le (by norm_num) ?_)
  have hj : 1 ≤ (2:ℝ)^τ := Real.one_le_rpow (by norm_num) h.exponent
  linarith only [one_le_pow₀ hj (n := 2)]

theorem Paced.inv19 {p : Ladder ρ γ τ M} (hp : Paced p r) (n : ℕ) :
    (p.gap n)⁻¹ = (p.gap 0)⁻¹ * ((2:ℝ)^τ)^n := by
  have h : 1+p.cutAt n = (1+p.cutAt 0)*2^n := by
    rw [add_comm, hp.growth, add_comm (p.cutAt 0)]
  rw [Ladder.gap,Ladder.gap,inv_div,inv_div,h,
    Real.mul_rpow (add_nonneg zero_le_one (p.nn 0)) (by positivity),
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  ring

end KAMDrift.MatrixNF

end
end

/- KAMLip.Budget -/
section

/-! The two costs of the moving inverse are paid by the stronger mass
envelope. In particular the change of coordinates has summable variation. -/
noncomputable section
namespace KAMDrift.MatrixNF
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M}

theorem Paced.cap19 (hp : Paced p r) (n : ℕ) :
    p.cap n = M * factor19 τ n := by
  apply mul_left_cancel₀ (inv_pos.mpr (p.gap_pos n)).ne'
  change p.fee n = _
  rw [p.fee_eq n,Ladder.fee,p.first,hp.inv19 n,← factor19_cancel τ n]
  ring

theorem Paced.mass19_le (hp : Paced p r) (ht : 0 ≤ τ) (n : ℕ) :
    mass19 τ M n ≤ p.cap n := by
  have he : mass19 τ M n = p.cap n * factor19 τ n := by
    rw [hp.cap19,mass19,sq,mul_assoc]
  rw [he]
  exact mul_le_of_le_one_right (p.pos n) (factor19_small ht n)

theorem Paced.small19 (hp : Paced p r) (ht : 0 ≤ τ) (n : ℕ) :
    (p.gap n)⁻¹ * mass19 τ M n ≤ 1/2048 :=
  (mul_le_mul_of_nonneg_left (hp.mass19_le ht n)
    (inv_nonneg.mpr (p.gap_pos n).le)).trans (p.fee_bound n)

theorem Paced.budget19 (hp : Paced p r) (ht : 0 ≤ τ) (n : ℕ) :
    ((p.gap n)⁻¹ * mass19 τ M n)^2*(p.cutAt n+1) ≤ rate19 τ r n / 32 := by
  have h := fee_budget_rate hp.growth hp.initial n
  have h0 := (factor19_pos τ n).le
  have h1 := factor19_small ht n
  have h2 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=n)
  have he : mass19 τ M n = p.cap n * factor19 τ n := by
    rw [hp.cap19,mass19,sq,mul_assoc]
  rw [he,← mul_assoc,← Ladder.fee]
  calc
    _ = ((p.fee n)^2*(p.cutAt n+1))*(factor19 τ n)^2 := by ring
    _ ≤ r*(1/2:ℝ)^n/32*(factor19 τ n)^2 :=
      mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ ≤ rate19 τ r n / 32 := by
      have hh := mul_le_of_le_one_right h0 h1
      have hi := mul_le_of_le_one_right hp.nonneg h2
      unfold rate19
      rw [sq,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul hi hh (mul_nonneg h0 h0) hp.nonneg) (by norm_num)

def Ladder.gaugeCost19 (p : Ladder ρ γ τ M) (r : ℝ) :=
  (p.gap 0)⁻¹ * (5*r + 2*p.fee 0*(p.cutAt 0+1))

theorem Paced.cost19_nn (hp : Paced p r) : 0 ≤ p.gaugeCost19 r := by
  have := p.gap_pos 0
  have := hp.nonneg
  have := p.fee_nn 0
  have := p.nn 0
  unfold Ladder.gaugeCost19
  positivity

theorem Paced.factor_cost19 (hp : Paced p r) (n : ℕ) :
    ((p.gap n)⁻¹)^2*(p.cutAt n+1)*mass19 τ M n =
    (p.gap 0)⁻¹*p.fee 0*(p.cutAt 0+1)*(1/2:ℝ)^n := by
  have hc := factor19_cancel τ n
  have hb : (1/2:ℝ)^n * 2^n = 1 := by rw [← mul_pow]; norm_num
  rw [hp.growth,hp.inv19,Ladder.fee,p.first,mass19]
  calc
    _ = (p.gap 0)⁻¹ ^ 2*M*(p.cutAt 0+1)*
        (((2:ℝ)^τ)^n * factor19 τ n)^2 * 2^n := by ring
    _ = _ := by rw [hc,sq ((1/2:ℝ)^n),mul_assoc _ _ ((2:ℝ)^n),mul_assoc ((1/2:ℝ)^n) _ (2^n), hb]; ring

theorem Paced.move19 (hp : Paced p r) (ht : 0 ≤ τ) (hm : 0 ≤ M) (n : ℕ)
    {δ : ℝ} (hd : 0 ≤ δ) :
    let V := rate19 τ r n*δ
    let L := ((p.gap n)⁻¹)^2*(p.cutAt n*δ+2*(1/4*δ))
    moveX (p.gap n) (mass19 τ M n) V L ≤ p.gaugeCost19 r * δ * (1/2:ℝ)^n := by
  intro V L
  have hM : 0 ≤ mass19 τ M n := mul_nonneg hm (sq_nonneg _)
  have hv : 0 ≤ rate19 τ r n := mul_nonneg hp.nonneg (factor19_pos τ n).le
  have he := (parameter_budget_rate (p.gap_pos n) hM (p.nn n) (Real.exp_pos _).le
    (hp.tail n) hd hv (hp.small19 ht n) (hp.budget19 ht n)).1
  have he' : (p.gap n)⁻¹ * moveE (mass19 τ M n) V L ≤
      (p.gap 0)⁻¹ * (5*r) * δ * (1/2:ℝ)^n := by
    apply le_trans (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (p.gap_pos n).le))
    rw [hp.inv19,rate19,← factor19_cancel τ n]
    exact le_of_eq (by ring)
  have hl : L * (2*mass19 τ M n) ≤
      (p.gap 0)⁻¹ * (2*p.fee 0*(p.cutAt 0+1)) * δ * (1/2:ℝ)^n := by
    have hh := mul_le_mul_of_nonneg_left
      (show p.cutAt n*δ+2*(1/4*δ) ≤ (p.cutAt n+1)*δ by linarith only [hd])
      (sq_nonneg ((p.gap n)⁻¹))
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (mul_nonneg zero_le_two hM)
      _ = 2*δ*(((p.gap n)⁻¹)^2*(p.cutAt n+1)*mass19 τ M n) := by ring
      _ = _ := by rw [hp.factor_cost19]; ring
  exact (add_le_add he' hl).trans_eq (by unfold Ladder.gaugeCost19; ring)

end KAMDrift.MatrixNF

end
end
