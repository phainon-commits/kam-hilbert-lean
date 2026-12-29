import Base32.Part14

/- KAMLip.Growth -/
section

/-! General shell growth. A fixed reference sequence may have arbitrary signs
and need not be ordered. Only its pairwise spacing enters the estimates. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

/-- A sufficient spacing law for the original count of spatial pairs. -/
def Growth19 (c : ℕ → ℝ) : Prop :=
  ∀ i j : ℕ, i ≠ j → ((max i j : ℕ) : ℝ) + 1 ≤ |c i - c j|

theorem Growth19.of_steps {c : ℕ → ℝ}
    (hs : ∀ i : ℕ, (i:ℝ)+2 ≤ c (i+1)-c i) : Growth19 c := by
  have hm : Monotone c := monotone_nat_of_le_succ (fun i => by
    linarith only [hs i,Nat.cast_nonneg (α:=ℝ) i])
  have low {i j : ℕ} (hij : i < j) : (j:ℝ)+1 ≤ |c i - c j| := by
    obtain _|j := j
    · exact (Nat.not_lt_zero _ hij).elim
    have hu := hm (Nat.le_of_lt_succ hij)
    push_cast
    linarith only [hu,hs j,neg_le_abs (c i - c (j+1))]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · rw [max_eq_right h.le]
    exact low h
  rw [max_eq_left h.le,abs_sub_comm]
  exact low h

theorem Growth19.squares : Growth19 (fun i : ℕ => ((i:ℝ)+1)^2) := by
  apply of_steps
  intro i
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) i]

theorem Growth19.cubes : Growth19 (fun i : ℕ => ((i:ℝ)+1)^3) := by
  apply of_steps
  intro i
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) i,sq_nonneg (i:ℝ)]

theorem Growth19.dyadic : Growth19 (fun i : ℕ => (2:ℝ)^(i+1)) := by
  apply of_steps
  intro i
  have h : (i:ℝ)+2 ≤ (2:ℝ)^(i+1) := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      rw [pow_succ _ (i+1)]
      push_cast
      linarith only [ih,Nat.cast_nonneg (α:=ℝ) i]
  rw [pow_succ _ (i+1)]
  linarith only [h]

theorem Growth19.recenter {c : ℕ → ℝ} (h : Growth19 c)
    {i j : ℕ} (hne : i ≠ j) {x y : ℝ} (hx : |x - c i| ≤ 1/4) (hy : |y - c j| ≤ 1/4) :
    ((max i j : ℕ) : ℝ)+1 ≤ |x-y| + 1/2 := by
  apply (h i j hne).trans
  rw [show c i - c j = (x-y) - ((x-c i)-(y-c j)) by ring]
  exact (abs_sub _ _).trans (add_le_add le_rfl ((abs_sub _ _).trans
    ((add_le_add hx hy).trans_eq (by norm_num))))

def Gap19 (a : ℕ → ℝ) : Prop := ∀ i j : ℕ, i ≠ j → 1 ≤ |a i - a j|

theorem Gap19.no_collision (h : Gap19 a) : Function.Injective a := by
  intro i j he
  by_contra hn
  have bad := h i j hn
  rw [he,sub_self,abs_zero] at bad
  norm_num at bad

theorem Gap19.separated (h : Gap19 a) (hg : 3*γ ≤ 1) (i j : ℕ) (hne : i ≠ j) :
    3*γ ≤ |a i - a j| := hg.trans (h i j hne)

structure Seed19 (Ω : Set (Frequency d)) (A : Frequency d → ℕ → ℝ)
    (f : Frequency d → MatrixData d) (ρ M r : ℝ) : Prop where
  profile : ∃ c : ℕ → ℝ, Growth19 c ∧ ∀ ω ∈ Ω, ∀ i, |A ω i-c i| ≤ 1/8
  slow : ∀ ω ∈ Ω, ∀ ν ∈ Ω, ∀ i, |A ω i-A ν i| ≤ 1/8*‖ω-ν‖
  input : ∀ ω ∈ Ω, Wiener ρ (f ω) ∧ Anti (f ω) ∧ size ρ (f ω) ≤ M
  variation : ∀ ω ∈ Ω, ∀ ν ∈ Ω, size ρ (f ω - f ν) ≤ r*‖ω-ν‖

theorem Seed18.to19 (h : Seed18 Ω A f ρ M r) : Seed19 Ω A f ρ M r :=
  ⟨⟨_,Growth19.squares,h.near⟩,h.slow,h.input,h.variation⟩

theorem Seed19.distinct (h : Seed19 Ω A f ρ M r) (hx : ω ∈ Ω) : Gap19 (A ω) := by
  obtain ⟨c,hc,hb⟩ := h.profile
  intro i j hne
  have h₀ : (1:ℕ) ≤ max i j := by omega
  have ht : (1:ℝ) ≤ ((max i j : ℕ) : ℝ) := by exact_mod_cast h₀
  have hh := hc.recenter hne ((hb ω hx i).trans (by norm_num : (1:ℝ)/8 ≤ 1/4))
    ((hb ω hx j).trans (by norm_num))
  linarith only [ht,hh]

theorem Seed19.mask (h : Seed19 Ω A f ρ M r) (hx : ω ∈ Ω) (hy : ν ∈ Ω)
    (φ : ℕ → ℕ) (i j : ℕ) :
    (A ω ∘ φ) i = (A ω ∘ φ) j ↔ (A ν ∘ φ) i = (A ν ∘ φ) j := by
  simp only [Function.comp_apply,(h.distinct hx).no_collision.eq_iff,
    (h.distinct hy).no_collision.eq_iff]

theorem Prefix18.current19 (h : Seed19 Ω A f ρ M r) (hp : Paced p r)
    (hg : Stable18 p Ω G) (hx : ω ∈ Ω) {u : Round p ω (A ω ∘ φ) (f ω) n}
    (hu : Prefix18 G p ω (A ω ∘ φ) (f ω) n u) :
    current18 G p A φ f n ω = u.target := by
  obtain ⟨v,hv,eq⟩ := current18_spec (hu.member hx)
  have hl := (hv.compare hp hg hx hx (h.mask hx hx φ) (h.variation _ hx _ hx) hu).1
  rw [sub_self,norm_zero,mul_zero] at hl
  exact eq.trans (sub_eq_zero.mp (norm_le_zero_iff.mp hl))

theorem current19_lip (h : Seed19 Ω A f ρ M r) (hp : Paced p r)
    (hg : Stable18 p Ω G) (hx : ω ∈ region18 G p Ω A φ f n)
    (hy : ν ∈ region18 G p Ω A φ f n) :
    ‖current18 G p A φ f n ω - current18 G p A φ f n ν‖ ≤ 1/8*‖ω-ν‖ := by
  obtain ⟨u,hu,e⟩ := current18_spec hx
  obtain ⟨v,hv,e'⟩ := current18_spec hy
  rw [e,e']
  exact (hu.compare hp hg hx.1 hy.1 (h.mask hx.1 hy.1 φ)
    (h.variation _ hx.1 _ hy.1) hv).1.trans
    (mul_le_mul_of_nonneg_right (hp.slow n) (norm_nonneg _))


theorem matrices_stable19 (p : Ladder ρ γ τ M) (h : Seed19 Ω A f ρ M r) (φ : ℕ → ℕ) :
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

end KAMDrift.MatrixNF

end
end

/- KAMLip.Record -/
section

/-! A step with a tighter residual budget, recording the exact factor inserted
in the ordered product. Forgetting this information recovers the original
transition, so all the spectral tests still apply. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

theorem RawStep.enlarge {L : W d →L[ℂ] W d} {g N s : ℝ} {B C : HS}
    {H : Point d → HS} {R : MatrixData d} {m : ℝ}
    (h : RawStep L g N ω a B F ρ s m C H R) (hm : m ≤ M) :
    RawStep L g N ω a B F ρ s M C H R := by
  obtain ⟨e,he,hu,hc,hg,hx,u,hr,ht,hs⟩ := h.witness
  have hm0 : 0 ≤ m := by linarith only [norm_nonneg e,he]
  have hi : 0 < g⁻¹ := inv_pos.mpr h.pos
  have h2 := mul_le_mul_of_nonneg_left hm zero_le_two
  have h4 : 4*(g⁻¹*m) ≤ 4*(g⁻¹*M) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hi.le) (by norm_num)
  have hq : 4*Real.exp (-(ρ-s)*N)*m ≤ 4*Real.exp (-(ρ-s)*N)*M :=
    mul_le_mul_of_nonneg_left hm (by positivity)
  have j := h.step
  refine ⟨⟨j.positive,j.width,j.input,j.anti,j.sizeBound.trans hm,j.off,j.skew,j.bound.trans h2,
    j.expansion.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hm 2) (by positivity)),
    j.hol,fun z hz => (j.close z hz).trans h4,j.unitary,j.residual,j.residualAnti,
    j.small.trans hq,?_⟩,h.pos,h.opBound,h.tail,⟨e,he.trans h2,hu,hc,hg,hx,u,hr,ht.trans hq,hs⟩⟩
  intro b hb hb'
  have c := j.conjugacy b hb hb'
  exact ⟨c.equation,c.periodic,fun z hz => (c.close z hz).trans h4,c.inverse⟩

def Transition19 (G : Select18 d) (m : ℝ) (u : Round p ω a F n) (v : Round p ω a F (n+1)) :=
  ∃ L C, G n ω u.target L ∧
    RawStep L (p.gap n) (p.cutAt n) ω a u.target u.rem
      (p.width n) (p.width (n+1)) m C (v.hist n) v.rem ∧
    v.target = u.target+C ∧ v.source = u.source ∧ Hop u v

theorem Transition19.old {m : ℝ} {u : Round p ω a F n} {v : Round p ω a F (n+1)}
    (h : Transition19 G m u v) (hm : m ≤ p.cap n) : Transition18 G u v := by
  obtain ⟨L,C,hl,hj,hc⟩ := h
  exact ⟨L,C,v.hist n,hl,hj.enlarge hm,hc⟩

theorem record_move19 (u : Round p ω a F n) {L : W d →L[ℂ] W d}
    {C : HS} {H : Point d → HS} {R : MatrixData d} {m : ℝ} (h : G n ω u.target L)
    (j' : RawStep L (p.gap n) (p.cutAt n) ω a u.target u.rem
      (p.width n) (p.width (n+1)) m C H R) (hm : m ≤ p.cap n) :
    ∃ v : Round p ω a F (n+1), Transition19 G m u v := by
  have j := (j'.enlarge hm).step
  have c := j.conjugacy _ (half_pos p.hr) (p.room _)
  let v : Round p ω a F (n+1) :=
    ⟨u.source,u.target+C,R,Function.update u.hist n H,u.left,u.right.add ⟨j.off,j.skew⟩,
      j.residual,j.residualAnti,j.small.trans (p.next n),by
        rw [chain_push]
        exact u.law.step c (continuousOn_const.add (wiener_cont u.hw (p.room _)))
          (continuousOn_const.add (wiener_cont j.residual (p.room _)))⟩
  refine ⟨v,L,C,h,?_,rfl,rfl,?_⟩
  · simpa only [v,Function.update_self] using j'
  constructor
  · exact fun _ h0 => Function.update_of_ne h0.ne _ _
  · simp only [v,sub_self,norm_zero]; exact mul_nonneg zero_le_two (p.pos _)
  · simpa only [v,add_sub_cancel_left] using j.bound
  · simpa only [v,Function.update_self] using c.equation.1
  · simpa only [v,Function.update_self] using c.periodic
  · simpa only [v,Function.update_self] using j.unitary
  · simp only [v,Function.update_self]; exact c.close

theorem BandFirst18.next19 (s : AutoSize ρ γ τ M r) (hp : Paced p r) (ha : Gap19 (A ω))
    (h : BandFirst18 p A φ f ω) {u : Round p ω (A ω ∘ φ) (f ω) n}
    (hu : Prefix18 (matrices18 p A φ) p ω (A ω ∘ φ) (f ω) n u) {m : ℝ}
    (hb : size (p.width n) u.rem ≤ m) (hm : m ≤ p.cap n) :
    ∃ v, Transition19 (matrices18 p A φ) m u v := by
  have hi := ha.no_collision
  have sep (i j : ℕ) (hne : i ≠ j) : 3*γ ≤ |A ω i - A ω j| :=
    ha.separated (by linarith [s.gap] : 3*γ ≤ 1) i j hne
  obtain ⟨R,t⟩ := h.band s.exponent hp.mono sep hu
  have hoff (i j : ℕ) (ne : φ i ≠ φ j) := u.right.off i j (fun e => ne (hi e))
  have hs : 2/p.margin n ≤ (p.gap n)⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (p.margin_pos n) (p.gap_pos n),one_mul]
    exact (p.margin_bounds n).1
  have hsmall := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr (p.gap_pos n).le)
  obtain ⟨C,H,Y,hY⟩ := raw_step (t.assemble_bound.trans hs) (t.assemble_skew u.right.skew)
    (fun e k i => t.assemble_equation hi hoff (p.nn n) e k i.1 i.2) (p.gap_pos n)
    (p.width_pos _) (p.drop n) u.hw u.ha hb (hsmall.trans ((p.fee_bound n).trans (by norm_num)))
  exact record_move19 u (G:=matrices18 p A φ) ⟨R,t,rfl⟩ hY hm

end KAMDrift.MatrixNF

end
end

/- KAMLip.Trace -/
section

/-! Keep the actual products of a run with the improved tail budget.
The same run witnesses the limiting dynamics and the parameter estimates. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology

variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ}
variable {ρ γ τ M : ℝ} {p : Ladder ρ γ τ M} {F : MatrixData d}
variable {G : Select18 d}

def Trace19 (G : Select18 d) (p : Ladder ρ γ τ M) (ω : Frequency d)
    (a : ℕ → ℝ) (F : MatrixData d) (T : Point d → V →L[ℂ] V) :=
  ∃ v : ∀ n, Round p ω a F n, (v 0).rem = F ∧
    (∀ n, Prefix18 G p ω a F n (v n)) ∧
    (∀ n, Transition19 G (mass19 τ M n) (v n) (v (n+1))) ∧
    TendstoUniformlyOn (chain (history v)) T atTop (strip d (ρ/2))

theorem close19 (ht : Tight19 p) (hm0 : 0 ≤ M) (hc : ∀ n, mass19 τ M n ≤ p.cap n)
    (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M)
    (step : ∀ n u, Prefix18 G p ω a F n u → size (p.width n) u.rem ≤ mass19 τ M n →
      ∃ v : Round p ω a F (n+1), Transition19 G (mass19 τ M n) u v) :
    ∃ B T, Ends18 G p ω a F B ∧ Kept a B ∧ ‖B‖ ≤ 4*M ∧
      BlockFlow ω a (synth F) B T (ρ/2) (16*p.fee 0) ∧ Trace19 G p ω a F T := by
  let u := initial p ω a hf ha hm
  let I := fun n (w : Round p ω a F n) =>
    Prefix18 G p ω a F n w ∧ size (p.width n) w.rem ≤ mass19 τ M n
  have hi : I 0 u := by
    refine ⟨.start hf ha hm,?_⟩
    simpa only [u,initial,p.start,mass19,factor19,pow_zero,one_pow,mul_one] using hm
  obtain ⟨v,hv,hp,hj⟩ := run_rounds I (fun n => Transition19 G (mass19 τ M n)) u hi (by
    intro n w hw
    obtain ⟨y,hy⟩ := step n w hw.1 hw.2
    refine ⟨y,⟨hw.1.next (hy.old (hc n)),?_⟩,hy⟩
    obtain ⟨_,_,_,h,_⟩ := hy
    exact h.step.small.trans (mass19_step hm0 (ht n) n))
  have hip (n : ℕ) : Hop (v n) (v (n+1)) ∧ (v (n+1)).source = (v n).source := by
    obtain ⟨_,_,_,_,_,he,hh⟩ := hj n
    exact ⟨hh,he⟩
  obtain ⟨A,B,T,hA,hB,_,hb,_,hM,hprod,hT⟩ := product_limit hf v (by rw [hv];rfl)
    (by rw [hv];rfl) (fun n => (hip n).1)
  have he (n : ℕ) : (v n).source = 0 := by
    induction n with
    | zero => rw [hv]; rfl
    | succ n ih => exact (hip n).2.trans ih
  have hz : A = 0 := tendsto_nhds_unique hA
    (tendsto_const_nhds.congr (fun n => (he n).symm))
  simp only [hz,sub_zero] at hT
  exact ⟨B,T,⟨v,fun n => (hp n).1,hB⟩,hb,hM,hT,
    ⟨v,by rw [hv];rfl,fun n => (hp n).1,hj,hprod⟩⟩

end KAMDrift.MatrixNF

end
end

/- KAMLip.Product -/
section

/-! Uniform dependence of limiting products with geometrically decaying
increments. A fixed envelope avoids division by a vanishing initial fee. -/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

theorem chain_lip19 {d : ℕ} {ρ γ τ M : ℝ} {p : Ladder ρ γ τ M}
    {X Y : ℕ → Point d → HS} {T U : Point d → V →L[ℂ] V} {D : ℝ}
    (hx : ∀ n z, z ∈ strip d (ρ/2) → ‖X n z‖ ≤ 4*p.fee n)
    (hy : ∀ n z, z ∈ strip d (ρ/2) → ‖Y n z‖ ≤ 4*p.fee n)
    (hd : 0 ≤ D)
    (hl : ∀ n z, z ∈ strip d (ρ/2) → ‖X n z - Y n z‖ ≤ D*(1/2:ℝ)^n)
    (ht : TendstoUniformlyOn (chain X) T atTop (strip d (ρ/2)))
    (hu : TendstoUniformlyOn (chain Y) U atTop (strip d (ρ/2))) :
    ∀ z ∈ strip d (ρ/2), ‖T z-U z‖ ≤ 8*D := by
  let b := fun n : ℕ => (1/8:ℝ)*(1/2:ℝ)^n
  have hs : Summable b := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left _
  have hn (n : ℕ) : 0 ≤ b n := by unfold b; positivity
  have he : ∑' n, b n ≤ 1/4 := by
    unfold b
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    norm_num
  have hb (n : ℕ) : 4*p.fee n ≤ b n := by
    rw [p.fee_eq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [p.fee_bound 0] : 4*p.fee 0 ≤ 1/8)
      (by positivity)
  intro z hz
  have h := product_bounds hs hn he le_rfl (show 0 ≤ 8*D by positivity)
    (X:=X) (Y:=Y) (fun n w hw => (hx n w hw).trans (hb n))
    (fun n w hw => (hy n w hw).trans (hb n))
    (fun n w hw => (hl n w hw).trans_eq (by unfold b; ring)) ht hu z hz
  simpa only [one_mul] using h.2

end KAMDrift.MatrixNF

end
end

/- KAMLip.Compare -/
section

/-! Pairwise estimates along actual runs. The histories occur in the same
convergence statements which give the block dynamics. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F F' : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

theorem Trace19.lip {T U : Point d → V →L[ℂ] V}
    (s : AutoSize ρ γ τ M r) (hp : Paced p r) (ht : Tight19 p)
    (hg : Stable18 p Ω G) (hx : ω ∈ Ω) (hy : ν ∈ Ω)
    (mask : ∀ i j, a i = a j ↔ a' i = a' j) (hf : size ρ (F-F') ≤ r*‖ω-ν‖)
    (hT : Trace19 G p ω a F T) (hU : Trace19 G p ν a' F' U) :
    ∀ z ∈ strip d (ρ/2), ‖T z-U z‖ ≤ 32*p.gaugeCost19 r*‖ω-ν‖ := by
  obtain ⟨v,hv₀,hv,vstep,vt⟩ := hT
  obtain ⟨w,hw₀,hw,wstep,wt⟩ := hU
  have h (j) (hR : size (p.width j) ((v j).rem-(w j).rem) ≤ rate19 τ r j*‖ω-ν‖) :
      size (p.width (j+1)) ((v (j+1)).rem-(w (j+1)).rem) ≤ rate19 τ r (j+1)*‖ω-ν‖ ∧
      ∀ z ∈ strip d (ρ/2), ‖history v j z-history w j z‖ ≤
        4*p.gaugeCost19 r*‖ω-ν‖*(1/2:ℝ)^j := by
    obtain ⟨L,_,hL,hj,_⟩ := vstep j
    obtain ⟨L',_,hL',hj',_⟩ := wstep j
    have hB := ((hv j).compare hp hg hx hy mask hf (hw j)).1
    have hl := hg j ω hx ν hy _ _ _ _ hL hL'
      (hB.trans (mul_le_mul_of_nonneg_right (hp.slow j) (norm_nonneg _)))
    have he := hj.variation hj' mask ((hp.small19 s.exponent j).trans (by norm_num)) hR hl
    have hm : 0 ≤ mass19 τ M j := mul_nonneg s.mass (sq_nonneg _)
    have hr : 0 ≤ rate19 τ r j := mul_nonneg s.rate (factor19_pos τ j).le
    constructor
    · rw [rate19_step]
      exact he.2.1.trans (fast_budget19 s.exponent (p.gap_pos j) hm (p.nn j)
        (Real.exp_pos _).le (ht j) (norm_nonneg _) hr
        (hp.small19 s.exponent j) (hp.budget19 s.exponent j))
    intro z hz
    apply (he.2.2 z (mem_larger hz (p.room j).le)).trans
    exact (mul_le_mul_of_nonneg_left (hp.move19 s.exponent s.mass j (norm_nonneg (ω-ν)))
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)
  have hR (j) : size (p.width j) ((v j).rem-(w j).rem) ≤ rate19 τ r j*‖ω-ν‖ := by
    induction j with
    | zero => simpa only [p.start,hv₀,hw₀,rate19,factor19,pow_zero,mul_one] using hf
    | succ j ih => exact (h j ih).1
  have vsize (j) : ∀ z ∈ strip d (ρ/2), ‖history v j z‖ ≤ 4*p.fee j := by
    obtain ⟨_,_,_,_,_,_,hh⟩ := vstep j
    exact hh.size
  have wsize (j) : ∀ z ∈ strip d (ρ/2), ‖history w j z‖ ≤ 4*p.fee j := by
    obtain ⟨_,_,_,_,_,_,hh⟩ := wstep j
    exact hh.size
  have hn : 0 ≤ 4*p.gaugeCost19 r*‖ω-ν‖ :=
    mul_nonneg (mul_nonneg (by norm_num) hp.cost19_nn) (norm_nonneg _)
  intro z hz
  exact (chain_lip19 (p:=p) vsize wsize hn (fun j => (h j (hR j)).2)
    vt wt z hz).trans_eq (by ring)

end KAMDrift.MatrixNF

end
end

/- KAMLip.Inverse -/
section

/-! A canonical holomorphic inverse, with quantitative parameter control
on the complex strip for the map, its inverse and their angular derivatives. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Metric

variable {d : ℕ} {S : Set (Frequency d)} {ρ L c : ℝ}
variable {A : Frequency d → ℕ → ℝ} {P : Frequency d → Point d → HS} {B : Frequency d → HS}
variable {T : Frequency d → Point d → V →L[ℂ] V}

/-- Cauchy's estimate applied to a parameter difference on the entire strip.
The derivative here is in the complex angle variables. -/
theorem angle_lip19 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Frequency d → Point d → E}
    (hr : 0 < ρ) (hf : ∀ x ∈ S, DifferentiableOn ℂ (F x) (strip d (ρ/2)))
    (hl : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ strip d (ρ/2), ‖F x z-F y z‖ ≤ L*‖x-y‖) :
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ strip d (ρ/4),
      ‖fderiv ℂ (F x) z - fderiv ℂ (F y) z‖ ≤ 4*L/ρ*‖x-y‖ := by
  intro x hx y hy z hz
  have hm : closedBall z (ρ/4) ⊆ strip d (ρ/2) := by
    intro w hw
    have hz' : z ∈ strip d (ρ/2 - ρ/4) := by rwa [show ρ/2 - ρ/4 = ρ/4 by ring]
    rw [mem_closedBall,dist_eq_norm] at hw
    simpa only [add_sub_cancel] using strip_shift hz' hw
  have hz' := mem_larger hz (by linarith only [hr] : ρ/4 ≤ ρ/2)
  have ho := open_strip d (ρ/2)
  rw [← fderiv_sub ((hf x hx).differentiableAt (ho.mem_nhds hz'))
    ((hf y hy).differentiableAt (ho.mem_nhds hz'))]
  exact (KAMGeneral.Ten.hol_derivative_bound ho ((hf x hx).sub (hf y hy))
    (by positivity : 0 < ρ/4) hm ((norm_nonneg _).trans (hl x hx y hy z hz'))
    (hl x hx y hy)).trans_eq (by ring)

structure Inverse19 (S : Set (Frequency d)) (T Q : Frequency d → Point d → V →L[ℂ] V)
    (ρ L : ℝ) : Prop where
  hol : ∀ x ∈ S, DifferentiableOn ℂ (Q x) (strip d (ρ/2))
  periodic : ∀ x ∈ S, ∀ z ∈ strip d (ρ/2), ∀ m : Mode d,
    Q x (z + lift (fun i => 2*Real.pi*(m i : ℝ))) = Q x z
  exactInv : ∀ x ∈ S, ∀ z ∈ strip d (ρ/2),
    ‖Q x z‖ ≤ 2 ∧ T x z * Q x z = 1 ∧ Q x z * T x z = 1
  lip : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ strip d (ρ/2), ‖Q x z-Q y z‖ ≤ 4*L*‖x-y‖
  directAngle : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ strip d (ρ/4),
    ‖fderiv ℂ (T x) z - fderiv ℂ (T y) z‖ ≤ 4*L/ρ*‖x-y‖
  inverseAngle : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ strip d (ρ/4),
    ‖fderiv ℂ (Q x) z - fderiv ℂ (Q y) z‖ ≤ 16*L/ρ*‖x-y‖

theorem inverse19 (hr : 0 < ρ)
    (hf : ∀ x ∈ S, BlockFlow x (A x) (P x) (B x) (T x) (ρ/2) c)
    (hl : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ strip d (ρ/2), ‖T x z-T y z‖ ≤ L*‖x-y‖) :
    ∃ Q, Inverse19 S T Q ρ L := by
  let Q := fun x z => Ring.inverse (T x z)
  have hi (x) (hx : x ∈ S) (z) (hz : z ∈ strip d (ρ/2)) :
      IsUnit (T x z) ∧ ‖Q x z‖ ≤ 2 ∧ T x z * Q x z = 1 ∧ Q x z * T x z = 1 := by
    obtain ⟨R,hr',he⟩ := (hf x hx).inverse z hz
    have h₁ : T x z * R = 1 := by ext v : 1; exact (he v).1
    have h₂ : R * T x z = 1 := by ext v : 1; exact (he v).2
    let u : (V →L[ℂ] V)ˣ := ⟨T x z,R,h₁,h₂⟩
    have hq : Q x z = R := Ring.inverse_unit u
    rw [hq]
    exact ⟨u.isUnit,hr',h₁,h₂⟩
  have hq (x) (hx : x ∈ S) : DifferentiableOn ℂ (Q x) (strip d (ρ/2)) :=
    (hf x hx).hol.inverse fun z hz => (hi x hx z hz).1
  have hd (x) (hx : x ∈ S) (y) (hy : y ∈ S) (z) (hz : z ∈ strip d (ρ/2)) :
      ‖Q x z-Q y z‖ ≤ 4*L*‖x-y‖ := by
    obtain ⟨_,h₁,_,h₂⟩ := hi x hx z hz
    obtain ⟨_,h₃,h₄,_⟩ := hi y hy z hz
    have he : Q x z-Q y z = Q x z*(T y z-T x z)*Q y z := by
      rw [mul_sub,sub_mul,h₂,mul_assoc,h₄,mul_one,one_mul]
    rw [he]
    have hb : ‖T y z-T x z‖ ≤ L*‖x-y‖ := by rw [norm_sub_rev]; exact hl x hx y hy z hz
    have hh := (norm_mul_le (Q x z) (T y z-T x z)).trans
      (mul_le_mul h₁ hb (norm_nonneg _) zero_le_two)
    exact ((norm_mul_le _ _).trans (mul_le_mul hh h₃ (norm_nonneg _)
      ((norm_nonneg _).trans hh))).trans_eq (by ring)
  refine ⟨Q,hq,?_,fun x hx z hz => (hi x hx z hz).2,hd,
    angle_lip19 hr (fun x hx => (hf x hx).hol) hl,?_⟩
  · intro x hx z hz m
    exact congrArg Ring.inverse ((hf x hx).periodic z hz m)
  · intro x hx y hy z hz
    exact (angle_lip19 hr hq hd x hx y hy z hz).trans_eq (by ring)

end KAMDrift.MatrixNF

end
end

/- KAMLip.Angular -/
section

/-! Full angular jets of the conjugating map and its inverse.

The compact-disk argument for complex smoothness is adapted from the earlier
finite-dimensional development (WhitneyNemyBase, TenHolNemy, WhitneyDisk,
TenHolTube and TenDerivative). It is included locally so that the proof does
not depend on the finite-dimensional KAM construction. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Metric Filter Topology
open scoped ContDiff

namespace AngularAux19

section
variable (T : Type*) [TopologicalSpace T]
    {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {f : E → F} {U : Set E}

def pointwise (f : E → F) (u : C(T,E)) : C(T,F) := by
  classical
  exact if h : Continuous (f ∘ u) then ⟨f ∘ u,h⟩ else 0

variable {T}

theorem pointwise_apply {u : C(T,E)} (hc : ContinuousOn f U)
    (hu : ∀ t, u t ∈ U) (t : T) : pointwise T f u t = f (u t) := by
  unfold pointwise
  rw [dif_pos (hc.comp_continuous u.continuous hu)]
  rfl

variable (T) [CompactSpace T]

theorem pointwise_open (ho : IsOpen U) :
    IsOpen {u : C(T,E) | ∀ t, u t ∈ U} := by
  simpa only [Set.range_subset_iff] using
    (ContinuousMap.isOpen_setOfPred_range_subset (X := T) ho)

end

section
section

variable (T : Type*) [TopologicalSpace T] [CompactSpace T]
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [NormedSpace ℂ E] [NormedSpace ℂ F]

def cPointwiseLinear : C(T,E →L[ℂ] F) →L[ℂ] C(T,E) →L[ℂ] C(T,F) := by
  let a := fun (u : C(T,E →L[ℂ] F)) (v : C(T,E)) =>
    (⟨fun t => u t (v t), u.continuous.clm_apply v.continuous⟩ : C(T,F))
  let b := LinearMap.mk₂ ℂ a
    (fun u v w => by ext t; rfl)
    (fun c u w => by ext t; rfl)
    (fun u v w => by ext t; exact map_add (u t) _ _)
    (fun c u v => by ext t; exact map_smul (u t) _ _)
  refine LinearMap.mkContinuous₂ (𝕜 := ℂ) (𝕜₂ := ℂ) (𝕜₃ := ℂ) (E := C(T,E →L[ℂ] F)) (F := C(T,E)) (G := C(T,F)) (σ₂₃ := RingHom.id ℂ) (σ₁₃ := RingHom.id ℂ) b 1 fun u v => ?_
  rw [one_mul]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  exact ((u t).le_opNorm (v t)).trans (mul_le_mul (u.norm_coe_le_norm t)
    (v.norm_coe_le_norm t) (norm_nonneg (v t)) (norm_nonneg u))

theorem cPointwiseLinear_apply (u : C(T,E →L[ℂ] F)) (v : C(T,E)) (t : T) :
    cPointwiseLinear T u v t = u t (v t) := rfl


end

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {U : Set E} {ε : ℝ}

private theorem uniform_remainder (ho : IsOpen U) (hf : ContDiffOn ℂ 1 f U)
    {K : Set E} (hk : IsCompact K) (hs : K ⊆ U) (he : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ x ∈ K,
      ‖f (x+v) - f x - fderiv ℂ f x v‖ ≤ ε * ‖v‖ := by
  refine hk.eventually_forall_of_forall_eventually (P := fun v x =>
    ‖f (x+v) - f x - fderiv ℂ f x v‖ ≤ ε * ‖v‖) ?_
  intro x hx
  have hd := hf.contDiffAt (ho.mem_nhds (hs hx))
  have h₁ := (hd.hasStrictFDerivAt (by simp)).isLittleO.def (half_pos he)
  have hD : ContDiffOn ℂ 0 (fderiv ℂ f) U := hf.fderiv_of_isOpen ho (by simp)
  have h₂ := (hD.continuousOn.continuousAt (ho.mem_nhds (hs hx))).tendsto.eventually
    (Metric.ball_mem_nhds _ (half_pos he))
  have hh : Tendsto (fun p : E × E => (p.2+p.1,p.2)) (𝓝 (0,x)) (𝓝 (x,x)) := by
    have h : Continuous (fun p : E × E => (p.2+p.1,p.2)) := by fun_prop
    simpa using h.tendsto (0,x)
  filter_upwards [hh.eventually h₁,continuous_snd.continuousAt.tendsto.eventually h₂] with p hp hv
  change ‖f (p.2+p.1) - f p.2 - fderiv ℂ f x (p.2+p.1-p.2)‖ ≤
    ε/2 * ‖p.2+p.1-p.2‖ at hp
  rw [add_sub_cancel_left] at hp
  have hD : ‖fderiv ℂ f x - fderiv ℂ f p.2‖ ≤ ε/2 := by
    rw [← dist_eq_norm,dist_comm]
    exact (Metric.mem_ball.mp hv).le
  have hE := ((fderiv ℂ f x - fderiv ℂ f p.2).le_opNorm p.1).trans
    (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have H := (norm_add_le _ _).trans (add_le_add hp hE)
  rw [_root_.sub_apply,sub_add_sub_cancel,← add_mul,add_halves] at H
  exact H

theorem cPointwise_hasFDerivAt (ho : IsOpen U) (hf : ContDiffOn ℂ 1 f U)
    {u : C(T,E)} (hu : ∀ t, u t ∈ U) :
    HasFDerivAt (pointwise T f)
      (cPointwiseLinear T (pointwise T (fderiv ℂ f) u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε he
  have hD : ContDiffOn ℂ 0 (fderiv ℂ f) U := hf.fderiv_of_isOpen ho (by simp)
  have hh := uniform_remainder ho hf (isCompact_range u.continuous)
    (Set.range_subset_iff.mpr hu) he
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff_ball.mp hh
  have ht : Tendsto (fun v : C(T,E) => u+v) (𝓝 0) (𝓝 u) := by
    simpa using! (continuous_const.add continuous_id' : Continuous (fun v : C(T,E) => u+v)).tendsto 0
  filter_upwards [ht ((pointwise_open T ho).mem_nhds hu),Metric.ball_mem_nhds _ hδ] with v hv hV
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  have hb : v t ∈ Metric.ball (0 : E) δ := by
    rw [Metric.mem_ball,dist_zero_right] at hV ⊢
    exact (v.norm_coe_le_norm t).trans_lt hV
  rw [ContinuousMap.sub_apply,ContinuousMap.sub_apply,pointwise_apply hf.continuousOn hv,
    pointwise_apply hf.continuousOn hu,cPointwiseLinear_apply,pointwise_apply hD.continuousOn hu]
  exact (H _ hb _ (Set.mem_range_self t)).trans
    (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm t) he.le)

omit [NormedSpace ℂ E] [NormedSpace ℂ F] in
private theorem continuous_pointwise (hf : ContinuousOn f U) :
    ContinuousOn (pointwise T f) {u : C(T,E) | ∀ t, u t ∈ U} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let S := {u : C(T,E) | ∀ t, u t ∈ U}
  let g : ↥S × T → E := fun x => x.1.val x.2
  have hg : Continuous g :=
    (continuous_subtype_val.comp continuous_fst).eval continuous_snd
  apply ContinuousMap.continuous_of_continuous_uncurry
  refine (hf.comp_continuous hg (fun x => x.1.property x.2)).congr ?_
  intro x
  exact (pointwise_apply hf x.1.property x.2).symm

theorem cPointwise_contDiffOn_nat (T : Type*) [TopologicalSpace T] [CompactSpace T]
    (ho : IsOpen U) (n : ℕ) (hf : ContDiffOn ℂ n f U) :
    ContDiffOn ℂ n (pointwise T f) {u : C(T,E) | ∀ t, u t ∈ U} := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact continuous_pointwise hf.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ] at hf
    have h1 : ContDiffOn ℂ 1 f U := hf.of_le (by simp)
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen (pointwise_open T ho)]
    refine ⟨fun _ hu => (cPointwise_hasFDerivAt ho h1 hu).differentiableAt.differentiableWithinAt,
      by simp,?_⟩
    have hD : ContDiffOn ℂ n (fderiv ℂ f) U := hf.fderiv_of_isOpen ho le_rfl
    have hl : ContDiff ℂ n (cPointwiseLinear T (E := E) (F := F)) :=
      ContinuousLinearMap.contDiff (𝕜 := ℂ) (E := C(T,E →L[ℂ] F))
        (F := C(T,E) →L[ℂ] C(T,F)) (cPointwiseLinear T)
    have hm := hl.comp_contDiffOn (ih hD)
    exact hm.congr (fun _ hu => (cPointwise_hasFDerivAt ho h1 hu).fderiv)

end

section
variable {F : Type} [NormedAddCommGroup F] {R : ℝ}

abbrev probeDisk (R : ℝ) := ↥(closedBall (0 : ℂ) R)

instance (R : ℝ) : CompactSpace (probeDisk R) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

def diskLift (g : C(probeDisk R,F)) (t : ℂ) : F := by
  classical
  exact if h : t ∈ closedBall (0 : ℂ) R then g ⟨t,h⟩ else 0

theorem diskLift_eq (g : C(probeDisk R,F)) {t : ℂ} (h : t ∈ closedBall (0 : ℂ) R) :
    diskLift g t = g ⟨t,h⟩ := by
  simp only [diskLift,dif_pos h]

theorem diskLift_sphere (g : C(probeDisk R,F)) :
    ContinuousOn (diskLift g) (sphere 0 R) := by
  apply ContinuousOn.mono _ sphere_subset_closedBall
  rw [continuousOn_iff_continuous_domRestrict]
  exact g.continuous.congr fun x => (diskLift_eq g x.property).symm

variable [NormedSpace ℂ F]

private theorem diskCauchy_sub (hR : 0 < R) (g h : C(probeDisk R,F)) :
    Complex.cderiv R (diskLift (g - h)) 0 =
      Complex.cderiv R (diskLift g) 0 - Complex.cderiv R (diskLift h) 0 := by
  rw [← Complex.cderiv_sub hR (diskLift_sphere g) (diskLift_sphere h)]
  unfold Complex.cderiv
  congr 1
  apply circleIntegral.integral_congr hR.le
  intro x hx
  dsimp only
  rw [Pi.sub_apply,diskLift_eq _ (sphere_subset_closedBall hx),
    diskLift_eq _ (sphere_subset_closedBall hx),diskLift_eq _ (sphere_subset_closedBall hx)]
  rfl

def diskCauchy (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] (hR : 0 < R) :
    C(probeDisk R,F) →L[ℂ] F := by
  let L : C(probeDisk R,F) →ₗ[ℂ] F :=
    { toFun := fun g => Complex.cderiv R (diskLift g) 0
      map_add' := by
        intro g h
        have hh := diskCauchy_sub hR (g+h) h
        rw [add_sub_cancel_right] at hh
        exact (eq_sub_iff_add_eq.mp hh).symm
      map_smul' := by
        intro c g
        rw [RingHom.id_apply,Complex.cderiv,Complex.cderiv,smul_comm c,
          ← circleIntegral.integral_smul c]
        congr 1
        refine circleIntegral.integral_congr hR.le (fun x hx => ?_)
        rw [diskLift_eq _ (sphere_subset_closedBall hx), diskLift_eq _ (sphere_subset_closedBall hx),
          ContinuousMap.smul_apply,smul_comm c] }
  refine L.mkContinuous R⁻¹ fun g => ?_
  rw [inv_mul_eq_div]
  apply Complex.norm_cderiv_le hR
  intro t ht
  rw [diskLift_eq _ (sphere_subset_closedBall ht)]
  exact g.norm_coe_le_norm _

theorem diskCauchy_eq [CompleteSpace F] (hR : 0 < R) {f : ℂ → F} {g : C(probeDisk R,F)}
    {U : Set ℂ} (ho : IsOpen U) (hd : DifferentiableOn ℂ f U)
    (hm : closedBall 0 R ⊆ U) (he : ∀ t, g t = f t) : diskCauchy F hR g = deriv f 0 := by
  rw [← Complex.cderiv_eq_deriv ho hd hR hm]
  change Complex.cderiv R (diskLift g) 0 = _
  unfold Complex.cderiv
  congr 1
  refine circleIntegral.integral_congr hR.le (fun x hx => ?_)
  rw [diskLift_eq _ (sphere_subset_closedBall hx),he]

end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {U : Set E} {f : E → F}

private theorem complex_direction_smooth (ho : IsOpen U) (hd : DifferentiableOn ℂ f U)
    {n : ℕ} (hf : ContDiffOn ℂ n f U) (v : E) {x : E} (hx : x ∈ U) :
    ContDiffAt ℂ n (fun y => fderiv ℂ f y v) x := by
  let line := fun (y : E) (t : ℂ) => y + t • v
  have hl (y : E) : Differentiable ℂ (line y) := by unfold line; fun_prop
  have h0 (y : E) : y = line y 0 := by simp [line]
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hl x).continuous.continuousAt (x := 0) (ho.mem_nhds (show line x 0 ∈ U from h0 x ▸ hx)))
  let V : C(probeDisk R,E) := ⟨fun t => (t : ℂ) • v, by fun_prop⟩
  let L := fun y : E => (ContinuousLinearMap.const ℂ (probeDisk R)) y + V
  have hL : ContDiff ℂ n L :=
    (ContinuousLinearMap.const ℂ (probeDisk R) (M := E)).contDiff.add contDiff_const
  have hu : ∀ t, L x t ∈ U := fun t => hsub t.property
  have hC := (cPointwise_contDiffOn_nat (probeDisk R) ho n hf).contDiffAt
    ((pointwise_open _ ho).mem_nhds hu)
  let D := diskCauchy F hR
  apply (D.contDiff.contDiffAt.comp x (hC.comp x hL.contDiffAt)).congr_of_eventuallyEq
  have hm : ∀ᶠ y in 𝓝 x, ∀ t, L y t ∈ U :=
    hL.continuous.continuousAt.eventually ((pointwise_open _ ho).eventually_mem hu)
  filter_upwards [hm,ho.mem_nhds hx] with y hy hyy
  have hclosed : closedBall (0 : ℂ) R ⊆ line y ⁻¹' U := fun t ht => hy ⟨t,ht⟩
  have he : HasDerivAt (line y) v 0 := by
    simpa only [id_eq,one_smul] using! (((hasDerivAt_id (0:ℂ)).smul_const v).const_add y)
  have hg := (hd.differentiableAt (ho.mem_nhds hyy)).hasFDerivAt
  change fderiv ℂ f y v = diskCauchy F hR (pointwise (probeDisk R) f (L y))
  rw [diskCauchy_eq hR (ho.preimage (hl y).continuous)
    (hd.comp (hl y).differentiableOn (Set.mapsTo_preimage (line y) U)) hclosed
    (fun t => pointwise_apply (u := L y) hd.continuousOn hy t),
    (hg.comp_hasDerivAt_of_eq 0 he (h0 y)).deriv, hg.fderiv]

theorem complex_hol_smooth [FiniteDimensional ℂ E] (ho : IsOpen U)
    (hd : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact hd.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho,contDiffOn_clm_apply]
    exact ⟨hd, by simp, fun v _ hx =>
      (complex_direction_smooth ho hd ih v hx).contDiffWithinAt⟩

end

section
open KAMGeneral.Ten
variable {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : F → G} {c : F} {R B r : ℝ}

theorem hol_iterated_bound (hg : ContDiffOn ℂ ∞ g (ball c R)) (hB : 0 ≤ B)
    (hb : ∀ x ∈ ball c R, ‖g x‖ ≤ B) (hr : 0 < r) (m : ℕ) (x : F)
    (hx : dist x c + m*r < R) : ‖iteratedFDeriv ℂ m g x‖ ≤ B*(r⁻¹)^m := by
  induction m generalizing G R B with
  | zero =>
    simpa only [norm_iteratedFDeriv_zero,pow_zero,mul_one] using
      hb x (mem_ball.mpr (by simpa using hx))
  | succ n ih =>
    have sub : ball c (R-r) ⊆ ball c R := ball_subset_ball (sub_le_self _ hr.le)
    have hd := (hg.fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).mono sub
    have he (y : F) (hy : y ∈ ball c (R-r)) : ‖fderiv ℂ g y‖ ≤ B/r := by
      refine hol_derivative_bound isOpen_ball (hg.differentiableOn (by simp)) hr ?_ hB hb
      intro z hz
      rw [mem_closedBall] at hz
      rw [mem_ball] at hy ⊢
      linarith [dist_triangle z y c]
    have hx' : dist x c + n*r < R-r := by
      rw [Nat.cast_succ] at hx
      linarith
    rw [← norm_iteratedFDeriv_fderiv]
    exact (ih hd (div_nonneg hB hr.le) he hx').trans_eq (by rw [div_eq_mul_inv,pow_succ]; ring)

end

end AngularAux19

variable {d : ℕ} {S : Set (Frequency d)} {ρ L c : ℝ}

/-- Full complex angular derivatives, with a Lipschitz estimate for their
dependence on the parameter. Order zero includes the maps themselves. -/
def Angular19 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Set (Frequency d)) (F : Frequency d → Point d → E) (ρ L : ℝ) : Prop :=
  ∀ k : ℕ, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ strip d (ρ/4),
    ‖iteratedFDeriv ℂ k (F x) z - iteratedFDeriv ℂ k (F y) z‖ ≤
      (4*((k:ℝ)+1)/ρ)^k * L * ‖x-y‖

/-- Split the angular loss ρ/4 into k+1 equal parts, keeping one part
in reserve for the strict inequality at the last Cauchy estimate. -/
theorem angular19 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {F : Frequency d → Point d → E}
    (hr : 0 < ρ) (hf : ∀ x ∈ S, DifferentiableOn ℂ (F x) (strip d (ρ/2)))
    (hl : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ strip d (ρ/2), ‖F x z-F y z‖ ≤ L*‖x-y‖) :
    Angular19 S F ρ L := by
  intro k x hx y hy z hz
  have hm : ball z (ρ/4) ⊆ strip d (ρ/2) := by
    intro w hw
    have hz' : z ∈ strip d (ρ/2 - ρ/4) := by rwa [show ρ/2 - ρ/4 = ρ/4 by ring]
    rw [mem_ball,dist_eq_norm] at hw
    simpa only [add_sub_cancel] using strip_shift hz' hw.le
  have ho := open_strip d (ρ/2)
  have hs (a) (ha : a ∈ S) := AngularAux19.complex_hol_smooth ho (hf a ha)
  have hz' := ho.mem_nhds (hm (mem_ball_self (by positivity)))
  have hD (a) (ha : a ∈ S) : ContDiffAt ℂ k (F a) z :=
    ((contDiffOn_infty.mp (hs a ha)) k).contDiffAt hz'
  rw [← iteratedFDeriv_sub_apply (hD x hx) (hD y hy)]
  let r := ρ/(4*((k:ℝ)+1))
  have hr' : 0 < r := by unfold r; positivity
  have hk : dist z z + (k:ℝ)*r < ρ/4 := by
    rw [dist_self,zero_add]
    unfold r
    field_simp
    linarith
  have hnonneg := (norm_nonneg _).trans (hl x hx y hy z (hm (mem_ball_self (by positivity))))
  have he : r⁻¹ = 4*((k:ℝ)+1)/ρ := by unfold r; rw [inv_div]
  exact (AngularAux19.hol_iterated_bound (((hs x hx).sub (hs y hy)).mono hm) hnonneg
    (fun w hw => hl x hx y hy w (hm hw)) hr' k z hk).trans_eq (by rw [he]; ring)

variable {A : Frequency d → ℕ → ℝ} {P : Frequency d → Point d → HS} {B : Frequency d → HS}
variable {T : Frequency d → Point d → V →L[ℂ] V}

theorem inverse_angular19 (hr : 0 < ρ)
    (hf : ∀ x ∈ S, BlockFlow x (A x) (P x) (B x) (T x) (ρ/2) c)
    (hl : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ strip d (ρ/2), ‖T x z-T y z‖ ≤ L*‖x-y‖) :
    ∃ Q, Inverse19 S T Q ρ L ∧ Angular19 S T ρ L ∧ Angular19 S Q ρ (4*L) := by
  obtain ⟨Q,hq⟩ := inverse19 hr hf hl
  exact ⟨Q,hq,angular19 hr (fun x hx => (hf x hx).hol) hl,angular19 hr hq.hol hq.lip⟩

end KAMDrift.MatrixNF

end
end

/- KAMLip.GrowthCharge -/
section

/-! Frequency exclusion with branch windows that grow at different rates.
When branch offsets are common to all shells, one diagonal pair suffices
for each ordered pair of branches, even with no spatial decay. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Divisor MeasureTheory
open scoped ENNReal

variable {d n : ℕ} {D t γ u v : ℝ} {Ω : Set (Frequency (n+1))}

/-- Every extended branch has the same reference profile. -/
structure Regular19 (c : ℕ → ℝ) (a : Frequency d → ℕ → ℝ) : Prop where
  growth : Growth19 c
  near : ∀ x i, |a x i - c i| ≤ 1/4
  slow : ∀ x y i, |a x i - a y i| ≤ 1/4*‖x-y‖

def Shared19 (b : Mode d → ℕ → Frequency d → ℕ → ℝ) : Prop :=
  ∃ c, ∀ k l, Regular19 c (b k l)

variable {c : ℕ → ℝ}

private theorem split_slow19 {a b : Frequency d → ℕ → ℝ}
    (ha : Regular19 c a) (hb : Regular19 c b) (i j : ℕ) :
    SlowShift (fun x => a x i - b x j) := by
  intro x y
  change |a x i - b x j - (a y i - b y j)| ≤ _
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (ha.slow _ _ _) (hb.slow _ _ _)).trans_eq (by ring))

theorem closed_screen19 {b : Mode d → ℕ → Frequency d → ℕ → ℝ}
    (hb : ∀ k l, Regular19 c (b k l)) (γ τ u v : ℝ) :
    IsClosed {x | Screen18 b γ τ u v x} := by
  simp only [Screen18,Set.ofPred_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun l =>
    isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun i => isClosed_iInter fun j => ?_
  have h : Continuous (mode k) :=
    continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  exact isClosed_le continuous_const
    ((h.add (split_slow19 (hb k l) (hb k r) i j).continuous).abs.mul continuous_const)

/-- Two different branches can use the same slab count as one branch
if their difference does not depend on the common shell index. -/
theorem offset_pair19 {a b : Frequency d → ℕ → ℝ} (ha : Regular19 c a) (hb : Regular19 c b)
    (hd : ∀ x i, a x i - b x i = a x 0 - b x 0) :
    PairControl (fun x ij => a x ij.1 - b x ij.2) := by
  refine ⟨fun ij => split_slow19 ha hb ij.1 ij.2,?_⟩
  intro ω i j
  change a ω i - b ω j = a ω 0 - b ω 0 ∨ _ ≤ |a ω i - b ω j| + 1/2
  by_cases e : i = j
  · subst j
    exact Or.inl (hd ω i)
  exact Or.inr (ha.growth.recenter e (ha.near ω i) (hb.near ω j))

private def window19 (k : Mode d) (u v : ℝ) : Finset (ℕ × ℕ) :=
  Finset.range ⌊2 * length₁ k ^ u⌋₊ ×ˢ Finset.range ⌊2 * length₁ k ^ v⌋₊

private theorem window_mem19 {k : Mode d} (hk : k ≠ 0) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {l r : ℕ} (hl : (l:ℝ) ≤ length₁ k ^ u) (hr : (r:ℝ) ≤ length₁ k ^ v) :
    (l,r) ∈ window19 k u v := by
  have index {w : ℝ} (hw : 0 ≤ w) (j : ℕ) (hj : (j:ℝ) ≤ length₁ k ^ w) :
      j < ⌊2 * length₁ k ^ w⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [hj,Real.one_le_rpow (length_one hk) hw]
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (index hu l hl),
    Finset.mem_range.mpr (index hv r hr)⟩

private theorem window_card19 {k : Mode d} (hk : k ≠ 0) (u v : ℝ) :
    ((window19 k u v).card : ℝ) ≤ 4 * length₁ k ^ (u+v) := by
  have hL := zero_lt_one.trans_le (length_one hk)
  rw [window19,Finset.card_product,Finset.card_range,Finset.card_range,Nat.cast_mul,
    Real.rpow_add hL,show 4 * (length₁ k ^ u * length₁ k ^ v) =
      (2 * length₁ k ^ u) * (2 * length₁ k ^ v) by ring]
  exact mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (Nat.cast_nonneg _) (by positivity)

variable {b : Mode (n+1) → ℕ → Frequency (n+1) → ℕ → ℝ}

private theorem weighted_slab19 (hb : ∀ k l, Regular19 c (b k l))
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
    pair_slab (offset_pair19 (hb k p.1) (hb k p.2) (hd k p.1 p.2))
      hD (add_nonneg (add_nonneg ht hu) hv) hg h1 k hk
  have sub : {x ∈ Ω | ∃ l r : ℕ, (l:ℝ) ≤ length₁ k ^ u ∧ (r:ℝ) ≤ length₁ k ^ v ∧
      ∃ i j, |mode k x + (b k l x i - b k r x j)| * length₁ k ^ (t+u+v) < γ} ⊆
      ⋃ p ∈ window19 k u v, E p := by
    rintro x ⟨hx,l,r,hl,hr,i,j,hij⟩
    refine Set.mem_iUnion₂.mpr ⟨(l,r),window_mem19 hk hu hv hl hr,?_,(i,j),hij⟩
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hD]
    intro s
    simpa using hΩ x hx s
  refine (measure_mono sub).trans ((measure_biUnion_finset_le _ E).trans ?_)
  refine (Finset.sum_le_sum (fun p _ => hs p)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul' hc]
  refine ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_right (window_card19 hk u v) hc).trans_eq ?_)
  have hpow : length₁ k ^ (u+v) * length₁ k ^ (-(t+u+v-1)) = length₁ k ^ (-(t-1)) := by
    rw [← Real.rpow_add hL]
    ring_nf
  unfold c
  rw [← hpow]
  ring

/-- The larger allowed number of ordered branch pairs costs u+v powers
of Fourier length. The remaining exponent t suffices to sum over the lattice. -/
theorem weighted_loss19 (hb : ∀ k l, Regular19 c (b k l))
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
    refine (measure_mono ?_).trans (weighted_slab19 hb hd hD ht' hg h1 hΩ hu hv k hk)
    exact fun _ h => ⟨h.1,h.2.2⟩

theorem closed_screens19 {b : Mode d → ℕ → Frequency d → ℕ → ℝ}
    (hb : ∀ k l, Regular19 c (b k l)) (γ t : ℝ) :
    IsClosed {x | Screens18 b γ t x} := by
  let S (τ u v : ℝ) := {x | Screen18 b (5*γ) τ u v x}
  have hS (τ u v : ℝ) : IsClosed (S τ u v) := closed_screen19 hb _ _ _ _
  have he : {x | Screens18 b γ t x} =
      (S t 0 0 ∩ S (3*t) (2*t) 0) ∩ (S (3*t) 0 (2*t) ∩ S (13*t) (6*t) (6*t)) := by
    ext x
    exact ⟨fun h => ⟨⟨h.both,h.left⟩,h.right,h.fine⟩,fun h =>
      ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩⟩
  rw [he]
  exact ((hS _ _ _).inter (hS _ _ _)).inter ((hS _ _ _).inter (hS _ _ _))

theorem screens_loss19 (hb : ∀ k l, Regular19 c (b k l))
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
    exact weighted_loss19 hb hd hD ht (by positivity) (by linarith only [h1]) hΩ hu hv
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

theorem large19 (hb : Shared19 b)
    (hd : ∀ k l r x i, b k l x i - b k r x i = b k l x 0 - b k r x 0)
    (hD : 0 ≤ D) (ht : (n:ℝ)+2 < t) (hg : 0 < γ) (h1 : γ ≤ 1/5) (hc : IsCompact Ω)
    (hΩ : ∀ x ∈ Ω, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (80*pairCost n D t * γ) < volume Ω) :
    ∃ S, Large Ω S (80*pairCost n D t * γ) ∧ ∀ x ∈ S, Screens18 b γ t x := by
  obtain ⟨c,hb⟩ := hb
  have hl := screens_loss19 hb hd hD ht hg h1 hΩ
  refine ⟨{x ∈ Ω | Screens18 b γ t x},⟨fun _ h => h.1,hc.inter_right (closed_screens19 hb γ t),
    positive_survivors (hl.trans_lt hv),(measure_mono ?_).trans hl⟩,fun _ h => h.2⟩
  exact fun _ h => ⟨h.1,fun e => h.2 ⟨h.1,e⟩⟩

end KAMDrift.MatrixNF

end
end

/- KAMLip.Profile -/
section

/-! Extend each base frequency about its own shell center while keeping the
ordered edge list common to every shell. The initial band and the limiting
separation depend only on injectivity and on the quantitative screens. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

variable {t : ℝ} {B : HS} {b : Mode d → ℕ → Frequency d → ℕ → ℝ}

theorem common_list19 (s : AutoSize ρ γ τ M r) (h : Seed19 Ω A f ρ M r) (hp : Paced p r)
    (φ : ℕ → ℕ) :
    ∃ b : Mode d → ℕ → Frequency d → ℕ → ℝ,
      Shared19 b ∧
      (∀ k l m x i, b k l x i - b k m x i = b k l x 0 - b k m x 0) ∧
      ∀ x ∈ Ω, ∀ n u, Prefix18 (matrices18 p A φ) p x (A x ∘ φ) (f x) n u →
        ∀ k : Mode d, Enters p n k → ∀ l i, b k l x i = A x i + edgeList18 (-u.target) l := by
  obtain ⟨c,hc,ha₀⟩ := h.profile
  choose a ha ha' ae using fun i =>
    extend_eighth (w:=fun x => A x i) (fun x hx => ha₀ x hx i)
      (fun x hx y hy => h.slow x hx y hy i)
  obtain ⟨idx,hi⟩ := choose_entry (d:=d) p
  let U := matrices18 p A φ
  have hg : Stable18 p Ω U := matrices_stable19 p h φ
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
    exact current19_lip h hp hg hx hy
  choose z hz hz' ze using fun n l => extend_eighth (size' n l) (lip n l)
  refine ⟨fun k l x i => a i x + z (idx k) l x,?_,?_,?_⟩
  · refine ⟨c,?_⟩
    intro k l
    refine ⟨hc,?_,?_⟩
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
  rw [hu.current19 h hp hg hx]

theorem Screens18.band19 (s : AutoSize ρ γ τ M r) (ht : 0 ≤ t) (hτ : 13*t ≤ τ)
    (ha : Gap19 (A ω)) (h : Screens18 b γ t ω)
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

theorem Ends18.tail19 (s : AutoSize ρ γ τ M r) (h : Seed19 Ω A f ρ M r)
    (hp : Paced p r) (hg : Stable18 p Ω G) (hx : ω ∈ Ω)
    (he : Ends18 G p ω (A ω ∘ φ) (f ω) B)
    (v : ∀ j, Round p ω (A ω ∘ φ) (f ω) j)
    (hv : ∀ j, Prefix18 G p ω (A ω ∘ φ) (f ω) j (v j)) (n : ℕ) :
    ‖B - (v n).target‖ ≤ 4*p.cap n := by
  obtain ⟨u,hu,ht⟩ := he
  have eq (j) (w : Round p ω (A ω ∘ φ) (f ω) j)
      (hw : Prefix18 G p ω (A ω ∘ φ) (f ω) j w) :
      (u j).target = w.target := ((hu j).current19 h hp hg hx).symm.trans (hw.current19 h hp hg hx)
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

theorem Screens18.limit19 (s : AutoSize ρ γ τ M r) (ht : 0 ≤ t) (hτ : 13*t ≤ τ)
    (seed : Seed19 Ω A f ρ M r) (hp : Paced p r) (hx : ω ∈ Ω)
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
  have hd := Ends18.tail19 s seed hp (matrices_stable19 p seed φ) hx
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

end KAMDrift.MatrixNF

end
end

/- KAMLip.Powers -/
section

/-! Explicit reference spectra. A nondecreasing factor above one can
multiply the square law without changing the pair-counting constant. -/
noncomputable section
namespace KAMDrift.MatrixNF

theorem Growth19.weighted {g : ℕ → ℝ} (h : Monotone g) (h₀ : 1 ≤ g 0) :
    Growth19 (fun i : ℕ => ((i:ℝ)+1)^2 * g i) := by
  apply of_steps
  intro i
  have hg := h₀.trans (h (Nat.zero_le i))
  have hu := mul_le_mul_of_nonneg_left (h (Nat.le_succ i))
    (sq_nonneg (((i+1:ℕ):ℝ)+1))
  have hd : (i:ℝ)+2 ≤ (((i+1:ℕ):ℝ)+1)^2 - ((i:ℝ)+1)^2 := by
    push_cast
    linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have hl := mul_le_mul hd hg zero_le_one (by linarith only [hd,Nat.cast_nonneg (α:=ℝ) i])
  linarith only [hu,hl]

theorem Growth19.powers {α : ℝ} (h : 2 ≤ α) :
    Growth19 (fun i : ℕ => ((i:ℝ)+1)^α) := by
  have hm : Monotone (fun i : ℕ => ((i:ℝ)+1)^(α-2)) := by
    intro i j hij
    exact Real.rpow_le_rpow (by positivity) (add_le_add_left (Nat.cast_le.mpr hij) _)
      (sub_nonneg.mpr h)
  have hs := weighted hm (by simp)
  have eq (i : ℕ) : ((i:ℝ)+1)^2 * ((i:ℝ)+1)^(α-2) = ((i:ℝ)+1)^α := by
    rw [← Real.rpow_two,← Real.rpow_add (by positivity : 0 < (i:ℝ)+1),
      add_sub_cancel]
  simpa only [eq] using hs

end KAMDrift.MatrixNF

end
end

/- KAMLip.Main -/
section

/-! The same transformation has exact dynamics, inverse identities and
uniform Lipschitz bounds for all angular derivatives. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F F' : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

def lipCost19 (ρ γ τ M r : ℝ) :=
  let K := Ladder.autoCut ρ τ
  32*((1+K)^τ/γ * (5*r + 2*Ladder.autoCost ρ γ τ M*(K+1)))

structure Family19 (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ)
    (φ : ℕ → ℕ) (f : Frequency d → MatrixData d)
    (B : Frequency d → HS) (T Q : Frequency d → Point d → V →L[ℂ] V)
    (ρ γ τ M b c L : ℝ) : Prop where
  block : ∀ x ∈ S, Kept (A x ∘ φ) (B x) ∧ ‖B x‖ ≤ 4*M
  separated : ∀ x ∈ S, SeparatedLimit γ τ x (A x) (B x)
  flow : ∀ x ∈ S, BlockFlow x (A x ∘ φ) (synth (f x)) (B x) (T x) (ρ/2) c
  drift : ∀ x ∈ S, ∀ y ∈ S, ‖B x-B y‖ ≤ b*‖x-y‖
  gauge : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ strip d (ρ/2), ‖T x z-T y z‖ ≤ L*‖x-y‖
  inverse : Inverse19 S T Q ρ L
  angles : Angular19 S T ρ L
  inverseAngles : Angular19 S Q ρ (4*L)

open MeasureTheory
open scoped ENNReal
variable {D t : ℝ} {W₀ : Set (Frequency (n+1))} {a₀ : Frequency (n+1) → ℕ → ℝ}
  {f₀ : Frequency (n+1) → MatrixData (n+1)}

/-- No hypothesis about any intermediate gauge, spectral branch or good set. -/
theorem lipschitz_kam19 (hD : 0 ≤ D) (ht : (n:ℝ)+2 < t)
    (hτ : 13*t ≤ τ) (hγ : γ ≤ 1/5)
    (hc : IsCompact W₀) (hb : ∀ x ∈ W₀, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (80*pairCost n D t * γ) < volume W₀)
    (s : AutoSize ρ γ τ M r) (h : Seed19 W₀ a₀ f₀ ρ M r) (φ : ℕ → ℕ) :
    ∃ S, Large W₀ S (80*pairCost n D t * γ) ∧ (∀ x ∈ S, Free18 x γ t) ∧
      ∃ B T Q, Family19 S a₀ φ f₀ B T Q ρ γ τ M (10*r)
        (16*Ladder.autoCost ρ γ τ M) (lipCost19 ρ γ τ M r) := by
  classical
  have ht' : 0 ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨p,hp,he,hk,hq⟩ := s.fast19
  obtain ⟨b,hr,hd,heq⟩ := common_list19 s h hp φ
  obtain ⟨S,hS,hw⟩ := large19 hr hd hD ht s.positive hγ hc hb hv
  refine ⟨S,hS,fun x hx => (hw x hx).free s.positive,?_⟩
  have step (x) (hx : x ∈ S) := (hw x hx).band19 s ht' hτ
    (h.distinct (hS.sub hx)) (heq x (hS.sub hx))
  have ex (x) (hx : x ∈ S) := close19 (p:=p) (G:=matrices18 p a₀ φ) (a:=a₀ x ∘ φ)
    (ω:=x) hq s.mass (hp.mass19_le s.exponent) (h.input x (hS.sub hx)).1
    (h.input x (hS.sub hx)).2.1 (h.input x (hS.sub hx)).2.2
    (fun j _ hu hb' => (step x hx).next19 s hp (h.distinct (hS.sub hx)) hu hb'
      (hp.mass19_le s.exponent j))
  choose! B T H using ex
  have flow (x) (hx : x ∈ S) : BlockFlow x (a₀ x ∘ φ) (synth (f₀ x)) (B x) (T x)
      (ρ/2) (16*Ladder.autoCost ρ γ τ M) := by
    rw [← he]
    exact (H x hx).2.2.2.1
  have hl (x) (hx : x ∈ S) (y) (hy : y ∈ S) (z) (hz : z ∈ strip (n+1) (ρ/2)) :
      ‖T x z-T y z‖ ≤ lipCost19 ρ γ τ M r*‖x-y‖ := by
    have hfee : 32*p.gaugeCost19 r = lipCost19 ρ γ τ M r := by
      rw [Ladder.gaugeCost19,he,Ladder.gap,hk,inv_div]
      rfl
    rw [← hfee]
    exact (H x hx).2.2.2.2.lip s hp hq (matrices_stable19 p h φ) (hS.sub hx) (hS.sub hy)
      (h.mask (hS.sub hx) (hS.sub hy) φ) (h.variation x (hS.sub hx) y (hS.sub hy))
      (H y hy).2.2.2.2 z hz
  obtain ⟨Q,hi,ha,ha'⟩ := inverse_angular19 (A:=fun x => a₀ x ∘ φ)
    (P:=fun x => synth (f₀ x)) s.width flow hl
  refine ⟨B,T,Q,fun x hx => ⟨(H x hx).2.1,(H x hx).2.2.1⟩,?_,flow,?_,hl,hi,ha,ha'⟩
  · intro x hx
    exact (hw x hx).limit19 s ht' hτ h hp (hS.sub hx) (heq x (hS.sub hx)) (H x hx).1
  intro x hx y hy
  exact (H x hx).1.compare hp (matrices_stable19 p h φ) (hS.sub hx) (hS.sub hy)
    (h.mask (hS.sub hx) (hS.sub hy) φ) (h.variation x (hS.sub hx) y (hS.sub hy)) (H y hy).1

end KAMDrift.MatrixNF

end
end

/- KAMLip.Classical -/
section

/-! Explicit linear and classical smallness laws. Under the quadratic law,
the Lipschitz constants of both transformations are uniform as γ decreases. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Cay
open Filter Topology
variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ}
variable {ρ γ τ M r : ℝ} {p : Ladder ρ γ τ M} {n : ℕ} {F F' : MatrixData d}
variable {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {f : Frequency d → MatrixData d}
variable {G : Select18 d} {φ : ℕ → ℕ}

def uniform19 (ρ τ : ℝ) :=
  let K := Ladder.autoCut ρ τ
  32*((1+K)^τ * (5/1024 + (K+1)/1024))

theorem uniform19_bound (hr : 0 < ρ) (hg : 0 < γ) (hγ : γ ≤ 1)
    (hs : M ≤ sizeConst18 ρ τ*γ^2) :
    lipCost19 ρ γ τ M (γ^2/1024) ≤ uniform19 ρ τ := by
  let K := Ladder.autoCut ρ τ
  have hk : 0 < K := Ladder.autoCut_pos hr τ
  have hd : 0 < (1+K)^τ := by positivity
  rw [sq,← mul_assoc] at hs
  have hb := fee_scaled hr hg hg.le hs
  have hc := mul_le_mul_of_nonneg_right
    (show 2*Ladder.autoCost ρ γ τ M ≤ γ/1024 by linarith only [hb])
    (show 0 ≤ K+1 by positivity)
  have h : 5*(γ^2/1024)+2*Ladder.autoCost ρ γ τ M*(K+1) ≤
      γ*(5/1024+(K+1)/1024) := by
    linarith only [hc,mul_le_mul_of_nonneg_left hγ hg.le]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
    (div_nonneg hd.le hg.le)) (by norm_num : (0:ℝ) ≤ 32))
  change 32*((1+K)^τ/γ * (γ*(5/1024+(K+1)/1024))) ≤
    32*((1+K)^τ * (5/1024+(K+1)/1024))
  exact le_of_eq (by field_simp)

open MeasureTheory
open scoped ENNReal
variable {D t : ℝ} {W₀ : Set (Frequency (n+1))} {a₀ : Frequency (n+1) → ℕ → ℝ}
  {f₀ : Frequency (n+1) → MatrixData (n+1)}

theorem classical19 (hD : 0 ≤ D) (ht : (n:ℝ)+2 < t) (hτ : 13*t ≤ τ)
    (hg : 0 < γ) (hγ : γ ≤ 1/5)
    (hc : IsCompact W₀) (hb : ∀ x ∈ W₀, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (80*pairCost n D t * γ) < volume W₀)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ τ * γ^2)
    (h : Seed19 W₀ a₀ f₀ ρ M (γ^2/1024)) (φ : ℕ → ℕ) :
    ∃ S, Large W₀ S (80*pairCost n D t * γ) ∧ (∀ x ∈ S, Free18 x γ t) ∧
      ∃ B T Q, Family19 S a₀ φ f₀ B T Q ρ γ τ M (5*γ^2/512) (γ/128) (uniform19 ρ τ) := by
  have hb' := uniform19_bound hr hg (by linarith : γ ≤ 1) hs
  rw [sq,← mul_assoc] at hs
  have s := AutoSize.scaled hr (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 0 ≤ τ)
    hg (by linarith) hm hg.le (by linarith) hs
  obtain ⟨S,hS,hx,B,T,_,H⟩ := lipschitz_kam19 hD ht hτ hγ hc hb hv s h φ
  have flow (x) (h' : x ∈ S) : BlockFlow x (a₀ x ∘ φ) (synth (f₀ x)) (B x) (T x)
      (ρ/2) (γ/128) := by
    refine { H.flow x h' with close := ?_ }
    exact fun z hz => ((H.flow x h').close z hz).trans (fee_scaled hr hg hg.le hs)
  have hl (x) (hu : x ∈ S) (y) (hv : y ∈ S) (z) (hz : z ∈ strip (n+1) (ρ/2)) :=
    (H.gauge x hu y hv z hz).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))
  obtain ⟨Q,hi,ha,ha'⟩ := inverse_angular19 (A:=fun x => a₀ x ∘ φ)
    (P:=fun x => synth (f₀ x)) hr flow hl
  refine ⟨S,hS,hx,B,T,Q,H.block,H.separated,flow,?_,hl,hi,ha,ha'⟩
  intro x hu y hv
  exact (H.drift x hu y hv).trans_eq (by ring)

theorem linear19 (hD : 0 ≤ D) (ht : (n:ℝ)+2 < t) (hτ : 13*t ≤ τ)
    (hg : 0 < γ) (hγ : γ ≤ 1/5)
    (hc : IsCompact W₀) (hb : ∀ x ∈ W₀, ∀ j, |x j| ≤ D)
    (hv : ENNReal.ofReal (80*pairCost n D t * γ) < volume W₀)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ τ * γ)
    (h : Seed19 W₀ a₀ f₀ ρ M (1/1024)) (φ : ℕ → ℕ) :
    ∃ S, Large W₀ S (80*pairCost n D t * γ) ∧ (∀ x ∈ S, Free18 x γ t) ∧
      ∃ B T Q, Family19 S a₀ φ f₀ B T Q ρ γ τ M (10*(1/1024))
        (16*Ladder.autoCost ρ γ τ M) (lipCost19 ρ γ τ M (1/1024)) :=
  lipschitz_kam19 hD ht hτ hγ hc hb hv
    (AutoSize.linear hr (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hg (by linarith) hm hs) h φ

end KAMDrift.MatrixNF

end
end

/- KAMLip.Analytic -/
section

/-! Holomorphic torus lifts, entire in the internal angles. The same
extension has quantitative joint angular derivative bounds. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Metric

variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}

/-- The embedding in real angle coordinates admits a single holomorphic
extension to the external strip and all complex internal angles. -/
def Analytic19 (Z : Angles19 d → Angles19 m → V) (r : ℝ) : Prop :=
  ∃ H : Point d × Point m → V, DifferentiableOn ℂ H (strip d r ×ˢ Set.univ) ∧
    ∀ θ q, H (lift θ,lift q) = Z (baseCircle19 θ) (baseCircle19 q)

def torusLift19 (T : Point d → V →L[ℂ] V) (v : Fin m → V) (R : Fin m → ℝ)
    (p : Point d × Point m) : V :=
  T p.1 (phaseVec19 v (fun j => (R j : ℂ) * Complex.exp (p.2 j * Complex.I)))

theorem BlockFlow.holLift19 (h : BlockFlow ω a P B T r c)
    (v : Fin m → V) (R : Fin m → ℝ) :
    DifferentiableOn ℂ (torusLift19 T v R) (strip d r ×ˢ Set.univ) := by
  have hd : Differentiable ℂ (fun p : Point d × Point m =>
      phaseVec19 v (fun j => (R j : ℂ) * Complex.exp (p.2 j * Complex.I))) := by
    unfold phaseVec19
    apply Differentiable.fun_sum
    intro j _
    fun_prop
  exact (h.hol.comp differentiable_fst.differentiableOn
    (fun _ hp => hp.1)).clm_apply hd.differentiableOn

theorem BlockFlow.analytic19 (h : BlockFlow ω a P B T r c)
    {v : Fin m → V} {R : Fin m → ℝ} {Z : Angles19 d → Angles19 m → V}
    (hz : ∀ θ q, Z (baseCircle19 θ) q = T (lift θ) (state19 v R q)) :
    Analytic19 Z r := by
  refine ⟨torusLift19 T v R,h.holLift19 v R,fun θ q => ?_⟩
  rw [hz]
  rfl

theorem BlockFlow.normLift19 (h : BlockFlow ω a P B T r c)
    (v : Fin m → V) (R : Fin m → ℝ) {s : ℝ} (p : Point d × Point m)
    (hp : p ∈ strip d r ×ˢ strip m s) :
    ‖torusLift19 T v R p‖ ≤ 2 * Real.exp s * ∑ j, |R j| * ‖v j‖ := by
  have h1 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro w
    rw [one_apply_eq_self,one_mul]
  have ht : ‖T p.1‖ ≤ 2 := by
    linarith only [h.near _ hp.1,h1,norm_le_norm_sub_add (T p.1) 1]
  unfold torusLift19 phaseVec19
  rw [mul_assoc]
  refine ((T p.1).le_opNorm _).trans (mul_le_mul ht ((norm_sum_le _ _).trans ?_)
    (norm_nonneg _) zero_le_two)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : ‖Complex.exp (p.2 j * Complex.I)‖ ≤ Real.exp s := by
    rw [Complex.norm_exp,Real.exp_le_exp,Complex.mul_I_re]
    exact (neg_le_abs _).trans (hp.2 j).le
  rw [norm_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm (Real.exp s),
    mul_assoc,mul_assoc,mul_comm ‖v j‖]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (abs_nonneg _)

theorem BlockFlow.jetLift19 (h : BlockFlow ω a P B T r c)
    (v : Fin m → V) (R : Fin m → ℝ) {s : ℝ} (k : ℕ) (p : Point d × Point m)
    (hp : p ∈ strip d (r/2) ×ˢ strip m s) :
    ‖iteratedFDeriv ℂ k (torusLift19 T v R) p‖ ≤
      (2 * Real.exp (s+r/2) * ∑ j, |R j| * ‖v j‖) * (2*((k:ℝ)+1)/r)^k := by
  have hr := h.positive
  have hsub : ball p (r/2) ⊆ strip d r ×ˢ strip m (s+r/2) := by
    intro q hq
    rw [mem_ball,dist_eq_norm] at hq
    have hx : p.1 ∈ strip d (r-r/2) := by rw [sub_half]; exact hp.1
    have hy : p.2 ∈ strip m ((s+r/2)-r/2) := by rw [add_sub_cancel_right]; exact hp.2
    have hx' : ‖q.1 - p.1‖ ≤ r/2 := (norm_fst_le (q-p)).trans hq.le
    have hy' : ‖q.2 - p.2‖ ≤ r/2 := (norm_snd_le (q-p)).trans hq.le
    exact ⟨by simpa only [add_sub_cancel] using strip_shift hx hx',
      by simpa only [add_sub_cancel] using strip_shift hy hy'⟩
  have hd := AngularAux19.complex_hol_smooth isOpen_ball
    ((h.holLift19 v R).mono (show ball p (r/2) ⊆ strip d r ×ˢ Set.univ from
      fun _ hq => ⟨(hsub hq).1,Set.mem_univ _⟩))
  let δ := r/(2*((k:ℝ)+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hk : dist p p + (k:ℝ)*δ < r/2 := by
    rw [dist_self,zero_add]
    unfold δ
    field_simp
    linarith
  have hb := (norm_nonneg _).trans (h.normLift19 v R p (hsub (mem_ball_self (half_pos hr))))
  have he : δ⁻¹ = 2*((k:ℝ)+1)/r := by unfold δ; rw [inv_div]
  exact (AngularAux19.hol_iterated_bound hd hb (fun q hq => h.normLift19 v R q (hsub hq))
    hδ k p hk).trans_eq (by rw [he])

end KAMDrift.MatrixNF

end
end

/- KAMLip.Supports -/
section

/-! Embedded invariant tori with an analytic lift, for every retained
frequency. All actions are chosen after the linear reduction. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {v : Fin m → V} {α β R : Fin m → ℝ}

variable {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
variable {F : Frequency d → MatrixData d} {D : Frequency d → HS}
variable {G Q : Frequency d → Point d → V →L[ℂ] V}
variable {ρ γ τ M b L : ℝ}

/-- The index list is fixed before the actions or the nonlinearity.
The same embedding works for every continuous scalar spin law. -/
def Supports19 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS) (B : HS)
    (r : ℝ) (i : Fin m → ℕ) :=
  ∃ l : Fin m → ℕ, ∀ R : Fin m → ℝ, (∀ j, 0 < R j) →
    ∃ Z, Analytic19 Z r ∧ ∀ f : ℝ → ℝ, Continuous f →
      Torus19 ω a P f R (fun j => -edgeList18 (-B) (l j) - a (i j) + f (energy19 R)) Z

theorem Family19.supports (h : Family19 S A φ F D G Q ρ γ τ M b c L)
    (hx : ω ∈ S) (i : Fin m → ℕ) (hi : Function.Injective ((A ω ∘ φ) ∘ i)) :
    Supports19 ω (A ω ∘ φ) (synth (F ω)) (D ω) (ρ/2) i := by
  obtain ⟨l,v,_,hv⟩ := (h.flow ω hx).tori19 (h.block ω hx).1 i hi
  refine ⟨l,fun R hr => ?_⟩
  obtain ⟨Z,hz,hZ⟩ := hv R hr
  exact ⟨Z,(h.flow ω hx).analytic19 hz,hZ⟩

/-- A one-circle family with variable positive radius and fixed bare frequency. -/
def Circles19 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (r β : ℝ) :=
  ∀ R : ℝ, 0 < R → ∃ Z : Angles19 d → Angles19 1 → V, Analytic19 Z r ∧
    ∀ κ : ℝ, Torus19 ω a P (fun u => κ*u) (fun _ => R) (fun _ => β+κ*R^2) Z

theorem Family19.circles (h : Family19 S A φ F D G Q ρ γ τ M b c L)
    (hx : ω ∈ S) (i : ℕ) :
    ∃ β : ℝ, |β + A ω (φ i)| ≤ 4*M ∧
      Circles19 ω (A ω ∘ φ) (synth (F ω)) (ρ/2) β := by
  obtain ⟨l,hl⟩ := h.supports hx (fun _ : Fin 1 => i)
    (fun _ _ _ => Subsingleton.elim _ _)
  refine ⟨-edgeList18 (-(D ω)) (l 0) - A ω (φ i),?_,?_⟩
  · rw [sub_add_cancel,abs_neg]
    exact (edgeList18_bound _ _).trans ((norm_neg _).trans_le (h.block ω hx).2)
  intro R hr
  obtain ⟨Z,hz,hT⟩ := hl (fun _ => R) (fun _ => hr)
  refine ⟨Z,hz,fun κ => ?_⟩
  have h₀ : l = fun _ => l 0 := funext fun i => congrArg l (Subsingleton.elim i 0)
  have hh := hT (fun u => κ*u) (continuous_const.mul continuous_id)
  rw [h₀] at hh
  simpa only [energy19,Fin.sum_univ_one,Function.comp_apply] using hh

end KAMDrift.MatrixNF

end
end

/- KAMLip.Action -/
section

/-! A quantitative Diophantine estimate for one internal angle at fixed
external frequency. The measure here is Lebesgue measure in action I, not
in radius. The slab estimate works on the entire real line. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory

variable {d : ℕ} {ω : Frequency d} {γ t δ κ : ℝ}

def actionCost19 (d : ℕ) (t κ δ : ℝ) :=
  6*δ/|κ| * ∑' k : Mode (d+1), length₁ k ^ (-t)

theorem actionCost19_nonneg (d : ℕ) (t κ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ actionCost19 d t κ δ := by
  exact mul_nonneg (by positivity : 0 ≤ 6*δ/|κ|) (tsum_nonneg fun k =>
    Real.rpow_nonneg (show 0 ≤ length₁ k from Finset.sum_nonneg fun _ _ => abs_nonneg _) _)

private theorem cons_mode19 (k : Mode (d+1)) (s : ℝ) (ω : Frequency d) :
    mode k (Fin.cons s ω) = (k 0 : ℝ) * s + mode (fun j => k j.succ) ω := by
  rw [mode,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,mode]

theorem action_slab19 (h : Free18 ω γ t) (hle : δ ≤ γ)
    (β : ℝ) (hk : κ ≠ 0) (k : Mode (d+1)) (hn : k ≠ 0) :
    volume {I : ℝ | |mode k (Fin.cons (β+κ*I) ω)| * length₁ k ^ t < 3*δ} ≤
      ENNReal.ofReal (6*δ/|κ| * length₁ k ^ (-t)) := by
  let u : Mode d := fun j => k j.succ
  by_cases hz : k 0 = 0
  · have hu : u ≠ 0 := by
      intro hu
      apply hn
      funext j
      refine Fin.cases hz (fun i => ?_) j
      exact congrFun hu i
    have hlen : length₁ k = length₁ u := by
      rw [length₁,Fin.sum_univ_succ]
      simp only [hz,Int.cast_zero,abs_zero,zero_add]
      rfl
    have hall (I : ℝ) : 3*δ ≤ |mode k (Fin.cons (β+κ*I) ω)| * length₁ k ^ t := by
      rw [cons_mode19,hz,Int.cast_zero,zero_mul,zero_add,hlen]
      exact (by linarith only [hle] : 3*δ ≤ 3*γ).trans (h u hu)
    refine (measure_mono (t:=∅) (fun I hI => (not_lt_of_ge (hall I) hI).elim)).trans ?_
    rw [measure_empty]
    exact bot_le
  have h1 : 1 ≤ |(k 0:ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have hL := zero_lt_one.trans_le (length_one hn)
  have hp := Real.rpow_pos_of_pos hL t
  have hak := abs_pos.mpr hk
  have hne : (k 0:ℝ) * κ ≠ 0 := mul_ne_zero (by exact_mod_cast hz) hk
  let c := -((k 0:ℝ) * β + mode u ω) / ((k 0:ℝ) * κ)
  let r := 3*δ/|κ| * length₁ k ^ (-t)
  have he (I : ℝ) : mode k (Fin.cons (β+κ*I) ω) = (k 0:ℝ)*κ*(I-c) := by
    rw [cons_mode19,mul_sub]
    unfold c
    rw [mul_div_cancel₀ _ hne]
    unfold u
    ring
  refine (measure_mono (t:=Set.Icc (c-r) (c+r)) ?_).trans ?_
  · intro I hI
    change |mode k (Fin.cons (β+κ*I) ω)| * length₁ k ^ t < 3*δ at hI
    rw [he,abs_mul,abs_mul] at hI
    have hd : |I-c| ≤ r := by
      unfold r
      rw [Real.rpow_neg hL.le,← div_eq_mul_inv,le_div_iff₀ hp,le_div_iff₀ hak]
      calc
        _ = 1 * (|I-c| * length₁ k ^ t * |κ|) := (one_mul _).symm
        _ ≤ |(k 0:ℝ)| * (|I-c| * length₁ k ^ t * |κ|) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = |(k 0:ℝ)| * |κ| * |I-c| * length₁ k ^ t := by ring
        _ ≤ 3*δ := hI.le
    obtain ⟨h₁,h₂⟩ := abs_sub_le_iff.mp hd
    exact ⟨by linarith only [h₂],by linarith only [h₁]⟩
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  unfold r
  exact le_of_eq (by ring)

theorem action_loss19 (ht : (d:ℝ)+1 < t) (h : Free18 ω γ t) (hδ : 0 < δ)
    (hle : δ ≤ γ) (β : ℝ) (hk : κ ≠ 0) :
    volume {I : ℝ | ¬ Free18 (Fin.cons (β+κ*I) ω) δ t} ≤
      ENNReal.ofReal (actionCost19 d t κ δ) := by
  have hs : Summable (fun k : Mode (d+1) => length₁ k ^ (-t)) := by
    have hl := Resonance.lattice_summable (Nat.succ_pos d) (τ:=t-1)
      (by push_cast; linarith)
    simpa only [sub_add_cancel] using hl
  let E (k : Mode (d+1)) :=
    {I : ℝ | k ≠ 0 ∧ |mode k (Fin.cons (β+κ*I) ω)| * length₁ k ^ t < 3*δ}
  have hsub : {I : ℝ | ¬ Free18 (Fin.cons (β+κ*I) ω) δ t} ⊆ ⋃ k, E k := by
    intro I hn
    change ¬ Free18 _ _ _ at hn
    unfold Free18 at hn
    push Not at hn
    obtain ⟨k,hh,hb⟩ := hn
    exact Set.mem_iUnion.mpr ⟨k,hh,hb⟩
  have hc : 0 ≤ 6*δ/|κ| := by positivity
  rw [actionCost19,ENNReal.ofReal_mul hc,ENNReal.ofReal_tsum_of_nonneg
    (fun k => Real.rpow_nonneg (show 0 ≤ length₁ k from Finset.sum_nonneg
      fun _ _ => abs_nonneg _) _) hs,← ENNReal.tsum_mul_left]
  refine (measure_mono hsub).trans ((measure_iUnion_le E).trans (ENNReal.tsum_le_tsum ?_))
  intro k
  by_cases hn : k = 0
  · simp [E,hn]
  rw [← ENNReal.ofReal_mul hc]
  exact (measure_mono (fun _ hi => hi.2)).trans (action_slab19 h hle β hk k hn)

theorem action_closed19 (ω : Frequency d) (β κ δ t : ℝ) :
    IsClosed {I : ℝ | Free18 (Fin.cons (β+κ*I) ω) δ t} := by
  simp only [Free18,Set.ofPred_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => ?_
  have hc : Continuous (fun I : ℝ => mode k (Fin.cons (β+κ*I) ω)) := by
    simp only [cons_mode19]
    exact (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))).add
      continuous_const
  exact isClosed_le continuous_const (hc.abs.mul continuous_const)

theorem action19 (ht : (d:ℝ)+1 < t) (h : Free18 ω γ t) (hδ : 0 < δ)
    (hle : δ ≤ γ) (β : ℝ) (hk : κ ≠ 0) (a b : ℝ) :
    ∃ S : Set ℝ, S ⊆ Set.Icc a b ∧ IsCompact S ∧
      (∀ I ∈ S, Free18 (Fin.cons (β+κ*I) ω) δ t) ∧
      volume (Set.Icc a b \ S) ≤ ENNReal.ofReal (actionCost19 d t κ δ) ∧
      (actionCost19 d t κ δ < b-a → 0 < volume S) := by
  let S := {I ∈ Set.Icc a b | Free18 (Fin.cons (β+κ*I) ω) δ t}
  have hb : volume (Set.Icc a b \ S) ≤ ENNReal.ofReal (actionCost19 d t κ δ) :=
    by
      refine (measure_mono ?_).trans (action_loss19 ht h hδ hle β hk)
      exact fun _ hy hgood => hy.2 ⟨hy.1,hgood⟩
  refine ⟨S,fun _ hy => hy.1,isCompact_Icc.inter_right (action_closed19 ω β κ δ t),
    fun _ hy => hy.2,hb,?_⟩
  intro hcost
  have hlt : volume (Set.Icc a b \ S) < volume (Set.Icc a b) := by
    rw [Real.volume_Icc]
    exact hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff
      ((actionCost19_nonneg d t κ hδ.le).trans_lt hcost)).mpr hcost)
  have hsum : volume (Set.Icc a b) ≤ volume S + volume (Set.Icc a b \ S) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro I hi
    by_cases hy : I ∈ S
    · exact Or.inl hy
    exact Or.inr ⟨hi,hy⟩
  by_contra! hn
  rw [nonpos_iff_eq_zero.mp hn,zero_add] at hsum
  exact hlt.not_ge hsum

end KAMDrift.MatrixNF

end
end
