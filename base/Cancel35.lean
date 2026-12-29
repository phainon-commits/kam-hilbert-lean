import Shared34

/- KAMCancel.Span -/
section

/-! Finite real sampling by elimination of one profile at a time.
A profile with zero trace is discarded by holomorphic uniqueness.
Every other pivot adds one real sample and leaves the residual profiles
zero at that point, so the recursion never reuses a pivot. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ : ℝ} {ι : Type}

theorem span35_eliminate (S : Finset ι) (g : ι → Point d → ℂ)
    (hd : ∀ i, DifferentiableOn ℂ (g i) (strip d ρ))
    (hb : ∀ i, ∃ B : ℝ, ∀ z ∈ strip d ρ, ‖g i z‖ ≤ B) :
    ∃ (T : Finset (Frequency d)) (F : Frequency d → Point d → ℂ) (K : ℝ),
    0 ≤ K ∧ (∀ b ∈ T, ∀ z ∈ strip d ρ, ‖F b z‖ ≤ K) ∧
    (∀ i ∈ S, ∀ z ∈ strip d ρ, g i z = ∑ b ∈ T, F b z * g i (lift b)) ∧
    (∀ b ∈ T, ∃ i ∈ S, g i (lift b) ≠ 0) ∧ T.card ≤ S.card ∧
    (∀ b ∈ T, DifferentiableOn ℂ (F b) (strip d ρ)) := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty => exact ⟨∅,0,0,by simp⟩
  | @insert i S hi ih =>
    by_cases hp : ∀ b : Frequency d, g i (lift b) = 0
    · have hz : Set.EqOn (g i) (fun _ => 0) (strip d ρ) :=
        polystrip_identity (hd i) (differentiableOn_const 0) hp
      obtain ⟨T,F,K,hK,hF,he,ht,hc,hhol⟩ := ih g hd hb
      refine ⟨T,F,K,hK,hF,?_,?_,by rw [Finset.card_insert_of_notMem hi]; omega,hhol⟩
      · intro j hj z h
        rcases Finset.mem_insert.mp hj with rfl|hj
        · simp only [hz h,hp,mul_zero,Finset.sum_const_zero]
        exact he j hj z h
      · intro b h
        obtain ⟨j,hj,hj'⟩ := ht b h
        exact ⟨j,Finset.mem_insert_of_mem hj,hj'⟩
    push Not at hp
    obtain ⟨p,hp⟩ := hp
    let a := fun j => g j (lift p) / g i (lift p)
    let G := fun j z => g j z - a j * g i z
    have hd' : ∀ j, DifferentiableOn ℂ (G j) (strip d ρ) :=
      fun j => (hd j).sub ((differentiableOn_const (a j)).mul (hd i))
    obtain ⟨B,hB⟩ := hb i
    have hb' : ∀ j, ∃ R : ℝ, ∀ z ∈ strip d ρ, ‖G j z‖ ≤ R := by
      intro j
      obtain ⟨C,hC⟩ := hb j
      refine ⟨C + ‖a j‖ * B, fun z hz => (norm_sub_le _ _).trans ?_⟩
      rw [norm_mul]
      exact add_le_add (hC z hz) (mul_le_mul_of_nonneg_left (hB z hz) (norm_nonneg _))
    obtain ⟨T,F,K,hK,hF,he,ht,hc,hhol⟩ := ih G hd' hb'
    have hpt : p ∉ T := by
      intro h
      obtain ⟨j,_,hn⟩ := ht p h
      exact hn (sub_eq_zero.mpr (div_mul_cancel₀ _ hp).symm)
    let P := fun z => (g i z - ∑ b ∈ T, F b z * g i (lift b)) / g i (lift p)
    let D := (B + ∑ b ∈ T, K * ‖g i (lift b)‖) / ‖g i (lift p)‖
    let H := fun b => if b = p then P else F b
    refine ⟨insert p T,H,max K D,le_max_of_le_left hK,?_,?_,?_,?_,?_⟩
    · intro b h z hz
      rcases Finset.mem_insert.mp h with rfl|h
      · apply le_max_of_le_right
        simp only [H,if_true,P,D,norm_div]
        apply div_le_div_of_nonneg_right _ (norm_nonneg _)
        refine (norm_sub_le _ _).trans (add_le_add (hB z hz) ((norm_sum_le _ _).trans ?_))
        apply Finset.sum_le_sum
        intro b h
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hF b h z hz) (norm_nonneg _)
      · have hne : b ≠ p := fun h' => hpt (h' ▸ h)
        simpa only [H,if_neg hne] using (hF b h z hz).trans (le_max_left K D)
    · intro j hj z hz
      have hsum : ∑ b ∈ T, H b z * g j (lift b) = ∑ b ∈ T, F b z * g j (lift b) := by
        apply Finset.sum_congr rfl
        intro b h
        have hne : b ≠ p := fun h' => hpt (h' ▸ h)
        simp only [H,if_neg hne]
      rw [Finset.sum_insert hpt,hsum,show H p = P by simp [H]]
      have he' : G j z = ∑ b ∈ T, F b z * G j (lift b) := by
        rcases Finset.mem_insert.mp hj with rfl|hj
        · simp only [G,a,div_self hp,one_mul,sub_self,mul_zero,Finset.sum_const_zero]
        exact he j hj z hz
      have hsub : g j z - a j * g i z = (∑ b ∈ T, F b z * g j (lift b)) -
          a j * ∑ b ∈ T, F b z * g i (lift b) := by
        change G j z = _
        rw [he',Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro b _
        unfold G
        ring
      rw [show P z * g j (lift p) = a j *
        (g i z - ∑ b ∈ T, F b z * g i (lift b)) by unfold P a; ring]
      linear_combination hsub
    · intro b h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨i,Finset.mem_insert_self _ _,hp⟩
      obtain ⟨j,hj,hn⟩ := ht b h
      by_cases hz : g i (lift b) = 0
      · exact ⟨j,Finset.mem_insert_of_mem hj,by simpa only [G,hz,mul_zero,sub_zero] using hn⟩
      exact ⟨i,Finset.mem_insert_self _ _,hz⟩
    · rw [Finset.card_insert_of_notMem hi,Finset.card_insert_of_notMem hpt]
      omega
    · intro b h
      rcases Finset.mem_insert.mp h with rfl|h
      · have hsum : DifferentiableOn ℂ
            (fun z => ∑ c ∈ T, F c z * g i (lift c)) (strip d ρ) :=
          DifferentiableOn.fun_sum (A := fun c z => F c z * g i (lift c))
            (fun c hc => (hhol c hc).mul_const _)
        simp only [H,if_true,P,div_eq_mul_inv]
        exact ((hd i).sub hsum).mul_const _
      · have hne : b ≠ p := fun h' => hpt (h' ▸ h)
        simpa only [H,if_neg hne] using hhol b h

theorem span35_finite_card [Fintype ι] (L : Layers32 d ρ) (f : ι → Signal32 d)
    (hf : ∀ j, (f j).Good ρ) (u : ℕ → ι → ℂ)
    (hu : ∀ i, ∀ z ∈ strip d ρ, (L.signal i).ext z = ∑ j, u i j * (f j).ext z) :
    ∃ (T : Finset (Frequency d)) (F : Frequency d → Point d → ℂ) (K : ℝ),
    T.card ≤ Fintype.card ι ∧ (∀ b ∈ T, DifferentiableOn ℂ (F b) (strip d ρ)) ∧
    0 ≤ K ∧ (∀ b ∈ T, ∀ z ∈ strip d ρ, ‖F b z‖ ≤ K) ∧
    ∀ i, ∀ z ∈ strip d ρ, (L.signal i).ext z =
      ∑ b ∈ T, F b z * (value33 L (base25 b) i : ℂ) := by
  obtain ⟨T,F,K,hK,hF,he,_,hc,hhol⟩ := span35_eliminate (ρ := ρ) Finset.univ
    (fun j => (f j).ext) (fun j => (hf j).ext_diff)
    (fun j => ⟨(f j).cost ρ,fun _ hz => (hf j).ext_le hz⟩)
  refine ⟨T,F,K,by simpa only [Finset.card_univ] using hc,hhol,hK,hF,?_⟩
  intro i z hz
  rw [hu i z hz]
  have hb (b : Frequency d) : lift b ∈ strip d ρ := by
    intro j
    simpa only [lift,Complex.ofReal_im,abs_zero] using L.pos
  have hreal (b : Frequency d) : (value33 L (base25 b) i : ℂ) =
      ∑ j, u i j * (f j).ext (lift b) :=
    ((L.signal i).ext_lift b).symm.trans (hu i _ (hb b))
  simp only [hreal,Finset.mul_sum]
  rw [Finset.sum_comm (s := T)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [he j hj z hz,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem span35_finite [Fintype ι] (L : Layers32 d ρ) (f : ι → Signal32 d)
    (hf : ∀ j, (f j).Good ρ) (u : ℕ → ι → ℂ)
    (hu : ∀ i, ∀ z ∈ strip d ρ, (L.signal i).ext z = ∑ j, u i j * (f j).ext z) :
    ∃ (T : Finset (Frequency d)) (F : Frequency d → Point d → ℂ) (K : ℝ),
    0 ≤ K ∧ (∀ b ∈ T, ∀ z ∈ strip d ρ, ‖F b z‖ ≤ K) ∧
    ∀ i, ∀ z ∈ strip d ρ, (L.signal i).ext z =
      ∑ b ∈ T, F b z * (value33 L (base25 b) i : ℂ) := by
  obtain ⟨T,F,K,_,_,h⟩ := span35_finite_card L f hf u hu
  exact ⟨T,F,K,h⟩

theorem span35_dictionary [Fintype ι] (L : Layers32 d ρ) (f : ι → Signal32 d)
    (hf : ∀ j, (f j).Good ρ) (a : ℕ → ℂ) (j : ℕ → ι)
    (hu : ∀ i, ∀ z ∈ strip d ρ, (L.signal i).ext z = a i * (f (j i)).ext z) :
    ∃ (T : Finset (Frequency d)) (F : Frequency d → Point d → ℂ) (K : ℝ),
    0 ≤ K ∧ (∀ b ∈ T, ∀ z ∈ strip d ρ, ‖F b z‖ ≤ K) ∧
    ∀ i, ∀ z ∈ strip d ρ, (L.signal i).ext z =
      ∑ b ∈ T, F b z * (value33 L (base25 b) i : ℂ) := by
  classical
  apply span35_finite L f hf (fun i k => if k = j i then a i else 0)
  intro i z hz
  simp [hu i z hz,ite_mul]

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMCancel.Linear -/
section

/-! Ordered linear tails on the complex strip, with arbitrary edge multiplicities. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ σ B : ℝ} {L : Layers32 d ρ} {S : Mesh29} {a v : ℕ → ℝ}

def lin35 (L : Layers32 d ρ) (S : Mesh29) (a : ℕ → ℝ) (n : ℕ) (z : Point d) : Op26 :=
  ((L.signal n).ext z * Complex.I / 2 * symbol (a (S.hub n)-a (S.leaf n))) •
    edge29 (S.hub n) (S.leaf n)

structure Cancel35 (L : Layers32 d ρ) (S : Mesh29) (a v : ℕ → ℝ) (B : ℝ) : Prop where
  tail : BareStrip33 (lin35 L S a) ρ v
  zero : Tendsto v atTop (𝓝 0)
  bound : ∀ i, v i ≤ B
  nn : 0 ≤ B

def cost35 (L : Layers32 d ρ) (Ω : Frequency d) (σ : ℝ) (v : ℕ → ℝ) (B : ℝ) (n : ℕ) :=
  v n + 3 * Real.exp L.A * B * tail28 L.b n + Real.exp L.A * tail28 (rateCost33 L Ω σ) n

theorem Cancel35.cost_zero (H : Cancel35 L S a v B) (Ω : Frequency d) (σ : ℝ) :
    Tendsto (cost35 L Ω σ v B) atTop (𝓝 0) := by
  have hr : Summable (rateCost33 L Ω σ) := (L.summable.mul_right ‖Ω‖).div_const _
  have hb : Summable L.b := L.summable
  unfold cost35
  simpa only [mul_zero,add_zero] using (H.zero.add
    ((tail28_zero hb).const_mul (3 * Real.exp L.A * B))).add
      ((tail28_zero hr).const_mul (Real.exp L.A))

theorem exp35 {A : ℝ} (w : ℂ) (hw : ‖w‖ ≤ A) :
    ‖Complex.exp w - 1 - w‖ ≤ 3 * Real.exp A * ‖w‖ ^ 2 := by
  have he := Real.one_le_exp_iff.mpr ((norm_nonneg _).trans hw)
  rcases le_total ‖w‖ 1 with h|h
  · exact (Complex.norm_exp_sub_one_sub_id_le h).trans (le_mul_of_one_le_left
      (sq_nonneg _) (by linarith))
  have hew : ‖Complex.exp w‖ ≤ Real.exp A := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans hw)
  have hs : ‖w‖ ≤ ‖w‖^2 := by rw [sq]; exact le_mul_of_one_le_left (norm_nonneg _) h
  have h₁ := le_mul_of_one_le_left (sq_nonneg ‖w‖) he
  have h₂ := le_mul_of_one_le_right (Real.exp_pos A).le (h.trans hs)
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le (Complex.exp w) 1) le_rfl).trans ?_)
  rw [norm_one]
  linarith

namespace Mesh34

theorem quad35 (h : Mesh34 L S) (a : ℕ → ℝ) (n : ℕ) {z : Point d} (hz : z ∈ strip d ρ) :
    ‖(L.mask n).swing33 (h.diag a n) (L.F n z) - lin35 L S a n z‖ ≤
      3 * Real.exp L.A * L.b n * ‖lin35 L S a n z‖ := by
  let w := (L.signal n).ext z * Complex.I
  let g := symbol (a (S.hub n)-a (S.leaf n))
  let e := edge29 (S.hub n) (S.leaf n)
  have hw : ‖w‖ ≤ L.b n := by
    unfold w
    rw [norm_mul,Complex.norm_I,mul_one]
    exact (L.good n).ext_le hz
  rw [h.swing]
  change ‖((Complex.exp w - 1)/2*g) • e - (w/2*g) • e‖ ≤
    3 * Real.exp L.A * L.b n * ‖(w/2*g) • e‖
  rw [← sub_smul,show (Complex.exp w-1)/2*g - w/2*g = (Complex.exp w-1-w)/2*g by ring,
    norm_smul,norm_smul,norm_mul,norm_mul,norm_div,norm_div]
  have ht : ‖Complex.exp w-1-w‖ ≤ 3 * Real.exp L.A * (L.b n * ‖w‖) := by
    refine (exp35 w (hw.trans (L.le_A n))).trans ?_
    rw [sq]
    gcongr
  calc
    _ ≤ (3 * Real.exp L.A * (L.b n * ‖w‖)) / ‖(2:ℂ)‖ * ‖g‖ * ‖e‖ := by gcongr
    _ = _ := by ring

end Mesh34
end KAMDrift.MatrixNF

end
end

/- KAMCancel.Control -/
section

/-! The remainder is absolutely summable because its linear factor is bounded. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {ρ σ B : ℝ} {L : Layers32 d ρ} {S : Mesh29} {a v : ℕ → ℝ}

namespace Mesh34
variable (h : Mesh34 L S) (H : Cancel35 L S a v B)
include h H

theorem bare35 (Ω : Frequency d) (hs : σ < ρ) :
    BareStrip33 (h.correction a Ω) σ (cost35 L Ω σ v B) := by
  intro n m hm z hz
  have hz' := mem_larger hz hs.le
  let F i := (L.mask i).swing33 (h.diag a i) (L.F i z)
  let D i := lin35 L S a i z
  have he : ‖∑ i ∈ Finset.Ico n m, (F i - D i)‖ ≤ 3 * Real.exp L.A * B * tail28 L.b n := by
    have hB := H.nn
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (ico28_le (show Summable L.b from L.summable) L.nn hm) (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (h.quad35 a i hz').trans ?_
    have hd : ‖lin35 L S a i z‖ ≤ B := by
      apply le_trans _ (H.bound i)
      simpa only [Finset.sum_Ico_eq_sub _ (Nat.le_succ i), Finset.sum_range_succ,add_sub_cancel_left] using H.tail (Nat.le_succ i) hz'
    rw [mul_right_comm _ B]
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg (by positivity) (L.nn i))
  rw [Finset.sum_sub_distrib] at he
  have hh := norm_add_le_of_le (H.tail hm hz') he
  unfold D at hh
  rw [add_sub_cancel] at hh
  have hb := norm_add_le_of_le hh (Star33.motion_bound (L := L) hs Ω hm hz)
  rw [← Finset.sum_add_distrib] at hb
  exact hb

theorem control35 (Ω : Frequency d)
    (hp : 0 < σ) (hs : σ < ρ) :
    ∃ (H : Control28 L.train a Ω) (C : ℕ → Point d → Op26),
      (∀ n, ContDiffOn ℂ ∞ (C n) (strip d σ)) ∧
      (∀ n b, C n (lift b) = H.C n (base25 b)) ∧
      BareStrip33 C σ (cost35 L Ω σ v B) := by
  let D (n : ℕ) (p : Ang25 d) := (L.mask n).drift27 (h.diag a n)
    (Circle.exp ((L.signal n).val p)) ((L.signal n).rate Ω p)
  have htD (n : ℕ) : Continuous (D n) :=
    (L.mask n).drift27_cont (h.diag a n) ((L.good n).phase L.pos) Ω
      ((L.good n).rate_cont L.pos Ω)
  have hd (n : ℕ) : Defect27 (L.train.link n) a Ω (D n) :=
    fun _ => (L.mask n).drift27_identity a _ (h.diag_spec a n) _ _
  have heq (n : ℕ) (b : Frequency d) : h.correction a Ω n (lift b) = D n (base25 b) := by
    rw [correction,Layers32.F,Signal32.front_lift,Signal32.vel_lift]
    rfl
  have hc : BareStrip33 (h.correction a Ω) σ (cost35 L Ω σ v B) := h.bare35 H Ω hs
  have hb : Bare28 D := by
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((H.cost_zero Ω σ).eventually
      (gt_mem_nhds hε))
    refine ⟨N,fun n hn m hm p => ?_⟩
    obtain ⟨b,rfl⟩ := (show Function.Surjective (@base25 d) from baseCircle19_surj d) p
    simp only [← heq]
    exact (hc hm ((real_lift b).mem hp)).trans (hN n hn).le
  refine ⟨⟨D,htD,hd,hb⟩,h.correction a Ω,fun n => ?_,heq,hc⟩
  exact (L.mask n).drift32_smooth _ ((L.good n).front_smooth.mono
    (fun _ hz j => (hz j).trans hs)) ((L.good n).vel_smooth hs Ω)

end Mesh34
end KAMDrift.MatrixNF

end
end

/- KAMCancel.Dynamics -/
section

/-! A common frequency set for all meshes with ordered linear cancellation. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ σ r : ℝ}

namespace Mesh34
variable {L : Layers32 d ρ} {S : Mesh29} {a v : ℕ → ℝ} {B : ℝ}

theorem regular35 (h : Mesh34 L S) (Hc : Cancel35 L S a v B) (Ω : Frequency d) :
    Regular28 L.train a Ω := by
  have hp := half_pos L.pos
  have hs := half_lt_self L.pos
  obtain ⟨H,_⟩ := h.control35 Hc Ω hp hs
  exact ⟨⟨H⟩, L.zeroControl33 Ω⟩

theorem wiener35 (h : Mesh34 L S) (Hc : Cancel35 L S a v B) (Ω : Frequency d)
    (hp : 0 < σ) (hs : σ < ρ) (hr : σ ≤ r)
    {f : MatrixData d} (hf : Wiener r f) {M : ℝ} (hm : size r f ≤ M)
    {u l : ℝ} (hw : Window24 (u,l)) :
    Generator33 L.train a Ω (synth (twin23 ∘ f)) u l σ L.b
      (cost35 L Ω σ v B) (2*M + 1/32) := by
  obtain ⟨H,C,hc,ht,hb⟩ := h.control35 Hc Ω hp hs
  have D : Routing33 L.train σ L.F L.G C L.b (cost35 L Ω σ v B) :=
    ⟨L.frame.narrow hp hs.le,hc,Hc.cost_zero Ω σ,hb⟩
  exact D.wiener H ht hr hf hm hw

theorem compact35 (h : Mesh34 L S) (Hc : Cancel35 L S a v B) (Ω : Frequency d) :
    ∃ H : Control28 L.train a Ω, ∀ (p : Ang25 d) (B : Op26),
      IsCompactOperator (H.remainder p B - B : Op26) := by
  let H := (h.regular35 Hc Ω).1.some
  have hm : L.train.Singles := fun n => ⟨_,_,_,h.mask n⟩
  exact ⟨H,H.rem_sub_compact hm⟩

end Mesh34

namespace TwoAngles
variable {Ω ν : Frequency 2} {K : Set (Frequency 2 × ℝ)}

def Result35 (L : Layers32 2 ρ) (Ω ν : Frequency 2)
    (Ψ : Flows24 2) (Z : Chart24 2) (v : ℝ) : Prop :=
  Outcome31 L.train Ω ν Ψ Z v ρ ∧
  (∀ N, Extends25 (L.train.steps N) ρ) ∧
  Jets31 ρ L.b (L.train.complexFront L.F) (L.train.complexTop L.F) ∧
  Jets31 ρ L.b (L.train.complexBack L.G) (L.train.complexBottom L.G) ∧
  ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ h l, Window24 (h,l) →
    ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) ∧ Generator33 L.train levels25 Ω drive23 h l σ L.b w
      (2 * mass 1 amplitude20 + 1/32)

def Family35 (Ω ν : Frequency 2) (Ψ : Flows24 2) (Z : Chart24 2) (v : ℝ) : Prop :=
  ∀ ρ : ℝ, ρ ≤ 1/2 → ∀ (L : Layers32 2 ρ) (S : Mesh29) (u : ℕ → ℝ) (B : ℝ),
    Mesh34 L S → Cancel35 L S levels25 u B → Result35 L Ω ν Ψ Z v

def Shared35 (Ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) : Prop :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ v : ℝ) (Z : Chart24 2),
    Dynamics24 Ω levels25 drive23 Ψ ∧ (Ω,v) ∈ K ∧ 0 < δ ∧ Free18 (Fin.append ν Ω) δ 6 ∧
    Family35 Ω ν Ψ Z v

theorem Witness24.shared35 (H : Witness24 Ω K) : Shared35 Ω K := by
  obtain ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,ht⟩ := H
  refine ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,fun ρ hle L S u B hg Hc => ?_⟩
  let T := L.train
  have hh := L.frame.hol
  have ha := hg.regular35 Hc Ω
  have hb : Train26.SameBase Ψ Ω := fun p => (hΨ.flow p).base
  refine ⟨⟨hh.1,hh.2,ha.domain,domain28_inv ha.1.some ha.2.some,
    hΨ.ordered28 drive_cont27 ha.1.some,T.time_uniform hΨ,
    fun h hx => ?_⟩,L.finite,L.frame.jets.1,L.frame.jets.2,?_⟩
  · obtain ⟨hc,hA,hy⟩ := ht h hx
    have hc' : Torus21 (Ψ h) Ω ν ρ (Z (same21 v,h)) := by
      obtain ⟨F,hF,he⟩ := hc.analytic
      exact ⟨hc.embedding,⟨F,hF.mono (fun _ hz =>
        ⟨fun j => (hz.1 j).trans_le hle,hz.2⟩),he⟩,hc.rotate⟩
    refine ⟨T.torus hh.1 hc',?_,?_⟩
    · intro t p q
      rw [Train26.family,Train26.atlas,← Train26.graph,Train26.intertwine]
      exact T.active _ (hA t p q)
    intro t p q
    dsimp only [Train26.atlas]
    rw [Train26.track _ hb]
    exact hy t p q
  intro σ hp hs h l hw
  refine ⟨_,Hc.cost_zero Ω σ,?_⟩
  exact hg.wiener35 Hc Ω hp hs (r := 1) (by linarith)
    (small 1 cross_example24.1).1 (small 1 cross_example24.1).2.2 hw

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMCancel.Profile -/
section

/-! A finite set of real observations which reconstructs the complex strip
reduces the analytic condition to finitely many ordered Cauchy criteria. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ : ℝ} {L : Layers32 d ρ} {S : Mesh29} {a α : ℕ → ℝ}

theorem modulus35 {f : ℕ → Op26} (hf : CauchySeq f) :
    ∃ (v : ℕ → ℝ) (B : ℝ), Tendsto v atTop (𝓝 0) ∧ 0 ≤ B ∧
      (∀ n, v n ≤ B) ∧ ∀ n m, n ≤ m → dist (f m) (f n) ≤ v n := by
  obtain ⟨B,hB⟩ := hf.isBounded_range.exists_norm_le
  let E (n : ℕ) := {t : ℝ | ∃ m, n ≤ m ∧ t = dist (f m) (f n)}
  have hn (n : ℕ) : 0 ∈ E n := ⟨n,le_rfl,(dist_self _).symm⟩
  have he (n : ℕ) : ∀ t ∈ E n, t ≤ B+B := by
    rintro _ ⟨m,_,rfl⟩
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hB _ (Set.mem_range_self m))
      (hB _ (Set.mem_range_self n)))
  have hb (n : ℕ) : BddAbove (E n) := ⟨_,fun _ h => he n _ h⟩
  refine ⟨fun n => sSup (E n),B+B,?_,he 0 0 (hn 0),
    fun n => csSup_le ⟨_,hn n⟩ (he n),
    fun n m h => le_csSup (hb n) (show _ ∈ E n from ⟨m,h,rfl⟩)⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hf _ (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_csSup (hb n) (hn n))]
  refine lt_of_le_of_lt (csSup_le ⟨_,hn n⟩ ?_) (half_lt_self hε)
  rintro _ ⟨m,hm,rfl⟩
  exact (hN m (h.trans hm) n h).le

def Reconstruct35 (L : Layers32 d ρ) (T : Finset (Frequency d)) : Prop :=
  ∃ (F : Frequency d → Point d → ℂ) (K : ℝ), 0 ≤ K ∧
    (∀ b ∈ T, ∀ z ∈ strip d ρ, ‖F b z‖ ≤ K) ∧
    ∀ i, ∀ z ∈ strip d ρ, (L.signal i).ext z =
      ∑ b ∈ T, F b z * (value33 L (base25 b) i : ℂ)

def Observed35 (L : Layers32 d ρ) (S : Mesh29) (a : ℕ → ℝ) (T : Finset (Frequency d)) : Prop :=
  ∀ b ∈ T, S.Ordered a (value33 L (base25 b))

variable {T : Finset (Frequency d)}

theorem lin35_eq (L : Layers32 d ρ) (S : Mesh29) (a : ℕ → ℝ) (i : ℕ) (z : Point d) :
    lin35 L S a i z =
    ((L.signal i).ext z * (-(a (S.hub i)-a (S.leaf i) : ℝ) : ℂ) / 2) •
      edge29 (S.hub i) (S.leaf i) := by
  unfold lin35 symbol
  congr 1
  push_cast
  linear_combination ((L.signal i).ext z * ((a (S.hub i) : ℂ) - a (S.leaf i)) / 2) * Complex.I_sq

theorem lin35_recover {F : Frequency d → Point d → ℂ} (i : ℕ) (z : Point d)
    (he : (L.signal i).ext z = ∑ b ∈ T, F b z * (value33 L (base25 b) i : ℂ)) :
    lin35 L S a i z = ∑ b ∈ T, (-F b z/2) • S.term a (value33 L (base25 b)) i := by
  rw [lin35_eq,he,Finset.sum_mul,Finset.sum_div,Finset.sum_smul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Mesh29.term,Mesh29.weight,smul_smul]
  congr 1
  push_cast
  ring

theorem Reconstruct35.cancel (H : Reconstruct35 L T) (ho : Observed35 L S a T) :
    ∃ v B, Cancel35 L S a v B := by
  classical
  obtain ⟨F,K,hK,hF,he⟩ := H
  have hf (b) (hb : b ∈ T) := modulus35 (ho b hb)
  choose! v B hv hB hb hd using hf
  refine ⟨fun n => ∑ b ∈ T, K/2 * v b n,∑ b ∈ T, K/2 * B b,?_,?_,?_,?_⟩
  · intro n m hnm z hz
    simp_rw [fun i => lin35_recover (S := S) (a := a) i z (he i z hz)]
    rw [Finset.sum_comm]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b h => ?_)
    rw [← Finset.smul_sum,norm_smul,norm_div,norm_neg,Complex.norm_ofNat]
    have hh := hd b h n m hnm
    rw [dist_eq_norm,← Finset.sum_Ico_eq_sub _ hnm] at hh
    exact mul_le_mul (div_le_div_of_nonneg_right (hF b h z hz) zero_le_two)
      hh (norm_nonneg _) (by positivity)
  · simpa only [mul_zero,Finset.sum_const_zero] using
      (tendsto_finsetSum T fun b h => (hv b h).const_mul (K/2))
  · exact fun n => Finset.sum_le_sum fun b h =>
      mul_le_mul_of_nonneg_left (hb b h n) (by positivity)
  · exact Finset.sum_nonneg fun b h => mul_nonneg (by positivity) (hB b h)

end KAMDrift.MatrixNF

end
end

/- KAMCancel.Detect -/
section

/-! Equivalent criteria for arbitrary meshes under finite reconstruction.
Necessity uses the identities of the actual finite generators. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ : ℝ} {L : Layers32 d ρ} {S : Mesh29} {a : ℕ → ℝ}
  {T : Finset (Frequency d)} {Ω : Frequency d} {C : ℕ → Ang25 d → Op26}

theorem Mesh34.prefix35 (h : Mesh34 L S) (c : Fin d)
    (hc : ∀ n, Defect27 (L.train.link n) a Ω (C n)) (B : Frequency d → Op26) :
    (∀ b ∈ T, ∃ R, Tendsto (fun n => prefixRem28 L.train C n (base25 b) (B b)) atTop (𝓝 R)) ↔
      Observed35 L S a T :=
  forall_congr' fun b => forall_congr' fun _ => h.prefix_iff _ a Ω hc c (B b)

theorem Mesh34.of_regular35 (h : Mesh34 L S) (c : Fin d) (hr : Regular28 L.train a Ω) :
    Observed35 L S a T := by
  obtain ⟨⟨D⟩,_⟩ := hr
  exact (h.prefix35 c D.defect (fun _ => 0)).mp fun b _ =>
    ⟨_,(D.prefix_uniform 0).tendsto_at (base25 b)⟩

theorem Reconstruct35.regular_iff (H : Reconstruct35 L T) (h : Mesh34 L S) (c : Fin d)
    (a : ℕ → ℝ) (Ω : Frequency d) : Regular28 L.train a Ω ↔ Observed35 L S a T := by
  refine ⟨h.of_regular35 c,fun ho => ?_⟩
  obtain ⟨_,_,hc⟩ := H.cancel ho
  exact h.regular35 hc Ω

theorem Reconstruct35.strip_iff (H : Reconstruct35 L T) (h : Mesh34 L S) (c : Fin d)
    (a : ℕ → ℝ) : (∃ v B, Cancel35 L S a v B) ↔ Observed35 L S a T := by
  refine ⟨?_,H.cancel⟩
  rintro ⟨_,_,hc⟩
  exact h.of_regular35 c (h.regular35 hc 0)

theorem Reconstruct35.compact_iff (H : Reconstruct35 L T) (h : Mesh34 L S) (c : Fin d)
    (hc : ∀ n, Defect27 (L.train.link n) a Ω (C n)) (B : Op26) :
    (∃ Q, TendstoUniformly (fun n p => prefixRem28 L.train C n p B) Q atTop ∧
      ∀ q, IsCompactOperator (Q q - B : Op26)) ↔ Observed35 L S a T := by
  constructor
  · rintro ⟨Q,hQ,_⟩
    exact (h.prefix35 c hc (fun _ => B)).mp fun b _ => ⟨_,hQ.tendsto_at (base25 b)⟩
  intro ho
  obtain ⟨_,_,ht⟩ := H.cancel ho
  obtain ⟨D,hd⟩ := h.compact35 ht Ω
  rw [show C = D.C from funext fun i => (hc i).unique (D.defect i)]
  exact ⟨_,D.prefix_uniform B,fun q => hd q B⟩

theorem Mesh34.of_generator35 (h : Mesh34 L S) (c : Fin d)
    {P : Point d → HS} {u l σ M : ℝ} {v w : ℕ → ℝ} (hp : 0 < σ)
    (g : Generator33 L.train a Ω P u l σ v w M) : Observed35 L S a T := by
  obtain ⟨C,hc⟩ := h.defects a Ω
  exact (h.prefix35 c hc (fun b => boundedPart25 P (blocks25 u l) b 0)).mp
    fun b _ => g.prefix34 hp hc b 0

theorem Reconstruct35.generator_iff (H : Reconstruct35 L T) (h : Mesh34 L S) (c : Fin d)
    (a : ℕ → ℝ) (Ω : Frequency d) {σ r : ℝ} (hp : 0 < σ) (hs : σ < ρ) (hr : σ ≤ r)
    {f : MatrixData d} (hf : Wiener r f) {M : ℝ} (hm : size r f ≤ M)
    {u l : ℝ} (hw : Window24 (u,l)) :
    (∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) ∧
      Generator33 L.train a Ω (synth (twin23 ∘ f)) u l σ L.b w (2*M + 1/32)) ↔
      Observed35 L S a T := by
  constructor
  · rintro ⟨_,_,g⟩
    exact h.of_generator35 c hp g
  intro ho
  obtain ⟨_,_,hc⟩ := H.cancel ho
  exact ⟨_,hc.cost_zero Ω σ,h.wiener35 hc Ω hp hs hr hf hm hw⟩

namespace TwoAngles

theorem Family35.iff_observed {L : Layers32 2 ρ} {T : Finset (Frequency 2)}
    {Ω ν : Frequency 2} {Ψ : Flows24 2} {Z : Chart24 2} {v : ℝ}
    (f : Family35 Ω ν Ψ Z v) (hle : ρ ≤ 1/2) (h : Mesh34 L S) (H : Reconstruct35 L T) :
    Result35 L Ω ν Ψ Z v ↔ Observed35 L S levels25 T := by
  constructor
  · intro G
    obtain ⟨_,_,g⟩ := G.2.2.2.2 _ (half_pos L.pos) (half_lt_self L.pos) 0 0 window24_zero
    exact h.of_generator35 0 (half_pos L.pos) g
  intro ho
  obtain ⟨w,B,hc⟩ := H.cancel ho
  exact f ρ hle L S w B h hc

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMCancel.Finite -/
section

/-! The samples are selected once per dictionary, before choosing the layers,
spectrum, graph, amplitudes or frequencies. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ : ℝ} {ι : Type} [Fintype ι]

def Uses35 (L : Layers32 d ρ) (f : ι → Signal32 d) : Prop :=
  ∃ u : ℕ → ι → ℂ, ∀ i, ∀ z ∈ strip d ρ, (L.signal i).ext z = ∑ j, u i j * (f j).ext z

theorem universal35 (f : ι → Signal32 d) (hf : ∀ j, (f j).Good ρ) :
    ∃ T : Finset (Frequency d), T.card ≤ Fintype.card ι ∧
      ∀ L : Layers32 d ρ, Uses35 L f → Reconstruct35 L T := by
  obtain ⟨T,F,K,hK,hF,he,_,hc,_⟩ := span35_eliminate (ρ := ρ) Finset.univ
    (fun j => (f j).ext) (fun j => (hf j).ext_diff)
    (fun j => ⟨(f j).cost ρ,fun _ hz => (hf j).ext_le hz⟩)
  refine ⟨T,hc,fun L ⟨u,hu⟩ => ⟨F,K,hK,hF,?_⟩⟩
  intro i z hz
  rw [hu i z hz]
  have hreal (b : Frequency d) : (value33 L (base25 b) i : ℂ) =
      ∑ j, u i j * (f j).ext (lift b) :=
    ((L.signal i).ext_lift b).symm.trans (hu i _ ((real_lift b).mem L.pos))
  simp only [hreal,Finset.mul_sum]
  rw [Finset.sum_comm (s := T)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [he j hj z hz,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem finite35_iff (c : Fin d) (f : ι → Signal32 d) (hf : ∀ j, (f j).Good ρ) :
    ∃ T : Finset (Frequency d), T.card ≤ Fintype.card ι ∧
      ∀ (L : Layers32 d ρ) (S : Mesh29), Uses35 L f → Mesh34 L S →
      Reconstruct35 L T ∧ ∀ (a : ℕ → ℝ) (Ω : Frequency d),
      ((∃ v B, Cancel35 L S a v B) ↔ Observed35 L S a T) ∧
      (Regular28 L.train a Ω ↔ Observed35 L S a T) ∧
      ∀ (C : ℕ → Ang25 d → Op26), (∀ n, Defect27 (L.train.link n) a Ω (C n)) →
        ∀ B : Op26, (∃ Q, TendstoUniformly (fun n p => prefixRem28 L.train C n p B) Q atTop ∧
          ∀ q, IsCompactOperator (Q q - B : Op26)) ↔ Observed35 L S a T := by
  obtain ⟨T,hT,H⟩ := universal35 f hf
  refine ⟨T,hT,fun L S hu h => ?_⟩
  have hr := H L hu
  exact ⟨hr,fun a Ω => ⟨hr.strip_iff h c a,hr.regular_iff h c a Ω,
    fun _ hc B => hr.compact_iff h c hc B⟩⟩

theorem finite35_result (hle : ρ ≤ 1/2) (f : ι → Signal32 2) (hf : ∀ j, (f j).Good ρ) :
    ∃ T : Finset (Frequency 2), T.card ≤ Fintype.card ι ∧
      ∀ (L : Layers32 2 ρ) (S : Mesh29), Uses35 L f → Mesh34 L S →
      ∀ Ω ν Ψ Z v, Family35 Ω ν Ψ Z v →
        (Result35 L Ω ν Ψ Z v ↔ Observed35 L S levels25 T) := by
  obtain ⟨T,hT,H⟩ := universal35 f hf
  exact ⟨T,hT,fun L _ hu h _ _ _ _ _ g => g.iff_observed hle h (H L hu)⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMCancel.Packet -/
section

/-! One nonzero evaluation is enough for a common packet, on any graph. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {S : Mesh29} {a α β : ℕ → ℝ} {ρ : ℝ}

theorem Mesh29.Ordered.mul35 (h : S.Ordered a α) (t : ℝ) :
    S.Ordered a (fun i => α i * t) := by
  have he (i : ℕ) : S.term a (fun j => α j * t) i = (t:ℂ) • S.term a α i := by
    rw [Mesh29.term,Mesh29.term,smul_smul]
    congr 1
    simp only [Mesh29.weight, Complex.ofReal_mul]
    ring
  unfold Mesh29.Ordered
  simp_rw [he,← Finset.smul_sum]
  exact (h.tendsto_limUnder.const_smul (t:ℂ)).cauchySeq

namespace TwoAngles
variable {R : ℝ} {δ : ℕ → ℝ} {L : Layers32 2 ρ}
  {Ω ν : Frequency 2} {Ψ : Flows24 2} {Z : Chart24 2} {v : ℝ}

theorem packet35_ext (r R : ℝ) (δ : ℕ → ℝ) (z : Point 2) :
    (packet32 r R δ).ext z = (r : ℂ) * (packet32 1 R δ).ext z := by
  rw [Signal32.ext,Signal32.ext,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Signal32.cwave,Signal32.arg,packet32,amp31,one_mul,Complex.ofReal_mul,mul_assoc]

theorem packet35_angle (he : ∀ n, L.signal n = packet32 (α n) R δ)
    {b : Frequency 2} (hb : (packet32 1 R δ).val (base25 b) ≠ 0) (S : Mesh29) (a : ℕ → ℝ) :
    Observed35 L S a {b} ↔ S.Ordered a α := by
  let t := (packet32 1 R δ).val (base25 b)
  have ht : t ≠ 0 := hb
  have hq : value33 L (base25 b) = (fun i => α i * t) := by
    funext i
    rw [value33,he,packet33_scale]
  simp only [Observed35,Finset.mem_singleton,forall_eq,hq]
  refine ⟨fun h => ?_,fun h => h.mul35 t⟩
  simpa only [mul_inv_cancel_right₀ ht] using h.mul35 t⁻¹

theorem packet35_test (hR : ρ < R) (he : ∀ n, L.signal n = packet32 (α n) R δ) :
    ∃ b : Frequency 2, Reconstruct35 L {b} ∧
      ∀ S a, Observed35 L S a {b} ↔ S.Ordered a α := by
  obtain ⟨_,c,hc,ht⟩ := packet33_test (L.pos.trans hR)
  obtain ⟨b,_,hb⟩ := ht δ
  let t := (packet32 1 R δ).val (base25 b)
  have hn : t ≠ 0 := abs_pos.mp (hc.trans_le hb)
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  let f := packet32 1 R δ
  refine ⟨b,?_,packet35_angle he hn⟩
  refine ⟨fun _ z => f.ext z / (t:ℂ),f.cost ρ / ‖(t:ℂ)‖,
    div_nonneg (f.cost_nonneg _) (norm_nonneg _),fun _ _ z hz => ?_,?_⟩
  · rw [norm_div]
    exact div_le_div_of_nonneg_right ((packet32_good 1 hR δ).ext_le hz) (norm_nonneg _)
  intro i z _
  rw [Finset.sum_singleton,value33,he,packet33_scale,packet35_ext,Complex.ofReal_mul]
  change (α i : ℂ) * f.ext z = f.ext z / (t:ℂ) * (α i * (t:ℂ))
  field_simp

theorem regular35_iff (hR : ρ < R) (h : Mesh34 L S)
    (he : ∀ n, L.signal n = packet32 (α n) R δ) (a : ℕ → ℝ) (Ω : Frequency 2) :
    Regular28 L.train a Ω ↔ S.Ordered a α := by
  obtain ⟨_,H,hb⟩ := packet35_test hR he
  exact (H.regular_iff h 0 a Ω).trans (hb S a)

theorem Family35.packet_iff (f : Family35 Ω ν Ψ Z v) (hle : ρ ≤ 1/2)
    (hR : ρ < R) (h : Mesh34 L S) (he : ∀ n, L.signal n = packet32 (α n) R δ) :
    Result35 L Ω ν Ψ Z v ↔ S.Ordered levels25 α := by
  obtain ⟨_,H,hb⟩ := packet35_test hR he
  exact (f.iff_observed hle h H).trans (hb S levels25)

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMCancel.Pointwise -/
section

/-! A pointwise criterion stated solely in terms of finite generators.
The original order is retained, including observations within a block. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ : ℝ} {L : Layers32 d ρ} {S : Mesh29} {a : ℕ → ℝ}

def Prefix35 (T : Train26 d) (a : ℕ → ℝ) (Ω : Frequency d) (P : Point d → HS)
    (u l : ℝ) (b : Frequency d) (j : Fin 2) : Prop :=
  ∃ (W : ℕ → Op26) (Q : Op26), Tendsto W atTop (𝓝 Q) ∧
    ∀ n y k, generator25 (T.steps n) Ω a P u l b j y k = free27 a y k + W n y k

theorem Mesh34.point35 (h : Mesh34 L S) (c : Fin d) (a : ℕ → ℝ) (Ω : Frequency d)
    (P : Point d → HS) (u l : ℝ) (b : Frequency d) (j : Fin 2) :
    Prefix35 L.train a Ω P u l b j ↔ S.Ordered a (value33 L (base25 b)) := by
  obtain ⟨C,hc⟩ := h.defects a Ω
  rw [← h.prefix_iff (base25 b) a Ω hc c (boundedPart25 P (blocks25 u l) b j)]
  constructor
  · rintro ⟨W,Q,hw,he⟩
    refine ⟨Q,hw.congr' (Eventually.of_forall fun n => ?_)⟩
    apply ContinuousLinearMap.ext
    intro y
    apply lp.ext
    funext k
    have H := he n y k
    rw [generator25,prefix_split28 C hc] at H
    exact (add_left_cancel H).symm
  rintro ⟨Q,hQ⟩
  exact ⟨_,Q,hQ,fun n y k => prefix_split28 C hc P (blocks25 u l) n b j y k⟩

namespace TwoAngles
variable {R : ℝ} {δ : ℕ → ℝ} {L : Layers32 2 ρ} {α : ℕ → ℝ}

theorem point35_iff (h : Mesh34 L S) (he : ∀ n, L.signal n = packet32 (α n) R δ)
    (a : ℕ → ℝ) (Ω : Frequency 2) (P : Point 2 → HS) (u l : ℝ) (b : Frequency 2) (j : Fin 2) :
    Prefix35 L.train a Ω P u l b j ↔ (packet32 1 R δ).val (base25 b) = 0 ∨ S.Ordered a α := by
  rw [h.point35 0]
  by_cases hb : (packet32 1 R δ).val (base25 b) = 0
  · rw [iff_true_intro (Or.inl hb : _ ∨ S.Ordered a α),iff_true]
    have hz (i : ℕ) : S.term a (value33 L (base25 b)) i = 0 := by
      rw [Mesh29.term,Mesh29.weight,value33,he,packet33_scale,hb]
      simp
    simp only [Mesh29.Ordered,hz,Finset.sum_const_zero]
    exact (tendsto_const_nhds (x := (0 : Op26)) (f := (atTop : Filter ℕ))).cauchySeq
  rw [or_iff_right hb]
  simpa only [Observed35,Finset.mem_singleton,forall_eq] using packet35_angle he hb S a

theorem dense35_trace (hρ : 0 < ρ) (hR : ρ < R) (δ : ℕ → ℝ) :
    Dense {b : Frequency 2 | (packet32 1 R δ).val (base25 b) ≠ 0} := by
  obtain ⟨b,hb⟩ := packet34_some one_ne_zero hρ hR δ
  refine (dense34_trace hρ ((packet32_good 1 hR δ).front_smooth.differentiableOn
    (by simp)) hb).mono ?_
  intro p hp he
  apply hp
  rw [Signal32.front_lift,he]
  simp

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMCancel.Blocks -/
section

/-! Two centres and one shared leaf per dyadic block.
In that block each edge is traversed 2m times. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

def braid35 : Mesh29 where
  hub n := start25 (n%2)
  leaf n := highSpokes27.leaf (dyad29 (n/2))
  sep _ := duo29_sep _ _

def tone35 (r s : ℝ) (b : Bool) (n : ℕ) : ℝ :=
  let k := n/2
  let m := dyad29 k
  let t := r / (m:ℝ)^s / highGap27 m
  if b then (if k % 2 = 0 then t else -t)
  else (if k+2 < 3*m then t else -t)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMCancel.Mass -/
section

/-! Both orderings have the same magnitudes, with distinct thresholds
for total absolute spectral cost and individual squared costs. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {r s : ℝ}

theorem braid35_gap (n : ℕ) :
    levels25 (braid35.hub n) - levels25 (braid35.leaf n) = -highGap27 (dyad29 (n/2)) := by
  change levels25 (start25 _) - levels25 (highSpokes27.leaf _) = _
  rw [(slots25 _).1]
  simp only [highSpokes27,levels25,Function.comp_apply,key_slot23,sizes20,levels20,repeats18,
    Nat.unpair_pair,highGap27,Nat.cast_add,Nat.cast_one]
  ring

theorem tone35_abs (r s : ℝ) (b : Bool) (n : ℕ) :
    |tone35 r s b n| = |r| / (dyad29 (n/2) : ℝ)^s / highGap27 (dyad29 (n/2)) := by
  have hm : 0 < (dyad29 (n/2) : ℝ) := by exact_mod_cast dyad29_pos _
  cases b <;> simp only [tone35,Bool.false_eq_true,if_false,if_true] <;>
    split <;> simp only [abs_neg,abs_div,abs_of_pos (highGap27_pos _),
      abs_of_pos (Real.rpow_pos_of_pos hm s)]

theorem tone35_weight (r s : ℝ) (b : Bool) (n : ℕ) :
    |braid35.weight levels25 (tone35 r s b) n| = |r| / (dyad29 (n/2) : ℝ)^s := by
  rw [Mesh29.weight,braid35_gap,abs_mul,abs_neg,abs_of_pos (highGap27_pos _),tone35_abs,
    mul_div_cancel₀ _ (highGap27_pos _).ne']

theorem dyad35_series (hs : 0 ≤ s) :
    Summable (fun n : ℕ => 1 / (dyad29 n : ℝ)^s) ↔ 1 < s := by
  have hp : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^s) ↔ 1 < s := by
    have hpos (n : ℕ) : |(n:ℝ)+1| = (n:ℝ)+1 := abs_of_pos (by positivity)
    simpa only [hpos]
      using Real.summable_one_div_nat_add_rpow 1 s
  constructor
  · intro h
    refine hp.mp (h.of_nonneg_of_le (fun _ => by positivity) fun n => ?_)
    have hm : 0 < (dyad29 n : ℝ) := by exact_mod_cast dyad29_pos _
    have hu : (dyad29 n : ℝ) ≤ (n:ℝ)+1 := by
      exact_mod_cast (show dyad29 n ≤ n + 1 from (Nat.pow_log_le_self 2 (by omega :
        n/2+1 ≠ 0)).trans (by omega))
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hm s)
      (Real.rpow_le_rpow hm.le hu hs)
  intro h
  refine ((hp.mpr h).mul_left ((4:ℝ)^s)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  have hm : 0 < (dyad29 n : ℝ) := by exact_mod_cast dyad29_pos _
  have hl : (n:ℝ)+1 ≤ 4*(dyad29 n:ℝ) := by exact_mod_cast dyad29_size n
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← Real.mul_rpow (by norm_num) hm.le]
  exact Real.rpow_le_rpow (by positivity) hl hs

theorem tone35_absolute (hr : r ≠ 0) (hs : 0 ≤ s) (b : Bool) :
    Summable (fun n => |braid35.weight levels25 (tone35 r s b) n|) ↔ 1 < s := by
  simp only [tone35_weight,← mul_one_div |r|]
  rw [summable_mul_left_iff (abs_ne_zero.mpr hr)]
  exact (repeat29_iff (fun n => 1/(dyad29 n:ℝ)^s)).trans (dyad35_series hs)

theorem tone35_abs_good (r : ℝ) (hs : 1 < s) (b : Bool) :
    Summable (braid35.term levels25 (tone35 r s b)) := by
  have ht := (((repeat29_iff (fun n => 1/(dyad29 n:ℝ)^s)).mpr
    ((dyad35_series (zero_le_one.trans hs.le)).mpr hs)).mul_left |r|).mul_right 2
  refine Summable.of_norm_bounded ht fun n => ?_
  rw [Mesh29.term,norm_smul,Complex.norm_real,Real.norm_eq_abs,tone35_weight,mul_one_div]
  exact mul_le_mul_of_nonneg_left (edge29_le _ _) (by positivity)

theorem tone35_square (hr : r ≠ 0) (hs : 0 ≤ s) (b : Bool) :
    square34 braid35 levels25 (tone35 r s b) ↔ 1/2 < s := by
  rw [square34_weight]
  have he : (fun n => (braid35.weight levels25 (tone35 r s b) n)^2) =
      fun n => |r|^2 * (1 / (dyad29 (n/2) : ℝ)^(s*(2:ℕ))) := by
    funext n
    rw [← sq_abs,tone35_weight,div_pow,Real.rpow_mul_natCast (by positivity),mul_one_div]
  rw [he,summable_mul_left_iff (pow_ne_zero _ (abs_ne_zero.mpr hr))]
  refine (repeat29_iff (fun n => 1 / (dyad29 n : ℝ)^(s*(2:ℕ)))).trans
    ((dyad35_series (mul_nonneg hs (Nat.cast_nonneg _))).trans ?_)
  norm_num
  constructor <;> intro <;> linarith

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMCancel.Dyad -/
section

/-! With unbounded edge multiplicity, a quartet has zero first-order
sum, but collecting equal signs creates a macroscopic excursion in
the row at the first centre. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {r s : ℝ}

theorem braid35_centres : braid35.Centres {start25 0, start25 1} := by
  constructor
  · intro n
    exact duo29_centres.1 n
  intro n
  simp only [braid35,Finset.mem_insert,Finset.mem_singleton]
  exact not_or.mpr ⟨(duo29_sep _ _).symm,(duo29_sep _ _).symm⟩

theorem dyad35_unbounded (m : ℕ) : ¬braid35.PairBound34 m := by
  intro hb
  let f := fun i : ℕ => 2*(begin29 m+i)
  let S := (Finset.range (2^m)).image f
  have hinj : Function.Injective f := by
    intro i j he
    unfold f at he
    omega
  have he : S.filter (fun i => braid35.hub i = start25 0 ∧
      braid35.leaf i = highSpokes27.leaf (2^m)) = S := by
    apply Finset.filter_true_of_mem
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    have hi' := Finset.mem_range.mp hi
    simp only [f,braid35,show 2*(begin29 m+i)%2 = 0 by omega,
      show 2*(begin29 m+i)/2 = begin29 m+i by omega,dyad29_block m i (by omega),and_self]
  have h := hb S (start25 0) (highSpokes27.leaf (2^m))
  rw [he,show S.card = 2^m by
    simp only [S,Finset.card_image_of_injective _ hinj,Finset.card_range]] at h
  have ht : m < 2^m := Nat.lt_two_pow_self
  omega

theorem dyad35_sum (r : ℝ) (hs : 0 ≤ s) (b : Bool) :
    Summable (fun n => |tone35 r s b n|) := by
  apply (((repeat29_iff _).mpr dyad29_sum).mul_left |r|).of_nonneg_of_le
    (fun _ => abs_nonneg _)
  intro n
  let m := dyad29 (n/2)
  have h : (1:ℝ) ≤ m := by exact_mod_cast dyad29_pos (n/2)
  rw [tone35_abs,div_div,mul_one_div]
  have hl : (m:ℝ)^2 ≤ highGap27 m :=
    (show (m:ℝ)^2 ≤ ((m:ℝ)+1)^3 by nlinarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) m) 3]).trans
      (highGap28_cubic m).1
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by
    change 0 < (m:ℝ)^2
    positivity)
  exact hl.trans (le_mul_of_one_le_left (highGap27_pos _).le (Real.one_le_rpow h hs))

theorem dyad35_flip (r s : ℝ) (k j : ℕ) (hj : j < 2) :
    braid35.term levels25 (tone35 r s true) (4*k+j+2) =
    -braid35.term levels25 (tone35 r s true) (4*k+j) := by
  have hm : dyad29 (2*k+1) = dyad29 (2*k) := by
    simp [dyad29,show (2*k+1)/2 = k by omega]
  simp [Mesh29.term,Mesh29.weight,tone35,braid35,
    show (4*k+j+2)/2 = 2*k+1 by omega,show (4*k+j)/2 = 2*k by omega,
    show (4*k+j+2)%2 = (4*k+j)%2 by omega,show (2*k+1)%2 = 1 by omega,hm]

theorem dyad35_zero (r s : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (4*k), braid35.term levels25 (tone35 r s true) i = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₀ := dyad35_flip r s k 0 (by decide)
    simp only [Nat.add_zero] at h₀
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,ih,h₀,dyad35_flip r s k 1 (by decide)]
    abel

theorem dyad35_vanish (r : ℝ) (hs : 0 < s) :
    Tendsto (fun n : ℕ => |r| / (dyad29 (n/2) : ℝ)^s) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => dyad29 (n/2)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (8*j)] with n hn
    have h := dyad29_size (n/2)
    omega
  exact tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop hs).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht))

theorem dyad35_lim (r : ℝ) (hs : 0 < s) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, braid35.term levels25 (tone35 r s true) i)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((dyad35_vanish r hs).eventually (gt_mem_nhds (show 0 < ε/8 by positivity)))
  filter_upwards [eventually_ge_atTop (4*N)] with n hn
  let k := n/4
  have hk : 4*k ≤ n := by unfold k; omega
  have hi (i : ℕ) (h : i ∈ Finset.Ico (4*k) n) :
      ‖braid35.term levels25 (tone35 r s true) i‖ ≤ ε/4 := by
    rw [Mesh29.term,norm_smul,Complex.norm_real,Real.norm_eq_abs,tone35_weight]
    have hi' := (Finset.mem_Ico.mp h).1
    have h₀ := hN i (by unfold k at hi'; omega)
    apply (mul_le_mul h₀.le (edge29_le _ _) (norm_nonneg _) (by positivity)).trans
    linarith
  rw [dist_zero_right,← sub_zero (∑ i ∈ Finset.range n, _),← dyad35_zero r s k,
      ← Finset.sum_Ico_eq_sub _ hk]
  apply (norm_sum_le _ _).trans_lt
  apply (Finset.sum_le_card_nsmul _ _ _ hi).trans_lt
  rw [nsmul_eq_mul,Nat.card_Ico]
  have h₀ : ((n-4*k:ℕ):ℝ) < 4 := by exact_mod_cast (show n-4*k < 4 by unfold k; omega)
  exact (mul_lt_mul_of_pos_right h₀ (by positivity : 0 < ε/4)).trans_eq (by ring)

theorem dyad35_alternating_iff (hr : r ≠ 0) (hs : 0 ≤ s) :
    braid35.Ordered levels25 (tone35 r s true) ↔ 0 < s := by
  refine ⟨fun h => ?_,fun h => (dyad35_lim r h).cauchySeq⟩
  rcases hs.eq_or_lt with he|he
  · subst s
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h _ (abs_pos.mpr hr)
    have he := hN (N+1) (Nat.le_succ _) N le_rfl
    rw [dist_eq_norm,Finset.sum_range_succ,add_sub_cancel_left] at he
    have hb := braid35.weight_le levels25 (tone35 r 0 true) N
    rw [tone35_weight,Real.rpow_zero,div_one] at hb
    exact False.elim (he.not_ge hb)
  exact he

theorem dyad35_swing (r : ℝ) (hs : s ≤ 1) (k : ℕ) :
    let A := braid35.term levels25 (tone35 r s false)
    |r| ≤ ‖(∑ n ∈ Finset.range (2*begin29 k + 2*2^k), A n) -
      ∑ n ∈ Finset.range (2*begin29 k), A n‖ := by
  let B := braid35.row levels25 (tone35 r s false) (start25 0)
  have hm : 0 < (2:ℕ)^k := by positivity
  have hi (i : ℕ) (h : i < 2^k) : B (2*begin29 k + 2*i) = B (2*begin29 k) := by
    have hx (j : ℕ) (hj : j < 2^k) :
        B (2*begin29 k + 2*j) = ((-highGap27 (2^k) *
          (r / ((2^k:ℕ):ℝ)^s / highGap27 (2^k)) : ℝ) : ℂ) •
            atom25 (highSpokes27.leaf (2^k)) := by
      have ht : begin29 k+j+2 < 3*2^k := by unfold begin29; omega
      simp only [B,Mesh29.row,Mesh29.weight,braid35_gap]
      simp only [tone35,braid35,Bool.false_eq_true,
        if_false,show (2*begin29 k+2*j)/2 = begin29 k+j by omega,
        show (2*begin29 k+2*j)%2 = 0 by omega,dyad29_block k j (by omega),if_pos ht,if_true]
    have hz := hx 0 hm
    rw [mul_zero,add_zero] at hz
    exact (hx i h).trans hz.symm
  have ho (i : ℕ) : B (2*begin29 k + (2*i+1)) = 0 := by
    have hn : start25 1 ≠ start25 0 := duo29_start_inj.ne (by decide)
    simp only [B,Mesh29.row,braid35,
      show (2*begin29 k + (2*i+1))%2 = 1 by omega,if_neg hn]
  have he (j : ℕ) (hj : j ≤ 2^k) :
      ∑ i ∈ Finset.range (2*j), B (2*begin29 k+i) = j • B (2*begin29 k) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,
        ih (by omega),ho,hi j (by omega),add_zero,add_smul,one_smul]
  dsimp only
  rw [← Finset.sum_Ico_eq_sub _ (Nat.le_add_right ..)]
  apply le_trans _ (braid35.row_norm_le levels25 _ braid35_centres _ (by
    simp : start25 0 ∈ ({start25 0, start25 1} : Finset ℕ)))
  rw [Finset.sum_Ico_eq_sub _ (Nat.le_add_right ..),Finset.sum_range_add,add_sub_cancel_left,
    he _ le_rfl,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast]
  have hh : braid35.hub (2*begin29 k) = start25 0 := by simp [braid35]
  have hd : dyad29 (2*begin29 k/2) = 2^k := by
    simpa using dyad29_block k 0 (by omega)
  unfold B
  rw [Mesh29.row,if_pos hh,norm_smul,Complex.norm_real,
    Real.norm_eq_abs,tone35_weight,atom25_norm,mul_one,hd]
  let m : ℕ := 2^k
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hw := Real.rpow_le_rpow_of_exponent_le hp hs
  rw [Real.rpow_one] at hw
  exact (div_le_iff₀' (by positivity : (0:ℝ) < m)).mp
    (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hw)

theorem dyad35_grouped_iff (hr : r ≠ 0) (_hs : 0 ≤ s) :
    braid35.Ordered levels25 (tone35 r s false) ↔ 1 < s := by
  refine ⟨fun h => ?_,fun h => (tone35_abs_good r h false).hasSum.tendsto_sum_nat.cauchySeq⟩
  by_contra! hle
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h _ (abs_pos.mpr hr)
  obtain ⟨k,hk⟩ := (begin29_tendsto.eventually (eventually_ge_atTop N)).exists
  have he := hN (2*begin29 k + 2*2^k) (by omega) (2*begin29 k) (by omega)
  rw [dist_eq_norm] at he
  exact (not_lt_of_ge (dyad35_swing r hle k)) he

theorem dyad35_summable_iff (hr : r ≠ 0) (hs : 0 ≤ s) (b : Bool) :
    Summable (braid35.term levels25 (tone35 r s b)) ↔ 1 < s := by
  refine ⟨fun h => ?_,fun h => tone35_abs_good r h b⟩
  have h' : Summable (braid35.term levels25 (tone35 r s false)) := by
    rw [braid35.summable_iff_unsigned levels25 _ braid35_centres] at h ⊢
    simp only [tone35_abs] at h ⊢
    exact h
  exact (dyad35_grouped_iff hr hs).mp h'.hasSum.tendsto_sum_nat.cauchySeq

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMCancel.Reorder -/
section

/-! An actual permutation of the edge-amplitude pairs.  It stays inside
each dyadic block, and preserves each centre and each leaf. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

theorem braid35_window (k : ℕ) : 2 * dyad29 k ≤ k+2 ∧ k+2 < 4 * dyad29 k := by
  have hl := Nat.pow_log_le_self 2 (show k/2+1 ≠ 0 by omega)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k/2+1)
  rw [pow_succ] at hu
  unfold dyad29
  omega

theorem braid35_stay (k i : ℕ) (hi : i < 2 * dyad29 k) :
    dyad29 (2 * dyad29 k - 2 + i) = dyad29 k := dyad29_block _ _ hi

def split35 (k : ℕ) :=
  let m := dyad29 k
  2*m-2 + ((k+2-2*m)/2 + if k%2=0 then 0 else m)

def merge35 (k : ℕ) :=
  let m := dyad29 k
  let i := k+2-2*m
  2*m-2 + (if i<m then 2*i else 2*(i-m)+1)

theorem split35_stay (k : ℕ) : dyad29 (split35 k) = dyad29 k := by
  apply braid35_stay
  have := braid35_window k
  split <;> omega

theorem merge35_stay (k : ℕ) : dyad29 (merge35 k) = dyad29 k := by
  apply braid35_stay
  have := braid35_window k
  split <;> omega

theorem merge35_split (k : ℕ) : merge35 (split35 k) = k := by
  simp only [merge35, split35_stay]
  have := braid35_window k
  simp only [split35]
  split_ifs <;> omega

theorem split35_merge (k : ℕ) : split35 (merge35 k) = k := by
  simp only [split35, merge35_stay]
  have := braid35_window k
  simp only [merge35]
  split_ifs <;> omega

theorem split35_sign (k : ℕ) : split35 k + 2 < 3 * dyad29 k ↔ k%2=0 := by
  have := braid35_window k
  simp only [split35]
  split <;> omega

def shuffle35 : ℕ ≃ ℕ where
  toFun n := 2*split35 (n/2)+n%2
  invFun n := 2*merge35 (n/2)+n%2
  left_inv := by
    intro n
    dsimp
    rw [show (2*split35 (n/2)+n%2)/2 = split35 (n/2) by omega, merge35_split]
    omega
  right_inv := by
    intro n
    dsimp
    rw [show (2*merge35 (n/2)+n%2)/2 = merge35 (n/2) by omega, split35_merge]
    omega

theorem shuffle35_div (n : ℕ) : shuffle35 n / 2 = split35 (n/2) := by
  change (2*split35 (n/2)+n%2)/2 = _
  omega

theorem shuffle35_hub (n : ℕ) : braid35.hub (shuffle35 n) = braid35.hub n := by
  change start25 ((2*split35 (n/2)+n%2)%2) = start25 (n%2)
  congr 1
  omega

theorem shuffle35_leaf (n : ℕ) : braid35.leaf (shuffle35 n) = braid35.leaf n := by
  simp only [braid35, shuffle35_div, split35_stay]

theorem shuffle35_tone (r s : ℝ) (n : ℕ) :
    tone35 r s false (shuffle35 n) = tone35 r s true n := by
  simp only [tone35, Bool.false_eq_true, if_false, if_true, shuffle35_div, split35_stay,
    split35_sign]

theorem shuffle35_term (r s : ℝ) (n : ℕ) :
    braid35.term levels25 (tone35 r s false) (shuffle35 n) =
      braid35.term levels25 (tone35 r s true) n := by
  simp only [Mesh29.term, Mesh29.weight, shuffle35_tone, shuffle35_hub, shuffle35_leaf]

theorem braid35_before (n k : ℕ) :
    n < 2 * begin29 k ↔ dyad29 (n/2) < 2^k := by
  have hw := braid35_window (n/2)
  unfold begin29
  constructor
  · intro
    omega
  intro h
  have hl : Nat.log 2 (n/2/2+1) < k := by
    by_contra! h'
    exact h.not_ge (Nat.pow_le_pow_right (by decide) h')
  have hu : 2 * dyad29 (n/2) ≤ 2^k := by
    rw [mul_comm,dyad29, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hl
  omega

theorem shuffle35_prefix (n k : ℕ) :
    n < 2 * begin29 k ↔ shuffle35 n < 2 * begin29 k := by
  rw [braid35_before,braid35_before,shuffle35_div,split35_stay]

theorem braid35_boundary (r s : ℝ) (b : Bool) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * begin29 k), braid35.term levels25 (tone35 r s b) i = 0 := by
  have h : ∑ i ∈ Finset.range (2 * begin29 k), braid35.term levels25 (tone35 r s true) i = 0 := by
    rw [show 2 * begin29 k = 4 * (2^k - 1) by unfold begin29; omega]
    exact dyad35_zero _ _ _
  cases b
  · refine Eq.trans (Eq.symm ?_) h
    apply Finset.sum_equiv shuffle35
    · intro n
      simpa only [Finset.mem_range] using shuffle35_prefix n k
    · exact fun n _ => (shuffle35_term r s n).symm
  exact h

theorem braid35_block_zero (r s : ℝ) (b : Bool) (k : ℕ) :
    ∑ i ∈ Finset.Ico (2 * begin29 k) (2 * begin29 (k+1)),
      braid35.term levels25 (tone35 r s b) i = 0 := by
  have h : 2 * begin29 k ≤ 2 * begin29 (k+1) := by rw [begin29_step]; omega
  rw [Finset.sum_Ico_eq_sub _ h, braid35_boundary, braid35_boundary, sub_zero]

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMCancel.Live -/
section

/-! The first four factors leave a nonzero trace on a leaf never visited
again. This detects the limiting transformation even though all linear
contributions from that block cancel. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ R r s : ℝ} {b : Bool} {δ : ℕ → ℝ} {L : Layers32 2 ρ}

theorem braid35_four {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {z w : ℂ} (hw : z*w = 1) :
    turn25 j k w (turn25 i k w (turn25 j k z (turn25 i k z (beam25 i j)))) k =
      -(((z-1)/2 * ((w-1)/2))^2) := by
  simp only [turn25_apply,avg25,beam25_left hik,beam25_right hik,beam25_left hjk,
    beam25_right hjk,beam25_off hij hik,beam25_off hij.symm hjk,beam25_left hij,
    beam25_right hij,beam25_off hik.symm hjk.symm,mul_one,mul_zero,add_zero,zero_add]
  linear_combination ((z*w+w+z+5)/8) * hw

theorem braid35_later {n : ℕ} (hn : 4 ≤ n) : highSpokes27.leaf 1 ≠ braid35.leaf n := by
  apply highSpokes27.inj.ne
  by_cases hg : 8 ≤ n
  · have := dyad29_size (n/2)
    omega
  interval_cases n <;> decide

variable (h : Mesh34 L braid35)
include h

theorem braid35_step (q : Ang25 2) (i : ℕ) (x : Space25) :
    L.train.stepOp q i x =
      turn25 (braid35.hub i) (braid35.leaf i) (Circle.exp (value33 L q i)) x := by
  rw [Train26.stepOp,Mask25.clm_apply]
  have hm : (L.train.link i).mask =
      Mask25.pair (braid35.hub i) (braid35.leaf i) (braid35.sep i) := h.mask i
  rw [hm]
  rfl

theorem braid35_front_step (q : Ang25 2) (n : ℕ) (x : Space25) :
    L.train.front q (n+1) x =
      turn25 (braid35.hub n) (braid35.leaf n) (Circle.exp (value33 L q n))
        (L.train.front q n x) := braid35_step h q n _

theorem braid35_freeze (q : Ang25 2) (x : Space25) :
    L.train.top q x (highSpokes27.leaf 1) = L.train.front q 4 x (highSpokes27.leaf 1) := by
  have ht : Tendsto (fun n => L.train.front q n x (highSpokes27.leaf 1)) atTop
      (𝓝 (L.train.top q x (highSpokes27.leaf 1))) :=
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 _).continuous.continuousAt.tendsto.comp
      (L.train.front_apply_lim q x)
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 4] with n hn
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [braid35_front_step h q n,turn25_off (show highSpokes27.leaf 1 ≠ braid35.hub n from
      (duo29_sep (n%2) 1).symm) (braid35_later hn)]
    exact ih

theorem braid35_commutator (q : Ang25 2) (k : ℕ) :
    let A := L.train.stepOp q (2*k)
    let B := L.train.stepOp q (2*k+1)
    ((A * B - B * A : Op26) (atom25 (start25 1))) (start25 0) =
      (((Circle.exp (value33 L q (2*k)) : ℂ) - 1) / 2) *
      (((Circle.exp (value33 L q (2*k+1)) : ℂ) - 1) / 2) := by
  let A := L.train.stepOp q (2*k)
  let B := L.train.stepOp q (2*k+1)
  let x := atom25 (start25 1)
  change A (B x) (start25 0) - B (A x) (start25 0) = _
  unfold A B x
  have h01 := duo29_start_inj.ne (by decide : (0:ℕ) ≠ 1)
  have h0 : braid35.hub (2*k) = start25 0 := congrArg start25 (by omega : 2*k%2 = 0)
  have h1 : braid35.hub (2*k+1) = start25 1 := congrArg start25 (by omega : (2*k+1)%2 = 1)
  have g0 : braid35.leaf (2*k) = highSpokes27.leaf (dyad29 k) :=
    congrArg (fun n => highSpokes27.leaf (dyad29 n)) (by omega : 2*k/2 = k)
  have g1 : braid35.leaf (2*k+1) = highSpokes27.leaf (dyad29 k) :=
    congrArg (fun n => highSpokes27.leaf (dyad29 n)) (by omega : (2*k+1)/2 = k)
  simp only [braid35_step h,h0,g0,h1,g1,turn25_apply,beam25_left (duo29_sep 0 (dyad29 k)),
    beam25_right (duo29_sep 1 (dyad29 k)),beam25_off h01 (duo29_sep 0 (dyad29 k)),avg25,atom25,
    lp.single_apply_ne _ _ _ h01,lp.single_apply_ne _ _ _ (duo29_sep 1 (dyad29 k)).symm,
    lp.single_apply_self]
  ring

omit h in
theorem tone35_active (hr : r ≠ 0) (s : ℝ) (b : Bool) (i : ℕ) : tone35 r s b i ≠ 0 := by
  have hm : 0 < (dyad29 (i/2) : ℝ) := by exact_mod_cast dyad29_pos _
  have hn := div_ne_zero (div_ne_zero hr (Real.rpow_pos_of_pos hm s).ne')
    (highGap27_pos (dyad29 (i/2))).ne'
  cases b <;> simp only [tone35,Bool.false_eq_true,if_false,if_true] <;>
    split <;> first | exact hn | exact neg_ne_zero.mpr hn

omit h in
theorem braid35_first (r s : ℝ) (b : Bool) :
    tone35 r s b 0 = r / highGap27 1 ∧
    tone35 r s b 1 = tone35 r s b 0 ∧
    tone35 r s b 2 = -tone35 r s b 0 ∧
    tone35 r s b 3 = -tone35 r s b 0 := by
  cases b <;> norm_num [tone35,show dyad29 0 = 1 from by decide,show dyad29 1 = 1 from by decide]

variable (he : ∀ n, L.signal n = packet32 (tone35 r s b n) R δ)
include he

theorem braid35_row (q : Ang25 2) (x : Space25) :
    let z := (Circle.exp (value33 L q 0) : ℂ)
    let w := (Circle.exp (-value33 L q 0) : ℂ)
    let i := start25 0
    let j := start25 1
    let k := highSpokes27.leaf 1
    L.train.top q x k = turn25 j k w (turn25 i k w (turn25 j k z (turn25 i k z x))) k := by
  dsimp only
  obtain ⟨_,e1,e2,e3⟩ := braid35_first r s b
  have h1 : value33 L q 1 = value33 L q 0 := by simp only [value33,he,e1]
  have h2 : value33 L q 2 = -value33 L q 0 := by
    rw [value33,he,e2,packet33_scale,neg_mul,value33,he,packet33_scale (tone35 r s b 0)]
  have h3 : value33 L q 3 = -value33 L q 0 := by
    rw [value33,he,e3,packet33_scale,neg_mul,value33,he,packet33_scale (tone35 r s b 0)]
  rw [braid35_freeze h,braid35_front_step h q 3,braid35_front_step h q 2,
    braid35_front_step h q 1,braid35_front_step h q 0,h1,h2,h3]
  rfl

theorem braid35_entry (q : Ang25 2) :
    let z := (Circle.exp (value33 L q 0) : ℂ)
    let w := (Circle.exp (-value33 L q 0) : ℂ)
    L.train.top q (beam25 (start25 0) (start25 1)) (highSpokes27.leaf 1) =
      -(((z-1)/2 * ((w-1)/2))^2) := by
  dsimp only
  have hw : (Circle.exp (value33 L q 0) : ℂ) * Circle.exp (-value33 L q 0) = 1 := by
    rw [← Circle.coe_mul,← Circle.exp_add,add_neg_cancel,Circle.exp_zero,Circle.coe_one]
  rw [braid35_row h he]
  exact braid35_four (duo29_start_inj.ne (by decide : (0:ℕ) ≠ 1)) (duo29_sep 0 1)
    (duo29_sep 1 1) hw

theorem braid35_live (q : Ang25 2) (hz : (Circle.exp (value33 L q 0) : ℂ) ≠ 1) :
    L.train.top q ≠ 1 := by
  intro hi
  have hw : (Circle.exp (-value33 L q 0) : ℂ) ≠ 1 := by
    intro e
    apply hz
    rw [← mul_one (Circle.exp (value33 L q 0) : ℂ),← e,← Circle.coe_mul,← Circle.exp_add,
      add_neg_cancel,Circle.exp_zero,Circle.coe_one,e]
  have hm := braid35_entry h he q
  dsimp only at hm
  rw [hi,one_apply_eq_self,beam25_off (duo29_sep 0 1).symm (duo29_sep 1 1).symm] at hm
  exact (neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero
    (div_ne_zero (sub_ne_zero.mpr hz) (by norm_num))
    (div_ne_zero (sub_ne_zero.mpr hw) (by norm_num))))) hm.symm

theorem braid35_dense (hr : r ≠ 0) (hR : ρ < R) :
    Dense {a : Frequency 2 | L.train.top (base25 a) ≠ 1 ∧
      ∀ k, ¬Commute (L.train.stepOp (base25 a) (2*k))
        (L.train.stepOp (base25 a) (2*k+1))} := by
  let V (i : ℕ) := {b : Frequency 2 | (L.signal i).front (lift b) ≠ 1}
  have ho (i : ℕ) : IsOpen (V i) := by
    have hc : Continuous ((L.signal i).front ∘ lift) :=
      (L.good i).front_smooth.continuousOn.comp_continuous lift34_cont
        (fun b => (real_lift b).mem L.pos)
    exact isOpen_ne_fun hc continuous_const
  have hd (i : ℕ) : Dense (V i) := by
    obtain ⟨b,hb⟩ := packet34_some (tone35_active hr s b i) L.pos hR δ
    rw [← he] at hb
    exact dense34_trace L.pos ((L.good i).front_smooth.differentiableOn (by simp)) hb
  refine (dense_iInter_of_isOpen ho hd).mono fun a hb => ?_
  have hn (i : ℕ) : (Circle.exp (value33 L (base25 a) i) : ℂ) ≠ 1 := by
    rw [value33,← Signal32.front_lift]
    exact Set.mem_iInter.mp hb i
  refine ⟨braid35_live h he _ (hn 0),?_⟩
  intro k hk
  have hm := braid35_commutator h (base25 a) k
  dsimp only at hm
  rw [hk.eq,sub_self,zero_apply,lp.coeFn_zero,Pi.zero_apply] at hm
  exact (mul_ne_zero (div_ne_zero (sub_ne_zero.mpr (hn _)) (by norm_num))
    (div_ne_zero (sub_ne_zero.mpr (hn _)) (by norm_num))) hm.symm

omit he in
theorem braid35_crest (he₀ : ∀ n, L.signal n = packet32 (tone35 r s b n) R 0)
    (hR : 0 < R) (hz : (Circle.exp (r / highGap27 1 * factor32 0 R) : ℂ) ≠ 1) :
    L.train.top crest31 ≠ 1 := by
  apply braid35_live h he₀
  rw [value33,he₀,(braid35_first r s b).1,packet33_scale,crest31,
    packet32_crest zero_le_one hR,one_mul]
  exact hz

omit he in
theorem braid35_pi (he₀ : ∀ n, L.signal n = packet32
    (tone35 (Real.pi * highGap27 1 / factor32 0 R) s b n) R 0) (hR : 0 < R) :
    L.train.top crest31 ≠ 1 := by
  apply braid35_crest h he₀ hR
  rw [show Real.pi * highGap27 1 / factor32 0 R / highGap27 1 * factor32 0 R = Real.pi by
    field_simp [(highGap27_pos 1).ne', (factor32_pos hR).ne'], Circle.coe_exp,
    Complex.exp_pi_mul_I]
  norm_num

omit he h in
theorem braid35_column_four {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {z w : ℂ} (hw : z*w = 1) :
    turn25 j k w (turn25 i k w (turn25 j k z (turn25 i k z (atom25 i)))) k =
      ((z-1)/2 * ((w-1)/2))*((z-w)/4 - 1) := by
  simp only [turn25_apply,avg25,beam25_left hik,beam25_right hik,beam25_left hjk,
    beam25_right hjk,beam25_off hij hik,beam25_off hij.symm hjk,atom25,lp.single_apply_self,
    lp.single_apply_ne _ _ _ hij.symm,lp.single_apply_ne _ _ _ hik.symm,mul_one,mul_zero,add_zero,zero_add]
  linear_combination ((z*w+3*w+3*z+1)/16) * hw

theorem braid35_column (q : Ang25 2) :
    let z := (Circle.exp (value33 L q 0) : ℂ)
    let w := (Circle.exp (-value33 L q 0) : ℂ)
    L.train.top q (atom25 (start25 0)) (highSpokes27.leaf 1) =
      ((z-1)/2 * ((w-1)/2))*((z-w)/4 - 1) := by
  dsimp only
  have hw : (Circle.exp (value33 L q 0) : ℂ) * Circle.exp (-value33 L q 0) = 1 := by
    rw [← Circle.coe_mul,← Circle.exp_add,add_neg_cancel,Circle.exp_zero,Circle.coe_one]
  rw [braid35_row h he]
  exact braid35_column_four (duo29_start_inj.ne (by decide : (0:ℕ) ≠ 1)) (duo29_sep 0 1)
    (duo29_sep 1 1) hw

theorem braid35_lower (q : Ang25 2) :
    (‖(Circle.exp (value33 L q 0) : ℂ) - 1‖ / 2)^2 ≤ ‖L.train.top q - 1‖ := by
  have hb := (lp.norm_apply_le_norm (by norm_num)
    ((L.train.top q - 1) (atom25 (start25 0))) (highSpokes27.leaf 1)).trans
    ((L.train.top q - 1).le_opNorm (atom25 (start25 0)))
  rw [atom25_norm,mul_one,sub_apply,one_apply_eq_self,lp.coeFn_sub,Pi.sub_apply,
    braid35_column h he,atom25,lp.single_apply_ne _ _ _ (duo29_sep 0 1).symm,sub_zero] at hb
  apply le_trans _ hb
  generalize value33 L q 0 = t
  let z := (Circle.exp t : ℂ)
  let w := (Circle.exp (-t) : ℂ)
  have hi : z*w = 1 := by
    rw [show z*w = _ from (Circle.coe_mul _ _).symm,← Circle.exp_add,add_neg_cancel,
      Circle.exp_zero,Circle.coe_one]
  have heq : ‖w - 1‖ = ‖z - 1‖ := by
    calc
      ‖w - 1‖ = ‖z * (w - 1)‖ := by rw [norm_mul,show ‖z‖ = 1 from Circle.norm_coe _,one_mul]
      _ = ‖z - 1‖ := by rw [mul_sub,hi,mul_one,norm_sub_rev]
  have hr : 1 ≤ ‖(z-w)/4 - 1‖ := by
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    have hrw : z.re = w.re := by
      simp only [z,w,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Real.cos_neg]
    norm_num [Complex.div_re,hrw]
  change _ ≤ ‖((z-1)/2 * ((w-1)/2))*((z-w)/4 - 1)‖
  rw [norm_mul,norm_mul,norm_div,norm_div,Complex.norm_ofNat,heq,sq]
  exact le_mul_of_one_le_right (by positivity) hr

theorem braid35_quadratic (q : Ang25 2) (hq : |value33 L q 0| ≤ Real.pi / 2) :
    (|value33 L q 0| / Real.pi)^2 ≤ ‖L.train.top q - 1‖ := by
  refine le_trans ?_ (braid35_lower h he q)
  apply pow_le_pow_left₀ (by positivity)
  rw [show |value33 L q 0| / Real.pi = 2 / Real.pi * |value33 L q 0| / 2 by ring]
  exact div_le_div_of_nonneg_right (phase28_lower hq) (by norm_num)

omit he in
theorem braid35_pi_lower (he₀ : ∀ n, L.signal n = packet32
    (tone35 (Real.pi * highGap27 1 / factor32 0 R) s b n) R 0) (hR : 0 < R) :
    1 ≤ ‖L.train.top crest31 - 1‖ := by
  have hz : (Circle.exp (value33 L crest31 0) : ℂ) = -1 := by
    rw [value33,he₀,(braid35_first _ s b).1,packet33_scale,crest31,
      packet32_crest zero_le_one hR,one_mul,
      show Real.pi * highGap27 1 / factor32 0 R / highGap27 1 * factor32 0 R = Real.pi by
        field_simp [(highGap27_pos 1).ne', (factor32_pos hR).ne'], Circle.coe_exp,
      Complex.exp_pi_mul_I]
  refine le_trans ?_ (braid35_lower h he₀ crest31)
  rw [hz,show (-1:ℂ) - 1 = -2 by norm_num,norm_neg,Complex.norm_ofNat]
  norm_num

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMCancel.Power -/
section

/-! The same sequence of signed layers up to a block permutation, with
different analytic thresholds. The raw strip costs are summable even at s=0. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ R s : ℝ} (r : ℝ) (hρ : 0 < ρ) (hR : ρ < R) (hs : 0 ≤ s)
  (b : Bool) (δ : ℕ → ℝ)

def braidLayers35 : Layers32 2 ρ where
  mask n := .pair (braid35.hub n) (braid35.leaf n) (braid35.sep n)
  signal n := packet32 (tone35 r s b n) R δ
  pos := hρ
  good _ := packet32_good _ hR _
  summable := by
    simp only [packet32_cost _ hR]
    exact (dyad35_sum r hs b).mul_right _

theorem braidMesh35 : Mesh34 (braidLayers35 r hρ hR hs b δ) braid35 := ⟨fun _ => rfl⟩

theorem braidPacket35 (n : ℕ) :
    (braidLayers35 r hρ hR hs b δ).signal n = packet32 (tone35 r s b n) R δ := rfl

theorem braidShuffle35 (n : ℕ) :
    let X := braidLayers35 r hρ hR hs true δ
    let Y := braidLayers35 r hρ hR hs false δ
    Y.signal (shuffle35 n) = X.signal n ∧ Y.mask (shuffle35 n) = X.mask n := by
  refine ⟨?_,?_⟩
  · rw [braidPacket35,braidPacket35,shuffle35_tone]
  simp only [braidLayers35,shuffle35_hub,shuffle35_leaf]

def cut35 (b : Bool) : ℝ := if b then 0 else 1

variable {r : ℝ} (hr : r ≠ 0)
include hr hs
theorem braidOrdered35 :
    braid35.Ordered levels25 (tone35 r s b) ↔ cut35 b < s := by
  cases b
  · exact dyad35_grouped_iff hr hs
  exact dyad35_alternating_iff hr hs

theorem braidEnergy35 :
    Summable (energy34 (braidLayers35 r hρ hR hs b δ) braid35 levels25) ↔ 1/2 < s :=
  (packet34_energy (δ := fun _ => δ) hR (braidPacket35 r hρ hR hs b δ)).trans
    (tone35_square hr hs b)

theorem braidAbsolute35 :
    (∃ g, (braidLayers35 r hρ hR hs b δ).Gaps levels25 g) ↔ 1 < s := by
  let L := braidLayers35 r hρ hR hs b δ
  have hh : (Summable fun n => gap34 braid35 levels25 n * L.b n) ↔ 1 < s := by
    have he : (fun n => gap34 braid35 levels25 n * L.b n) =
        (fun n => |braid35.weight levels25 (tone35 r s b) n| * factor32 ρ R) := by
      funext n
      rw [Layers32.b,show L.signal n = _ from braidPacket35 r hρ hR hs b δ n,
        packet32_cost _ hR,← mul_assoc,Mesh29.weight,abs_mul,gap34]
    rw [he,summable_mul_right_iff (factor32_pos hR).ne']
    exact tone35_absolute hr hs b
  constructor
  · rintro ⟨g,hg⟩
    exact hh.mp (hg.finite.of_nonneg_of_le (fun n =>
      mul_nonneg (abs_nonneg _) (L.nn n)) (fun n =>
        mul_le_mul_of_nonneg_right (hg.gap n) (L.nn n)))
  exact fun h => ⟨_,fun _ => abs_nonneg _,fun _ => le_rfl,hh.mpr h⟩

theorem braidRegular35 (Ω : Frequency 2) :
    Regular28 (braidLayers35 r hρ hR hs b δ).train levels25 Ω ↔ cut35 b < s :=
  (regular35_iff hR (braidMesh35 r hρ hR hs b δ) (braidPacket35 r hρ hR hs b δ)
    levels25 Ω).trans (braidOrdered35 hs b hr)

theorem braidPoint35 (Ω : Frequency 2) (P : Point 2 → HS) (u l : ℝ) (x : Frequency 2)
    (j : Fin 2) :
    Prefix35 (braidLayers35 r hρ hR hs b δ).train levels25 Ω P u l x j ↔
      (packet32 1 R δ).val (base25 x) = 0 ∨ cut35 b < s := by
  rw [point35_iff (braidMesh35 r hρ hR hs b δ) (braidPacket35 r hρ hR hs b δ),
    braidOrdered35 hs b hr]

theorem braidDense35 :
    Dense {x : Frequency 2 | ∀ (b : Bool) (Ω : Frequency 2) (P : Point 2 → HS)
      (u l : ℝ) (j : Fin 2), Prefix35 (braidLayers35 r hρ hR hs b δ).train
        levels25 Ω P u l x j ↔ cut35 b < s} := by
  refine (dense35_trace hρ hR δ).mono fun x hx b Ω P u l j => ?_
  exact (braidPoint35 hρ hR hs b δ hr Ω P u l x j).trans (or_iff_right hx)

variable {Ω ν : Frequency 2} {Ψ : Flows24 2} {Z : Chart24 2} {v : ℝ}

theorem Family35.braid (f : Family35 Ω ν Ψ Z v) (hle : ρ ≤ 1/2) :
    Result35 (braidLayers35 r hρ hR hs b δ) Ω ν Ψ Z v ↔ cut35 b < s :=
  (f.packet_iff hle hR (braidMesh35 r hρ hR hs b δ) (braidPacket35 r hρ hR hs b δ)).trans
    (braidOrdered35 hs b hr)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMCancel.Main -/
section

/-! The complete analytic result and the exact cutoffs on one common
large set, with witnesses chosen before the ordering and decay exponent. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

def Complete35 (Ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) : Prop :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (γ v : ℝ) (Z : Chart24 2),
    Dynamics24 Ω levels25 drive23 Ψ ∧ (Ω,v) ∈ K ∧ 0 < γ ∧ Free18 (Fin.append ν Ω) γ 6 ∧
    Family35 Ω ν Ψ Z v ∧
    ∀ (ρ R r s : ℝ) (_hr : r ≠ 0) (hρ : 0 < ρ) (hR : ρ < R) (hs : 0 ≤ s)
      (δ : ℕ → ℝ), ρ ≤ 1/2 → ∀ b : Bool,
      let L := braidLayers35 r hρ hR hs b δ
      (Result35 L Ω ν Ψ Z v ↔ cut35 b < s) ∧
      (Regular28 L.train levels25 Ω ↔ cut35 b < s) ∧
      (Summable (energy34 L braid35 levels25) ↔ 1/2 < s) ∧
      ((∃ g, L.Gaps levels25 g) ↔ 1 < s) ∧
      (Summable (braid35.term levels25 (tone35 r s b)) ↔ 1 < s) ∧
      (∀ P u l x j, Prefix35 L.train levels25 Ω P u l x j ↔
        (packet32 1 R δ).val (base25 x) = 0 ∨ cut35 b < s) ∧
      Dense {x : Frequency 2 | L.train.top (base25 x) ≠ 1 ∧
        ∀ k, ¬Commute (L.train.stepOp (base25 x) (2*k))
          (L.train.stepOp (base25 x) (2*k+1))} ∧
      (∀ q, (‖(Circle.exp (value33 L q 0) : ℂ) - 1‖ / 2)^2 ≤ ‖L.train.top q - 1‖)

theorem Shared35.complete {Ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}
    (H : Shared35 Ω K) : Complete35 Ω K := by
  obtain ⟨Ψ,ν,γ,v,Z,hΨ,hu,hd,hf,f⟩ := H
  refine ⟨Ψ,ν,γ,v,Z,hΨ,hu,hd,hf,f,fun ρ R r s hr hρ hR hs δ hle b => ?_⟩
  have h := braidMesh35 r hρ hR hs b δ
  have he := braidPacket35 r hρ hR hs b δ
  exact ⟨f.braid hρ hR hs b δ hr hle,braidRegular35 hρ hR hs b δ hr Ω,
    braidEnergy35 hρ hR hs b δ hr,braidAbsolute35 hρ hR hs b δ hr,
    dyad35_summable_iff hr hs b,braidPoint35 hρ hR hs b δ hr Ω,
    braid35_dense h he hr hR,braid35_lower h he⟩

theorem Family35.separation {ρ R r s : ℝ} {Ω ν : Frequency 2} {Ψ : Flows24 2}
    {Z : Chart24 2} {v : ℝ} (f : Family35 Ω ν Ψ Z v)
    (hr : r ≠ 0) (hρ : 0 < ρ) (hle : ρ ≤ 1/2) (hR : ρ < R)
    (hs : 0 ≤ s) (δ : ℕ → ℝ) :
    let X := braidLayers35 r hρ hR hs true δ
    let Y := braidLayers35 r hρ hR hs false δ
    (∀ n, Y.signal (shuffle35 n) = X.signal n ∧ Y.mask (shuffle35 n) = X.mask n) ∧
    ((Result35 X Ω ν Ψ Z v ∧ ¬Result35 Y Ω ν Ψ Z v) ↔ 0 < s ∧ s ≤ 1) ∧
    ((Result35 X Ω ν Ψ Z v ∧ ¬Summable (energy34 X braid35 levels25)) ↔ 0 < s ∧ s ≤ 1/2) ∧
    ((Summable (energy34 Y braid35 levels25) ∧ ¬Result35 Y Ω ν Ψ Z v) ↔ 1/2 < s ∧ s ≤ 1) := by
  refine ⟨braidShuffle35 r hρ hR hs δ,?_⟩
  simp only [f.braid hρ hR hs _ δ hr hle,braidEnergy35 hρ hR hs _ δ hr,not_lt,
    cut35,if_true,Bool.false_eq_true,if_false,and_self]

theorem cancel_example35 :
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss26 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ Ω ∈ S, Ordered28 Ω sizes20 (forcing amplitude20) repeats18 (G Ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Complete31 Ω K ∧ Complete32 Ω K ∧ Complete33 Ω K ∧ Complete34 Ω K ∧ Complete35 Ω K := by
  obtain ⟨_,_,_,_,_,S,hS,_,G,J,K,hR,hL,h⟩ := cross_example24
  refine ⟨S,hS,G,J,K,hR,hL.wave.limit,fun Ω hw => ?_⟩
  obtain ⟨hb,ht⟩ := h Ω hw
  exact ⟨hb.ordered28 (by norm_num) drive_cont27,ht.shared31.complete,ht.shared32.complete,ht.shared33.complete,
    ht.shared34.complete,ht.shared35.complete⟩

end KAMDrift.MatrixNF.TwoAngles

end
end
