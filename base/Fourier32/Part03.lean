import Fourier32.Part02

/- KAMMesh.Ordered -/
section

/-! A single nonflat observation detects ordered convergence.
The argument applies to arbitrary incidence patterns. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

theorem cauchy29_small {f : ℕ → Op26}
    (h : CauchySeq (fun n => ∑ i ∈ Finset.range n, f i)) :
    ∀ᶠ n in atTop, ‖f n‖ ≤ 1 := by
  obtain ⟨N,hN⟩ := (Metric.cauchySeq_iff.mp h) 1 zero_lt_one
  filter_upwards [eventually_ge_atTop N] with n hn
  have he := hN (n+1) (Nat.le_succ_of_le hn) n hn
  rw [dist_eq_norm,Finset.sum_range_succ,add_sub_cancel_left] at he
  exact he.le

namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (c : Fin d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d)

def error (C : ℕ → Ang25 d → Op26) (n : ℕ) (p : Ang25 d) : Op26 :=
  C n p - scale29 c p • M.term a u n

theorem Ordered.bound {M : Mesh29} {a u : ℕ → ℝ} (h : M.Ordered a u) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ i, |M.weight a u i| ≤ b := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (cauchy29_small h)
  let b := ∑ i ∈ Finset.range N, |M.weight a u i|
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨b+1,by positivity,fun i => ?_⟩
  rcases lt_or_ge i N with hi|hi
  · exact (Finset.single_le_sum (f := fun j => |M.weight a u j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hi)).trans (le_add_of_nonneg_right zero_le_one)
  exact ((M.weight_le a u i).trans (hN i hi)).trans (le_add_of_nonneg_left hb)

variable (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((M.train c u hu).link n) a ω (C n))
include hc

theorem residual_budget (h : M.Ordered a u) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ n p, ‖M.error a c u C n p‖ ≤ |u n| * b := by
  obtain ⟨b,hb,hi⟩ := h.bound
  refine ⟨‖ω‖+2*b,by positivity,fun n p => (M.error29 a c u hu ω n (hc n) p).trans ?_⟩
  gcongr
  exact hi n

theorem bare_of_ordered (h : M.Ordered a u) : Bare28 C := by
  obtain ⟨b,_,hb⟩ := M.residual_budget a c u hu ω C hc h
  have herr : Bare28 (M.error a c u C) := Bare28.of_abs (hu.mul_right b) hb
  intro ε he
  obtain ⟨N,hN⟩ := herr _ (half_pos he)
  obtain ⟨L,hL⟩ := (Metric.cauchySeq_iff.mp h) _ (half_pos he)
  refine ⟨max N L,fun n hn m hm p => ?_⟩
  have hl := (le_max_right N L).trans hn
  have hu' := hL m (hl.trans hm) n hl
  rw [dist_eq_norm,← Finset.sum_Ico_eq_sub _ hm] at hu'
  have hr := hN n ((le_max_left N L).trans hn) m hm p
  simp only [error,Finset.sum_sub_distrib,← Finset.smul_sum] at hr
  have hi := norm_add_le_of_le hr ((norm_smul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (scale29_le c p)).trans hu'.le))
  rwa [sub_add_cancel,add_halves] at hi

theorem observation_bound (p : Ang25 d) (hp : (p c : ℂ).im ≠ 0)
    (h : CauchySeq (fun n => partial28 C n p)) :
    ∀ᶠ n in atTop, |M.weight a u n| ≤ 2*(1+‖ω‖)/‖scale29 c p‖ := by
  have hs := norm_pos_iff.mpr (scale29_ne hp)
  have ht : ∀ᶠ n in atTop, ‖C n p‖ ≤ 1 := cauchy29_small (f := fun i => C i p) h
  filter_upwards [ht,hu.tendsto_atTop_zero.eventually (ge_mem_nhds zero_lt_one),
    hu.tendsto_atTop_zero.eventually (ge_mem_nhds (show 0 < ‖scale29 c p‖/4 by positivity))]
    with n hn h1 h2
  have hr := M.error29 a c u hu ω n (hc n) p
  have hh := norm_sub_le (C n p) (C n p - scale29 c p • M.term a u n)
  rw [sub_sub_cancel,norm_smul] at hh
  have hw := mul_le_mul_of_nonneg_left (M.weight_le a u n) hs.le
  apply (le_div_iff₀ hs).mpr
  linarith only [hh,hr,hn,hw,mul_le_mul_of_nonneg_right h1 (norm_nonneg ω),
    mul_le_mul_of_nonneg_right h2 (abs_nonneg (M.weight a u n))]

theorem ordered_of_observation (p : Ang25 d) (hp : (p c : ℂ).im ≠ 0)
    (h : CauchySeq (fun n => partial28 C n p)) : M.Ordered a u := by
  have herr : Summable (fun i => M.error a c u C i p) := by
    apply Summable.of_norm_bounded_eventually_nat
      (hu.mul_right (‖ω‖ + 2 * (2*(1+‖ω‖)/‖scale29 c p‖)))
    filter_upwards [M.observation_bound a c u hu ω C hc p hp h] with n hn
    apply (M.error29 a c u hu ω n (hc n) p).trans
    gcongr
  have he := (h.tendsto_limUnder.sub herr.hasSum.tendsto_sum_nat).const_smul (scale29 c p)⁻¹
  have hi : (fun n => (scale29 c p)⁻¹ •
      (partial28 C n p - ∑ i ∈ Finset.range n, M.error a c u C i p)) =
      (fun n => ∑ i ∈ Finset.range n, M.term a u i) := by
    funext n
    simp only [partial28,error,Finset.sum_sub_distrib,← Finset.smul_sum,sub_sub_cancel,
      inv_smul_smul₀ (scale29_ne hp)]
  unfold Ordered
  rw [← hi]
  exact he.cauchySeq

theorem observation_iff (p : Ang25 d) :
    CauchySeq (fun n => partial28 C n p) ↔ (p c : ℂ).im = 0 ∨ M.Ordered a u := by
  constructor
  · intro h
    by_cases hp : (p c : ℂ).im = 0
    · exact Or.inl hp
    exact Or.inr (M.ordered_of_observation a c u hu ω C hc p hp h)
  rintro (hp|h)
  · have hs : Summable (fun i => C i p) := by
      apply Summable.of_norm_bounded (hu.mul_right ‖ω‖)
      intro n
      obtain ⟨D,hD,_,hb⟩ := defect27_exists ((M.train c u hu).link n) a ω
        |a (M.hub n)-a (M.leaf n)| (abs_nonneg _)
        (show Gap27 ((M.train c u hu).link n).mask a |a (M.hub n)-a (M.leaf n)| from le_rfl)
        (ripple27_rate c (u n) ω).1
      rw [← hD.unique (hc n)]
      apply (hb p).trans
      have hz : (((M.train c u hu).link n).phase.val p : ℂ) = 1 := by
        simp [train,ripple25,hp]
      rw [hz,sub_self,norm_zero,mul_zero,zero_add]
      exact (ripple27_rate c (u n) ω).2 p
    exact hs.hasSum.tendsto_sum_nat.cauchySeq
  exact ((M.bare_of_ordered a c u hu ω C hc h).tendsto p).cauchySeq

theorem prefix_iff (p : Ang25 d) (B : Op26) :
    (∃ R, Tendsto (fun n => prefixRem28 (M.train c u hu) C n p B) atTop (𝓝 R)) ↔
    (p c : ℂ).im = 0 ∨ M.Ordered a u :=
  ((M.train c u hu).prefix_iff29 C p B).trans (M.observation_iff a c u hu ω C hc p)

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMMesh.Control -/
section

/-! Three distinct conditions: convergence in the given order,
unconditional convergence for the fixed transported terms, and absolute
summability of the layer norms. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}
namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (c : Fin d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d)

theorem onStrip (ρ : ℝ) : (M.train c u hu).OnStrip ρ :=
  (M.train c u hu).onStrip_ripple ρ (fun _ => c) u hu (fun _ => rfl)

theorem singles : (M.train c u hu).Singles := fun n => ⟨M.hub n,M.leaf n,M.sep n,rfl⟩

theorem control_iff :
    Nonempty (Control28 (M.train c u hu) a ω) ↔ M.Ordered a u := by
  constructor
  · rintro ⟨H⟩
    apply M.ordered_of_observation a c u hu ω H.C H.defect (crest26 d)
    · simp [crest26,Circle.coe_exp]
    exact (H.bare.tendsto _).cauchySeq
  intro h
  obtain ⟨C,ht,hc⟩ := M.defects a c u hu ω
  exact ⟨⟨C,ht,hc,M.bare_of_ordered a c u hu ω C hc h⟩⟩

theorem flat : Nonempty (Control28 (M.train c u hu) (fun _ => 0) ω) := by
  rw [M.control_iff]
  simp only [Ordered,term,weight,sub_self,zero_mul,Complex.ofReal_zero,zero_smul,Finset.sum_const_zero]
  exact (tendsto_const_nhds (x := (0:Op26)) (f := (atTop : Filter ℕ))).cauchySeq

theorem regular_iff : Regular28 (M.train c u hu) a ω ↔ M.Ordered a u :=
  ⟨fun h => (M.control_iff a c u hu ω).mp h.1,fun h =>
    ⟨(M.control_iff a c u hu ω).mpr h,M.flat c u hu ω⟩⟩

theorem domain (h : M.Ordered a u) (p : Ang25 d) (x : Space25) :
    InDom27 a ((M.train c u hu).top p x) ↔ InDom27 a x :=
  ((M.regular_iff a c u hu 0).mpr h).domain p x

theorem domain_inv (h : M.Ordered a u) (p : Ang25 d) (x : Space25) :
    InDom27 a ((M.train c u hu).bottom p x) ↔ InDom27 a x :=
  domain28_inv ((M.control_iff a c u hu 0).mpr h).some (M.flat c u hu 0).some p x

variable (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((M.train c u hu).link n) a ω (C n))

include hc

theorem uniform_iff (B : Op26) :
    (∃ R, TendstoUniformly (fun n p => prefixRem28 (M.train c u hu) C n p B) R atTop) ↔
      M.Ordered a u := by
  constructor
  · rintro ⟨R,hR⟩
    have h := (M.prefix_iff a c u hu ω C hc (crest26 d) B).mp
      ⟨R (crest26 d),hR.tendsto_at _⟩
    exact h.resolve_left (by simp [crest26,Circle.coe_exp])
  intro h
  obtain ⟨H⟩ := (M.control_iff a c u hu ω).mpr h
  have he : C = H.C := funext fun i => (hc i).unique (H.defect i)
  rw [he]
  exact ⟨_,H.prefix_uniform B⟩

theorem residual_sum (h : M.Ordered a u) (p : Ang25 d) :
    Summable (fun i => ‖M.error a c u C i p‖) := by
  obtain ⟨b,_,hb⟩ := M.residual_budget a c u hu ω C hc h
  exact (hu.mul_right b).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hb i p)

theorem summable_iff (p : Ang25 d) (hp : (p c : ℂ).im ≠ 0) :
    Summable (fun i => routed28 (M.train c u hu) C i p) ↔ Summable (M.term a u) := by
  rw [Train26.summable_iff29]
  constructor
  · intro h
    have h₀ := M.ordered_of_observation a c u hu ω C hc p hp h.hasSum.tendsto_sum_nat.cauchySeq
    have hr := (M.residual_sum a c u hu ω C hc h₀ p).of_norm
    apply ((h.sub hr).const_smul (scale29 c p)⁻¹).congr
    intro i
    simp only [error,sub_sub_cancel,inv_smul_smul₀ (scale29_ne hp)]
  intro h
  have hr := (M.residual_sum a c u hu ω C hc h.hasSum.tendsto_sum_nat.cauchySeq p).of_norm
  apply (hr.add (h.const_smul (scale29 c p))).congr
  intro i
  simp only [error,sub_add_cancel]

theorem abs_iff (p : Ang25 d) (hp : (p c : ℂ).im ≠ 0) :
    Summable (fun i => ‖routed28 (M.train c u hu) C i p‖) ↔
      Summable (fun i => |M.weight a u i|) := by
  simp only [routed28,Train26.wrap28_norm]
  constructor
  · intro h
    have h₀ := M.ordered_of_observation a c u hu ω C hc p hp
      h.of_norm.hasSum.tendsto_sum_nat.cauchySeq
    have hr := M.residual_sum a c u hu ω C hc h₀ p
    apply ((h.add hr).div_const ‖scale29 c p‖).of_nonneg_of_le (fun _ => abs_nonneg _)
    intro i
    apply (le_div_iff₀ (norm_pos_iff.mpr (scale29_ne hp))).mpr
    rw [mul_comm]
    have he := norm_sub_le (C i p) (M.error a c u C i p)
    rw [error,sub_sub_cancel,norm_smul] at he
    exact (mul_le_mul_of_nonneg_left (M.weight_le a u i) (norm_nonneg _)).trans he
  intro h
  have ht : Summable (fun i => ‖M.term a u i‖) := by
    apply (h.mul_right 2).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [term,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (edge29_le _ _) (abs_nonneg _)
  have hr := M.residual_sum a c u hu ω C hc ht.of_norm.hasSum.tendsto_sum_nat.cauchySeq p
  apply (hr.add ht).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  have he := norm_add_le (M.error a c u C i p) (scale29 c p • M.term a u i)
  rw [error,sub_add_cancel,norm_smul] at he
  exact he.trans (add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (scale29_le _ _)))

omit hc in
theorem absolute_iff :
    Nonempty (Control27 (M.train c u hu) a ω) ↔ Summable (fun i => |M.weight a u i|) := by
  constructor
  · rintro ⟨H⟩
    apply (M.abs_iff a c u hu ω H.C H.defect (crest26 d) (by simp [crest26,Circle.coe_exp])).mp
    simp only [routed28,Train26.wrap28_norm]
    exact H.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => H.bound i _)
  intro h
  refine (tame27_ripple _ a ω (fun n => |a (M.hub n) - a (M.leaf n)|)
    (fun _ => abs_nonneg _) (fun _ => le_rfl) ?_ (fun _ => c) u hu (fun _ => rfl)).control
  simpa only [weight,abs_mul,train] using h

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMMesh.DuoDomain -/
section

/-! Exact domain and finite-section criteria for the shared-leaf,
two-centre train. Every amplitude is allowed its own sign. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}
variable (c : Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (p : Ang25 d)

theorem duo29_square_iff :
    duo29.Ordered levels25 u ↔ Summable (fun n => (duo29.weight levels25 u n)^2) :=
  duo29.ordered_iff_square levels25 u duo29_centres duo29_inj

theorem duo29_probes (hp : (p c : ℂ).im ≠ 0)
    (h : ∀ j : ℕ, j < 2 → ∃ x, InDom27 levels25 x ∧
      InDom27 levels25 ((duo29.train c u hu).top p x) ∧
      ∀ᶠ n in atTop, ‖(duo29.train c u hu).front p n x - atom25 (start25 j)‖ ≤ 1/8) :
    duo29.Ordered levels25 u := by
  obtain ⟨x,hx,hX,ex⟩ := h 0 (by decide)
  obtain ⟨y,hy,hY,ey⟩ := h 1 (by decide)
  let T := duo29.train c u hu
  let j := highSpokes27.leaf
  let t := (p c : ℂ).im
  apply (duo29_square_iff u).mpr
  apply duo29_assemble (fun k => ‖T.top p x (j k) - x (j k)‖)
    (fun k => ‖T.top p y (j k) - y (j k)‖) t hp (high29_diff hx hX) (high29_diff hy hY)
  have hsmall : ∀ᶠ n in atTop, |u n * t| ≤ Real.pi/2 := by
    have h₀ := hu.tendsto_atTop_zero.mul_const |t|
    rw [zero_mul] at h₀
    simpa only [abs_mul] using h₀.eventually (ge_mem_nhds (half_pos Real.pi_pos))
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((ex.and ey).and hsmall)
  filter_upwards [eventually_ge_atTop N] with k hk
  obtain ⟨⟨hx₀,hy₀⟩,h₀⟩ := hN (2*k) (by omega)
  obtain ⟨⟨hx₁,hy₁⟩,h₁⟩ := hN (2*k+1) (by omega)
  have ha := probeDuo29_close c u hu p x k 0 (by decide) 0 (by decide) hx₀
  have hb := probeDuo29_close c u hu p x k 1 (by decide) 0 (by decide) hx₁
  have hr := probeDuo29_close c u hu p y k 0 (by decide) 1 (by decide) hy₀
  have hs := probeDuo29_close c u hu p y k 1 (by decide) 1 (by decide) hy₁
  rw [if_pos rfl] at ha hs
  rw [if_neg one_ne_zero,sub_zero] at hb
  rw [if_neg zero_ne_one,sub_zero] at hr
  have hi := isolate29 (((ripple25 c (u (2*k))).val p : ℂ)-1)
    (((ripple25 c (u (2*k+1))).val p : ℂ)-1) _ _ _ _ ha hb hr hs
  unfold T j
  rw [duo29_path,duo29_path]
  apply le_trans _ hi
  rw [← abs_mul,← abs_mul]
  exact add_le_add (phase28_lower h₀) (phase28_lower h₁)

theorem duo29_domain_iff (hp : (p c : ℂ).im ≠ 0) :
    (∀ x, InDom27 levels25 x → InDom27 levels25 ((duo29.train c u hu).top p x)) ↔
    duo29.Ordered levels25 u := by
  refine ⟨fun h => duo29_probes c u hu p hp (fun j _ => ?_),fun h x hx =>
    (duo29.domain levels25 c u hu h p x).mpr hx⟩
  exact (duo29.train c u hu).probe29 p levels25 (start25 j) h

theorem duo29_inverse_iff (hp : (p c : ℂ).im ≠ 0) :
    (∀ j : ℕ, j < 2 → InDom27 levels25
      ((duo29.train c u hu).bottom p (atom25 (start25 j)))) ↔ duo29.Ordered levels25 u := by
  let T := duo29.train c u hu
  refine ⟨fun h => duo29_probes c u hu p hp (fun j hj => ?_),fun h j _ =>
    (duo29.domain_inv levels25 c u hu h p _).mpr (atom29_inDom _ _)⟩
  let y := atom25 (start25 j)
  refine ⟨T.bottom p y,h j hj,?_,?_⟩
  · change InDom27 levels25 (T.top p (T.bottom p y))
    rw [T.top_bottom]
    exact atom29_inDom _ _
  have ht := T.front_apply_lim p (T.bottom p y)
  rw [T.top_bottom] at ht
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/8))] with n hn
  rw [← dist_eq_norm]
  exact (Metric.mem_ball.mp hn).le

theorem duo29_vector_escape (hp : (p c : ℂ).im ≠ 0) (ho : ¬duo29.Ordered levels25 u) :
    let T := duo29.train c u hu
    ∃ j : ℕ, j < 2 ∧ ¬InDom27 levels25 (T.bottom p (atom25 (start25 j))) ∧
      ∀ (ω : Frequency d) (C : ℕ → Ang25 d → Op26), (∀ n, Defect27 (T.link n) levels25 ω (C n)) →
        ∀ B, Tendsto (fun n => ‖prefixRem28 T C n p B (atom25 (start25 j))‖) atTop atTop := by
  have h := mt (duo29_inverse_iff c u hu p hp).mp ho
  push Not at h
  obtain ⟨j,hj,he⟩ := h
  exact ⟨j,hj,he,fun ω C hc B => vector28_escape C hc (duo29.flat c u hu ω).some
    p B _ (atom29_inDom _ _) he⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMesh.Duo -/
section

/-! Exact generator entries at the zero angle. Products at the base are
the identity. At each leaf, both visiting layers contribute to the velocity,
but a basis vector at one of the two centres singles out its own layer. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

namespace Mesh29
variable (M : Mesh29) (c : Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)

theorem front_zero (x : Space25) (n : ℕ) :
    (M.train c u hu).front (base25 0) n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply,ih]
    change turn25 (M.hub n) (M.leaf n) ((ripple25 c (u n)).val (base25 0)) x = x
    simp [base25,ripple25,turn25_one]

theorem top_zero (x : Space25) : (M.train c u hu).top (base25 0) x = x := by
  refine tendsto_nhds_unique ((M.train c u hu).front_apply_lim (base25 0) x)
    (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun n => (M.front_zero c u hu x n).symm

theorem bottom_zero (x : Space25) : (M.train c u hu).bottom (base25 0) x = x := by
  have h := (M.train c u hu).bottom_top (base25 0) x
  rw [M.top_zero] at h
  exact h

theorem jet_zero_next (ω : Frequency d) (x : Space25) (v : ℕ → ℂ) (n k : ℕ) :
    (M.train c u hu).jet ω (base25 0) x v (n+1) k =
    (M.train c u hu).jet ω (base25 0) x v n k +
      symbol (u n * ω c) * avg25 (M.hub n) (M.leaf n) x * beam25 (M.hub n) (M.leaf n) k := by
  rw [Train26.jet,M.front_zero]
  simp [train,Mask25.push,push25,Link25.coeff,ripple25,base25]

end Mesh29

namespace TwoAngles
section
variable (c : Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (ω : Frequency d)

theorem duo29_step (n : ℕ) (x : Space25) :
    (duo29.train c u hu).stepOp (crest26 d) n x =
      turn25 (duo29.hub n) (duo29.leaf n) (Circle.exp (u n)) x := by
  rw [Train26.stepOp,Mask25.clm_apply]
  change turn25 (duo29.hub n) (duo29.leaf n) ((ripple25 c (u n)).val (fun _ => Circle.exp (Real.pi/2))) x = _
  rw [ripple25_quarter]

theorem duo29_commutator (k : ℕ) :
    let A := (duo29.train c u hu).stepOp (crest26 d) (2*k)
    let B := (duo29.train c u hu).stepOp (crest26 d) (2*k+1)
    ((A * B - B * A : Op26) (atom25 (start25 1))) (start25 0) =
      (((Circle.exp (u (2*k)) : ℂ) - 1) / 2) * (((Circle.exp (u (2*k+1)) : ℂ) - 1) / 2) := by
  let A := (duo29.train c u hu).stepOp (crest26 d) (2*k)
  let B := (duo29.train c u hu).stepOp (crest26 d) (2*k+1)
  let x := atom25 (start25 1)
  change A (B x) (start25 0) - B (A x) (start25 0) = _
  unfold A B x
  have h01 := duo29_start_inj.ne (by decide : (0:ℕ) ≠ 1)
  have h0 : duo29.hub (2*k) = start25 0 := duo29_hub 0 k (by decide)
  have g0 : duo29.leaf (2*k) = highSpokes27.leaf k := duo29_leaf 0 k (by decide)
  simp only [duo29_step,h0,g0,duo29_hub 1 k (by decide),duo29_leaf 1 k (by decide),
    turn25_apply,beam25_left (duo29_sep 0 k),beam25_right (duo29_sep 1 k),
    beam25_off h01 (duo29_sep 0 k),avg25,atom25,
    lp.single_apply_ne _ _ _ h01,lp.single_apply_ne _ _ _ (duo29_sep 1 k).symm,
    lp.single_apply_self]
  ring

theorem duo29_noncommute (k : ℕ) (h₀ : 0 < u (2*k) ∧ u (2*k) < Real.pi)
    (h₁ : 0 < u (2*k+1) ∧ u (2*k+1) < Real.pi) :
    ¬Commute ((duo29.train c u hu).stepOp (crest26 d) (2*k))
      ((duo29.train c u hu).stepOp (crest26 d) (2*k+1)) := by
  intro hc
  have e := duo29_commutator c u hu k
  dsimp only at e
  rw [hc.eq,sub_self,zero_apply,lp.coeFn_zero,Pi.zero_apply] at e
  exact mul_ne_zero (phase27_nonzero h₀).1 (phase27_nonzero h₁).1 e.symm

theorem duo29_eventually_noncommute (hs : ∀ n, u n ≠ 0) :
    ∀ᶠ k in atTop, ¬Commute ((duo29.train c u hu).stepOp (crest26 d) (2*k))
      ((duo29.train c u hu).stepOp (crest26 d) (2*k+1)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hu.tendsto_atTop_zero.eventually (ge_mem_nhds (half_pos Real.pi_pos)))
  have h0 (i : ℕ) (hi : N ≤ i) : (((Circle.exp (u i) : ℂ) - 1) / 2) ≠ 0 := by
    have h := phase28_lower (hN i hi)
    have hp : 0 < 2/Real.pi * |u i| :=
      mul_pos (div_pos zero_lt_two Real.pi_pos) (abs_pos.mpr (hs i))
    exact div_ne_zero (norm_pos_iff.mp (hp.trans_le h)) (by norm_num)
  filter_upwards [eventually_ge_atTop N] with k hk hc
  have e := duo29_commutator c u hu k
  dsimp only at e
  rw [hc.eq,sub_self,zero_apply,lp.coeFn_zero,Pi.zero_apply] at e
  exact mul_ne_zero (h0 (2*k) (by omega)) (h0 (2*k+1) (by omega)) e.symm

theorem duo29_jet (v : ℕ → ℂ) (j k : ℕ) (hj : j < 2) (n : ℕ) :
    (duo29.train c u hu).jet ω (base25 0) (atom25 (start25 j)) v n (highSpokes27.leaf k) =
    v (highSpokes27.leaf k) + if 2*k+j < n then symbol (u (2*k+j) * ω c) / 2 else 0 := by
  induction n with
  | zero => simp [Train26.jet]
  | succ n ih =>
    rw [Mesh29.jet_zero_next,ih]
    by_cases he : n = 2*k+j
    · subst n
      rw [duo29_hub j k hj,duo29_leaf j k hj,beam25_right (duo29_sep j k),
        avg25,atom25,lp.single_apply_self,lp.single_apply_ne _ _ _ (duo29_sep j k).symm,
        if_neg (lt_irrefl _),if_pos (Nat.lt_succ_self _)]
      ring
    simp only [show 2*k+j < n+1 ↔ 2*k+j < n by omega]
    by_cases hq : n/2 = k
    · have h₁ : start25 (n%2) ≠ start25 j := duo29_start_inj.ne (by omega)
      have h₂ : avg25 (duo29.hub n) (duo29.leaf n) (atom25 (start25 j)) = 0 := by
        change avg25 (start25 (n%2)) (highSpokes27.leaf (n/2)) _ = 0
        rw [avg25,atom25,lp.single_apply_ne _ _ _ h₁,lp.single_apply_ne _ _ _
          (duo29_sep j (n/2)).symm,add_zero,zero_div]
      rw [h₂,mul_zero,zero_mul,add_zero]
    have h₃ : highSpokes27.leaf k ≠ duo29.hub n := (duo29_sep (n%2) k).symm
    have h₄ : highSpokes27.leaf k ≠ duo29.leaf n := highSpokes27.inj.ne (Ne.symm hq)
    rw [beam25_off h₃ h₄,mul_zero,add_zero]

theorem duo29_velocity (v : ℕ → ℂ) (j k : ℕ) (hj : j < 2) :
    (duo29.train c u hu).velocity ω (base25 0) (atom25 (start25 j)) v (highSpokes27.leaf k) =
    v (highSpokes27.leaf k) + symbol (u (2*k+j) * ω c) / 2 := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (2*k+j)] with n hn
  rw [duo29_jet c u hu ω v j k hj,if_pos hn]

theorem duo29_column (G : Lin25 d) (m : Fin 2) (j k : ℕ) (hj : j < 2) :
    (duo29.train c u hu).change ω G 0 m (atom25 (start25 j)) (highSpokes27.leaf k) =
      G 0 m (atom25 (start25 j)) (highSpokes27.leaf k) + symbol (u (2*k+j) * ω c) / 2 := by
  rw [Train26.change,Mesh29.bottom_zero,duo29_velocity c u hu ω _ j k hj]

end
variable (c : Fin 2) (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (ω : Frequency 2)
  (h l : ℝ) (m : Fin 2)

theorem duo29_raw_zero (i : ℕ) (b : Frequency 2) (k n : ℕ) :
    source25 levels25 drive23 (blocks25 h l) b m (atom25 (start25 i))
      (slot23 1 (Nat.pair (k+1) n)) = 0 := by
  let j := Nat.pair (k+1) n
  have hp : drive23 (lift b) (slot23 1 j,start25 i) = 0 := by
    have hw := (small 1 cross_example24.1).1
    have he : drive23 (lift b) = twin23 (drive20 (lift b)) :=
      twin_synth23 hw ((real_lift _).mem zero_lt_one)
    simp [he,start25,twin_slot23]
  have hx (u : Fin 2) : atom25 (start25 i) (slot23 u j) = 0 := by
    rw [atom25,lp.single_apply_ne]
    intro e
    have he : j = Nat.pair 0 i := by simpa [start25] using congrArg key23 e
    exact (Nat.succ_ne_zero k) (Nat.pair_eq_pair.mp he).1
  have hb : blocks25 h l m (atom25 (start25 i)) (slot23 1 j) = 0 := by
    have hd (x : Space25) (t : ℕ) : det24 (signed25 h m) x t =
        ((![signed25 h m,-signed25 h m] (side23 t) : ℝ):ℂ)*x t :=
      laneDiag23_diag _ x t
    change block24 (signed25 h m) l _ _ = _
    rw [block24_apply,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,
      hd,flip24_slot,hx,hx,mul_zero,smul_zero,zero_add]
  rw [source25,lp.coeFn_smul,Pi.smul_apply,hb,hx,atom25,mv_single,hp]
  simp

theorem duo29_entry (j k : ℕ) (hj : j < 2) :
    (duo29.train c u hu).generator ω levels25 drive23 h l 0 m (atom25 (start25 j))
      (highSpokes27.leaf k) = symbol (u (2*k+j) * ω c) / 2 := by
  have e := duo29_column c u hu ω (source25 levels25 drive23 (blocks25 h l)) m j k hj
  rw [show highSpokes27.leaf k = slot23 1 (Nat.pair (k+1) k) from rfl,
    duo29_raw_zero,zero_add] at e
  exact e

theorem duo29_nonzero (j k : ℕ) (hj : j < 2) (hx : u (2*k+j) ≠ 0) (hw : ω c ≠ 0) :
    (duo29.train c u hu).generator ω levels25 drive23 h l 0 m (atom25 (start25 j))
      (highSpokes27.leaf k) ≠ 0 := by
  rw [duo29_entry c u hu ω h l m j k hj]
  exact div_ne_zero (symbol_ne_zero (abs_pos.mpr (mul_ne_zero hx hw)) le_rfl) (by norm_num)

theorem duo29_not_sparse (j : ℕ) (hj : j < 2) (hx : ∀ k, u (2*k+j) ≠ 0) (hw : ω c ≠ 0) :
    ¬Column27 ((duo29.train c u hu).generator ω levels25 drive23 h l) := by
  intro hf
  obtain ⟨n,hn⟩ := ((hf 0 0 _ (atom27_sparse (start25 j))).off highSpokes27).exists
  exact duo29_nonzero c u hu ω h l 0 j n hj (hx n) hw hn

theorem duo29_generator_not_finite (j : ℕ) (hj : j < 2)
    (hx : ∀ k, u (2*k+j) ≠ 0) (hw : ω c ≠ 0)
    (A : ℕ → ℝ) (H L : ℝ) (Ω : Frequency 2) (ls : List (Link25 2)) :
    (duo29.train c u hu).generator ω levels25 drive23 h l ≠ generator25 ls Ω A drive23 H L := by
  intro e
  apply duo29_not_sparse c u hu ω h l j hj hx hw
  rw [e]
  exact generator27_sparse A H L Ω ls

theorem duo29_generator_not_local (j : ℕ) (hj : j < 2)
    (hx : ∀ k, u (2*k+j) ≠ 0) (hw : ω c ≠ 0)
    (A : ℕ → ℝ) (H L : ℝ) (Ω : Frequency 2) {T : Train26 2} (hT : T.Local) :
    (duo29.train c u hu).generator ω levels25 drive23 h l ≠ T.generator Ω A drive23 H L := by
  intro e
  apply duo29_not_sparse c u hu ω h l j hj hx hw
  rw [e]
  exact hT.column27 Ω (source27_sparse A H L)

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMMesh.QuadBasic -/
section

/-! Two centres visit the same high leaf in alternating order twice each. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

def quad29 : Mesh29 where
  hub n := start25 (n%2)
  leaf n := highSpokes27.leaf (n/4)
  sep _ := duo29_sep _ _

theorem quad29_centres : quad29.Centres {start25 0, start25 1} := by
  constructor
  · intro n
    exact duo29_centres.1 n
  intro n
  simp only [quad29,Finset.mem_insert,Finset.mem_singleton]
  exact not_or.mpr ⟨(duo29_sep _ _).symm,(duo29_sep _ _).symm⟩

theorem quad29_hub (j k : ℕ) (_hj : j < 4) :
    quad29.hub (4*k+j) = start25 (j%2) := by
  change start25 ((4*k+j)%2) = _
  rw [show (4*k+j)%2 = j%2 by omega]

theorem quad29_leaf (j k : ℕ) (hj : j < 4) :
    quad29.leaf (4*k+j) = highSpokes27.leaf k := by
  change highSpokes27.leaf ((4*k+j)/4) = _
  rw [show (4*k+j)/4 = k by omega]

theorem quad29_gap (n : ℕ) :
    levels25 (quad29.hub n) - levels25 (quad29.leaf n) = -highGap27 (n/4) := by
  change levels25 (start25 _) - levels25 (highSpokes27.leaf _) = _
  rw [(slots25 _).1]
  simp only [highSpokes27,levels25,Function.comp_apply,key_slot23,sizes20,levels20,repeats18,
    Nat.unpair_pair,highGap27,Nat.cast_add,Nat.cast_one]
  ring

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMesh.Examples -/
section

/-! Revisit each leaf once before moving on. Reversing just the second
visit changes convergence even though all absolute amplitudes agree. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {r s : ℝ}

def doubleMesh29 : Mesh29 where
  hub _ := start25 0
  leaf i := highSpokes27.leaf (i/2)
  sep i := highSpokes27.sep (i/2)

def doubleAmp29 (r s : ℝ) (b : Bool) (i : ℕ) :=
  if b = true ∧ i % 2 = 1 then -powerAmp28 r s (i/2) else powerAmp28 r s (i/2)

theorem doubleAmp29_abs (r s : ℝ) (b : Bool) (i : ℕ) :
    |doubleAmp29 r s b i| = |powerAmp28 r s (i/2)| := by
  unfold doubleAmp29
  split <;> simp

theorem doubleAmp29_sum (r : ℝ) (hs : -2 < s) (b : Bool) :
    Summable (fun i => |doubleAmp29 r s b i|) := by
  apply Summable.even_add_odd
  · apply (powerAmp28_sum r hs).congr
    intro i
    rw [doubleAmp29_abs,show 2*i/2 = i by omega]
  apply (powerAmp28_sum r hs).congr
  intro i
  rw [doubleAmp29_abs,show (2*i+1)/2 = i by omega]

def doubleTerm29 (r s : ℝ) (b : Bool) := doubleMesh29.term levels25 (doubleAmp29 r s b)

theorem doubleTerm29_even (r s : ℝ) (b : Bool) (i : ℕ) :
    doubleTerm29 r s b (2*i) = doubleTerm29 r s false (2*i) := by
  simp only [doubleTerm29,Mesh29.term,Mesh29.weight,doubleAmp29,show 2*i%2 = 0 by omega,
    zero_ne_one,and_false,if_false]

theorem doubleTerm29_odd (r s : ℝ) (b : Bool) (i : ℕ) :
    doubleTerm29 r s b (2*i+1) =
      if b then -doubleTerm29 r s false (2*i) else doubleTerm29 r s false (2*i) := by
  cases b <;>
    simp [doubleTerm29,Mesh29.term,Mesh29.weight,doubleAmp29,doubleMesh29,
      show (2*i+1)/2 = i by omega,show (2*i+1)%2 = 1 by omega]

theorem doubleWeight29_even (r s : ℝ) (b : Bool) (i : ℕ) :
    |doubleMesh29.weight levels25 (doubleAmp29 r s b) (2*i)| =
      highGap27 i * |powerAmp28 r s i| := by
  rw [Mesh29.weight,abs_mul,doubleAmp29_abs]
  simp only [doubleMesh29,show 2*i/2 = i by omega,highGap27_exact]

theorem doubleAmp29_no_square (hr : r ≠ 0) (hs : s ≤ 1/2) (b : Bool) :
    ¬Summable (fun i => (doubleMesh29.weight levels25 (doubleAmp29 r s b) i)^2) := by
  intro h
  have hv := h.comp_injective (show Function.Injective (fun i : ℕ => 2*i) by
    intro i j hij
    dsimp only at hij
    omega)
  apply (not_lt_of_ge hs)
  apply (powerAmp28_square_iff hr s).mp
  unfold Square28
  apply hv.congr
  intro i
  simp only [Function.comp_apply,highGap27_exact,← doubleWeight29_even r s b i,sq_abs]

theorem doubleTerm29_even_small (r : ℝ) (hs : 0 < s) :
    Tendsto (fun i => doubleTerm29 r s false (2*i)) atTop (𝓝 0) := by
  have h := (powerAmp28_vanish r hs).mul_const 2
  rw [zero_mul] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) h
  rw [doubleTerm29,Mesh29.term,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    doubleWeight29_even]
  exact mul_le_mul_of_nonneg_left (edge29_le _ _) (mul_nonneg (highGap27_pos i).le (abs_nonneg _))

theorem echo29_even (r s : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (2*n), doubleTerm29 r s true j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      doubleTerm29_even,doubleTerm29_odd,if_pos rfl,zero_add,add_neg_cancel]

theorem echo29_ordered (r : ℝ) (hs : 0 < s) :
    doubleMesh29.Ordered levels25 (doubleAmp29 r s true) := by
  suffices Tendsto (fun n => ∑ j ∈ Finset.range n, doubleTerm29 r s true j) atTop (𝓝 0) from
    this.cauchySeq
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp (doubleTerm29_even_small r hs) ε he)
  filter_upwards [eventually_ge_atTop (2*N)] with n hn
  let k := n/2
  have h : n = 2*k ∨ n = 2*k+1 := by unfold k; omega
  rcases h with h|h
  · rw [h,echo29_even,dist_self]
    exact he
  rw [h,Finset.sum_range_succ,echo29_even,zero_add,doubleTerm29_even]
  exact hN k (by unfold k; omega)

theorem doubleTerm29_hub (r s : ℝ) (i : ℕ) :
    doubleTerm29 r s false (2*i) (atom25 (start25 0)) =
      (-(doubleMesh29.weight levels25 (doubleAmp29 r s false) (2*i) : ℂ)) •
        atom25 (highSpokes27.leaf i) := by
  have hh : atom25 (start25 0) (start25 0) = 1 := lp.single_apply_self _ _ _
  have hl : atom25 (start25 0) (highSpokes27.leaf i) = 0 :=
    lp.single_apply_ne _ _ _ (highSpokes27.sep i).symm
  simp only [doubleTerm29,Mesh29.term,smul_apply,edge29_apply,
    doubleMesh29,show 2*i/2 = i by omega,hh,hl,zero_smul,one_smul,zero_sub,smul_neg,neg_smul]

theorem doubleTerm29_hub_sq (r s : ℝ) (n : ℕ) :
    ‖(∑ i ∈ Finset.range n, doubleTerm29 r s false (2*i)) (atom25 (start25 0))‖ ^ 2 =
      ∑ i ∈ Finset.range n, (highGap27 i * |powerAmp28 r s i|)^2 := by
  rw [sum_apply]
  simp only [doubleTerm29_hub]
  rw [highSpokes27.leafCol28]
  simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,doubleWeight29_even]

theorem doubleTerm29_escape (hr : r ≠ 0) (hs : s ≤ 1/2) :
    Tendsto (fun n => ‖∑ i ∈ Finset.range n, doubleTerm29 r s false (2*i)‖) atTop atTop := by
  have hn : ¬Summable (fun i => (highGap27 i * |powerAmp28 r s i|)^2) := by
    simpa only [Square28,highGap27_exact] using
      mt (powerAmp28_square_iff hr s).mp (not_lt_of_ge hs)
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i =>
    sq_nonneg (highGap27 i * |powerAmp28 r s i|))).mp hn
  rw [tendsto_atTop]
  intro b
  filter_upwards [ht.eventually (eventually_ge_atTop (b^2))] with n hn'
  let A := ∑ i ∈ Finset.range n, doubleTerm29 r s false (2*i)
  have h := A.le_opNorm (atom25 (start25 0))
  rw [atom25_norm,mul_one] at h
  apply le_trans _ h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [show ‖A (atom25 (start25 0))‖^2 = _ from doubleTerm29_hub_sq r s n]
  exact hn'

theorem echo29_not_summable (hr : r ≠ 0) (hs : s ≤ 1/2) (b : Bool) :
    ¬Summable (doubleMesh29.term levels25 (doubleAmp29 r s b)) := by
  intro h
  have hv := h.comp_injective (show Function.Injective (fun i : ℕ => 2*i) by
    intro i j hij
    dsimp only at hij
    omega)
  have hs' : Summable (fun i => doubleTerm29 r s false (2*i)) :=
    hv.congr (fun i => doubleTerm29_even r s b i)
  obtain ⟨R,hR⟩ := hs'.hasSum.tendsto_sum_nat.norm.bddAbove_range
  obtain ⟨n,hn⟩ := ((doubleTerm29_escape hr hs).eventually (eventually_gt_atTop R)).exists
  exact (not_lt_of_ge (hR (Set.mem_range_self n))) hn

theorem twice29_even (r s : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (2*n), doubleTerm29 r s false j =
    (∑ i ∈ Finset.range n, doubleTerm29 r s false (2*i)) +
      ∑ i ∈ Finset.range n, doubleTerm29 r s false (2*i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      doubleTerm29_odd,if_neg (by decide : ¬false = true),Finset.sum_range_succ]
    abel

theorem twice29_not_ordered (hr : r ≠ 0) (hs : s ≤ 1/2) :
    ¬doubleMesh29.Ordered levels25 (doubleAmp29 r s false) := by
  intro h
  obtain ⟨R,_,hR⟩ := cauchySeq_bdd h
  obtain ⟨n,hn⟩ := ((doubleTerm29_escape hr hs).eventually (eventually_gt_atTop R)).exists
  have h' := hR (2*n) 0
  change dist (∑ j ∈ Finset.range (2*n), doubleTerm29 r s false j)
    (∑ j ∈ Finset.range 0, doubleTerm29 r s false j) < R at h'
  rw [twice29_even,Finset.range_zero,Finset.sum_empty,dist_zero_right,← two_smul ℝ,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h'
  linarith [norm_nonneg (∑ i ∈ Finset.range n, doubleTerm29 r s false (2*i))]

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMesh.Quartet -/
section

/-! Two hubs reach the same leaf in order A, B, A, B. A large echo
cancels only to first order. A smaller common term survives at each leaf. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}
variable {r s : ℝ}

theorem repeat29_iff (f : ℕ → ℝ) :
    Summable (fun n => f (n/2)) ↔ Summable f := by
  constructor
  · intro h
    have hv := h.comp_injective (show Function.Injective (fun i : ℕ => 2*i) by
      intro i j he
      dsimp only at he
      omega)
    exact hv.congr (fun i => by simp only [Function.comp_apply,show 2*i/2 = i by omega])
  intro h
  apply Summable.even_add_odd
  · exact h.congr (fun i => by rw [show 2*i/2 = i by omega])
  exact h.congr (fun i => by rw [show (2*i+1)/2 = i by omega])

theorem repeat29_four (f : ℕ → ℝ) (h : Summable f) :
    Summable (fun n => f (n/4)) := by
  have ht := (repeat29_iff (fun n => f (n/2))).mpr ((repeat29_iff f).mpr h)
  exact ht.congr (fun n => by rw [show n/2/2 = n/4 by omega])

theorem quad29_twice : quad29.Multiplicity 2 := by
  intro s h k
  let E := s.filter (fun i => quad29.hub i = h ∧ quad29.leaf i = k)
  let f := fun i : ℕ => i/2%2
  have he : Set.InjOn f E := by
    intro i hi j hj e
    obtain ⟨_,hi₀,hi₁⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,hj₀,hj₁⟩ := Finset.mem_filter.mp hj
    have hh : i%2 = j%2 := duo29_start_inj (hi₀.trans hj₀.symm)
    have hl : i/4 = j/4 := highSpokes27.inj (hi₁.trans hj₁.symm)
    unfold f at e
    omega
  have hs : E.image f ⊆ Finset.range 2 := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  simpa only [Finset.card_image_of_injOn he,Finset.card_range] using Finset.card_le_card hs

def echoPart29 (r s : ℝ) (n : ℕ) := doubleAmp29 r s true (n/2)
def kept29 (r : ℝ) (n : ℕ) := midAmp28 r (n/4)
def quartet29 (r s : ℝ) := echoPart29 r s + kept29 r

theorem quartet29_sum (r : ℝ) (hs : -2 < s) : Summable (fun n => |quartet29 r s n|) := by
  have h₁ := (repeat29_iff (fun i => |doubleAmp29 r s true i|)).mpr (doubleAmp29_sum r hs true)
  have h₂ := repeat29_four (fun i => |midAmp28 r i|) (midAmp28_sum r)
  exact (h₁.add h₂).of_nonneg_of_le (fun _ => abs_nonneg _)
    (fun i => abs_add_le (echoPart29 r s i) (kept29 r i))

theorem kept29_sum (r : ℝ) : Summable (quad29.term levels25 (kept29 r)) := by
  apply quad29.summable_of_square levels25 _ quad29_centres quad29_twice
  have hs := midAmp28_square r
  unfold Square28 at hs
  simp only [highGap27_exact] at hs
  apply (repeat29_four _ hs).congr
  intro n
  simp only [Mesh29.weight,quad29_gap,kept29,mul_pow,sq_abs,neg_sq]

theorem echoPart29_abs (r s : ℝ) (n : ℕ) :
    |quad29.weight levels25 (echoPart29 r s) n| = highGap27 (n/4) * |powerAmp28 r s (n/4)| := by
  rw [Mesh29.weight,quad29_gap,abs_mul,abs_neg,abs_of_pos (highGap27_pos _),
    echoPart29,doubleAmp29_abs,show n/2/2 = n/4 by omega]

theorem echoPart29_not_sum (hr : r ≠ 0) (hs : s ≤ 1/2) :
    ¬Summable (quad29.term levels25 (echoPart29 r s)) := by
  intro h
  have hv := (quad29.square_of_summable levels25 _ quad29_centres h).comp_injective
    (show Function.Injective (fun i : ℕ => 4*i) by
      intro i j he
      dsimp only at he
      omega)
  apply not_lt_of_ge hs
  apply (powerAmp28_square_iff hr s).mp
  unfold Square28
  apply hv.congr
  intro i
  rw [Function.comp_apply,← sq_abs,echoPart29_abs,show 4*i/4 = i by omega,highGap27_exact]

theorem quartet29_split (r s : ℝ) (n : ℕ) :
    quad29.term levels25 (quartet29 r s) n =
      quad29.term levels25 (echoPart29 r s) n + quad29.term levels25 (kept29 r) n := by
  simp only [quartet29,Mesh29.term,Mesh29.weight,Pi.add_apply,mul_add,Complex.ofReal_add,add_smul]

theorem quartet29_not_sum (hr : r ≠ 0) (hs : s ≤ 1/2) :
    ¬Summable (quad29.term levels25 (quartet29 r s)) := by
  intro h
  apply echoPart29_not_sum hr hs
  exact (h.sub (kept29_sum r)).congr fun i => by rw [quartet29_split,add_sub_cancel_right]

theorem quartet29_no_square (hr : r ≠ 0) (hs : s ≤ 1/2) :
    ¬Summable (fun i => (quad29.weight levels25 (quartet29 r s) i)^2) :=
  mt (quad29.summable_of_square levels25 _ quad29_centres quad29_twice)
    (quartet29_not_sum hr hs)

theorem echoPart29_flip (r s : ℝ) (k j : ℕ) (hj : j < 2) :
    echoPart29 r s (4*k+j+2) = -echoPart29 r s (4*k+j) := by
  simp [echoPart29,doubleAmp29,show (4*k+j+2)/2 = 2*k+1 by omega,
    show (4*k+j)/2 = 2*k by omega,show (2*k+1)/2 = k by omega,
    show (2*k+1)%2 = 1 by omega]

theorem quartet29_net (r s : ℝ) (k j : ℕ) (hj : j < 2) :
    quartet29 r s (4*k+j) + quartet29 r s (4*k+j+2) = 2 * midAmp28 r k := by
  simp only [quartet29,Pi.add_apply,echoPart29_flip r s k j hj,
    kept29,show (4*k+j)/4 = k by omega,show (4*k+j+2)/4 = k by omega]
  ring

theorem echoPart29_term_flip (r s : ℝ) (k j : ℕ) (hj : j < 2) :
    quad29.term levels25 (echoPart29 r s) (4*k+j+2) =
    -quad29.term levels25 (echoPart29 r s) (4*k+j) := by
  have he : quad29.hub (4*k+j+2) = quad29.hub (4*k+j) := by
    simp only [quad29,show (4*k+j+2)%2 = (4*k+j)%2 by omega]
  have hl : quad29.leaf (4*k+j+2) = quad29.leaf (4*k+j) := by
    simp only [quad29,show (4*k+j+2)/4 = (4*k+j)/4 by omega]
  simp only [Mesh29.term,Mesh29.weight,he,hl,echoPart29_flip r s k j hj,mul_neg,
    Complex.ofReal_neg,neg_smul]

theorem echoPart29_zero (r s : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (4*k), quad29.term levels25 (echoPart29 r s) i = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₀ := echoPart29_term_flip r s k 0 (by decide)
    simp only [Nat.add_zero] at h₀
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,
      Finset.sum_range_succ,ih,h₀,echoPart29_term_flip r s k 1 (by decide)]
    abel

theorem echoPart29_lim (r : ℝ) (hs : 0 < s) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, quad29.term levels25 (echoPart29 r s) i)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((powerAmp28_vanish r hs).eventually (gt_mem_nhds (show 0 < ε/8 by positivity)))
  filter_upwards [eventually_ge_atTop (4*N)] with n hn
  let k := n/4
  have hk : 4*k ≤ n := by unfold k; omega
  have hi (i : ℕ) (h : i ∈ Finset.Ico (4*k) n) :
      ‖quad29.term levels25 (echoPart29 r s) i‖ ≤ ε/4 := by
    rw [Mesh29.term,norm_smul,Complex.norm_real,Real.norm_eq_abs,echoPart29_abs]
    have hi' := (Finset.mem_Ico.mp h).1
    have h₀ := hN (i/4) (by unfold k at hi'; omega)
    apply (mul_le_mul h₀.le (edge29_le _ _) (norm_nonneg _) (by positivity)).trans
    linarith
  rw [dist_zero_right,← sub_zero (∑ i ∈ Finset.range n, _),← echoPart29_zero r s k,
      ← Finset.sum_Ico_eq_sub _ hk]
  apply (norm_sum_le _ _).trans_lt
  apply (Finset.sum_le_card_nsmul _ _ _ hi).trans_lt
  rw [nsmul_eq_mul,Nat.card_Ico]
  have h₀ : ((n-4*k:ℕ):ℝ) < 4 := by exact_mod_cast (show n-4*k < 4 by unfold k; omega)
  exact (mul_lt_mul_of_pos_right h₀ (by positivity : 0 < ε/4)).trans_eq (by ring)

theorem quartet29_ordered (r : ℝ) (hs : 0 < s) : quad29.Ordered levels25 (quartet29 r s) := by
  unfold Mesh29.Ordered
  simp only [quartet29_split,Finset.sum_add_distrib]
  exact ((echoPart29_lim r hs).add (kept29_sum r).hasSum.tendsto_sum_nat).cauchySeq

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMesh.Threshold -/
section

/-! Arbitrary signed, two-centre profiles and exact power thresholds.
Every high leaf is common to both hubs. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}
variable {r β : ℝ}

def pairAmp29 (r β : ℝ) (n : ℕ) := plainAmp28 r β (n/2)

theorem pairAmp29_sum (hr : r ≠ 0) (hβ : 1 < β) :
    Summable fun n => |pairAmp29 r β n| :=
  (repeat29_iff (fun k => |plainAmp28 r β k|)).mpr ((plainAmp28_sum_iff hr β).mpr hβ)

def pairTrain29 (c : Fin d) (hr : r ≠ 0) (hβ : 1 < β) :=
  duo29.train c (pairAmp29 r β) (pairAmp29_sum hr hβ)

theorem duo29_ordered_iff (hr : r ≠ 0) (β : ℝ) :
    duo29.Ordered levels25 (pairAmp29 r β) ↔ 7/2 < β := by
  rw [duo29_square_iff,← plainAmp28_square_iff hr β]
  unfold Square28
  simp only [highGap27_exact]
  apply Iff.trans _ (repeat29_iff (fun i => (highGap27 i * |plainAmp28 r β i|)^2))
  have h : (fun i => (duo29.weight levels25 (pairAmp29 r β) i)^2) =
      (fun i => (highGap27 (i/2)*|plainAmp28 r β (i/2)|)^2) := by
    funext i
    rw [← sq_abs,duo29_weight]
    rfl
  rw [h]

theorem pairTrain29_absolute (c : Fin d) (hr : r ≠ 0) (hβ : 1 < β) (ω : Frequency d) :
    Nonempty (Control27 (pairTrain29 c hr hβ) levels25 ω) ↔ 4 < β := by
  rw [pairTrain29,Mesh29.absolute_iff,← plainAmp28_abs_iff hr β]
  simp only [duo29_weight,pairAmp29]
  exact repeat29_iff (fun i => highGap27 i * |plainAmp28 r β i|)

theorem pairTrain29_regular (c : Fin d) (hr : r ≠ 0) (hβ : 1 < β) (ω : Frequency d) :
    Regular28 (pairTrain29 c hr hβ) levels25 ω ↔ 7/2 < β :=
  (duo29.regular_iff levels25 c _ (pairAmp29_sum hr hβ) ω).trans (duo29_ordered_iff hr β)

theorem pairTrain29_domain (c : Fin d) (hr : r ≠ 0) (hβ : 1 < β)
    (p : Ang25 d) (hp : (p c : ℂ).im ≠ 0) :
    (∀ x, InDom27 levels25 x → InDom27 levels25 ((pairTrain29 c hr hβ).top p x)) ↔
      7/2 < β :=
  (duo29_domain_iff c _ (pairAmp29_sum hr hβ) p hp).trans (duo29_ordered_iff hr β)

theorem pairTrain29_escape (c : Fin d) (hr : r ≠ 0) (hβ : 1 < β)
    (p : Ang25 d) (hp : (p c : ℂ).im ≠ 0) (h : β ≤ 7/2) :
    let T := pairTrain29 c hr hβ
    ∃ j : ℕ, j < 2 ∧ ¬ InDom27 levels25 (T.bottom p (atom25 (start25 j))) ∧
      ∀ (ω : Frequency d) (C : ℕ → Ang25 d → Op26), (∀ n, Defect27 (T.link n) levels25 ω (C n)) →
        ∀ B, Tendsto (fun n => ‖prefixRem28 T C n p B (atom25 (start25 j))‖) atTop atTop :=
  duo29_vector_escape c _ (pairAmp29_sum hr hβ) p hp (mt (duo29_ordered_iff hr β).mp (not_lt.mpr h))

theorem pairTrain29_noncommute (c : Fin d) (hr : r ≠ 0) (hβ : 1 < β) :
    let T := pairTrain29 c hr hβ
    ∀ᶠ k in atTop, ¬Commute (T.stepOp (crest26 d) (2*k)) (T.stepOp (crest26 d) (2*k+1)) := by
  refine duo29_eventually_noncommute c _ (pairAmp29_sum hr hβ) (fun n => ?_)
  unfold pairAmp29 plainAmp28
  exact div_ne_zero hr (by positivity)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMesh.Quad -/
section

/-! Two visits from each centre. Although adjacent rotations do not
commute in general, the derivative at zero sees their signed sum. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}
section
variable (c : Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (ω : Frequency d)

theorem quad29_not_local : ¬(quad29.train c u hu).Local := by
  intro h
  obtain ⟨C,N,hc,hN⟩ := h (start25 0)
  obtain ⟨i,j,hij,he,_,hl⟩ := hN (4*N)
  change Mask25.pair (quad29.hub (4*N)) (quad29.leaf (4*N)) (quad29.sep (4*N)) =
    Mask25.pair i j hij at he
  cases he
  have h₀ : quad29.hub (4*N) = start25 0 := quad29_hub 0 N (by decide)
  have := hl (h₀.symm ▸ hc : quad29.hub (4*N) ∈ C)
  omega

theorem quad29_step (n : ℕ) (x : Space25) :
    (quad29.train c u hu).stepOp (crest26 d) n x =
      turn25 (quad29.hub n) (quad29.leaf n) (Circle.exp (u n)) x := by
  rw [Train26.stepOp,Mask25.clm_apply]
  change turn25 (quad29.hub n) (quad29.leaf n) ((ripple25 c (u n)).val (fun _ => Circle.exp (Real.pi/2))) x = _
  rw [ripple25_quarter]

theorem quad29_commutator (k : ℕ) :
    let A := (quad29.train c u hu).stepOp (crest26 d) (4*k)
    let B := (quad29.train c u hu).stepOp (crest26 d) (4*k+1)
    ((A * B - B * A : Op26) (atom25 (start25 1))) (start25 0) =
      (((Circle.exp (u (4*k)) : ℂ) - 1) / 2) * (((Circle.exp (u (4*k+1)) : ℂ) - 1) / 2) := by
  let A := (quad29.train c u hu).stepOp (crest26 d) (4*k)
  let B := (quad29.train c u hu).stepOp (crest26 d) (4*k+1)
  let x := atom25 (start25 1)
  change A (B x) (start25 0) - B (A x) (start25 0) = _
  unfold A B x
  have h01 := duo29_start_inj.ne (by decide : (0:ℕ) ≠ 1)
  have h0 : quad29.hub (4*k) = start25 0 := quad29_hub 0 k (by decide)
  have g0 : quad29.leaf (4*k) = highSpokes27.leaf k := quad29_leaf 0 k (by decide)
  have h1 : quad29.hub (4*k+1) = start25 1 := quad29_hub 1 k (by decide)
  have g1 : quad29.leaf (4*k+1) = highSpokes27.leaf k := quad29_leaf 1 k (by decide)
  simp only [quad29_step,h0,g0,h1,g1,
    turn25_apply,beam25_left (duo29_sep 0 k),beam25_right (duo29_sep 1 k),
    beam25_off h01 (duo29_sep 0 k),avg25,atom25,
    lp.single_apply_ne _ _ _ h01,lp.single_apply_ne _ _ _ (duo29_sep 1 k).symm,
    lp.single_apply_self]
  ring

theorem quad29_noncommute (k : ℕ) (h₀ : 0 < u (4*k) ∧ u (4*k) < Real.pi)
    (h₁ : 0 < u (4*k+1) ∧ u (4*k+1) < Real.pi) :
    ¬Commute ((quad29.train c u hu).stepOp (crest26 d) (4*k))
      ((quad29.train c u hu).stepOp (crest26 d) (4*k+1)) := by
  intro hc
  have e := quad29_commutator c u hu k
  dsimp only at e
  rw [hc.eq,sub_self,zero_apply,lp.coeFn_zero,Pi.zero_apply] at e
  exact mul_ne_zero (phase27_nonzero h₀).1 (phase27_nonzero h₁).1 e.symm

theorem quad29_eventually_noncommute (hs : ∀ n, u n ≠ 0) :
    ∀ᶠ k in atTop, ¬Commute ((quad29.train c u hu).stepOp (crest26 d) (4*k))
      ((quad29.train c u hu).stepOp (crest26 d) (4*k+1)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hu.tendsto_atTop_zero.eventually (ge_mem_nhds (half_pos Real.pi_pos)))
  have h0 (i : ℕ) (hi : N ≤ i) : (((Circle.exp (u i) : ℂ) - 1) / 2) ≠ 0 := by
    have h := phase28_lower (hN i hi)
    have hp : 0 < 2/Real.pi * |u i| :=
      mul_pos (div_pos zero_lt_two Real.pi_pos) (abs_pos.mpr (hs i))
    exact div_ne_zero (norm_pos_iff.mp (hp.trans_le h)) (by norm_num)
  filter_upwards [eventually_ge_atTop N] with k hk hc
  have e := quad29_commutator c u hu k
  dsimp only at e
  rw [hc.eq,sub_self,zero_apply,lp.coeFn_zero,Pi.zero_apply] at e
  exact mul_ne_zero (h0 (4*k) (by omega)) (h0 (4*k+1) (by omega)) e.symm

theorem quad29_jet (v : ℕ → ℂ) (j k : ℕ) (hj : j < 2) (n : ℕ) :
    (quad29.train c u hu).jet ω (base25 0) (atom25 (start25 j)) v n (highSpokes27.leaf k) =
    v (highSpokes27.leaf k) +
      (if 4*k+j < n then symbol (u (4*k+j) * ω c) / 2 else 0) +
      (if 4*k+j+2 < n then symbol (u (4*k+j+2) * ω c) / 2 else 0) := by
  induction n with
  | zero => simp [Train26.jet]
  | succ n ih =>
    rw [Mesh29.jet_zero_next,ih]
    by_cases he : n = 4*k+j ∨ n = 4*k+j+2
    · have hh : quad29.hub n = start25 j := congrArg start25 (show n % 2 = j by omega)
      have hg : quad29.leaf n = highSpokes27.leaf k :=
        congrArg highSpokes27.leaf (show n / 4 = k by omega)
      rw [hh,hg,beam25_right (duo29_sep j k),avg25,atom25,lp.single_apply_self,
        lp.single_apply_ne _ _ _ (duo29_sep j k).symm]
      rcases he with he|he
      · rw [if_neg (show ¬4*k+j < n by omega),if_neg (show ¬4*k+j+2 < n by omega),
          if_pos (show 4*k+j < n+1 by omega),if_neg (show ¬4*k+j+2 < n+1 by omega),he]
        ring
      rw [if_pos (show 4*k+j < n by omega),if_neg (show ¬4*k+j+2 < n by omega),
        if_pos (show 4*k+j < n+1 by omega),if_pos (show 4*k+j+2 < n+1 by omega),he]
      ring
    simp only [show 4*k+j < n+1 ↔ 4*k+j < n by omega,
      show 4*k+j+2 < n+1 ↔ 4*k+j+2 < n by omega]
    by_cases hq : n/4 = k
    · have h₁ : start25 (n%2) ≠ start25 j := duo29_start_inj.ne (by omega)
      have h₂ : avg25 (quad29.hub n) (quad29.leaf n) (atom25 (start25 j)) = 0 := by
        change avg25 (start25 (n%2)) (highSpokes27.leaf (n/4)) _ = 0
        rw [avg25,atom25,lp.single_apply_ne _ _ _ h₁,lp.single_apply_ne _ _ _
          (duo29_sep j (n/4)).symm,add_zero,zero_div]
      rw [h₂,mul_zero,zero_mul,add_zero]
    have h₃ : highSpokes27.leaf k ≠ quad29.hub n := (duo29_sep (n%2) k).symm
    have h₄ : highSpokes27.leaf k ≠ quad29.leaf n := highSpokes27.inj.ne (Ne.symm hq)
    rw [beam25_off h₃ h₄,mul_zero,add_zero]

theorem quad29_velocity (v : ℕ → ℂ) (j k : ℕ) (hj : j < 2) :
    (quad29.train c u hu).velocity ω (base25 0) (atom25 (start25 j)) v (highSpokes27.leaf k) =
    v (highSpokes27.leaf k) + symbol ((u (4*k+j)+u (4*k+j+2)) * ω c) / 2 := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (4*k+j+2)] with n hn
  rw [quad29_jet c u hu ω v j k hj,if_pos (show 4*k+j < n by omega),if_pos hn]
  simp only [symbol,Complex.ofReal_mul,Complex.ofReal_add]
  ring

theorem quad29_column (G : Lin25 d) (m : Fin 2) (j k : ℕ) (hj : j < 2) :
    (quad29.train c u hu).change ω G 0 m (atom25 (start25 j)) (highSpokes27.leaf k) =
      G 0 m (atom25 (start25 j)) (highSpokes27.leaf k) +
        symbol ((u (4*k+j)+u (4*k+j+2)) * ω c) / 2 := by
  rw [Train26.change,Mesh29.bottom_zero,quad29_velocity c u hu ω _ j k hj]

end
variable (c : Fin 2) (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (ω : Frequency 2)
  (h l : ℝ) (m : Fin 2)

theorem quad29_entry (j k : ℕ) (hj : j < 2) :
    (quad29.train c u hu).generator ω levels25 drive23 h l 0 m (atom25 (start25 j))
      (highSpokes27.leaf k) = symbol ((u (4*k+j)+u (4*k+j+2)) * ω c) / 2 := by
  have e := quad29_column c u hu ω (source25 levels25 drive23 (blocks25 h l)) m j k hj
  rw [show highSpokes27.leaf k = slot23 1 (Nat.pair (k+1) k) from rfl,
    duo29_raw_zero,zero_add] at e
  exact e

theorem quad29_nonzero (j k : ℕ) (hj : j < 2) (hx : (u (4*k+j)+u (4*k+j+2)) ≠ 0) (hw : ω c ≠ 0) :
    (quad29.train c u hu).generator ω levels25 drive23 h l 0 m (atom25 (start25 j))
      (highSpokes27.leaf k) ≠ 0 := by
  rw [quad29_entry c u hu ω h l m j k hj]
  exact div_ne_zero (symbol_ne_zero (abs_pos.mpr (mul_ne_zero hx hw)) le_rfl) (by norm_num)

theorem quad29_not_sparse (j : ℕ) (hj : j < 2) (hx : ∀ k, (u (4*k+j)+u (4*k+j+2)) ≠ 0) (hw : ω c ≠ 0) :
    ¬Column27 ((quad29.train c u hu).generator ω levels25 drive23 h l) := by
  intro hf
  obtain ⟨n,hn⟩ := ((hf 0 0 _ (atom27_sparse (start25 j))).off highSpokes27).exists
  exact quad29_nonzero c u hu ω h l 0 j n hj (hx n) hw hn

theorem quad29_generator_not_finite (j : ℕ) (hj : j < 2)
    (hx : ∀ k, (u (4*k+j)+u (4*k+j+2)) ≠ 0) (hw : ω c ≠ 0)
    (A : ℕ → ℝ) (H L : ℝ) (Ω : Frequency 2) (ls : List (Link25 2)) :
    (quad29.train c u hu).generator ω levels25 drive23 h l ≠ generator25 ls Ω A drive23 H L := by
  intro e
  apply quad29_not_sparse c u hu ω h l j hj hx hw
  rw [e]
  exact generator27_sparse A H L Ω ls

theorem quad29_generator_not_local (j : ℕ) (hj : j < 2)
    (hx : ∀ k, (u (4*k+j)+u (4*k+j+2)) ≠ 0) (hw : ω c ≠ 0)
    (A : ℕ → ℝ) (H L : ℝ) (Ω : Frequency 2) {T : Train26 2} (hT : T.Local) :
    (quad29.train c u hu).generator ω levels25 drive23 h l ≠ T.generator Ω A drive23 H L := by
  intro e
  apply quad29_not_sparse c u hu ω h l j hj hx hw
  rw [e]
  exact hT.column27 Ω (source27_sparse A H L)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMesh.Interleaved -/
section

/-! A noncommuting train with a conditionally convergent physical correction.
The echo changes the criterion but its first jet cancels at zero. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}
variable {r s : ℝ}

def quartetTrain29 (c : Fin d) (r : ℝ) (hs : 0 < s) :=
  quad29.train c (quartet29 r s) (quartet29_sum r (show -2 < s by linarith))

theorem quartet29_first (hr : r ≠ 0) (s : ℝ) (k j : ℕ) (hj : j < 2) :
    quartet29 r s (4*k+j) ≠ 0 := by
  simp [quartet29,echoPart29,doubleAmp29,kept29,show (4*k+j)/2 = 2*k by omega,
    show (4*k+j)/4 = k by omega]
  unfold powerAmp28 midAmp28
  rw [← add_div,div_eq_mul_inv r,div_eq_mul_inv r,← mul_add]
  exact div_ne_zero (mul_ne_zero hr (by positivity)) (highGap27_pos _).ne'

section
variable (c : Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)

theorem quad29_front_noncommute (hs : ∀ k j : ℕ, j < 2 → u (4*k+j) ≠ 0) :
    ∀ᶠ k in atTop, ¬Commute ((quad29.train c u hu).stepOp (crest26 d) (4*k))
      ((quad29.train c u hu).stepOp (crest26 d) (4*k+1)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hu.tendsto_atTop_zero.eventually (ge_mem_nhds (half_pos Real.pi_pos)))
  have h0 (i : ℕ) (hi : N ≤ i) (hi' : u i ≠ 0) : (((Circle.exp (u i) : ℂ) - 1) / 2) ≠ 0 := by
    have h := phase28_lower (hN i hi)
    have hp : 0 < 2/Real.pi * |u i| :=
      mul_pos (div_pos zero_lt_two Real.pi_pos) (abs_pos.mpr hi')
    exact div_ne_zero (norm_pos_iff.mp (hp.trans_le h)) (by norm_num)
  filter_upwards [eventually_ge_atTop N] with k hk hc
  have e := quad29_commutator c u hu k
  dsimp only at e
  rw [hc.eq,sub_self,zero_apply,lp.coeFn_zero,Pi.zero_apply] at e
  exact mul_ne_zero (h0 (4*k) (by omega) (hs k 0 (by decide)))
    (h0 (4*k+1) (by omega) (hs k 1 (by decide))) e.symm


end

theorem quartet29_noncommute (c : Fin d) (hr : r ≠ 0) (hs : 0 < s) :
    let T := quartetTrain29 c r hs
    ∀ᶠ k in atTop, ¬Commute (T.stepOp (crest26 d) (4*k)) (T.stepOp (crest26 d) (4*k+1)) :=
  quad29_front_noncommute c _ (quartet29_sum r (show -2 < s by linarith)) (quartet29_first hr s)

theorem quartet29_regular (c : Fin d) (r : ℝ) (hs : 0 < s) (ω : Frequency d) :
    Regular28 (quartetTrain29 c r hs) levels25 ω :=
  (quad29.regular_iff levels25 c _ (quartet29_sum r (show -2 < s by linarith)) ω).mpr
    (quartet29_ordered r hs)

theorem quartet29_conditional (c : Fin d) (hr : r ≠ 0) (hs : 0 < s) (hs' : s ≤ 1/2)
    (ω : Frequency d) (C : ℕ → Ang25 d → Op26)
    (hc : ∀ n, Defect27 ((quartetTrain29 c r hs).link n) levels25 ω (C n)) :
    let T := quartetTrain29 c r hs
    (∀ B, ∃ R, TendstoUniformly (fun n p => prefixRem28 T C n p B) R atTop) ∧
      ∀ p : Ang25 d, (p c : ℂ).im ≠ 0 → ¬Summable (fun i => routed28 T C i p) := by
  have hu := quartet29_sum r (show -2 < s by linarith)
  exact ⟨fun B => (quad29.uniform_iff levels25 c _ hu ω C hc B).mpr (quartet29_ordered r hs),
    fun p hp => mt (quad29.summable_iff levels25 c _ hu ω C hc p hp).mp (quartet29_not_sum hr hs')⟩

theorem quartet29_no_control (c : Fin d) (hr : r ≠ 0) (hs : 0 < s) (hs' : s ≤ 1/2)
    (ω : Frequency d) : ¬Nonempty (Control27 (quartetTrain29 c r hs) levels25 ω) := by
  rintro ⟨H⟩
  apply (quartet29_conditional c hr hs hs' ω H.C H.defect).2 (crest26 d)
    (by simp [crest26,Circle.coe_exp])
  apply Summable.of_norm
  simp only [routed28,Train26.wrap28_norm]
  exact H.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => H.bound i _)

theorem quartet29_live (hr : r ≠ 0) (s : ℝ) (j : ℕ) (hj : j < 2) (k : ℕ) :
    quartet29 r s (4*k+j) + quartet29 r s (4*k+j+2) ≠ 0 := by
  rw [quartet29_net r s k j hj,midAmp28]
  exact mul_ne_zero two_ne_zero (div_ne_zero (div_ne_zero hr (by positivity)) (highGap27_pos k).ne')

theorem quartet29_entry (c : Fin 2) (r : ℝ) (hs : 0 < s) (ω : Frequency 2)
    (h l : ℝ) (m : Fin 2) (j k : ℕ) (hj : j < 2) :
    (quartetTrain29 c r hs).generator ω levels25 drive23 h l 0 m (atom25 (start25 j))
      (highSpokes27.leaf k) = symbol (midAmp28 r k * ω c) := by
  rw [quartetTrain29,quad29_entry c _ _ ω h l m j k hj,quartet29_net r s k j hj]
  simp only [symbol,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMesh.Unsigned -/
section

/-! Unconditional summability with no multiplicity assumption. For each
edge the absolute amplitudes have a common factor given by its spectral
difference. Domination is needed on arbitrary finite subsets. -/
noncomputable section
namespace KAMDrift.MatrixNF.Mesh29
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

variable (M : Mesh29) (a u : ℕ → ℝ) {H s t : Finset ℕ}

theorem unsigned_summable (hs : Summable (M.term a u)) :
    Summable (M.term a (fun n => |u n|)) := by
  let S : Set ℕ := {n | 0 ≤ u n}
  apply ((hs.indicator S).sub (hs.indicator Sᶜ)).congr
  intro n
  by_cases hn : n ∈ S
  · rw [Set.indicator_of_mem hn,Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hn), sub_zero]
    simp only [term,weight,abs_of_nonneg (show 0 ≤ u n from hn)]
  rw [Set.indicator_of_notMem hn,Set.indicator_of_mem (Set.mem_compl hn),zero_sub]
  have hu : u n ≤ 0 := (not_le.mp hn).le
  simp only [term,weight,abs_of_nonpos hu,mul_neg,Complex.ofReal_neg,neg_smul]

theorem edge_unsigned (t : Finset ℕ) (h k : ℕ) :
    |∑ i ∈ t.filter (fun i => M.hub i = h ∧ M.leaf i = k),
      M.weight a (fun n => |u n|) i| =
    ∑ i ∈ t.filter (fun i => M.hub i = h ∧ M.leaf i = k), |M.weight a u i| := by
  let T := t.filter (fun i => M.hub i = h ∧ M.leaf i = k)
  have he : (∑ i ∈ T, M.weight a (fun n => |u n|) i) =
      (a h - a k)*(∑ i ∈ T, |u i|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨_,hh,hk⟩ := Finset.mem_filter.mp hi
    rw [weight,hh,hk]
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ ∑ i ∈ T, |u i| from Finset.sum_nonneg (fun _ _ => abs_nonneg _)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨_,hh,hk⟩ := Finset.mem_filter.mp hi
  rw [weight,hh,hk,abs_mul]

theorem edge_domination (hst : s ⊆ t) (h k : ℕ) :
    |∑ i ∈ s.filter (fun i => M.hub i = h ∧ M.leaf i = k), M.weight a u i| ≤
    |∑ i ∈ t.filter (fun i => M.hub i = h ∧ M.leaf i = k),
      M.weight a (fun n => |u n|) i| := by
  rw [M.edge_unsigned]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hst)
    (fun _ _ _ => abs_nonneg _)

theorem row_domination (hst : s ⊆ t) (h : ℕ) :
    ‖∑ i ∈ s, M.row a u h i‖^2 ≤ ‖∑ i ∈ t, M.row a (fun n => |u n|) h i‖^2 := by
  rw [M.row_energy_real,M.row_energy_real]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_mono M.leaf hst)
    (fun _ _ _ => sq_nonneg _))
  exact Finset.sum_le_sum fun k _ => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (M.edge_domination a u hst h k) 2

variable (hh : M.Centres H)
include hh

theorem term_domination (hst : s ⊆ t) :
    ‖∑ i ∈ s, M.term a u i‖^2 ≤ H.card * ‖∑ i ∈ t, M.term a (fun n => |u n|) i‖^2 := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) (M.term_norm_le a u hh s) 2
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at ht
  apply ht.trans
  apply le_trans _ (le_of_eq (show (∑ _ ∈ H, ‖∑ i ∈ t, M.term a (fun n => |u n|) i‖^2) =
    H.card * ‖∑ i ∈ t, M.term a (fun n => |u n|) i‖^2 by rw [Finset.sum_const,nsmul_eq_mul]))
  refine Finset.sum_le_sum fun h he => (M.row_domination a u hst h).trans ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (M.row_norm_le a _ hh t he) 2

theorem summable_iff_unsigned :
    Summable (M.term a u) ↔ M.Ordered a (fun n => |u n|) := by
  refine ⟨fun hs => (M.unsigned_summable a u hs).hasSum.tendsto_sum_nat.cauchySeq,fun ho => ?_⟩
  refine summable_iff_vanishing_norm.mpr fun ε he => ?_
  let A := (H.card : ℝ)
  have ha : 0 ≤ A := Nat.cast_nonneg _
  have hd : 0 < A+1 := by positivity
  let b := ε^2 / (A+1)
  have hb : 0 < b := div_pos (pow_pos he 2) hd
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp ho _ (Real.sqrt_pos.mpr hb)
  refine ⟨Finset.range N, fun v hv => ?_⟩
  obtain ⟨n,hn,he'⟩ := ((eventually_ge_atTop N).and
    (tendsto_finset_range.eventually (eventually_ge_atTop v))).exists
  have hst : v ⊆ Finset.Ico N n := by
    intro i hi
    refine Finset.mem_Ico.mpr ⟨le_of_not_gt fun h => ?_, Finset.mem_range.mp (he' hi)⟩
    exact Finset.disjoint_left.mp hv hi (Finset.mem_range.mpr h)
  have ht := hN n hn
  rw [dist_eq_norm,← Finset.sum_Ico_eq_sub _ hn] at ht
  have hq := pow_le_pow_left₀ (norm_nonneg _) ht.le 2
  rw [Real.sq_sqrt hb.le] at hq
  apply lt_of_pow_lt_pow_left₀ 2 he.le
  apply lt_of_le_of_lt ((M.term_domination a u hh hst).trans (mul_le_mul_of_nonneg_left hq ha))
  exact (mul_lt_mul_of_pos_right (lt_add_one _) hb).trans_eq (mul_div_cancel₀ (ε^2) hd.ne')

theorem summable_iff_unsigned_rows :
    Summable (M.term a u) ↔ M.Rows a (fun n => |u n|) H :=
  (M.summable_iff_unsigned a u hh).trans (M.ordered_iff_rows a _ hh)

end KAMDrift.MatrixNF.Mesh29


end
end

/- KAMMesh.Mass -/
section

/-! Exact mixed-norm criterion. The outer square sum runs over leaves.
The inner absolute sum runs over every occurrence of the very same edge. -/
noncomputable section
namespace KAMDrift.MatrixNF.Mesh29
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable (M : Mesh29) (a u : ℕ → ℝ) {H : Finset ℕ}

def ticket (h k i : ℕ) : ℝ :=
  if M.hub i = h ∧ M.leaf i = k then |M.weight a u i| else 0

def edgeMass (h k : ℕ) := ∑' i, M.ticket a u h k i

def Mass (H : Finset ℕ) : Prop :=
  ∀ h ∈ H, Summable fun k => (M.edgeMass a u h k)^2

theorem ticket_nn (h k i : ℕ) : 0 ≤ M.ticket a u h k i := by
  unfold ticket
  split
  · exact abs_nonneg _
  exact le_rfl

theorem ticket_sum (hu : Summable fun n => |u n|) (h k : ℕ) :
    Summable (M.ticket a u h k) := by
  apply Summable.of_norm_bounded (hu.mul_left |a h - a k|)
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (M.ticket_nn a u h k i)]
  unfold ticket
  split
  · rename_i he
    rw [weight,he.1,he.2,abs_mul]
  exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem unsigned_coord (s : Finset ℕ) (h k : ℕ) :
    ‖(∑ i ∈ s, M.row a (fun n => |u n|) h i) k‖ = ∑ i ∈ s, M.ticket a u h k i := by
  rw [M.row_sum_apply,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,
    M.edge_unsigned,Finset.sum_filter]
  rfl

theorem unsigned_energy (s K : Finset ℕ) (h : ℕ) (hs : s.image M.leaf ⊆ K) :
    ‖∑ i ∈ s, M.row a (fun n => |u n|) h i‖^2 =
      ∑ k ∈ K, (∑ i ∈ s, M.ticket a u h k i)^2 := by
  let v := ∑ i ∈ s, M.row a (fun n => |u n|) h i
  have he : ‖v‖^2 = ∑' k, ‖v k‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ENNReal).toReal) v
  rw [he,tsum_eq_sum (s := K) (fun k hk => by
    dsimp only [v]
    rw [M.row_sum_off _ _ s h k (fun hi => hk (hs hi)),
      norm_zero,zero_pow (by decide : 2 ≠ 0)])]
  exact Finset.sum_congr rfl fun k _ => by rw [← M.unsigned_coord]

/-- An unsigned row moves in a fixed orthant. Its squared norm pays for
the squared distance to every earlier prefix. -/
theorem row_orthant (h : ℕ) {n m : ℕ} (hn : n ≤ m) :
    let v (l : ℕ) := ∑ i ∈ Finset.range l, M.row a (fun n => |u n|) h i
    dist (v m) (v n)^2 + ‖v n‖^2 ≤ ‖v m‖^2 := by
  let K := (Finset.range m).image M.leaf
  have he : (Finset.Ico n m).image M.leaf ⊆ K :=
    Finset.image_mono _ (fun _ hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
  have he' : (Finset.range n).image M.leaf ⊆ K := Finset.image_mono _ (Finset.range_mono hn)
  dsimp only
  rw [dist_eq_norm,← Finset.sum_Ico_eq_sub _ hn,M.unsigned_energy _ _ _ K _ he,
    M.unsigned_energy _ _ _ K _ he',M.unsigned_energy _ _ _ K _ (Finset.Subset.refl _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  let f := M.ticket a u h k
  have ha : 0 ≤ ∑ i ∈ Finset.Ico n m, f i := Finset.sum_nonneg fun _ _ => M.ticket_nn _ _ _ _ _
  have hb : 0 ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_nonneg fun _ _ => M.ticket_nn _ _ _ _ _
  have hh := mul_nonneg ha hb
  unfold f at hh
  rw [Finset.sum_Ico_eq_sub _ hn] at hh ⊢
  nlinarith only [hh]

theorem row_mass_iff (hu : Summable fun n => |u n|) (h : ℕ) :
    CauchySeq (fun n => ∑ i ∈ Finset.range n, M.row a (fun j => |u j|) h i) ↔
    Summable (fun k => (M.edgeMass a u h k)^2) := by
  let v (n : ℕ) := ∑ i ∈ Finset.range n, M.row a (fun j => |u j|) h i
  constructor
  · intro hv
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hv
    have he (k : ℕ) : ‖x k‖ = M.edgeMass a u h k := by
      have ht := ((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).continuous.continuousAt.tendsto.comp hx).norm
      refine tendsto_nhds_unique ht (((M.ticket_sum a u hu h k).hasSum.tendsto_sum_nat).congr' ?_)
      exact Eventually.of_forall fun n => (M.unsigned_coord a u _ h k).symm
    simp only [← he]
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      (lp.memℓp x).summable (by norm_num)
  intro hs
  let E (n : ℕ) := ‖v n‖^2
  have hb : BddAbove (Set.range E) := by
    refine ⟨∑' k, (M.edgeMass a u h k)^2, ?_⟩
    rintro _ ⟨n,rfl⟩
    unfold E v
    rw [M.unsigned_energy _ _ _ _ _ (Finset.Subset.refl _)]
    refine le_trans ?_ (hs.sum_le_tsum ((Finset.range n).image M.leaf) (fun _ _ => sq_nonneg _))
    refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀
      (Finset.sum_nonneg (fun i _ => M.ticket_nn a u h k i)) ?_ 2
    exact (M.ticket_sum a u hu h k).sum_le_tsum (Finset.range n) (fun i _ => M.ticket_nn a u h k i)
  refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
  obtain ⟨_,⟨N,rfl⟩,hN⟩ := exists_lt_of_lt_csSup (Set.range_nonempty E)
    (sub_lt_self _ (pow_pos he 2))
  refine ⟨N,fun n hn => ?_⟩
  have hd : dist (v n) (v N)^2 + E N ≤ E n := M.row_orthant a u h hn
  have hx := hd.trans (le_csSup hb (Set.mem_range_self n))
  exact lt_of_pow_lt_pow_left₀ 2 he.le (show dist (v n) (v N)^2 < ε^2 by linarith only [hx,hN])

theorem summable_iff_mass (hh : M.Centres H) (hu : Summable fun n => |u n|) :
    Summable (M.term a u) ↔ M.Mass a u H := by
  rw [M.summable_iff_unsigned_rows a u hh]
  exact ⟨fun he h hf => (M.row_mass_iff a u hu h).mp (he h hf),
    fun he h hf => (M.row_mass_iff a u hu h).mpr (he h hf)⟩

end KAMDrift.MatrixNF.Mesh29


end
end

/- KAMMesh.Main -/
section

/-! Exact tests on physical prefixes and transported increments, then a
single simultaneous KAM selection including a noncommuting example. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory Filter Topology
namespace Mesh29
variable {d : ℕ} (M : Mesh29) (a : ℕ → ℝ) (c : Fin d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d)
  (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((M.train c u hu).link n) a ω (C n))
include hc

theorem compact_iff (B : Op26) :
    (∃ R, TendstoUniformly (fun n p => prefixRem28 (M.train c u hu) C n p B) R atTop ∧
      ∀ p, IsCompactOperator (R p - B : Op26)) ↔ M.Ordered a u := by
  constructor
  · rintro ⟨R,hR,_⟩
    exact (M.uniform_iff a c u hu ω C hc B).mp ⟨R,hR⟩
  intro ho
  obtain ⟨H⟩ := (M.control_iff a c u hu ω).mpr ho
  rw [show C = H.C from funext fun i => (hc i).unique (H.defect i)]
  exact ⟨_,H.prefix_uniform B,fun p => H.rem_sub_compact (M.singles c u hu) p B⟩

theorem routed_iff_mass {H : Finset ℕ} (hh : M.Centres H)
    (p : Ang25 d) (hp : (p c : ℂ).im ≠ 0) :
    Summable (fun i => routed28 (M.train c u hu) C i p) ↔ M.Mass a u H :=
  (M.summable_iff a c u hu ω C hc p hp).trans (M.summable_iff_mass a u hh hu)

end Mesh29
namespace TwoAngles

def Shared29 (ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ u : ℝ) (Z : Chart24 2),
    (ω,u) ∈ K ∧ 0 < δ ∧ Free18 (Fin.append ν ω) δ 6 ∧
    (∀ c : Fin 2, ω c ≠ 0) ∧
    ∀ (M : Mesh29) (c : Fin 2) (v : ℕ → ℝ) (hv : Summable fun n => |v n|),
      M.Ordered levels25 v →
      let T := M.train c v hv
      (∀ p x, InDom27 levels25 (T.top p x) ↔ InDom27 levels25 x) ∧
      (∀ p x, InDom27 levels25 (T.bottom p x) ↔ InDom27 levels25 x) ∧
      Dynamics26 T ω levels25 drive23 (T.family Ψ) ∧
      (∀ x : State25 2, TendstoUniformly (fun n (w : (ℝ × ℝ) × ℝ) =>
        (family25 (T.steps n) Ψ w.1 w.2 (net25 (T.steps n) x)).2)
        (fun w => (T.family Ψ w.1 w.2 (T.homeo x)).2) atTop) ∧
      ∀ h : ℝ × ℝ, Window24 h →
      Torus21 (T.family Ψ h) ω ν (1/2) (T.atlas Z (same21 u,h)) ∧
      (∀ t p q, Active24 h.1 h.2 (T.family Ψ h t (p,T.atlas Z (same21 u,h) p q)).2) ∧
      ∀ t p q,
        let e := ‖(T.family Ψ h t (p,T.atlas Z (same21 u,h) p q)).2 -
          (T.family Ψ 0 t (p,T.atlas Z (same21 u,0) p q)).2‖
        ‖h‖/40 ≤ e ∧ e ≤ 14*|h.1| + |h.2|

theorem Witness28.shared29 {ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}
    (H : Witness28 ω K) : Shared29 ω K := by
  obtain ⟨Ψ,ν,δ,u,Z,hu,hd,hf,hw,hall⟩ := H
  refine ⟨Ψ,ν,δ,u,Z,hu,hd,hf,hw,fun M c v hv ho => ?_⟩
  exact ⟨M.domain levels25 c v hv ho,M.domain_inv levels25 c v hv ho,
    hall _ ((M.regular_iff levels25 c v hv ω).mpr ho) (M.onStrip c v hv _)⟩

theorem mesh_example29 :
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss26 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ ω ∈ S, Ordered28 ω sizes20 (forcing amplitude20) repeats18 (G ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Shared29 ω K ∧
        ∀ (c : Fin 2) (r s : ℝ), r ≠ 0 → ∀ hs : 0 < s, s ≤ 1/2 →
          let T := quartetTrain29 c r hs
          quad29.Ordered levels25 (quartet29 r s) ∧
          ¬Summable (fun i => (quad29.weight levels25 (quartet29 r s) i)^2) ∧
          Regular28 T levels25 ω ∧ ¬Nonempty (Control27 T levels25 ω) ∧
          T.OnStrip (1/2) ∧ ¬T.Local ∧
          (∀ᶠ k in atTop, ¬Commute (T.stepOp (crest26 2) (4*k)) (T.stepOp (crest26 2) (4*k+1))) ∧
          ∀ (h l : ℝ), ¬Column27 (T.generator ω levels25 drive23 h l) ∧
            ∀ (m : Fin 2) (j k : ℕ), j < 2 →
              T.generator ω levels25 drive23 h l 0 m (atom25 (start25 j))
                (highSpokes27.leaf k) = symbol (midAmp28 r k * ω c) ∧
              T.generator ω levels25 drive23 h l 0 m (atom25 (start25 j))
                (highSpokes27.leaf k) ≠ 0 := by
  obtain ⟨S,hS,G,J,K,hR,hL,h⟩ := square_example28
  refine ⟨S,hS,G,J,K,hR,hL,fun ω hw => ?_⟩
  obtain ⟨hb,ht,_⟩ := h ω hw
  refine ⟨hb,ht.shared29,fun c r s hr hs hs' => ?_⟩
  have hu := quartet29_sum r (show -2 < s by linarith)
  exact ⟨quartet29_ordered r hs,quartet29_no_square hr hs',
    quartet29_regular c r hs ω,quartet29_no_control c hr hs hs' ω,
    quad29.onStrip c _ hu _,quad29_not_local c _ hu,quartet29_noncommute c hr hs,
    fun u l => ⟨quad29_not_sparse c _ hu ω u l 0 (by decide)
      (quartet29_live hr s 0 (by decide)) (ht.coord c),
      fun m j k hj => ⟨quartet29_entry c r hs ω u l m j k hj,
        quad29_nonzero c _ hu ω u l m j k hj (quartet29_live hr s j hj k) (ht.coord c)⟩⟩⟩

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMMesh.ExamplesMore -/
section

/-! A dyadic block contains m visits with positive sign followed by m
visits of the opposite sign. The same edge is used throughout the block.
The limiting unitary is the identity but the ordered test fails despite
square summability of all the individual coefficients. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {r : ℝ}

def dyad29 (n : ℕ) := 2 ^ Nat.log 2 (n/2+1)
def begin29 (k : ℕ) : ℕ := 2 * 2^k - 2

theorem dyad29_pos (n : ℕ) : 0 < dyad29 n := by unfold dyad29; positivity

theorem dyad29_size (n : ℕ) : n+1 ≤ 4*dyad29 n := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n/2+1)
  rw [pow_succ] at h
  unfold dyad29
  omega

theorem begin29_step (k : ℕ) : begin29 (k+1) = begin29 k + 2*2^k := by
  have h : 0 < (2:ℕ)^k := by positivity
  unfold begin29
  rw [pow_succ]
  omega

theorem begin29_tendsto : Tendsto begin29 atTop atTop := by
  apply tendsto_atTop_mono (f := fun i : ℕ => i) _ tendsto_id
  intro i
  have h : i < (2:ℕ)^i := Nat.lt_two_pow_self
  unfold begin29
  omega

theorem dyad29_block (k i : ℕ) (hi : i < 2*2^k) : dyad29 (begin29 k + i) = 2^k := by
  have h : 0 < (2:ℕ)^k := by positivity
  unfold dyad29 begin29
  congr 1
  apply (Nat.log_eq_iff (Or.inr ⟨by decide,by omega⟩)).mpr
  rw [pow_succ]
  omega

def excursion29 : Mesh29 where
  hub _ := start25 0
  leaf n := highSpokes27.leaf (dyad29 n)
  sep n := highSpokes27.sep (dyad29 n)

def stroke29 (r : ℝ) (m : ℕ) := r / m / highGap27 m

def excursionAmp29 (r : ℝ) (n : ℕ) :=
  if n+2 < 3 * dyad29 n then stroke29 r (dyad29 n) else -stroke29 r (dyad29 n)

theorem excursionAmp29_abs (r : ℝ) (n : ℕ) :
    |excursionAmp29 r n| = |r| / dyad29 n / highGap27 (dyad29 n) := by
  have h : 0 < (dyad29 n:ℝ) := by exact_mod_cast dyad29_pos n
  unfold excursionAmp29 stroke29
  split <;> simp only [abs_neg,abs_div,abs_of_pos (highGap27_pos _),abs_of_pos h]

theorem excursion29_weight (r : ℝ) (n : ℕ) :
    |excursion29.weight levels25 (excursionAmp29 r) n| = |r| / dyad29 n := by
  rw [Mesh29.weight,abs_mul,excursionAmp29_abs]
  simp only [excursion29,highGap27_exact,mul_div_cancel₀ _ (highGap27_pos _).ne']

theorem dyad29_sum : Summable (fun n => 1/(dyad29 n:ℝ)^2) := by
  have ht : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
    simpa only [Real.rpow_two,sq_abs]
      using (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  apply (ht.mul_left 16).of_nonneg_of_le (fun _ => by positivity)
  intro n
  have h : (n:ℝ)+1 ≤ 4*(dyad29 n:ℝ) := by exact_mod_cast dyad29_size n
  have hp : 0 < (dyad29 n:ℝ) := by exact_mod_cast dyad29_pos n
  rw [mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [pow_le_pow_left₀ (by positivity) h 2]

theorem excursionAmp29_sum (r : ℝ) : Summable (fun n => |excursionAmp29 r n|) := by
  apply (dyad29_sum.mul_left |r|).of_nonneg_of_le (fun _ => abs_nonneg _)
  intro n
  have h : 0 < (dyad29 n:ℝ) := by exact_mod_cast dyad29_pos n
  rw [excursionAmp29_abs,div_div,mul_one_div,sq]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ h.le
  exact (le_add_of_nonneg_right zero_le_one).trans (highGap27_lower _)

theorem excursion29_square (r : ℝ) :
    Summable (fun n => (excursion29.weight levels25 (excursionAmp29 r) n)^2) := by
  apply (dyad29_sum.mul_left (|r|^2)).congr
  intro n
  rw [mul_one_div,← div_pow,← excursion29_weight,sq_abs]

theorem excursion29_forward (r : ℝ) (k i : ℕ) (hi : i < 2^k) :
    excursionAmp29 r (begin29 k + i) = stroke29 r (2^k) := by
  have h : 0 < (2:ℕ)^k := by positivity
  rw [excursionAmp29,dyad29_block k i (by omega),if_pos]
  unfold begin29
  omega

theorem excursion29_reverse (r : ℝ) (k i : ℕ) (hi : i < 2^k) :
    excursionAmp29 r (begin29 k + 2^k + i) = -stroke29 r (2^k) := by
  have h : 0 < (2:ℕ)^k := by positivity
  rw [excursionAmp29,add_assoc (begin29 k) _ i,dyad29_block k _ (by omega),if_neg]
  unfold begin29
  omega

theorem excursion29_swing (r : ℝ) (k : ℕ) :
    let A := excursion29.term levels25 (excursionAmp29 r)
    |r| ≤ ‖(∑ n ∈ Finset.range (begin29 k + 2^k), A n) -
      ∑ n ∈ Finset.range (begin29 k), A n‖ := by
  let A := excursion29.term levels25 (excursionAmp29 r)
  have hm : 0 < (2:ℕ)^k := by positivity
  have he (i : ℕ) (hi : i ∈ Finset.range (2^k)) : A (begin29 k+i) = A (begin29 k) := by
    have hi' := Finset.mem_range.mp hi
    have h0 := excursion29_forward r k 0 hm
    rw [add_zero] at h0
    have hh := dyad29_block k 0 (by omega)
    rw [add_zero] at hh
    simp only [A,Mesh29.term,Mesh29.weight,excursion29,excursion29_forward r k i hi',
      h0,dyad29_block k i (by omega),hh]
  dsimp only
  rw [Finset.sum_range_add,add_sub_cancel_left,Finset.sum_congr rfl he,Finset.sum_const,
    Finset.card_range,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_natCast]
  have hb := excursion29.weight_le levels25 (excursionAmp29 r) (begin29 k)
  rw [excursion29_weight,show dyad29 (begin29 k) = 2^k by
    simpa using dyad29_block k 0 (by omega)] at hb
  let m : ℕ := 2^k
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  exact (div_le_iff₀' hp).mp hb

theorem excursion29_not_ordered (hr : r ≠ 0) :
    ¬excursion29.Ordered levels25 (excursionAmp29 r) := by
  intro h
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h _ (abs_pos.mpr hr)
  obtain ⟨k,hk⟩ := (begin29_tendsto.eventually (eventually_ge_atTop N)).exists
  have he := hN (begin29 k + 2^k) (hk.trans (Nat.le_add_right ..)) (begin29 k) hk
  rw [dist_eq_norm] at he
  exact (not_lt_of_ge (excursion29_swing r k)) he


def excursionTrain29 (c : Fin d) (r : ℝ) :=
  excursion29.train c (excursionAmp29 r) (excursionAmp29_sum r)

theorem excursion29_step (c : Fin d) (r : ℝ) (p : Ang25 d) (n : ℕ) (x : Space25) :
    (excursionTrain29 c r).front p (n+1) x =
      turn25 (start25 0) (highSpokes27.leaf (dyad29 n))
        ((ripple25 c (excursionAmp29 r n)).val p)
        ((excursionTrain29 c r).front p n x) := by
  rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
  rfl

theorem excursion29_retrace (c : Fin d) (r : ℝ) (p : Ang25 d) (x : Space25)
    (k i : ℕ) (hi : i ≤ 2^k) :
    (excursionTrain29 c r).front p (begin29 k + 2^k + i) x =
      (excursionTrain29 c r).front p (begin29 k + (2^k-i)) x := by
  induction i with
  | zero => rw [add_zero,Nat.sub_zero]
  | succ i ih =>
    have hm : 0 < (2:ℕ)^k := by positivity
    have hi' : i < 2^k := by omega
    have hj : 2^k-(i+1) < 2^k := by omega
    have hk := dyad29_block k (2^k+i) (by omega)
    rw [← add_assoc] at hk
    have hn := ih (by omega)
    rw [show begin29 k + (2^k-i) = begin29 k + (2^k-(i+1))+1 by omega] at hn
    rw [show begin29 k + 2^k + (i+1) = begin29 k + 2^k + i+1 by omega,
      excursion29_step,hn,excursion29_step c r p (begin29 k + (2^k-(i+1))),
      hk,dyad29_block k _ (by omega),excursion29_reverse r k i hi',
      excursion29_forward r k _ hj,turn25_mul (highSpokes27.sep _)]
    let z := (ripple25 c (stroke29 r (2^k))).val p
    have he : (ripple25 c (-stroke29 r (2^k))).val p = z⁻¹ := by
      simp only [z,ripple25,neg_mul,Circle.exp_neg]
    rw [he,show ((↑(z⁻¹) : ℂ) * (z:ℂ)) = 1 by rw [← Circle.coe_mul,inv_mul_cancel,Circle.coe_one],
      turn25_one]

theorem excursion29_reset (c : Fin d) (r : ℝ) (p : Ang25 d) (x : Space25) (k : ℕ) :
    (excursionTrain29 c r).front p (begin29 k) x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [begin29_step,two_mul,← add_assoc,excursion29_retrace c r p x k _ le_rfl,
      Nat.sub_self,add_zero,ih]

theorem excursion29_top (c : Fin d) (r : ℝ) (p : Ang25 d) :
    (excursionTrain29 c r).top p = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  have h := ((excursionTrain29 c r).front_apply_lim p x).comp begin29_tendsto
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_))
  exact (excursion29_reset c r p x k).symm

end KAMDrift.MatrixNF.TwoAngles

end
end
