import Fourier32.Part01

/- KAMSquare.Main -/
section

/-! Concrete joint selection on the original two-dimensional base.
Every admissible train has the very same internal frequencies. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory Filter Topology

theorem star28_regular_iff {d : ℕ} (S : Spokes27) (a : ℕ → ℝ) (c : Fin d)
    (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (ω : Frequency d) :
    Regular28 (star27 S c u hu) a ω ↔ Square28 S a u :=
  ⟨fun h => (star28_control_iff S a c u hu ω).mp h.1,
    fun h => ⟨star_control28 S a c u hu ω h,star_flat28 S c u hu ω⟩⟩

namespace TwoAngles
section
variable {d : ℕ} (c : Fin d) (ω : Frequency d) {r s β : ℝ} (hr : r ≠ 0)

include hr

theorem powerStar28_regular_iff (hs : -2 < s) :
    Regular28 (powerStar28 c r hs) levels25 ω ↔ 1/2 < s :=
  (star28_regular_iff _ _ _ _ _ _).trans (powerAmp28_square_iff hr s)

theorem plainStar28_regular_iff (hβ : 1 < β) :
    Regular28 (star27 highSpokes27 c (plainAmp28 r β)
      ((plainAmp28_sum_iff hr β).mpr hβ)) levels25 ω ↔ 7/2 < β :=
  (star28_regular_iff _ _ _ _ _ _).trans (plainAmp28_square_iff hr β)

theorem powerStar28_escape (hs : -2 < s) (hs' : s ≤ 1/2)
    (C : ℕ → Ang25 d → Op26)
    (hc : ∀ n, Defect27 ((powerStar28 c r hs).link n) levels25 ω (C n)) (B : Op26) :
    Tendsto (fun n => ‖prefixRem28 (powerStar28 c r hs) C n (crest26 d) B‖) atTop atTop :=
  star28_escape highSpokes27 levels25 c _ (powerAmp28_sum r hs) ω C hc
    (mt (powerAmp28_square_iff hr s).mp (not_lt.mpr hs')) B

omit hr in
theorem midStar28_regular :
    Regular28 (midStar28 c r) levels25 ω :=
  (star28_regular_iff highSpokes27 levels25 c _ (midAmp28_sum r) ω).mpr (midAmp28_square r)

end
variable {ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}

def Witness28 (ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ u : ℝ) (Z : Chart24 2),
    (ω,u) ∈ K ∧ 0 < δ ∧ Free18 (Fin.append ν ω) δ 6 ∧
    (∀ c : Fin 2, ω c ≠ 0) ∧
    ∀ T : Train26 2, Regular28 T levels25 ω → T.OnStrip (1/2) →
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

theorem Witness24.ordered28 (H : Witness24 ω K) : Witness28 ω K := by
  obtain ⟨Ψ,ν,δ,u,Z,hΨ,hu,hd,hf,ht⟩ := H
  refine ⟨Ψ,ν,δ,u,Z,hu,hd,hf,free25_coord hd hf,fun T hg hs => ?_⟩
  have hb : Train26.SameBase Ψ ω := fun p => (hΨ.flow p).base
  refine ⟨hΨ.ordered28 drive_cont27 hg.1.some,T.time_uniform hΨ,fun h hh => ?_⟩
  obtain ⟨hc,hx,hy⟩ := ht h hh
  refine ⟨T.torus (T.hol_of_strip (by norm_num) hs _ T.front_lim) hc,?_,?_⟩
  · intro t p q
    rw [Train26.family,Train26.atlas,← Train26.graph,Train26.intertwine]
    exact T.active _ (hx t p q)
  intro t p q
  dsimp only [Train26.atlas]
  rw [Train26.track _ hb]
  exact hy t p q


theorem Witness28.coord (H : Witness28 ω K) (c : Fin 2) : ω c ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,hc,_⟩ := H
  exact hc c

theorem square_example28 :
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss26 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ ω ∈ S, Ordered28 ω sizes20 (forcing amplitude20) repeats18 (G ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Witness28 ω K ∧
        ∀ (c : Fin 2) (r : ℝ), r ≠ 0 →
          let T := midStar28 c r
          Regular28 T levels25 ω ∧ ¬Nonempty (Control27 T levels25 ω) ∧
          T.OnStrip (1/2) ∧ ¬T.Local ∧
          ∀ (h l : ℝ) (m : Fin 2),
            (∀ n, T.generator ω levels25 drive23 h l 0 m
              (atom25 (start25 0)) (highSpokes27.leaf n) ≠ 0) ∧
            ∀ n, highGap27 n * ‖T.generator ω levels25 drive23 h l 0 m
              (atom25 (start25 0)) (highSpokes27.leaf n)‖ = |r| * |ω c| / (2*((n:ℝ)+1)) := by
  obtain ⟨_,_,_,_,_,S,hS,_,G,J,K,hR,hL,h⟩ := cross_example24
  refine ⟨S,hS,G,J,K,hR,hL.wave.limit,fun ω hw => ?_⟩
  obtain ⟨hb,ht⟩ := h ω hw
  refine ⟨hb.ordered28 (by norm_num) drive_cont27,ht.ordered28,fun c r hr =>
    ⟨midStar28_regular c ω,midStar28_no_control c ω hr,midStar28_onStrip _ _ _,
      midStar28_not_local _ _,fun u l m => ?_⟩⟩
  exact ⟨midStar28_nonzero c ω u l m hr (ht.ordered28.coord c),midStar28_weighted c ω u l m r⟩

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMSquare.Phase -/
section

/-! Pointwise dichotomy. Remove the speed term with a zero-spectrum control,
then read the remaining norm exactly from a rescaled star. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}
variable (S : Spokes27) (a : ℕ → ℝ) (c : Fin d) (u : ℕ → ℝ)
    (hu : Summable fun n => |u n|) (ω : Frequency d)
    (C : ℕ → Ang25 d → Op26)
    (hc : ∀ n, Defect27 ((star27 S c u hu).link n) a ω (C n))

include hc in
theorem star28_static (Z : Control28 (star27 S c u hu) (fun _ => 0) ω) (n : ℕ) :
    Defect27 ((star27 S c u hu).link n) a 0 ((C - Z.C) n) := by
  have h := (hc n).sub_ripple (Z.defect n) (c := c) (u := u n) rfl
  rw [show a - (fun _ : ℕ => (0:ℝ)) = a from sub_zero a,sub_self] at h
  exact h

theorem star28_static_rescale (D : ℕ → Ang25 d → Op26)
    (hd : ∀ n, Defect27 ((star27 S c u hu).link n) a 0 (D n)) (p : Ang25 d)
    (t : ℝ) (hp : (p c : ℂ).im = t) (hv : Summable fun n => |u n * t|)
    (E : ℕ → Ang25 d → Op26)
    (he : ∀ n, Defect27 ((star27 S c (fun n => u n * t) hv).link n) a 0 (E n))
    (s : Finset ℕ) :
    ‖∑ i ∈ s, D i p‖ = ‖∑ i ∈ s, E i (crest26 d)‖ := by
  have h₁ (i) : ((star27 S c u hu).link i).coeff 0 p = 0 := by
    simp [Link25.coeff,star27,ripple25,symbol]
  have h₂ (i) : ((star27 S c (fun n => u n * t) hv).link i).coeff 0 (crest26 d) = 0 := by
    simp [Link25.coeff,star27,ripple25,symbol]
  rw [S.flat_norm28 a c u hu s hd p h₁,
    S.flat_norm28 a c _ hv s he (crest26 d) h₂]
  simp only [Spokes27.weight28,ripple25,crest26,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,
    hp,Real.sin_pi_div_two,mul_one]

include hc

theorem star28_escape_phase (p : Ang25 d) (hp : (p c : ℂ).im ≠ 0)
    (hs : ¬ Square28 S a u) (B : Op26) :
    Tendsto (fun n => ‖prefixRem28 (star27 S c u hu) C n p B‖) atTop atTop := by
  let t := (p c : ℂ).im
  let T := star27 S c u hu
  let Z := (star_flat28 S c u hu ω).some
  let D := C - Z.C
  have hd := star28_static S a c u hu ω C hc Z
  have hv : Summable fun n => |u n * t| := by simpa only [abs_mul] using hu.mul_right |t|
  let W := star27 S c (fun n => u n * t) hv
  choose E he _ _ using fun i => defect27_exists (W.link i) a 0
    |a (start25 0)-a (S.leaf i)| (abs_nonneg _)
    (show Gap27 (W.link i).mask a |a (start25 0)-a (S.leaf i)| from le_rfl)
    (ripple27_rate c (u i * t) 0).1
  have hh := star28_static_rescale S a c u hu D hd p t rfl hv E he
  have hi (i : ℕ) : ‖D i p‖ = ‖E i (crest26 d)‖ := by
    simpa only [Finset.sum_singleton] using hh {i}
  have ho (s : Finset ℕ) : ‖∑ i ∈ s, D i p‖^2 = ∑ i ∈ s, ‖D i p‖^2 := by
    simp only [hh,hi,star28_sum_crest_norm S a c _ hv 0 E he s]
  have hn : ¬Summable (fun i => ‖D i p‖^2) := by
    simp only [hi,star28_crest_square_iff S a c _ hv 0 he]
    exact fun h => hs (square28_unscale S a u hp h)
  have hD := T.escape28 D p ho hn B
  have hZ := (Z.drift_uniform.tendsto_at p).norm
  rw [tendsto_atTop]
  intro b
  let r := ‖Z.total p‖ + 1
  filter_upwards [hD.eventually (eventually_ge_atTop (b+r)),
    hZ.eventually (gt_mem_nhds (lt_add_one _))] with n hd' hz
  have heq : partial28 (routed28 T D) n p = partial28 (routed28 T C) n p - Z.drift n p := by
    unfold partial28 Control28.drift
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change T.wrap28 p i (C i p - Z.C i p) = T.wrap28 p i (C i p) - T.wrap28 p i (Z.C i p)
    simp only [Train26.wrap28,sub_mul,mul_sub]
  rw [T.prefix28_norm,heq,← add_sub_assoc] at hd'
  rw [Train26.prefix28_norm]
  exact le_of_add_le_add_right ((hd'.trans (norm_sub_le _ _)).trans (add_le_add le_rfl hz.le))

theorem star28_phase_prefix_iff (p : Ang25 d) (B : Op26) :
    (∃ R, Tendsto (fun n => prefixRem28 (star27 S c u hu) C n p B) atTop (𝓝 R)) ↔
    (p c : ℂ).im = 0 ∨ Square28 S a u := by
  constructor
  · rintro ⟨R,hR⟩
    by_cases hp : (p c : ℂ).im = 0
    · exact Or.inl hp
    right
    by_contra hn
    have h := star28_escape_phase S a c u hu ω C hc p hp hn B
    obtain ⟨n,h₁,h₂⟩ := ((hR.norm.eventually (gt_mem_nhds (lt_add_one _))).and
      (h.eventually (eventually_ge_atTop (‖R‖ + 1)))).exists
    exact (not_le_of_gt h₁) h₂
  rintro (hp|hs)
  · let T := star27 S c u hu
    let Z := (star_flat28 S c u hu ω).some
    have hd := star28_static S a c u hu ω C hc Z
    have h₀ (i) : (T.link i).coeff 0 p = 0 := by
      simp [T,Link25.coeff,star27,ripple25,symbol]
    have eq (i : ℕ) : C i p = Z.C i p := by
      have hx := S.flat_norm28 a c u hu {i} hd p h₀
      simp [Spokes27.weight28,ripple25,hp] at hx
      exact sub_eq_zero.mp hx
    refine ⟨_, ((Z.prefix_uniform B).tendsto_at p).congr' (Eventually.of_forall fun n => ?_)⟩
    simp only [prefixRem28,partial28,routed28,eq]
  obtain ⟨R,hR⟩ := (star28_prefix_iff S a c u hu ω C hc B).mpr hs
  exact ⟨R p,hR.tendsto_at p⟩

end KAMDrift.MatrixNF

end
end

/- KAMSquare.Quantitative -/
section

/-! Quantitative error in the physical frame and variation in the weighted
square metric. The train is fixed, but spectrum, frequency and input vary. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a b : ℕ → ℝ} {ω ν : Frequency d}

private theorem contract28 {A : Op26} (h : ∀ x, ‖A x‖ = ‖x‖) : ‖A‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [h,one_mul]

private theorem sandwich28 {A B U V D E : Op26} {r s m : ℝ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    (hL : ‖A - U‖ ≤ r) (hR : ‖B - V‖ ≤ r)
    (hE : ‖E‖ ≤ m) (hD : ‖D - E‖ ≤ s) :
    ‖A * (D * B) - U * (E * V)‖ ≤ 2 * m * r + s := by
  have he : A * (D * B) - U * (E * V) =
      (A - U) * (E * B) + U * (E * (B - V)) + A * ((D - E) * B) := by
    simp only [mul_sub, sub_mul]
    abel
  rw [he]
  refine (norm_add_le_of_le (norm_add_le_of_le
    (norm_mul_le_of_le hL (norm_mul_le_of_le hE hB))
    (norm_mul_le_of_le hU (norm_mul_le_of_le hE hR)))
    (norm_mul_le_of_le hA (norm_mul_le_of_le hD hB))).trans_eq ?_
  ring

theorem Control28.truncation_tail (H : Control28 T a ω) (n : ℕ) (p : Ang25 d) (S : Op26) :
    ‖H.truncation n p S - H.remainder p S‖ ≤
      2 * (‖S‖ + ‖H.total p‖) * (∑' j, T.cost (n+j)) + ‖H.total p - H.drift n p‖ := by
  refine sandwich28 (D := S + H.drift n p)
    (T.front28_le p n) (T.back28_le p n) (contract28 (T.top_norm p))
    (T.front_tail p n) (T.back_tail p n) (norm_add_le S (H.total p)) ?_
  rw [add_sub_add_left_eq_sub,norm_sub_rev]

theorem Control28.rem_close (H : Control28 T a ω) (p : Ang25 d) (S : Op26) :
    ‖H.remainder p S - S‖ ≤ 2 * ‖S‖ * (∑' i, T.cost i) + ‖H.total p‖ := by
  have h := sandwich28 (contract28 (T.top_norm p)) (contract28 (T.bottom_norm p))
    (contract28 (A := 1) (fun _ => rfl)) (T.top_close p) (T.bottom_close p)
    le_rfl (show ‖S + H.total p - S‖ ≤ ‖H.total p‖ by rw [add_sub_cancel_left])
  rw [mul_one,one_mul] at h
  exact h

theorem Control28.truncation_uniform (H : Control28 T a ω) {X : Type*} (p : X → Ang25 d)
    (S : X → Op26) {M : ℝ} (hS : ∀ x, ‖S x‖ ≤ M) :
    TendstoUniformly (fun n x => H.truncation n (p x) (S x))
      (fun x => H.remainder (p x) (S x)) atTop := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn H.total_cont.continuousOn
  have h := T.tail_zero.const_mul (2 * (M + B))
  rw [mul_zero] at h
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [h.eventually (gt_mem_nhds (half_pos hε)),
    (Metric.tendstoUniformly_iff.mp H.drift_uniform) _ (half_pos hε)] with n hn he x
  rw [dist_comm,dist_eq_norm]
  have h₀ := he (p x)
  rw [dist_eq_norm] at h₀
  apply (H.truncation_tail n (p x) (S x)).trans_lt
  apply lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add (hS x) (hB (p x) (Set.mem_univ _))) (by norm_num))
    (tsum_nonneg fun j => T.cost_nn (n+j))) le_rfl)
  exact (add_lt_add hn h₀).trans_eq (add_halves ε)

variable (S : Spokes27) (c : Fin d) (u : ℕ → ℝ) (hu : Summable fun i => |u i|)
    (H : Control28 (star27 S c u hu) a ω) (K : Control28 (star27 S c u hu) b ν)

def star28_sub : Control28 (star27 S c u hu) (a-b) (ω-ν) where
  C := H.C - K.C
  cont i := (H.cont i).sub (K.cont i)
  defect i := (H.defect i).sub_ripple (K.defect i) (c := c) (u := u i) rfl
  bare := by
    intro ε he
    obtain ⟨N,hN⟩ := H.bare _ (half_pos he)
    obtain ⟨M,hM⟩ := K.bare _ (half_pos he)
    refine ⟨max N M, fun n hn m hm p => ?_⟩
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    exact (norm_sub_le _ _).trans ((add_le_add (hN n (le_trans (le_max_left ..) hn) m hm p)
      (hM n (le_trans (le_max_right ..) hn) m hm p)).trans_eq (add_halves ε))

theorem star28_total_sub (p : Ang25 d) :
    (star28_sub S c u hu H K).total p = H.total p - K.total p := by
  apply tendsto_nhds_unique ((star28_sub S c u hu H K).drift_uniform.tendsto_at p)
  have ht := (H.drift_uniform.tendsto_at p).sub (K.drift_uniform.tendsto_at p)
  apply ht.congr'
  filter_upwards with n
  dsimp only [Control28.drift]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let T := star27 S c u hu
  change T.wrap28 p i (H.C i p) - T.wrap28 p i (K.C i p) = T.wrap28 p i (H.C i p - K.C i p)
  simp only [Train26.wrap28,sub_mul,mul_sub]

theorem star28_rem_diff (p : Ang25 d) (A B : Op26) :
    ‖H.remainder p A - K.remainder p B‖ ≤ ‖A-B‖ +
      (1 + ∑' i, (star27 S c u hu).variation28 i) *
      (Real.sqrt (∑' i, (|(a-b) (start25 0) - (a-b) (S.leaf i)| * |u i|)^2)/2 +
        (∑' i, |u i|) * ‖ω-ν‖) := by
  have ht := star28_error S (a-b) c u hu (ω-ν) (star28_sub S c u hu H K) p 0
  rw [Control28.drift_zero,sub_zero,star28_total_sub] at ht
  simp only [tail28,Finset.range_zero,Finset.sum_empty,sub_zero] at ht
  let T := star27 S c u hu
  have hb := norm_add_le_of_le (le_refl ‖A-B‖) ht
  rw [← add_sub_add_comm] at hb
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hb) fun x => ?_
  simp only [sub_apply,Control28.remainder,ContinuousLinearMap.comp_apply,← map_sub,
    Train26.top_norm]
  exact (((A + H.total p) - (B + K.total p)).le_of_opNorm_le hb (T.bottom p x)).trans_eq
    (by rw [T.bottom_norm])

end KAMDrift.MatrixNF

end
end

/- KAMSquare.Variation -/
section

/-! Bounds on the same physical Hilbert space for two different spectra
and frequencies. The choices of controls can be completely independent. -/
noncomputable section
namespace KAMDrift.MatrixNF.Control28
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a b : ℕ → ℝ} {ω ν : Frequency d}
    (H : Control28 T a ω) (K : Control28 T b ν)

theorem rem_diff (p : Ang25 d) (S S' : Op26) {v : ℕ → ℝ}
    (hv : Summable v) (h : ∀ n, ‖H.C n p - K.C n p‖ ≤ v n) :
    ‖H.remainder p S - K.remainder p S'‖ ≤ ‖S-S'‖ + ∑' n, v n := by
  have ht : ‖H.total p - K.total p‖ ≤ ∑' n, v n := by
    have hl := ((H.drift_uniform.tendsto_at p).sub (K.drift_uniform.tendsto_at p)).norm
    apply le_of_tendsto hl
    filter_upwards with n
    change ‖H.drift n p - K.drift n p‖ ≤ _
    rw [drift,drift,← Finset.sum_sub_distrib]
    have v₀ (i : ℕ) := (norm_nonneg _).trans (h i)
    apply (norm_sum_le _ _).trans
    apply le_trans _ (hv.sum_le_tsum (Finset.range n) (fun i _ => v₀ i))
    apply Finset.sum_le_sum
    intro i _
    have e : H.increment i p - K.increment i p = T.wrap28 p i (H.C i p - K.C i p) := by
      change T.wrap28 p i (H.C i p) - T.wrap28 p i (K.C i p) = _
      rw [Train26.wrap28,Train26.wrap28,Train26.wrap28,sub_mul,mul_sub]
    rw [e]
    exact (T.wrap28_le _ _ _).trans (h i)
  have hb : ‖(S + H.total p) - (S' + K.total p)‖ ≤ ‖S-S'‖ + ∑' n, v n := by
    rw [add_sub_add_comm]
    exact norm_add_le_of_le le_rfl ht
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hb) fun x => ?_
  simp only [sub_apply,remainder,ContinuousLinearMap.comp_apply,← map_sub,T.top_norm]
  exact (((S + H.total p) - (S' + K.total p)).le_of_opNorm_le hb (T.bottom p x)).trans_eq
    (by rw [T.bottom_norm])

theorem rem_gap_lip (p : Ang25 d) (S S' : Op26) (c : ℕ → Fin d) (u : ℕ → ℝ)
    (hp : ∀ n, (T.link n).phase = ripple25 (c n) (u n)) (hu : Summable fun n => |u n|)
    (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) (hgap : ∀ n, Gap27 (T.link n).mask (a-b) (g n))
    (hs : Summable fun n => g n / 2 * |u n|) :
    ‖H.remainder p S - K.remainder p S'‖ ≤
      ‖S-S'‖ + ((∑' n, g n / 2 * |u n|) + (∑' n, |u n|) * ‖ω-ν‖) := by
  rw [← tsum_mul_right, ← hs.tsum_add (hu.mul_right ‖ω-ν‖)]
  refine H.rem_diff K p S S' (hs.add (hu.mul_right ‖ω-ν‖)) fun n => ?_
  apply ((H.defect n).diff_bound (K.defect n) (hp n) (hg n) (hgap n) p).trans
  rw [hp n]
  exact add_le_add (mul_le_mul_of_nonneg_left (ripple25_small _ _ p)
    (div_nonneg (hg n) zero_le_two)) le_rfl

theorem rem_lip (K' : Control28 T a ν) (p : Ang25 d) (S S' : Op26)
    (c : ℕ → Fin d) (u : ℕ → ℝ) (hp : ∀ n, (T.link n).phase = ripple25 (c n) (u n))
    (hu : Summable fun n => |u n|) :
    ‖H.remainder p S - K'.remainder p S'‖ ≤ ‖S-S'‖ + (∑' n, |u n|) * ‖ω-ν‖ := by
  have hg (n : ℕ) : Gap27 (T.link n).mask (a-a) 0 := by
    cases (T.link n).mask <;> simp [Gap27]
  simpa only [zero_div,zero_mul,tsum_zero,zero_add] using
    H.rem_gap_lip K' p S S' c u hp hu (fun _ => 0) (fun _ => le_rfl) hg
      (by simp)

end KAMDrift.MatrixNF.Control28
end

/-! Frequency variation for the KAM input, after arbitrary relabelling. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {T : Train26 d} {ω ν : Frequency d}
  {ρ M r : ℝ} {Ω : Set (Frequency d)} {A : Frequency d → ℕ → ℝ}
  {F : Frequency d → MatrixData d}

theorem Seed19.rem_lip28 (h : Seed19 Ω A F ρ M r) (hr : 0 < ρ)
    (hw : ω ∈ Ω) (hv : ν ∈ Ω) (φ : ℕ → ℕ)
    (H : Control28 T (A ω ∘ φ) ω) (K : Control28 T (A ν ∘ φ) ν)
    (c : ℕ → Fin d) (u : ℕ → ℝ) (hp : ∀ n, (T.link n).phase = ripple25 (c n) (u n))
    (hu : Summable fun n => |u n|) (B : Fin 2 → Op26) (b : Frequency d) (m : Fin 2) :
    ‖H.remainder (base25 b) (boundedPart25 (synth (twin23 ∘ F ω)) B b m) -
      K.remainder (base25 b) (boundedPart25 (synth (twin23 ∘ F ν)) B b m)‖ ≤
      (2*r + 9/8 * (∑' n, |u n|)) * ‖ω-ν‖ := by
  let g := 1/4 * ‖ω-ν‖
  have hg : 0 ≤ g := by unfold g; positivity
  let a := (A ω ∘ φ) - (A ν ∘ φ)
  have hdiff (i j : ℕ) : |a i - a j| ≤ g :=
    (abs_sub _ _).trans ((add_le_add (h.slow ω hw ν hv (φ i)) (h.slow ω hw ν hv (φ j))).trans_eq
      (by unfold g; ring))
  have hgap (n : ℕ) : Gap27 (T.link n).mask a g := by
    cases (T.link n).mask with
    | pair i j _ => exact hdiff i j
    | bank f _ => exact fun k => hdiff k (f k)
  apply (H.rem_gap_lip K _ _ _ c u hp hu (fun _ => g) (fun _ => hg) hgap (hu.mul_left (g/2))).trans
  apply (add_le_add (h.variation27 hr hw hv B b m) le_rfl).trans_eq
  rw [tsum_mul_left]
  unfold g
  ring

end KAMDrift.MatrixNF

end
end

/- KAMSquare.Compact -/
section

/-! Arbitrary one-pair layers give a compact correction modulo the original
bounded input. Finite defect ranks and norm convergence suffice. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped InnerProductSpace
variable {d : ℕ}

variable {T : Train26 d} {L : Link25 d} {a : ℕ → ℝ} {ω : Frequency d}
    {C : Ang25 d → Op26}

theorem Defect27.pair_rank28 (hc : Defect27 L a ω C) {i j : ℕ} {h : i ≠ j}
    (hm : L.mask = Mask25.pair i j h) (p : Ang25 d) :
    RankBound26 (C p) 2 := by
  let v : Fin 2 → Space25 := ![atom25 i,atom25 j]
  let W := Submodule.span ℂ (Set.range v)
  refine ⟨W,FiniteDimensional.span_of_finite ℂ (Set.finite_range v),?_,fun x => ?_⟩
  · exact (finrank_range_le_card (R:=ℂ) v).trans (Fintype.card_fin 2).le
  have hi : atom25 i ∈ W := Submodule.subset_span ⟨0,rfl⟩
  have hj : atom25 j ∈ W := Submodule.subset_span ⟨1,rfl⟩
  have he : C p x = C p x i • atom25 i + C p x j • atom25 j := by
    apply lp.ext
    funext k
    simp only [lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,atom25]
    by_cases hk : k = i
    · rw [hk,lp.single_apply_self,lp.single_apply_ne _ _ _ h,mul_one,mul_zero,add_zero]
    by_cases hk' : k = j
    · rw [hk',lp.single_apply_self,lp.single_apply_ne _ _ _ h.symm,mul_one,mul_zero,zero_add]
    rw [lp.single_apply_ne _ _ _ hk,lp.single_apply_ne _ _ _ hk',mul_zero,mul_zero,zero_add]
    have hd := hc p x k
    rw [Link25.act,hm,Mask25.turn,Mask25.push,push25,beam25_off hk hk',mul_zero,add_zero,
      free27,free27,turn25_off hk hk'] at hd
    exact add_left_cancel (hd.symm.trans (add_zero _).symm)
  rw [he]
  exact W.add_mem (W.smul_mem _ hi) (W.smul_mem _ hj)

namespace Control28
variable (H : Control28 T a ω) (hs : T.Singles)

include hs

theorem defect_compact (n : ℕ) (p : Ang25 d) : IsCompactOperator (H.C n p) := by
  obtain ⟨_,_,_,hm⟩ := hs n
  exact ((H.defect n).pair_rank28 hm p).compact

theorem drift_compact (n : ℕ) (p : Ang25 d) : IsCompactOperator (H.drift n p) := by
  apply (compactOperator (RingHom.id ℂ) Space25 Space25).sum_mem
  intro i _
  exact ((H.defect_compact hs i p).comp_clm (T.front p i)).clm_comp (T.back p (i+1))

theorem total_compact (p : Ang25 d) : IsCompactOperator (H.total p) :=
  isCompactOperator_of_tendsto (H.drift_uniform.tendsto_at p)
    (Eventually.of_forall fun n => H.drift_compact hs n p)

theorem rem_sub_compact (p : Ang25 d) (A : Op26) : IsCompactOperator (H.remainder p A - A : Op26) := by
  have he : H.remainder p A - A = (T.top p - 1).comp (A.comp (T.bottom p)) +
      A.comp (T.bottom p - 1) + (T.top p).comp ((H.total p).comp (T.bottom p)) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [sub_apply,add_apply,one_apply_eq_self,ContinuousLinearMap.comp_apply,
      remainder,map_add,map_sub]
    abel
  rw [he]
  exact (((hs.top_compact p).comp_clm (A.comp (T.bottom p))).add
    ((hs.bottom_compact p).clm_comp A)).add
      (((H.total_compact hs p).comp_clm (T.bottom p)).clm_comp (T.top p))

theorem rem_compact_iff (p : Ang25 d) (A : Op26) :
    IsCompactOperator (H.remainder p A) ↔ IsCompactOperator A := by
  have hc := H.rem_sub_compact hs p A
  constructor
  · intro hr
    have h : IsCompactOperator (H.remainder p A - (H.remainder p A - A) : Op26) := hr.sub hc
    rwa [sub_sub_cancel] at h
  intro ha
  have h : IsCompactOperator (H.remainder p A - A + A : Op26) := hc.add ha
  rwa [sub_add_cancel] at h

end Control28

theorem star28_singles (S : Spokes27) (c : Fin d) (u : ℕ → ℝ)
    (hu : Summable fun n => |u n|) : (star27 S c u hu).Singles :=
  fun n => ⟨start25 0,S.leaf n,S.sep n,rfl⟩

end KAMDrift.MatrixNF

end
end

/- KAMSquare.Unconditional -/
section

/-! Uniform convergence over arbitrary finite subsets for a *fixed* train.
The partial products defining each routed summand retain their original order. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {C : ℕ → Ang25 d → Op26}

/-- Uniform Cauchy criterion for the net of finite sums. -/
def Unconditional28 (C : ℕ → Ang25 d → Op26) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset ℕ, ∀ t, Disjoint t s → ∀ p, ‖∑ i ∈ t, C i p‖ < ε

theorem Unconditional28.uniform (h : Unconditional28 C) (hb : Bare28 C) :
    TendstoUniformly (fun (t : Finset ℕ) p => ∑ i ∈ t, C i p) (sum28 C) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  obtain ⟨s,hs⟩ := h (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop s] with t ht p
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  apply le_of_tendsto (((hb.tendsto p).sub
    (tendsto_const_nhds (x := ∑ i ∈ t, C i p))).norm)
  filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop t)] with n hn
  have heq : (∑ i ∈ Finset.range n \ t, C i p) = partial28 C n p - ∑ i ∈ t, C i p :=
    eq_sub_iff_add_eq.mpr (Finset.sum_sdiff hn)
  rw [← heq]
  exact (hs _ (Finset.sdiff_disjoint.mono_right ht) p).le

/-- Mask out terms before applying summation by parts. -/
theorem Unconditional28.routed (h : Unconditional28 C) (T : Train26 d) :
    Unconditional28 (routed28 T C) := by
  intro ε he
  let M := 1 + ∑' j, T.variation28 j
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg T.var28_nn)
  obtain ⟨s,hs⟩ := h (ε/2/M) (div_pos (half_pos he) hM)
  refine ⟨s,fun t ht p => ?_⟩
  obtain ⟨m,hm⟩ := (tendsto_finset_range.eventually (eventually_ge_atTop t)).exists
  let D (i : ℕ) := if i ∈ t then C i p else 0
  have hsub (j : ℕ) : (Finset.Ico 0 j).filter (fun i => i ∈ t) ⊆ t :=
    fun _ hi => (Finset.mem_filter.mp hi).2
  have hD (j : ℕ) (_ : 0 ≤ j) (_ : j ≤ m) :
      ‖∑ i ∈ Finset.Ico 0 j, D i‖ ≤ ε/2/M := by
    unfold D
    rw [← Finset.sum_filter]
    exact (hs _ (ht.mono_left (hsub j)) p).le
  have hf : (Finset.Ico 0 m).filter (fun i => i ∈ t) = t := by
    apply Finset.Subset.antisymm (hsub m)
    intro i hi
    exact Finset.mem_filter.mpr ⟨by rw [Nat.Ico_zero_eq_range]; exact hm hi,hi⟩
  have hw (i : ℕ) : T.wrap28 p i (D i) = if i ∈ t then routed28 T C i p else 0 := by
    by_cases hi : i ∈ t
    · simp only [D,hi,if_true,routed28]
    simp only [D,hi,if_false,Train26.wrap28,zero_mul,mul_zero]
  have hA := T.abel28 p D (Nat.zero_le m) hD
  simp only [hw,← Finset.sum_filter,hf] at hA
  apply hA.trans_lt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ))
    (T.var28_sum.sum_le_tsum _ (fun i _ => T.var28_nn i))) (div_pos (half_pos he) hM).le)
  exact (mul_div_cancel₀ (ε/2) hM.ne').trans_lt (half_lt_self he)

variable (S : Spokes27) (a : ℕ → ℝ) (c : Fin d)
    (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (ω : Frequency d)

theorem star28_unconditional
    (hc : ∀ n, Defect27 ((star27 S c u hu).link n) a ω (C n))
    (h : Square28 S a u) : Unconditional28 C := by
  intro ε he
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp h (ε^2) (pow_pos he 2)
  obtain ⟨r,hr⟩ := summable_iff_vanishing_norm.mp (hu.mul_right ‖ω‖) (ε/2) (half_pos he)
  refine ⟨s ∪ r,fun t ht p => ?_⟩
  have hs' := hs t (ht.mono_right Finset.subset_union_left)
  have hr' := hr t (ht.mono_right Finset.subset_union_right)
  rw [← Finset.sum_mul,Real.norm_eq_abs] at hr'
  rw [Real.norm_eq_abs] at hs'
  have hsq := Real.sqrt_le_sqrt ((le_abs_self _).trans hs'.le)
  rw [Real.sqrt_sq he.le] at hsq
  apply (star28_sum_le S a c u hu ω C hc t p).trans_lt
  exact (add_lt_add_of_le_of_lt (div_le_div_of_nonneg_right hsq zero_le_two)
    ((le_abs_self _).trans_lt hr')).trans_eq (add_halves ε)

variable (H : Control28 (star27 S c u hu) a ω)

theorem star28_uniform_finset (h : Square28 S a u) :
    TendstoUniformly (fun (t : Finset ℕ) p => ∑ i ∈ t, H.increment i p) H.total atTop :=
  ((star28_unconditional S a c u hu ω H.defect h).routed _).uniform H.increment_bare

theorem star28_hasSum (h : Square28 S a u) (p : Ang25 d) :
    HasSum (fun i => H.increment i p) (H.total p) :=
  (star28_uniform_finset S a c u hu ω H h).tendsto_at p

end KAMDrift.MatrixNF

end
end

/- KAMSquare.Hub -/
section

/-! Divergence on a fixed input, without choosing a new extremizing
vector at each finite stage. This argument is independent of the Abel
lower bound. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {ω : Frequency d}

theorem diagonal28_escape {x : Space25} {X Y : ℕ → Space25}
    (hx : Tendsto X atTop (𝓝 x)) (hy : ∀ n k, Y n k = free27 a (X n) k)
    (h : ¬InDom27 a x) : Tendsto (fun n => ‖Y n‖) atTop atTop := by
  have hs : ¬Summable (fun k => ‖free27 a x k‖ ^ 2) := by
    intro hh
    have he : Memℓp (E := fun _ : ℕ => ℂ) (free27 a x) 2 := by
      apply (memℓp_gen_iff (by norm_num : 0 < (2:ENNReal).toReal)).mpr
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hh
    exact h ⟨⟨free27 a x,he⟩,fun k => rfl⟩
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun k => sq_nonneg ‖free27 a x k‖)).mp hs
  rw [tendsto_atTop]
  intro b
  obtain ⟨m,hm⟩ := (ht.eventually (eventually_gt_atTop (b^2))).exists
  have hu : Tendsto (fun n => ∑ k ∈ Finset.range m, ‖Y n k‖^2) atTop
      (𝓝 (∑ k ∈ Finset.range m, ‖free27 a x k‖^2)) := by
    apply tendsto_finsetSum
    intro i _
    simp only [hy,free27]
    exact (((((lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i).continuous.continuousAt.tendsto).comp hx
      ).const_mul (-symbol (a i))).norm.pow 2)
  filter_upwards [hu.eventually (lt_mem_nhds hm)] with n hn
  have hb := lp.sum_rpow_le_norm_rpow (by norm_num) (Y n) (Finset.range m)
  norm_num at hb
  exact le_of_sq_le_sq (hn.le.trans hb) (norm_nonneg _)

theorem diagonal28_raw (C : ℕ → Ang25 d → Op26)
    (hc : ∀ n, Defect27 (T.link n) a ω (C n)) (Z : Control28 T (fun _ => 0) ω)
    (n : ℕ) (p : Ang25 d) (B : Op26) (y w : Space25)
    (hw : ∀ k, w k = free27 a y k) (k : ℕ) :
    free27 a (T.back p n y) k =
      T.back p n (w - prefixRem28 T Z.C n p B y + prefixRem28 T C n p B y) k := by
  let x := T.back p n y
  let V := partial28 (routed28 T C) n p
  have he : T.jet ω p x (fun k => free27 a x k + (T.back p n 0 - V x : Space25) k) n =
      fun k => free27 a y k + (0 : Space25) k := by
    unfold x V
    rw [jet_raw28 C hc,sub_add_cancel,T.front_back,T.front_back]
  have hz := Z.jet_inv n p y w
  simp only [zero_free27,zero_add,hw] at hz
  simp only [lp.coeFn_zero,Pi.zero_apply,add_zero,map_zero,zero_sub,lp.coeFn_neg,Pi.neg_apply] at he
  have eq := congrFun (T.jet_injective27 ω p x n (he.trans hz.symm)) k
  have hz' : T.back p n (prefixRem28 T Z.C n p B y) = B x + Z.drift n p x :=
    T.back_front p n _
  have he' : T.back p n (prefixRem28 T C n p B y) = B x + V x := T.back_front p n _
  rw [map_add,map_sub,hz',he',lp.coeFn_add,Pi.add_apply,lp.coeFn_sub,Pi.sub_apply,
    lp.coeFn_add,Pi.add_apply,lp.coeFn_add,Pi.add_apply]
  change free27 a x k = _
  rw [lp.coeFn_sub,Pi.sub_apply] at eq
  linear_combination eq

theorem vector28_escape (C : ℕ → Ang25 d → Op26)
    (hc : ∀ n, Defect27 (T.link n) a ω (C n)) (Z : Control28 T (fun _ => 0) ω)
    (p : Ang25 d) (B : Op26) (y : Space25) (hy : InDom27 a y)
    (hx : ¬InDom27 a (T.bottom p y)) :
    Tendsto (fun n => ‖prefixRem28 T C n p B y‖) atTop atTop := by
  obtain ⟨w,hw⟩ := hy
  have hh := diagonal28_escape (op26_tendsto (T.back_lim p) (tendsto_const_nhds (x := y)))
    (Y := fun n => T.back p n (w - prefixRem28 T Z.C n p B y + prefixRem28 T C n p B y))
    (fun n k => (diagonal28_raw C hc Z n p B y w hw k).symm) hx
  have hz := (tendsto_const_nhds (x := w) |>.sub (op26_tendsto
    ((Z.prefix_uniform B).tendsto_at p) (tendsto_const_nhds (x := y)))).norm
  rw [tendsto_atTop]
  intro b
  let r := ‖w - Z.remainder p B y‖ + 1
  filter_upwards [hh.eventually (eventually_ge_atTop (r+b)),
    hz.eventually (gt_mem_nhds (lt_add_one _))] with n he hn
  rw [T.back_norm] at he
  exact le_of_add_le_add_left ((he.trans (norm_add_le _ _)).trans (add_le_add hn.le le_rfl))

variable (S : Spokes27) (a : ℕ → ℝ) (c : Fin d) (u : ℕ → ℝ)
    (hu : Summable fun n => |u n|) (ω : Frequency d) (C : ℕ → Ang25 d → Op26)
    (hc : ∀ n, Defect27 ((star27 S c u hu).link n) a ω (C n))

include hc

theorem star28_hub_escape (p : Ang25 d) (hp : (p c : ℂ).im ≠ 0)
    (hs : ¬Square28 S a u) (B : Op26) :
    Tendsto (fun n => ‖prefixRem28 (star27 S c u hu) C n p B (atom25 (start25 0))‖)
      atTop atTop :=
  vector28_escape C hc (star_flat28 S c u hu ω).some p B _ (hub_atom28 a)
    (mt (star28_inverse_test S a c u hu p hp).mp hs)

theorem star28_hub_iff (p : Ang25 d) (B : Op26) :
    (∃ y, Tendsto (fun n => prefixRem28 (star27 S c u hu) C n p B (atom25 (start25 0)))
      atTop (𝓝 y)) ↔ (p c : ℂ).im = 0 ∨ Square28 S a u := by
  constructor
  · rintro ⟨y,hy⟩
    by_cases hp : (p c : ℂ).im = 0
    · exact Or.inl hp
    right
    by_contra hn
    have h := star28_hub_escape S a c u hu ω C hc p hp hn B
    obtain ⟨n,h₁,h₂⟩ := ((hy.norm.eventually (gt_mem_nhds (lt_add_one _))).and
      (h.eventually (eventually_ge_atTop (‖y‖ + 1)))).exists
    exact (not_le_of_gt h₁) h₂
  intro h
  obtain ⟨R,hR⟩ := (star28_phase_prefix_iff S a c u hu ω C hc p B).mpr h
  exact ⟨_,op26_tendsto hR (tendsto_const_nhds (x := atom25 (start25 0)))⟩

end KAMDrift.MatrixNF

end
end

/- KAMSquare.Critical -/
section

/-! No controls assumed. The static and dynamic tests use the very same
physical truncations. At the critical power the layer defects themselves
even vanish uniformly while their transported partial sums escape. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

theorem star28_defects (S : Spokes27) (a : ℕ → ℝ) (c : Fin d)
    (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (ω : Frequency d) :
    ∃ C : ℕ → Ang25 d → Op26, (∀ n, Continuous (C n)) ∧
      (∀ n, Defect27 ((star27 S c u hu).link n) a ω (C n)) ∧
      ∀ n p, ‖C n p‖ ≤ |a (start25 0) - a (S.leaf n)| * |u n| / 2 + |u n| * ‖ω‖ := by
  let T := star27 S c u hu
  let g (i) := |a (start25 0)-a (S.leaf i)|
  choose C hc ht hb using fun i => defect27_exists (T.link i) a ω (g i) (abs_nonneg _)
    (show Gap27 (T.link i).mask a (g i) from le_rfl) (ripple27_rate c (u i) ω).1
  refine ⟨C, ht, hc, fun n p => (hb n p).trans (add_le_add ?_ ((ripple27_rate c (u n) ω).2 p))⟩
  apply (mul_le_mul_of_nonneg_left (ripple25_small c (u n) p)
    (div_nonneg (show 0 ≤ g n from abs_nonneg _) zero_le_two)).trans_eq
  unfold g
  ring

theorem star28_dichotomy (S : Spokes27) (a : ℕ → ℝ) (c : Fin d)
    (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (ω : Frequency d) :
    let T := star27 S c u hu
    ∃ C : ℕ → Ang25 d → Op26, (∀ n, Continuous (C n)) ∧
      (∀ n, Defect27 (T.link n) a ω (C n)) ∧
      ∀ p : Ang25 d, ∀ B : Op26,
      ((∀ x, InDom27 a x → InDom27 a (T.top p x)) ↔
        InDom27 a (T.bottom p (atom25 (start25 0)))) ∧
      (InDom27 a (T.bottom p (atom25 (start25 0))) ↔
        (∃ R, Tendsto (fun n => prefixRem28 T C n p B) atTop (𝓝 R))) ∧
      ((∃ R, Tendsto (fun n => prefixRem28 T C n p B) atTop (𝓝 R)) ↔
        (p c : ℂ).im = 0 ∨ Square28 S a u) ∧
      ((∃ y, Tendsto (fun n => prefixRem28 T C n p B (atom25 (start25 0))) atTop (𝓝 y)) ↔
        (p c : ℂ).im = 0 ∨ Square28 S a u) ∧
      ((p c : ℂ).im ≠ 0 → ¬Square28 S a u →
        Tendsto (fun n => ‖prefixRem28 T C n p B‖) atTop atTop ∧
        Tendsto (fun n => ‖prefixRem28 T C n p B (atom25 (start25 0))‖) atTop atTop) := by
  obtain ⟨C,ht,hc,_⟩ := star28_defects S a c u hu ω
  let T := star27 S c u hu
  refine ⟨C,ht,hc,fun p B => ?_⟩
  have hi : InDom27 a (T.bottom p (atom25 (start25 0))) ↔
      (p c : ℂ).im = 0 ∨ Square28 S a u := by
    by_cases hp : (p c : ℂ).im = 0
    · have hh := T.top_bottom p (atom25 (start25 0))
      have hT : T.top p = 1 := star27_flat28 S c u hu p hp
      rw [hT,one_apply_eq_self] at hh
      rw [hh]
      exact iff_of_true (hub_atom28 a) (Or.inl hp)
    rw [or_iff_right hp]
    exact star28_inverse_test S a c u hu p hp
  have hR := star28_phase_prefix_iff S a c u hu ω C hc p B
  exact ⟨(star28_domain_iff S a c u hu p).trans hi.symm,hi.trans hR.symm,hR,
    star28_hub_iff S a c u hu ω C hc p B,fun hp hs =>
    ⟨star28_escape_phase S a c u hu ω C hc p hp hs B,
      star28_hub_escape S a c u hu ω C hc p hp hs B⟩⟩

namespace TwoAngles

theorem powerAmp28_budget (r s : ℝ) :
    (∑' n, |powerAmp28 r s n|) = |r| * ∑' n, |powerAmp28 1 s n| := by
  rw [← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [← abs_mul]
  simp only [powerAmp28,← mul_div_assoc,mul_one]

theorem powerAmp28_vanish (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => highGap27 n * |powerAmp28 r s n|) atTop (𝓝 0) := by
  simp only [powerAmp28_cost]
  have ht : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := by
    rw [tendsto_atTop]
    intro x
    filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop x))] with i hi
    exact hi.trans (le_add_of_nonneg_right zero_le_one)
  exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hs).comp ht)

theorem critical28 (c : Fin d) (ω : Frequency d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧
    let T := powerStar28 c r (by norm_num : (-2:ℝ) < 1/2)
    (∀ ρ, T.OnStrip ρ) ∧ (∀ p, ‖T.top p - 1‖ ≤ δ) ∧
    ∃ C : ℕ → Ang25 d → Op26, (∀ n, Continuous (C n)) ∧
      (∀ n, Defect27 (T.link n) levels25 ω (C n)) ∧
      TendstoUniformly C (fun _ => 0) atTop ∧
      ∀ p : Ang25 d, (p c : ℂ).im ≠ 0 →
        ¬InDom27 levels25 (T.bottom p (atom25 (start25 0))) ∧
        ∀ B, Tendsto (fun n => ‖prefixRem28 T C n p B‖) atTop atTop ∧
          Tendsto (fun n => ‖prefixRem28 T C n p B (atom25 (start25 0))‖) atTop atTop := by
  let L := ∑' n, |powerAmp28 1 (1/2) n|
  have hn : 0 ≤ L := tsum_nonneg fun _ => abs_nonneg _
  let r := δ / (1+L)
  have hr : 0 < r := by unfold r; positivity
  have hs : (-2:ℝ) < 1/2 := by norm_num
  let hu := powerAmp28_sum r hs
  obtain ⟨C,ht,hc,hb⟩ := star28_defects highSpokes27 levels25 c _ hu ω
  have hq : ¬Square28 highSpokes27 levels25 (powerAmp28 r (1/2)) :=
    mt (powerAmp28_square_iff hr.ne' _).mp (lt_irrefl _)
  refine ⟨r,hr,powerStar28_onStrip c r hs,?_,C,ht,hc,?_,fun p hp =>
    ⟨mt (star28_inverse_test highSpokes27 levels25 c _ hu p hp).mp hq,
      fun B => ⟨star28_escape_phase highSpokes27 levels25 c _ hu ω C hc p hp hq B,
        star28_hub_escape highSpokes27 levels25 c _ hu ω C hc p hp hq B⟩⟩⟩
  · intro p
    apply ((powerStar28 c r hs).top_close p).trans
    change (∑' n, |powerAmp28 r (1/2) n|) ≤ δ
    rw [powerAmp28_budget,abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hr.le).trans
      ((le_div_iff₀ (by positivity : 0 < 1+L)).mp le_rfl)
  have h := ((powerAmp28_vanish r (by norm_num : (0:ℝ) < 1/2)).div_const 2).add
    (hu.tendsto_atTop_zero.mul_const ‖ω‖)
  simp only [zero_div,zero_mul,zero_add] at h
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  filter_upwards [h.eventually (gt_mem_nhds he)] with n hn' p
  rw [dist_eq_norm,zero_sub,norm_neg]
  apply (hb n p).trans_lt
  rw [highGap27_exact]
  exact hn'

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMMesh.Basic -/
section

/-! Ordered edges. Both endpoints may be visited without any multiplicity
bound. The finite centre hypothesis is only used for the row test. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

structure Mesh29 where
  hub : ℕ → ℕ
  leaf : ℕ → ℕ
  sep : ∀ n, hub n ≠ leaf n

def edge29 (i j : ℕ) : Op26 :=
  (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).smulRight (atom25 i) -
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i).smulRight (atom25 j)

theorem edge29_apply (i j : ℕ) (x : Space25) :
    edge29 i j x = x j • atom25 i - x i • atom25 j := rfl

namespace Mesh29
variable (M : Mesh29) (a u : ℕ → ℝ)

def train (c : Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|) : Train26 d where
  link n := ⟨.pair (M.hub n) (M.leaf n) (M.sep n),ripple25 c (u n)⟩
  cost n := |u n|
  summable := hu
  bound n := ripple25_small c (u n)

def weight (n : ℕ) := (a (M.hub n) - a (M.leaf n)) * u n

def term (n : ℕ) : Op26 := (M.weight a u n : ℂ) • edge29 (M.hub n) (M.leaf n)

def Ordered : Prop := CauchySeq (fun n => ∑ i ∈ Finset.range n, M.term a u i)

def Centres (H : Finset ℕ) : Prop := (∀ n, M.hub n ∈ H) ∧ (∀ n, M.leaf n ∉ H)

def row (h n : ℕ) : Space25 :=
  if M.hub n = h then (M.weight a u n : ℂ) • atom25 (M.leaf n) else 0

def Rows (H : Finset ℕ) : Prop :=
  ∀ h ∈ H, CauchySeq (fun n => ∑ i ∈ Finset.range n, M.row a u h i)

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMMesh.DuoBasic -/
section

/-! Two distinct centres visit each high leaf successively. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

theorem duo29_sep (j k : ℕ) : start25 j ≠ highSpokes27.leaf k := by
  intro h
  have he := congrArg side23 h
  simp [start25, highSpokes27] at he

theorem duo29_start_inj : Function.Injective start25 := by
  intro i j h
  simpa only [lane26_start] using congrArg lane26 h

def duo29 : Mesh29 where
  hub n := start25 (n % 2)
  leaf n := highSpokes27.leaf (n/2)
  sep _ := duo29_sep _ _

theorem duo29_centres : duo29.Centres {start25 0, start25 1} := by
  constructor
  · intro n
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h|h <;> simp [duo29,h]
  intro n
  simp only [duo29,Finset.mem_insert,Finset.mem_singleton]
  exact not_or.mpr ⟨(duo29_sep _ _).symm,(duo29_sep _ _).symm⟩

theorem duo29_hub (j k : ℕ) (hj : j < 2) : duo29.hub (2*k+j) = start25 j := by
  change start25 ((2*k+j)%2) = _
  rw [show (2*k+j)%2 = j by omega]

theorem duo29_leaf (j k : ℕ) (hj : j < 2) : duo29.leaf (2*k+j) = highSpokes27.leaf k := by
  change highSpokes27.leaf ((2*k+j)/2) = _
  rw [show (2*k+j)/2 = k by omega]

theorem duo29_gap (n : ℕ) :
    levels25 (duo29.hub n) - levels25 (duo29.leaf n) = -highGap27 (n/2) := by
  change levels25 (start25 _) - levels25 (highSpokes27.leaf _) = _
  rw [(slots25 _).1]
  simp only [highSpokes27,levels25,Function.comp_apply,key_slot23,sizes20,levels20,repeats18,
    Nat.unpair_pair,highGap27,Nat.cast_add,Nat.cast_one]
  ring

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMesh.Tests -/
section

/-! Two input probes isolate the two interacting hub contributions.
Only the final values need to be close to the unit probes. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

theorem InDom27.sub29 {a : ℕ → ℝ} {x y : Space25} (hx : InDom27 a x)
    (hy : InDom27 a y) : InDom27 a (x-y) := by
  obtain ⟨v,hv⟩ := hx
  obtain ⟨w,hw⟩ := hy
  refine ⟨v-w,fun k => ?_⟩
  rw [lp.coeFn_sub,Pi.sub_apply,hv,hw,free27,free27,free27,lp.coeFn_sub,Pi.sub_apply,mul_sub]

theorem atom29_inDom (a : ℕ → ℝ) (i : ℕ) : InDom27 a (atom25 i) := by
  refine ⟨(-symbol (a i)) • atom25 i,fun k => ?_⟩
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,free27]
  by_cases he : k = i
  · rw [he]
  rw [atom25,lp.single_apply_ne _ _ _ he,mul_zero,mul_zero]

theorem Train26.probe29 (T : Train26 d) (p : Ang25 d) (a : ℕ → ℝ) (i : ℕ)
    (h : ∀ x, InDom27 a x → InDom27 a (T.top p x)) :
    ∃ x, InDom27 a x ∧ InDom27 a (T.top p x) ∧
      ∀ᶠ n in atTop, ‖T.front p n x - atom25 i‖ ≤ 1/8 := by
  have ht : Tendsto (fun n => T.top p (T.back p n (atom25 i))) atTop (𝓝 (atom25 i)) := by
    have h₁ := (T.top p).continuous.continuousAt.tendsto.comp
      (op26_tendsto (T.back_lim p) (tendsto_const_nhds (x := atom25 i)))
    rw [T.top_bottom] at h₁
    exact h₁
  obtain ⟨m,hm⟩ := (ht.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/8))).exists
  have hx := (T.back_sparse28 p m (atom27_sparse i)).inDom28 a
  refine ⟨_,hx,h _ hx,?_⟩
  have he := (T.front_apply_lim p (T.back p m (atom25 i))).eventually (Metric.isOpen_ball.mem_nhds (show T.top p (T.back p m (atom25 i)) ∈
      Metric.ball (atom25 i) (1/8) from hm))
  filter_upwards [he] with n hn
  rw [← dist_eq_norm]
  exact (Metric.mem_ball.mp hn).le

theorem isolate29 (z w a b r s : ℂ) (ha : ‖a-1‖ ≤ 1/4) (hb : ‖b‖ ≤ 1/4)
    (hr : ‖r‖ ≤ 1/4) (hs : ‖s-1‖ ≤ 1/4) :
    ‖z‖ + ‖w‖ ≤ 4 * (‖(z*a+w*b)/2‖ + ‖(z*r+w*s)/2‖) := by
  have h₁ : ‖z‖ ≤ ‖z*a+w*b‖ + (‖z‖*(1/4)+‖w‖*(1/4)) := by
    have h := norm_sub_le (z*a+w*b) (z*(a-1)+w*b)
    rw [show z*a+w*b-(z*(a-1)+w*b) = z by ring] at h
    apply h.trans
    exact add_le_add le_rfl (norm_add_le_of_le
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))))
  have h₂ : ‖w‖ ≤ ‖z*r+w*s‖ + (‖z‖*(1/4)+‖w‖*(1/4)) := by
    have h := norm_sub_le (z*r+w*s) (z*r+w*(s-1))
    rw [show z*r+w*s-(z*r+w*(s-1)) = w by ring] at h
    apply h.trans
    exact add_le_add le_rfl (norm_add_le_of_le
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _)))
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))))
  rw [norm_div,norm_div,Complex.norm_ofNat]
  linarith

namespace TwoAngles

theorem high29_diff {x y : Space25} (hx : InDom27 levels25 x) (hy : InDom27 levels25 y) :
    Summable (fun k => (highGap27 k * ‖y (highSpokes27.leaf k) - x (highSpokes27.leaf k)‖)^2) := by
  have h := ((hy.sub29 hx).gap_square (start25 0)).comp_injective highSpokes27.inj
  apply h.congr
  intro i
  simp only [Function.comp_apply,highGap27_exact,lp.coeFn_sub,Pi.sub_apply]

theorem duo29_inj : Function.Injective (fun i => (duo29.hub i,duo29.leaf i)) := by
  intro i j he
  have hh : i%2 = j%2 := duo29_start_inj (congrArg Prod.fst he)
  have hl : i/2 = j/2 := highSpokes27.inj (congrArg Prod.snd he)
  omega

theorem duo29_weight (u : ℕ → ℝ) (n : ℕ) :
    |duo29.weight levels25 u n| = highGap27 (n/2) * |u n| := by
  rw [Mesh29.weight,duo29_gap,abs_mul,abs_neg,abs_of_pos (highGap27_pos _)]

theorem duo29_assemble {u : ℕ → ℝ} (X Y : ℕ → ℝ) (t : ℝ)
    (ht : t ≠ 0)
    (hx : Summable fun k => (highGap27 k * X k)^2)
    (hy : Summable fun k => (highGap27 k * Y k)^2)
    (h : ∀ᶠ k in atTop, 2/Real.pi * (|u (2*k)| * |t|) + 2/Real.pi * (|u (2*k+1)| * |t|) ≤
      4 * (X k + Y k)) :
    Summable fun n => (duo29.weight levels25 u n)^2 := by
  have hboth (j : ℕ) (hj : j < 2) :
      Summable (fun k => (duo29.weight levels25 u (2*k+j))^2) := by
    apply Summable.of_norm_bounded_eventually_nat
      ((hx.add hy).mul_left ((2 * Real.pi / |t|)^2 * 2))
    filter_upwards [h] with k hk
    have ht' := abs_pos.mpr ht
    have hi : |u (2*k+j)| ≤ 2 * Real.pi / |t| * (X k + Y k) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ ht']
      have h₁ := mul_le_mul_of_nonneg_left hk Real.pi_pos.le
      rw [mul_add,← mul_assoc,← mul_assoc Real.pi (2/Real.pi) _,mul_div_cancel₀ _ Real.pi_ne_zero] at h₁
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
      · simp only [Nat.add_zero]
        linarith only [h₁,mul_nonneg (abs_nonneg (u (2*k+1))) ht'.le]
      · linarith only [h₁,mul_nonneg (abs_nonneg (u (2*k))) ht'.le]
    rw [Real.norm_eq_abs,abs_pow,duo29_weight,show (2*k+j)/2 = k by omega]
    apply (pow_le_pow_left₀ (mul_nonneg (highGap27_pos k).le (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hi (highGap27_pos k).le) 2).trans
    refine le_trans (le_of_eq (by ring : _ = (2 * Real.pi / |t|)^2 *
      (highGap27 k * X k + highGap27 k * Y k)^2)) ?_
    rw [mul_assoc _ 2]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (highGap27 k * X k - highGap27 k * Y k)])
      (sq_nonneg _)
  exact Summable.even_add_odd (hboth 0 (by decide)) (hboth 1 (by decide))

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMMesh.DuoPath -/
section

/-! Exact motion at a leaf with two visits. The second displacement
uses the state after the first visit, and so includes its cross term. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} (c : Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)
  (p : Ang25 d) (x : Space25)

def probeDuo29 (k j : ℕ) : ℂ :=
  let y := (duo29.train c u hu).front p (2*k+j) x
  y (start25 j) + y (highSpokes27.leaf k)

theorem duo29_front_step (n : ℕ) :
    (duo29.train c u hu).front p (n+1) x =
      turn25 (duo29.hub n) (duo29.leaf n) ((ripple25 c (u n)).val p)
        ((duo29.train c u hu).front p n x) := rfl

theorem duo29_away (k n : ℕ) (hn : k ≠ n/2) :
    (duo29.train c u hu).front p (n+1) x (highSpokes27.leaf k) =
      (duo29.train c u hu).front p n x (highSpokes27.leaf k) := by
  rw [duo29_front_step]
  have hi : highSpokes27.leaf k ≠ duo29.hub n := (duo29_sep (n%2) k).symm
  have hj : highSpokes27.leaf k ≠ duo29.leaf n := highSpokes27.inj.ne hn
  exact turn25_off hi hj _ _

theorem duo29_before (k n : ℕ) (hn : n ≤ 2*k) :
    (duo29.train c u hu).front p n x (highSpokes27.leaf k) = x (highSpokes27.leaf k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [duo29_away c u hu p x k n (by omega)]
    exact ih (by omega)

theorem duo29_stable (k : ℕ) :
    (duo29.train c u hu).top p x (highSpokes27.leaf k) =
    (duo29.train c u hu).front p (2*k+2) x (highSpokes27.leaf k) := by
  let T := duo29.train c u hu
  have ev : Continuous (fun y : Space25 => y (highSpokes27.leaf k)) :=
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 (highSpokes27.leaf k)).continuous
  refine tendsto_nhds_unique (ev.continuousAt.tendsto.comp (T.front_apply_lim p x))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (2*k+2)] with n hn
  change T.front p (2*k+2) x (highSpokes27.leaf k) = T.front p n x (highSpokes27.leaf k)
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    unfold T
    rw [duo29_away c u hu p x k n (by omega)]
    exact ih

theorem duo29_hit (k j : ℕ) (hj : j < 2) :
    (duo29.train c u hu).front p (2*k+j+1) x (highSpokes27.leaf k) =
    (duo29.train c u hu).front p (2*k+j) x (highSpokes27.leaf k) +
      (((ripple25 c (u (2*k+j))).val p : ℂ)-1) * (probeDuo29 c u hu p x k j / 2) := by
  simp only [duo29_front_step,duo29_hub j k hj,duo29_leaf j k hj,turn25_apply,
    beam25_right (duo29_sep j k),mul_one,probeDuo29,avg25]

theorem duo29_path (k : ℕ) :
    (duo29.train c u hu).top p x (highSpokes27.leaf k) - x (highSpokes27.leaf k) =
      ((((ripple25 c (u (2*k))).val p : ℂ)-1) * probeDuo29 c u hu p x k 0 +
       (((ripple25 c (u (2*k+1))).val p : ℂ)-1) * probeDuo29 c u hu p x k 1) / 2 := by
  have h₀ := duo29_hit c u hu p x k 0 (by decide)
  simp only [Nat.add_zero] at h₀
  rw [duo29_stable,show 2*k+2 = 2*k+1+1 by omega,duo29_hit c u hu p x k 1 (by decide),h₀,
    duo29_before c u hu p x k _ le_rfl]
  ring

theorem probeDuo29_close (k j : ℕ) (_hj : j < 2) (v : ℕ) (_hv : v < 2)
    (h : ‖(duo29.train c u hu).front p (2*k+j) x - atom25 (start25 v)‖ ≤ 1/8) :
    ‖probeDuo29 c u hu p x k j - (if j=v then (1:ℂ) else 0)‖ ≤ 1/4 := by
  let y := (duo29.train c u hu).front p (2*k+j) x
  have he (i : ℕ) : ‖y i - atom25 (start25 v) i‖ ≤ 1/8 := by
    simpa only [lp.coeFn_sub,Pi.sub_apply] using
      (lp.norm_apply_le_norm (by norm_num) (y - atom25 (start25 v)) i).trans h
  have h₀ : atom25 (start25 v) (start25 j) = if j=v then (1:ℂ) else 0 := by
    by_cases e : j=v
    · rw [e,if_pos rfl,atom25,lp.single_apply_self]
    rw [if_neg e,atom25,lp.single_apply_ne _ _ _ (duo29_start_inj.ne e)]
  have h₁ : atom25 (start25 v) (highSpokes27.leaf k) = 0 :=
    lp.single_apply_ne _ _ _ (duo29_sep v k).symm
  change ‖y (start25 j) + y (highSpokes27.leaf k) - _‖ ≤ _
  have hb := norm_add_le_of_le (he (start25 j)) (he (highSpokes27.leaf k))
  rw [h₀,h₁,sub_zero] at hb
  refine le_trans (le_of_eq ?_) (hb.trans_eq (by norm_num : (1:ℝ)/8 + 1/8 = 1/4))
  congr 1
  ring

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMesh.Rows -/
section

/-! A finite mesh has a block off-diagonal static part. Its operator norm
is bounded below by each hub column and above by the Hilbert--Schmidt
norm of the leaf-by-hub block, even with arbitrary repeated visits. -/
noncomputable section
namespace KAMDrift.MatrixNF.Mesh29
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped InnerProductSpace
variable (M : Mesh29) (a u : ℕ → ℝ) {H : Finset ℕ}

private theorem atom_inner (i : ℕ) (x : Space25) :
    ⟪atom25 i,x⟫_ℂ = x i := by
  rw [atom25,lp.inner_single_left]
  change x i * star (1:ℂ) = _
  rw [star_one,mul_one]

private theorem coord_sum (s : Finset ℕ) (v : ℕ → Space25) (k : ℕ) :
    (∑ i ∈ s, v i) k = ∑ i ∈ s, v i k := by
  simpa only [atom_inner] using inner_sum (𝕜 := ℂ) s v (atom25 k)

theorem row_sum_apply (s : Finset ℕ) (h k : ℕ) :
    (∑ i ∈ s, M.row a u h i) k =
      ∑ i ∈ s.filter (fun i => M.hub i = h ∧ M.leaf i = k), (M.weight a u i : ℂ) := by
  rw [coord_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hh : M.hub i = h
  · rw [row,if_pos hh,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,atom25]
    by_cases hk : M.leaf i = k
    · rw [hk,lp.single_apply_self,mul_one,if_pos ⟨hh,rfl⟩]
    rw [lp.single_apply_ne _ _ _ (Ne.symm hk),mul_zero,if_neg (fun e => hk e.2)]
  rw [row,if_neg hh,lp.coeFn_zero,Pi.zero_apply,if_neg (fun e => hh e.1)]

theorem row_sum_off (s : Finset ℕ) (h k : ℕ) (hk : k ∉ s.image M.leaf) :
    (∑ i ∈ s, M.row a u h i) k = 0 := by
  rw [M.row_sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨hi',_,he⟩ := Finset.mem_filter.mp hi
  exact (hk (Finset.mem_image.mpr ⟨i,hi',he⟩)).elim

/-- Sum the signed weights on each edge before taking its squared modulus. -/
theorem row_energy (s : Finset ℕ) (h : ℕ) :
    ‖∑ i ∈ s, M.row a u h i‖^2 =
      ∑ k ∈ s.image M.leaf,
        ‖∑ i ∈ s.filter (fun i => M.hub i = h ∧ M.leaf i = k), (M.weight a u i : ℂ)‖^2 := by
  let v := ∑ i ∈ s, M.row a u h i
  have he : ‖v‖^2 = ∑' k, ‖v k‖^2 := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ENNReal).toReal) v
  rw [he,tsum_eq_sum (s := s.image M.leaf) (fun k hk => by
    dsimp only [v]
    rw [M.row_sum_off a u s h k hk,norm_zero,zero_pow (by decide : 2 ≠ 0)])]
  exact Finset.sum_congr rfl fun k _ => by rw [← M.row_sum_apply]

private theorem synth_apply (H : Finset ℕ) (b : ℕ → ℂ) (h : ℕ) (hh : h ∈ H) :
    (∑ i ∈ H, b i • atom25 i : Space25) h = b h := by
  rw [coord_sum,Finset.sum_eq_single_of_mem h hh]
  · rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,atom25,lp.single_apply_self,mul_one]
  intro i _ hi
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,atom25,lp.single_apply_ne _ _ _ hi.symm,mul_zero]

private theorem synth_inner (H : Finset ℕ) (b : ℕ → ℂ) (x : Space25)
    (hx : ∀ h ∈ H, x h = 0) :
    ⟪∑ i ∈ H, b i • atom25 i,x⟫_ℂ = 0 := by
  rw [sum_inner]
  exact Finset.sum_eq_zero fun i hi => by rw [inner_smul_left,atom_inner,hx i hi,mul_zero]

private theorem synth_norm (H : Finset ℕ) (b : ℕ → ℂ) :
    ‖∑ i ∈ H, b i • atom25 i‖^2 = ∑ i ∈ H, ‖b i‖^2 := by
  rw [@norm_sq_eq_re_inner ℂ,sum_inner,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_smul_left,atom_inner,synth_apply H b i hi,RCLike.conj_mul,
    ← RCLike.ofReal_pow,RCLike.ofReal_re]

variable (hh : M.Centres H)
include hh

theorem term_hub (s : Finset ℕ) {h : ℕ} (he : h ∈ H) :
    (∑ i ∈ s, M.term a u i) (atom25 h) = -(∑ i ∈ s, M.row a u h i) := by
  rw [sum_apply,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hn : M.leaf i ≠ h := fun e => hh.2 i (e.symm ▸ he)
  have hv : atom25 h (M.leaf i) = 0 := lp.single_apply_ne _ _ _ hn
  change (M.weight a u i : ℂ) • edge29 (M.hub i) (M.leaf i) (atom25 h) = _
  rw [edge29_apply,hv,zero_smul,zero_sub,smul_neg,row]
  split_ifs with e
  · rw [e,show atom25 h h = 1 from lp.single_apply_self _ _ _,one_smul]
  rw [show atom25 h (M.hub i) = 0 from lp.single_apply_ne _ _ _ e,zero_smul,smul_zero]

theorem row_norm_le (s : Finset ℕ) {h : ℕ} (he : h ∈ H) :
    ‖∑ i ∈ s, M.row a u h i‖ ≤ ‖∑ i ∈ s, M.term a u i‖ := by
  have hb := (∑ i ∈ s, M.term a u i).le_opNorm (atom25 h)
  rwa [M.term_hub a u hh s he,norm_neg,atom25_norm,mul_one] at hb

theorem term_split (s : Finset ℕ) (x : Space25) :
    (∑ i ∈ s, M.term a u i) x =
      (∑ h ∈ H, ⟪∑ i ∈ s, M.row a u h i,x⟫_ℂ • atom25 h) -
      (∑ h ∈ H, x h • (∑ i ∈ s, M.row a u h i)) := by
  simp only [sum_apply,sum_inner,Finset.sum_smul,Finset.smul_sum]
  rw [Finset.sum_comm (s := H), Finset.sum_comm (s := H),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (M.hub i) (hh.1 i),
    Finset.sum_eq_single_of_mem (M.hub i) (hh.1 i)]
  · change (M.weight a u i : ℂ) • edge29 (M.hub i) (M.leaf i) x = _
    rw [row,if_pos rfl,inner_smul_left,atom_inner,edge29_apply,smul_sub,smul_smul,
      smul_smul,smul_smul,Complex.conj_ofReal,mul_comm (x (M.hub i))]
  · intro h _ hne
    rw [row,if_neg hne.symm,smul_zero]
  intro h _ hne
  rw [row,if_neg hne.symm,inner_zero_left,zero_smul]

theorem term_norm_le (s : Finset ℕ) :
    ‖∑ i ∈ s, M.term a u i‖ ≤ Real.sqrt (∑ h ∈ H, ‖∑ i ∈ s, M.row a u h i‖^2) := by
  let r (h : ℕ) := ∑ i ∈ s, M.row a u h i
  let E := ∑ h ∈ H, ‖r h‖^2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  let y := ∑ h ∈ H, x h • atom25 h
  let z := x - y
  have hz (h : ℕ) (he : h ∈ H) : z h = 0 := by
    simp only [z,lp.coeFn_sub,Pi.sub_apply,y,synth_apply H _ h he,sub_self]
  have hr (h : ℕ) (k : ℕ) (hk : k ∈ H) : r h k = 0 := by
    refine M.row_sum_off a u s h k ?_
    rintro hk'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk'
    exact hh.2 i hk
  have hx : ‖y‖^2 + ‖z‖^2 = ‖x‖^2 := by
    have ho : ⟪y,z⟫_ℂ = 0 := synth_inner H _ z hz
    rw [sq,sq,← norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,
      show y+z=x from add_sub_cancel _ _,sq]
  let b (h : ℕ) := ⟪r h,x⟫_ℂ
  let v := ∑ h ∈ H, b h • atom25 h
  let w := ∑ h ∈ H, x h • r h
  have hv : ‖v‖^2 ≤ E * ‖z‖^2 := by
    unfold v E
    rw [synth_norm,Finset.sum_mul]
    refine Finset.sum_le_sum fun h _ => ?_
    have ho : ⟪y,r h⟫_ℂ = 0 := synth_inner H _ _ (hr h)
    have he : ⟪r h,z⟫_ℂ = b h := by
      rw [show z = x-y by rfl,inner_sub_right,inner_eq_zero_symm.mp ho,sub_zero]
    rw [← he,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  have hw : ‖w‖^2 ≤ ‖y‖^2 * E := by
    have hu : ‖w‖ ≤ ∑ h ∈ H, ‖x h‖ * ‖r h‖ := by
      simpa only [norm_smul] using norm_sum_le H (fun h => x h • r h)
    unfold y
    rw [synth_norm]
    exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have ho : ⟪v,-w⟫_ℂ = 0 := by
    rw [inner_neg_right,neg_eq_zero]
    apply synth_inner
    intro k hk
    unfold w
    rw [coord_sum]
    exact Finset.sum_eq_zero fun h _ => by rw [lp.coeFn_smul,Pi.smul_apply,hr h k hk,smul_zero]
  rw [M.term_split a u hh s]
  change ‖v-w‖ ≤ Real.sqrt E * ‖x‖
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [sub_eq_add_neg,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,
    norm_neg,← sq,← sq,mul_pow,Real.sq_sqrt hE]
  apply (add_le_add hv hw).trans_eq
  rw [mul_comm _ E,← mul_add,add_comm,hx]

theorem ordered_iff_rows : M.Ordered a u ↔ M.Rows a u H := by
  constructor
  · intro he h hH
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp he ε hε
    refine ⟨N,fun n hn => ?_⟩
    have hb := hN n hn
    rw [dist_eq_norm,← Finset.sum_Ico_eq_sub _ hn] at hb ⊢
    exact (M.row_norm_le a u hh _ hH).trans_lt hb
  intro he
  let R (h n : ℕ) := ∑ i ∈ Finset.range n, M.row a u h i
  let V (n : ℕ) := ∑ i ∈ Finset.range n, M.term a u i
  have ht : Tendsto (fun n : ℕ × ℕ => ∑ h ∈ H, dist (R h n.1) (R h n.2)^2) atTop
      (𝓝 (∑ _ ∈ H, (0:ℝ)^2)) := by
    refine tendsto_finsetSum H fun h hH => ?_
    exact (cauchySeq_iff_tendsto_dist_atTop_0.mp (he h hH)).pow 2
  simp only [zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at ht
  have hs := ht.sqrt
  rw [Real.sqrt_zero] at hs
  have hb (m n : ℕ) (hm : m ≤ n) :
      dist (V n) (V m) ≤ Real.sqrt (∑ h ∈ H, dist (R h n) (R h m)^2) := by
    simp only [V,R,dist_eq_norm,← Finset.sum_Ico_eq_sub _ hm]
    exact M.term_norm_le a u hh _
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => dist_nonneg) fun n => ?_
  rcases le_total n.2 n.1 with h|h
  · exact hb _ _ h
  change dist (V n.1) (V n.2) ≤ Real.sqrt (∑ i ∈ H, dist (R i n.1) (R i n.2)^2)
  rw [dist_comm]
  simpa only [dist_comm (R _ n.1)] using hb _ _ h

end KAMDrift.MatrixNF.Mesh29


end
end

/- KAMMesh.Multiplicity -/
section

/-! Bounded edge multiplicity converts square summability to unconditional
summability. Necessity does not require bounded multiplicity: test the
two signed subfamilies separately. -/
noncomputable section
namespace KAMDrift.MatrixNF.Mesh29
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

variable (M : Mesh29) (a u : ℕ → ℝ) {H : Finset ℕ} {L : ℕ}

def Multiplicity (L : ℕ) : Prop :=
  ∀ (s : Finset ℕ) (h k : ℕ),
    (s.filter (fun i => M.hub i = h ∧ M.leaf i = k)).card ≤ L

theorem row_energy_real (s : Finset ℕ) (h : ℕ) :
    ‖∑ i ∈ s, M.row a u h i‖^2 =
      ∑ k ∈ s.image M.leaf,
        (∑ i ∈ s.filter (fun i => M.hub i = h ∧ M.leaf i = k), M.weight a u i)^2 := by
  rw [M.row_energy]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs]

variable (hh : M.Centres H)
include hh

theorem group_edges (s : Finset ℕ) (f : ℕ → ℝ) :
    (∑ h ∈ H, ∑ k ∈ s.image M.leaf,
      ∑ i ∈ s.filter (fun i => M.hub i = h ∧ M.leaf i = k), f i) =
    ∑ i ∈ s, f i := by
  have h₁ (h : ℕ) :
      (∑ k ∈ s.image M.leaf, ∑ i ∈ s.filter (fun i => M.hub i = h ∧ M.leaf i = k), f i) =
      ∑ i ∈ s.filter (fun i => M.hub i = h), f i := by
    simpa only [Finset.filter_filter] using Finset.sum_fiberwise_of_maps_to
      (s := s.filter (fun i => M.hub i = h)) (t := s.image M.leaf)
      (g := M.leaf) (fun i hi => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hi).1) f
  simp_rw [h₁]
  exact Finset.sum_fiberwise_of_maps_to (g := M.hub) (fun i _ => hh.1 i) f

theorem term_sum_sq_le (hL : M.Multiplicity L) (s : Finset ℕ) :
    ‖∑ i ∈ s, M.term a u i‖^2 ≤ L * ∑ i ∈ s, (M.weight a u i)^2 := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) (M.term_norm_le a u hh s) 2
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at ht
  apply ht.trans
  rw [← M.group_edges hh s, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  rw [M.row_energy_real, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  let t := s.filter (fun i => M.hub i = h ∧ M.leaf i = k)
  have ha := Finset.sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) (M.weight a u)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right
    (show (t.card:ℝ) ≤ L from by exact_mod_cast hL s h k)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem summable_of_square (hL : M.Multiplicity L)
    (hs : Summable fun n => (M.weight a u n)^2) : Summable (M.term a u) := by
  refine summable_iff_vanishing_norm.mpr fun ε he => ?_
  obtain ⟨s,hs'⟩ := summable_iff_vanishing_norm.mp (hs.mul_left (L:ℝ)) (ε^2) (pow_pos he 2)
  refine ⟨s,fun t ht => ?_⟩
  have hb := hs' t ht
  rw [← Finset.mul_sum,Real.norm_eq_abs] at hb
  have hl := (M.term_sum_sq_le a u hh hL t).trans_lt ((le_abs_self _).trans_lt hb)
  exact lt_of_pow_lt_pow_left₀ 2 he.le hl

theorem same_sign_sq_le (s : Finset ℕ)
    (hsg : (∀ i ∈ s, 0 ≤ M.weight a u i) ∨ (∀ i ∈ s, M.weight a u i ≤ 0)) :
    (∑ i ∈ s, (M.weight a u i)^2) ≤ H.card * ‖∑ i ∈ s, M.term a u i‖^2 := by
  have hsq (t : Finset ℕ) (ht : t ⊆ s) :
      (∑ i ∈ t, (M.weight a u i)^2) ≤ (∑ i ∈ t, M.weight a u i)^2 := by
    rcases hsg with hp|hn
    · exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i hi => hp i (ht hi))
    simpa only [neg_sq,Finset.sum_neg_distrib] using
      Finset.sum_sq_le_sq_sum_of_nonneg (s := t) (f := fun i => -M.weight a u i)
        (fun i hi => neg_nonneg.mpr (hn i (ht hi)))
  apply le_trans _ (le_of_eq (show (∑ _ ∈ H, ‖∑ i ∈ s, M.term a u i‖^2) =
    H.card * ‖∑ i ∈ s, M.term a u i‖^2 by rw [Finset.sum_const,nsmul_eq_mul]))
  rw [← M.group_edges hh s]
  refine Finset.sum_le_sum fun h he => ?_
  apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) (M.row_norm_le a u hh s he) 2)
  rw [M.row_energy_real]
  exact Finset.sum_le_sum fun _ _ => hsq _ (Finset.filter_subset _ _)

theorem square_of_summable (hs : Summable (M.term a u)) :
    Summable fun n => (M.weight a u n)^2 := by
  refine summable_iff_vanishing_norm.mpr fun ε he => ?_
  let A := (H.card : ℝ)
  have ha : 0 ≤ A := Nat.cast_nonneg _
  have hd : 0 < 2*A+1 := by positivity
  let b := ε / (2*A+1)
  have hb : 0 < b := div_pos he hd
  obtain ⟨s,hs'⟩ := summable_iff_vanishing_norm.mp hs _ (Real.sqrt_pos.mpr hb)
  refine ⟨s,fun t ht => ?_⟩
  have hk (v : Finset ℕ) (hv : v ⊆ t)
      (hsg : (∀ i ∈ v, 0 ≤ M.weight a u i) ∨ (∀ i ∈ v, M.weight a u i ≤ 0)) :
      (∑ i ∈ v, (M.weight a u i)^2) ≤ A*b := by
    apply (M.same_sign_sq_le a u hh v hsg).trans
    have hi := pow_le_pow_left₀ (norm_nonneg _) (hs' v (ht.mono_left hv)).le 2
    rw [Real.sq_sqrt hb.le] at hi
    exact mul_le_mul_of_nonneg_left hi ha
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    ← Finset.sum_filter_add_sum_filter_not t (fun i => 0 ≤ M.weight a u i)]
  apply lt_of_le_of_lt (add_le_add
    (hk _ (Finset.filter_subset _ _) (.inl fun _ hi => (Finset.mem_filter.mp hi).2))
    (hk _ (Finset.filter_subset _ _) (.inr fun _ hi => (not_le.mp (Finset.mem_filter.mp hi).2).le)))
  calc
    _ = (2*A)*b := by ring
    _ < (2*A+1)*b := mul_lt_mul_of_pos_right (lt_add_one _) hb
    _ = ε := mul_div_cancel₀ ε hd.ne'

theorem summable_iff_square (hL : M.Multiplicity L) :
    Summable (M.term a u) ↔ Summable (fun n => (M.weight a u n)^2) :=
  ⟨M.square_of_summable a u hh,M.summable_of_square a u hh hL⟩

omit hh in
theorem multiplicity_one (hi : Function.Injective (fun i => (M.hub i, M.leaf i))) :
    M.Multiplicity 1 := by
  intro s h k
  apply Finset.card_le_one.mpr
  intro i hi' j hj'
  obtain ⟨_,hi₁,hi₂⟩ := Finset.mem_filter.mp hi'
  obtain ⟨_,hj₁,hj₂⟩ := Finset.mem_filter.mp hj'
  exact hi (Prod.ext (hi₁.trans hj₁.symm) (hi₂.trans hj₂.symm))

theorem simple_energy (hL : M.Multiplicity 1) (s : Finset ℕ) :
    (∑ i ∈ s, (M.weight a u i)^2) = ∑ h ∈ H, ‖∑ i ∈ s, M.row a u h i‖^2 := by
  rw [← M.group_edges hh s]
  apply Finset.sum_congr rfl
  intro h _
  rw [M.row_energy_real]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases (hL s h k).eq_or_lt with hk|hk
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hk
    rw [hi,Finset.sum_singleton,Finset.sum_singleton]
  rw [Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hk),Finset.sum_empty,Finset.sum_empty,
    zero_pow (by decide : 2 ≠ 0)]

theorem simple_lower (hL : M.Multiplicity 1) (s : Finset ℕ) :
    (∑ i ∈ s, (M.weight a u i)^2) ≤ H.card * ‖∑ i ∈ s, M.term a u i‖^2 := by
  rw [M.simple_energy a u hh hL s]
  apply le_trans _ (le_of_eq (show (∑ _ ∈ H, ‖∑ i ∈ s, M.term a u i‖^2) =
    H.card * ‖∑ i ∈ s, M.term a u i‖^2 by rw [Finset.sum_const,nsmul_eq_mul]))
  exact Finset.sum_le_sum fun h he =>
    pow_le_pow_left₀ (norm_nonneg _) (M.row_norm_le a u hh s he) 2

theorem square_of_ordered (hL : M.Multiplicity 1) (ho : M.Ordered a u) :
    Summable (fun i => (M.weight a u i)^2) := by
  by_contra hn
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => sq_nonneg (M.weight a u i))).mp hn
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp ho 1 zero_lt_one
  obtain ⟨n,h₁,h₂⟩ := ((eventually_ge_atTop N).and
    (ht.eventually (eventually_gt_atTop ((H.card:ℝ) + ∑ i ∈ Finset.range N,
      (M.weight a u i)^2)))).exists
  have hi := hN n h₁
  rw [dist_eq_norm,← Finset.sum_Ico_eq_sub _ h₁] at hi
  have hk := (M.simple_lower a u hh hL (Finset.Ico N n)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hi.le 2) (Nat.cast_nonneg _))
  rw [one_pow,mul_one,Finset.sum_Ico_eq_sub _ h₁] at hk
  exact (not_le_of_gt h₂) (sub_le_iff_le_add.mp hk)

theorem ordered_iff_square (hi : Function.Injective (fun i => (M.hub i,M.leaf i))) :
    M.Ordered a u ↔ Summable (fun i => (M.weight a u i)^2) := by
  have hL := M.multiplicity_one hi
  exact ⟨M.square_of_ordered a u hh hL,fun hs =>
    (M.summable_of_square a u hh hL hs).hasSum.tendsto_sum_nat.cauchySeq⟩

end KAMDrift.MatrixNF.Mesh29


end
end

/- KAMMesh.Linear -/
section

/-! Linearization for arbitrary ordered, repeated, and reversed edges.
The signed first-order part captures all nonsummable contributions. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

theorem edge29_le (i j : ℕ) : ‖edge29 i j‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_two fun x => ?_
  rw [edge29_apply,two_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,norm_smul,atom25_norm,atom25_norm,mul_one,mul_one]
  exact add_le_add (lp.norm_apply_le_norm (by norm_num) x j)
    (lp.norm_apply_le_norm (by norm_num) x i)

theorem edge29_ge {i j : ℕ} (h : i ≠ j) : 1 ≤ ‖edge29 i j‖ := by
  have ht := (edge29 i j).le_opNorm (atom25 j)
  have hj : atom25 j j = 1 := lp.single_apply_self _ _ _
  have hi : atom25 j i = 0 := lp.single_apply_ne _ _ _ h
  rwa [edge29_apply,hj,hi,one_smul,zero_smul,sub_zero,atom25_norm,atom25_norm,mul_one] at ht

def scale29 (c : Fin d) (p : Ang25 d) : ℂ := -((p c : ℂ).im : ℂ)/2

theorem scale29_le (c : Fin d) (p : Ang25 d) : ‖scale29 c p‖ ≤ 1 := by
  rw [scale29,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  have hb := Complex.abs_im_le_norm (p c : ℂ)
  rw [Circle.norm_coe] at hb
  linarith

theorem scale29_ne {c : Fin d} {p : Ang25 d} (hp : (p c : ℂ).im ≠ 0) :
    scale29 c p ≠ 0 := div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hp)) (by norm_num)

theorem ripple29_quad (c : Fin d) (p : Ang25 d) (v : ℝ) :
    ‖((ripple25 c v).val p : ℂ) - 1 - ((v * (p c : ℂ).im : ℝ) : ℂ)*Complex.I‖ ≤ 2*|v|^2 := by
  let z := ((v * (p c : ℂ).im : ℝ) : ℂ)*Complex.I
  have hz : ‖z‖ ≤ |v| := by
    unfold z
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_im_le_norm _).trans
      (le_of_eq (Circle.norm_coe _)))
  by_cases hv : |v| ≤ 1
  · change ‖(Circle.exp (v * (p c : ℂ).im) : ℂ) - 1 - z‖ ≤ _
    rw [Circle.coe_exp]
    exact (Complex.norm_exp_sub_one_sub_id_le (hz.trans hv)).trans
      ((pow_le_pow_left₀ (norm_nonneg _) hz 2).trans (by nlinarith [sq_nonneg |v|]))
  apply (norm_sub_le _ _).trans
  exact (add_le_add (ripple25_small _ _ _) hz).trans (by nlinarith)

namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (c : Fin d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d)

def factor (p : Ang25 d) (n : ℕ) : ℂ :=
  (((ripple25 c (u n)).val p : ℂ) - 1)/2 * symbol (a (M.hub n) - a (M.leaf n))

theorem factor_error (p : Ang25 d) (n : ℕ) :
    ‖M.factor a c u p n - scale29 c p * (M.weight a u n : ℂ)‖ ≤
      |u n| * |M.weight a u n| := by
  let g := a (M.hub n)-a (M.leaf n)
  have e : M.factor a c u p n - scale29 c p * (M.weight a u n : ℂ) =
      (((ripple25 c (u n)).val p : ℂ) - 1 - ((u n * (p c : ℂ).im : ℝ) : ℂ)*Complex.I)
        /2 * symbol g := by
    simp only [factor,scale29,weight,symbol,g,Complex.ofReal_mul]
    linear_combination ((p c : ℂ).im * (u n : ℂ) * (g : ℂ) / 2) * Complex.I_sq
  rw [e,norm_mul,norm_div,Complex.norm_ofNat,norm_symbol,weight,abs_mul]
  apply (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (ripple29_quad c p (u n)) zero_le_two) (abs_nonneg _)).trans_eq
  unfold g
  ring

theorem frozen (n : ℕ) {D : Ang25 d → Op26}
    (hd : Defect27 ((M.train c u hu).link n) a 0 D) (p : Ang25 d) :
    D p = M.factor a c u p n • edge29 (M.hub n) (M.leaf n) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  let z : ℂ := (ripple25 c (u n)).val p
  apply add_left_cancel (a := free27 a (turn25 (M.hub n) (M.leaf n) z x) k)
  have h := hd p x k
  have h0 : ((M.train c u hu).link n).coeff 0 p = 0 := by
    simp [train,Link25.coeff,ripple25,symbol]
  rw [h0,zero_mul] at h
  change push25 (M.hub n) (M.leaf n) z 0 x (free27 a x) k =
    free27 a (turn25 (M.hub n) (M.leaf n) z x) k + D p x k at h
  rw [← h]
  simp only [push25,free27,turn25_apply,smul_apply,edge29_apply,lp.coeFn_sub,
    Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,factor,avg25,symbol,Complex.ofReal_sub]
  by_cases hk : k = M.hub n
  · rw [hk,beam25_left (M.sep n),atom25,atom25,lp.single_apply_self,
      lp.single_apply_ne _ _ _ (M.sep n)]
    unfold z
    ring
  by_cases hk' : k = M.leaf n
  · rw [hk',beam25_right (M.sep n),atom25,atom25,lp.single_apply_self,
      lp.single_apply_ne _ _ _ (M.sep n).symm]
    unfold z
    ring
  rw [beam25_off hk hk',atom25,atom25,lp.single_apply_ne _ _ _ hk,lp.single_apply_ne _ _ _ hk']
  ring

theorem defects :
    ∃ C : ℕ → Ang25 d → Op26, (∀ n, Continuous (C n)) ∧
      ∀ n, Defect27 ((M.train c u hu).link n) a ω (C n) := by
  choose C hc ht _ using fun i => defect27_exists ((M.train c u hu).link i) a ω
    |a (M.hub i)-a (M.leaf i)| (abs_nonneg _)
    (show Gap27 ((M.train c u hu).link i).mask a |a (M.hub i)-a (M.leaf i)| from le_rfl)
    (ripple27_rate c (u i) ω).1
  exact ⟨C,ht,hc⟩

theorem error29 (n : ℕ) {D : Ang25 d → Op26}
    (hd : Defect27 ((M.train c u hu).link n) a ω D) (p : Ang25 d) :
    ‖D p - scale29 c p • M.term a u n‖ ≤ |u n| * (‖ω‖ + 2 * |M.weight a u n|) := by
  obtain ⟨C,_,hc⟩ := M.defects a c u hu 0
  have hg : Gap27 ((M.train c u hu).link n).mask (a-a) 0 := by
    change |(a-a) (M.hub n) - (a-a) (M.leaf n)| ≤ 0
    simp
  have hb : ‖D p - C n p‖ ≤ |u n| * ‖ω‖ := by
    simpa only [zero_div,zero_mul,zero_add,sub_zero] using
      hd.diff_bound (hc n) (c := c) (u := u n) rfl le_rfl hg p
  apply (norm_sub_le_norm_sub_add_norm_sub _ (C n p) _).trans
  rw [mul_add]
  apply add_le_add hb
  rw [M.frozen a c u hu n (hc n),term,smul_smul,← sub_smul,norm_smul]
  exact (mul_le_mul (M.factor_error a c u p n) (edge29_le _ _) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

theorem weight_le (n : ℕ) : |M.weight a u n| ≤ ‖M.term a u n‖ := by
  rw [term,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact le_mul_of_one_le_right (abs_nonneg _) (edge29_ge (M.sep n))

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMMesh.Reverse -/
section

/-! Inverse summation by parts for arbitrary ordered products of unitaries.
The moving frames transport and reflect both ordered and unconditional
convergence. No relation between the input errors and a spectrum is needed. -/
noncomputable section
namespace KAMDrift.MatrixNF.Train26
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} (T : Train26 d)

def unwrap29 (p : Ang25 d) (n : ℕ) (X : Op26) : Op26 :=
  T.front p (n+1) * (X * T.back p n)

theorem unwrap_wrap29 (p : Ang25 d) (n : ℕ) (X : Op26) :
    T.unwrap29 p n (T.wrap28 p n X) = X := by
  apply ContinuousLinearMap.ext
  intro x
  change T.front p (n+1) (T.back p (n+1) (X (T.front p n (T.back p n x)))) = X x
  rw [T.front_back,T.front_back]

theorem wrap_unwrap29 (p : Ang25 d) (n : ℕ) (X : Op26) :
    T.wrap28 p n (T.unwrap29 p n X) = X := by
  apply ContinuousLinearMap.ext
  intro x
  change T.back p (n+1) (T.front p (n+1) (X (T.back p n (T.front p n x)))) = X x
  rw [T.back_front,T.back_front]

theorem unwrap29_norm (p : Ang25 d) (n : ℕ) (X : Op26) :
    ‖T.unwrap29 p n X‖ = ‖X‖ := by
  rw [← T.wrap28_norm p n (T.unwrap29 p n X),T.wrap_unwrap29]

theorem unwrap29_step (p : Ang25 d) (n : ℕ) (X : Op26) :
    ‖T.unwrap29 p n X - T.unwrap29 p (n+1) X‖ ≤ T.variation28 n * ‖X‖ := by
  have hx := T.wrap28_step p n (T.unwrap29 p (n+1) X)
  rw [T.wrap_unwrap29,T.unwrap29_norm,norm_sub_rev] at hx
  have he (Y Z : Op26) : T.wrap28 p n (Y-Z) = T.wrap28 p n Y - T.wrap28 p n Z := by
    simp only [wrap28,mul_sub,sub_mul]
  rw [← T.wrap28_norm p n,he,T.wrap_unwrap29]
  exact hx

/-- Inverse Abel estimate in exactly the same variation budget. -/
theorem abel29_inverse (p : Ang25 d) (D : ℕ → Op26) {n m : ℕ} (hm : n ≤ m) {b : ℝ}
    (h : ∀ j, n ≤ j → j ≤ m → ‖∑ i ∈ Finset.Ico n j, D i‖ ≤ b) :
    ‖∑ i ∈ Finset.Ico n m, T.unwrap29 p i (D i)‖ ≤
      (1 + ∑ i ∈ Finset.Ico n m, T.variation28 i) * b := by
  have ha : ‖(∑ i ∈ Finset.Ico n m, T.unwrap29 p i (D i)) -
      T.unwrap29 p m (∑ i ∈ Finset.Ico n m, D i)‖ ≤
      (∑ i ∈ Finset.Ico n m, T.variation28 i) * b := by
    induction m,hm using Nat.le_induction with
    | base => simp [unwrap29]
    | succ m hm ih =>
      have hv := ih (fun j hj hj' => h j hj (Nat.le_succ_of_le hj'))
      have hw := (T.unwrap29_step p m (∑ i ∈ Finset.Ico n (m+1), D i)).trans
        (mul_le_mul_of_nonneg_left (h (m+1) (Nat.le_succ_of_le hm) le_rfl) (T.var28_nn m))
      have hc := norm_add_le_of_le hv hw
      rw [Finset.sum_Ico_succ_top hm,Finset.sum_Ico_succ_top hm,Finset.sum_Ico_succ_top hm,add_mul]
      rw [Finset.sum_Ico_succ_top hm] at hc
      refine le_trans (le_of_eq ?_) hc
      congr 1
      simp only [unwrap29,add_mul,mul_add]
      abel
  have hb := (T.unwrap29_norm p m _).trans_le (h m hm le_rfl)
  rw [add_mul,one_mul,add_comm b]
  simpa only [sub_add_cancel] using norm_add_le_of_le ha hb

private theorem abel29_cauchy (F : ℕ → Op26 → Op26)
    (hF : ∀ (D : ℕ → Op26) {n m : ℕ}, n ≤ m → ∀ {b : ℝ},
      (∀ j, n ≤ j → j ≤ m → ‖∑ i ∈ Finset.Ico n j, D i‖ ≤ b) →
      ‖∑ i ∈ Finset.Ico n m, F i (D i)‖ ≤ (1 + ∑ i ∈ Finset.Ico n m, T.variation28 i) * b)
    (D : ℕ → Op26) (h : CauchySeq (fun n => ∑ i ∈ Finset.range n, D i)) :
    CauchySeq (fun n => ∑ i ∈ Finset.range n, F i (D i)) := by
  refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
  let M := 1 + ∑' j, T.variation28 j
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg T.var28_nn)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp h (ε/2/M) (div_pos (half_pos he) hM)
  refine ⟨N,fun m hm => ?_⟩
  rw [dist_eq_norm,← Finset.sum_Ico_eq_sub _ hm]
  have hD (j : ℕ) (hj : N ≤ j) (_ : j ≤ m) :
      ‖∑ i ∈ Finset.Ico N j, D i‖ ≤ ε/2/M := by
    rw [Finset.sum_Ico_eq_sub _ hj,← dist_eq_norm]
    exact (hN j hj).le
  apply (hF D hm hD).trans_lt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ))
    (T.var28_sum.sum_le_tsum _ (fun i _ => T.var28_nn i))) (div_pos (half_pos he) hM).le)
  exact (mul_div_cancel₀ (ε/2) hM.ne').trans_lt (half_lt_self he)

theorem cauchy_iff29 (C : ℕ → Ang25 d → Op26) (p : Ang25 d) :
    CauchySeq (fun n => partial28 (routed28 T C) n p) ↔
      CauchySeq (fun n => partial28 C n p) := by
  constructor
  · intro h
    have hu := T.abel29_cauchy (T.unwrap29 p) (T.abel29_inverse p)
      (fun i => T.wrap28 p i (C i p)) h
    simpa only [unwrap_wrap29,partial28] using hu
  exact T.abel29_cauchy (T.wrap28 p) (T.abel28 p) (fun i => C i p)

theorem prefix_iff29 (C : ℕ → Ang25 d → Op26) (p : Ang25 d) (B : Op26) :
    (∃ R, Tendsto (fun n => prefixRem28 T C n p B) atTop (𝓝 R)) ↔
      CauchySeq (fun n => partial28 C n p) := by
  rw [← T.cauchy_iff29 C p]
  constructor
  · rintro ⟨R,hR⟩
    have h := ((T.back_lim p).mul (hR.mul (T.front_lim p))).sub (tendsto_const_nhds (x := B))
    apply Tendsto.cauchySeq (x := T.bottom p * (R * T.top p) - B)
    apply h.congr'
    filter_upwards with n
    have he : T.back p n * (prefixRem28 T C n p B * T.front p n) =
        B + partial28 (routed28 T C) n p := by
      apply ContinuousLinearMap.ext
      intro x
      let D := B + partial28 (routed28 T C) n p
      change T.back p n (T.front p n (D (T.back p n (T.front p n x)))) = D x
      rw [T.back_front,T.back_front]
    rw [he,add_sub_cancel_left]
  intro hh
  obtain ⟨R,hR⟩ := cauchySeq_tendsto_of_complete hh
  exact ⟨_,(T.front_lim p).mul (((tendsto_const_nhds (x := B)).add hR).mul (T.back_lim p))⟩

private theorem abel29_summable (F : ℕ → Op26 → Op26) (h₀ : ∀ i, F i 0 = 0)
    (hF : ∀ (D : ℕ → Op26) {n m : ℕ}, n ≤ m → ∀ {b : ℝ},
      (∀ j, n ≤ j → j ≤ m → ‖∑ i ∈ Finset.Ico n j, D i‖ ≤ b) →
      ‖∑ i ∈ Finset.Ico n m, F i (D i)‖ ≤ (1 + ∑ i ∈ Finset.Ico n m, T.variation28 i) * b)
    (D : ℕ → Op26) (h : Summable D) : Summable (fun i => F i (D i)) := by
  refine summable_iff_vanishing_norm.mpr fun ε he => ?_
  let M := 1 + ∑' j, T.variation28 j
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg T.var28_nn)
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp h (ε/2/M) (div_pos (half_pos he) hM)
  refine ⟨s,fun t ht => ?_⟩
  obtain ⟨m,hm⟩ := (tendsto_finset_range.eventually (eventually_ge_atTop t)).exists
  let E (i : ℕ) := if i ∈ t then D i else 0
  have hsub (j : ℕ) : (Finset.Ico 0 j).filter (fun i => i ∈ t) ⊆ t :=
    fun _ hi => (Finset.mem_filter.mp hi).2
  have hD (j : ℕ) (_ : 0 ≤ j) (_ : j ≤ m) :
      ‖∑ i ∈ Finset.Ico 0 j, E i‖ ≤ ε/2/M := by
    unfold E
    rw [← Finset.sum_filter]
    exact (hs _ (ht.mono_left (hsub j))).le
  have hf : (Finset.Ico 0 m).filter (fun i => i ∈ t) = t := by
    apply Finset.Subset.antisymm (hsub m)
    intro i hi
    exact Finset.mem_filter.mpr ⟨by rw [Nat.Ico_zero_eq_range]; exact hm hi,hi⟩
  have hw (i : ℕ) : F i (E i) = if i ∈ t then F i (D i) else 0 := by
    by_cases hi : i ∈ t <;> simp only [E,hi,if_true,if_false,h₀]
  have hA := hF E (Nat.zero_le m) hD
  simp only [hw,← Finset.sum_filter,hf] at hA
  apply hA.trans_lt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ))
    (T.var28_sum.sum_le_tsum _ (fun i _ => T.var28_nn i))) (div_pos (half_pos he) hM).le)
  exact (mul_div_cancel₀ (ε/2) hM.ne').trans_lt (half_lt_self he)

theorem summable_iff29 (C : ℕ → Ang25 d → Op26) (p : Ang25 d) :
    Summable (fun i => routed28 T C i p) ↔ Summable (fun i => C i p) := by
  constructor
  · intro h
    have hu := T.abel29_summable (T.unwrap29 p) (by simp [unwrap29]) (T.abel29_inverse p)
      (fun i => T.wrap28 p i (C i p)) h
    simpa only [unwrap_wrap29] using hu
  exact T.abel29_summable (T.wrap28 p) (by simp [wrap28]) (T.abel28 p) (fun i => C i p)

end KAMDrift.MatrixNF.Train26


end
end
