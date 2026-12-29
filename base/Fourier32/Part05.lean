import Fourier32.Part04

/- KAMMulti.DiagonalTime -/
section

/-! Along each nonresonant external orbit the good times are exactly two
arithmetic progressions. Outside the same countable set every bounded input
leads to escape on a fixed vector, even if the initial angle was a crest. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {r s : ℝ}
open MeasureTheory
variable {ω ν : Frequency 2} {δ τ : ℝ}

theorem diagonal30_freq (hd : 0 < δ) (hf : Free18 (Fin.append ν ω) δ τ) :
    ω 1 - ω 0 ≠ 0 ∧ ω 1 + ω 0 ≠ 0 := by
  let i := Fin.natAdd 2 (1 : Fin 2)
  let j := Fin.natAdd 2 (0 : Fin 2)
  have hji : i ≠ j := by decide
  have hs (m : Fin 2) (z : ℤ) :
      mode (Pi.single (Fin.natAdd 2 m) z) (Fin.append ν ω) = (z : ℝ) * ω m := by
    unfold mode
    rw [Finset.sum_eq_single (Fin.natAdd 2 m)]
    · rw [Fin.append_right,Pi.single_eq_same]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk,Int.cast_zero,zero_mul]
    simp
  have h (z : ℤ) : ω 1 + (z:ℝ) * ω 0 ≠ 0 := by
    let k : Mode (2+2) := Pi.single i 1 + Pi.single j z
    have hk : k ≠ 0 := by
      intro he
      have e := congrFun he i
      simp [k,Pi.single_eq_of_ne hji] at e
    have he : mode k (Fin.append ν ω) = ω 1 + (z:ℝ) * ω 0 := by
      have hm : mode k (Fin.append ν ω) =
          mode (Pi.single i 1) (Fin.append ν ω) + mode (Pi.single j z) (Fin.append ν ω) := by
        simp only [mode,k,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]
      rw [hm,hs 1,hs 0,Int.cast_one,one_mul]
    intro h₀
    have hx := hf k hk
    rw [he,h₀,abs_zero,zero_mul] at hx
    linarith
  exact ⟨by simpa [sub_eq_add_neg] using h (-1),by simpa using h 1⟩

def diagonalTimes30 (ω b : Frequency 2) : Set ℝ :=
  Set.range (fun k : ℤ => (2*k*Real.pi + b 0 - b 1)/(ω 1 - ω 0)) ∪
  Set.range (fun k : ℤ => ((2*k+1)*Real.pi - b 0 - b 1)/(ω 1 + ω 0))

theorem diagonalTimes30_countable (ω b : Frequency 2) :
    (diagonalTimes30 ω b).Countable :=
  (Set.countable_range _).union (Set.countable_range _)

theorem diagonal30_time_iff (hd : 0 < δ) (hf : Free18 (Fin.append ν ω) δ τ)
    (b : Frequency 2) (t : ℝ) :
    (rot25 ω (base25 b) t 0 : ℂ).im = (rot25 ω (base25 b) t 1 : ℂ).im ↔
    t ∈ diagonalTimes30 ω b := by
  obtain ⟨hm,hp⟩ := diagonal30_freq hd hf
  rw [rot25_base]
  simp only [base25,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Real.sin_eq_sin_iff,diagonalTimes30,Set.mem_union,Set.mem_range]
  constructor
  · rintro ⟨k,h|h⟩
    · exact Or.inl ⟨k,(div_eq_iff hm).mpr (by linarith)⟩
    · exact Or.inr ⟨k,(div_eq_iff hp).mpr (by linarith)⟩
  rintro (⟨k,h⟩|⟨k,h⟩)
  · exact ⟨k,Or.inl (by linarith only [(div_eq_iff hm).mp h])⟩
  · exact ⟨k,Or.inr (by linarith only [(div_eq_iff hp).mp h])⟩

theorem diagonal30_timed (hr : r ≠ 0) (hs : 0 < s) (hs' : s ≤ 1/2)
    (hd : 0 < δ) (hf : Free18 (Fin.append ν ω) δ τ)
    (b : Frequency 2) (C : ℕ → Ang25 2 → Op26)
    (hc : ∀ n, Defect27 ((diagonalTrain30 r (show -2 < s by linarith)).link n) levels25 ω (C n)) :
    let T := diagonalTrain30 r (show -2 < s by linarith)
    (∀ t B, (∃ R, Tendsto (fun n => prefixRem28 T C n (rot25 ω (base25 b) t) B) atTop (𝓝 R))
      ↔ t ∈ diagonalTimes30 ω b) ∧
    (∀ᵐ t : ℝ ∂volume, ∀ B : Op26,
      Tendsto (fun n => ‖prefixRem28 T C n (rot25 ω (base25 b) t) B (atom25 (start25 0))‖)
        atTop atTop) := by
  have hs₀ : -2 < s := by linarith
  constructor
  · intro t B
    exact (doubleMesh29.prefix30 levels25 alternate30 _ (doubleAmp29_sum r hs₀ true)
      ω C hc _ B).trans ((diagonal30_iff hr hs hs' _).trans (diagonal30_time_iff hd hf b t))
  have he : ∀ᵐ t : ℝ ∂volume, t ∉ diagonalTimes30 ω b := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using (diagonalTimes30_countable ω b).measure_zero volume
  filter_upwards [he] with t ht B
  exact diagonal30_vector_escape hr hs₀ hs' _ (mt (diagonal30_time_iff hd hf b t).mp ht) ω C hc B

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMulti.Domain -/
section

/-! At a fixed angle all finite and infinite change-of-coordinate operators
are those of an ordinary single-direction train at the crest, with the
amplitude of each link projected onto its chosen coordinate. This applies
to the operators, not to their time derivatives. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

namespace Mesh29
variable (M : Mesh29) (σ : ℕ → Fin d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (p : Ang25 d) (c : Fin d)

theorem front30_at (n : ℕ) :
    (M.multi30 σ u hu).front p n =
    (M.train c _ (at30_sum σ u hu p)).front (crest26 d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Train26.front,Train26.front,ih]
    apply ContinuousLinearMap.ext
    intro x
    let y := (M.train c _ (at30_sum σ u hu p)).front (crest26 d) n x
    change turn25 (M.hub n) (M.leaf n) ((ripple25 (σ n) (u n)).val p) y =
      turn25 (M.hub n) (M.leaf n) ((ripple25 c (at30 σ u p n)).val
        (fun _ => Circle.exp (Real.pi/2))) y
    rw [ripple25_quarter]
    rfl

theorem back30_at (n : ℕ) :
    (M.multi30 σ u hu).back p n =
    (M.train c _ (at30_sum σ u hu p)).back (crest26 d) n := by
  apply ContinuousLinearMap.ext
  intro x
  have h := (M.multi30 σ u hu).front_back p n x
  rw [M.front30_at σ u hu p c] at h
  have he := congrArg ((M.train c _ (at30_sum σ u hu p)).back (crest26 d) n) h
  rwa [Train26.back_front] at he

theorem top30_at :
    (M.multi30 σ u hu).top p =
    (M.train c _ (at30_sum σ u hu p)).top (crest26 d) :=
  congrArg (limUnder atTop) (funext (M.front30_at σ u hu p c))

theorem bottom30_at :
    (M.multi30 σ u hu).bottom p =
    (M.train c _ (at30_sum σ u hu p)).bottom (crest26 d) :=
  congrArg (limUnder atTop) (funext (M.back30_at σ u hu p c))

theorem domain30_at (a : ℕ → ℝ) (h : M.Ordered a (at30 σ u p)) (x : Space25) :
    InDom27 a ((M.multi30 σ u hu).top p x) ↔ InDom27 a x := by
  rw [M.top30_at σ u hu p (σ 0)]
  exact M.domain a (σ 0) _ (at30_sum σ u hu p) h (crest26 d) x

theorem inverse30_at (a : ℕ → ℝ) (h : M.Ordered a (at30 σ u p)) (x : Space25) :
    InDom27 a ((M.multi30 σ u hu).bottom p x) ↔ InDom27 a x := by
  rw [M.bottom30_at σ u hu p (σ 0)]
  exact M.domain_inv a (σ 0) _ (at30_sum σ u hu p) h (crest26 d) x

end Mesh29

namespace TwoAngles
variable (σ : ℕ → Fin d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (p : Ang25 d)

theorem duo30_domain_iff :
    (∀ x, InDom27 levels25 x → InDom27 levels25 ((duo29.multi30 σ u hu).top p x)) ↔
      duo29.Ordered levels25 (at30 σ u p) := by
  rw [duo29.top30_at σ u hu p (σ 0)]
  exact duo29_domain_iff (σ 0) _ (at30_sum σ u hu p) (crest26 d)
    (by simp [crest26,Circle.coe_exp])

theorem duo30_inverse_iff :
    (∀ j : ℕ, j < 2 → InDom27 levels25
      ((duo29.multi30 σ u hu).bottom p (atom25 (start25 j)))) ↔
      duo29.Ordered levels25 (at30 σ u p) := by
  rw [duo29.bottom30_at σ u hu p (σ 0)]
  exact duo29_inverse_iff (σ 0) _ (at30_sum σ u hu p) (crest26 d)
    (by simp [crest26,Circle.coe_exp])

theorem duo30_vector_escape (ho : ¬duo29.Ordered levels25 (at30 σ u p)) :
    let T := duo29.multi30 σ u hu
    ∃ j : ℕ, j < 2 ∧ ¬ InDom27 levels25 (T.bottom p (atom25 (start25 j))) ∧
      ∀ (ω : Frequency d) (C : ℕ → Ang25 d → Op26), (∀ n, Defect27 (T.link n) levels25 ω (C n)) →
        ∀ B, Tendsto (fun n => ‖prefixRem28 T C n p B (atom25 (start25 j))‖) atTop atTop := by
  have h := mt (duo30_inverse_iff σ u hu p).mp ho
  push Not at h
  obtain ⟨j,hj,he⟩ := h
  refine ⟨j,hj,he,fun ω C hc B => ?_⟩
  have hz : Tame27 (duo29.multi30 σ u hu) (fun _ => 0) ω := by
    apply tame27_ripple _ _ _ (fun _ => 0) (fun _ => le_rfl) _ _ σ u hu (fun _ => rfl)
    · intro n
      change |(0:ℝ) - 0| ≤ 0
      simp
    · simp
  exact vector28_escape C hc hz.regular28.1.some p B _ (atom29_inDom _ _) he

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMMulti.Duo -/
section

/-! Two centres with independent directions and independent profiles. At a
given angle a flat coordinate suppresses exactly its own weighted test.
The other centre is still subject to the sharp cubic-gap threshold. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} (c e : Fin d) (f g : ℕ → ℝ) (p : Ang25 d)

def duoDir30 (n : ℕ) : Fin d := if n % 2 = 0 then c else e
def weave30 (n : ℕ) : ℝ := if n % 2 = 0 then f (n/2) else g (n/2)

theorem sum30_parity (a : ℕ → ℝ) :
    Summable a ↔ Summable (fun k => a (2*k)) ∧ Summable (fun k => a (2*k+1)) := by
  constructor
  · intro h
    exact ⟨h.comp_injective (show Function.Injective (fun k : ℕ => 2*k) by
      intro i j hij
      dsimp only at hij
      omega), h.comp_injective (show Function.Injective (fun k : ℕ => 2*k+1) by
      intro i j hij
      dsimp only at hij
      omega)⟩
  rintro ⟨h,h'⟩
  exact h.even_add_odd h'

theorem weave30_sum_iff :
    (Summable fun n => |weave30 f g n|) ↔
      (Summable fun k => |f k|) ∧ (Summable fun k => |g k|) := by
  rw [sum30_parity]
  simp [weave30,show ∀ k : ℕ, (2*k+1)%2 = 1 by intro k; omega,
    show ∀ k : ℕ, (2*k+1)/2 = k by intro k; omega]

theorem duo30_weave :
    duo29.Ordered levels25 (weave30 f g) ↔
      Square28 highSpokes27 levels25 f ∧ Square28 highSpokes27 levels25 g := by
  have he (n : ℕ) : (duo29.weight levels25 (weave30 f g) n)^2 =
      (highGap27 (n/2) * |weave30 f g n|)^2 := by rw [← duo29_weight,sq_abs]
  rw [duo29_square_iff,sum30_parity]
  simp [he,Square28,highGap27_exact,weave30,show ∀ k : ℕ, (2*k+1)%2 = 1 by intro k; omega,
    show ∀ k : ℕ, (2*k+1)/2 = k by intro k; omega]

theorem scale30_summable_iff (v : ℕ → ℝ) (t : ℝ) (ht : t ≠ 0) :
    (Summable fun n => v n * t) ↔ Summable v := by
  refine ⟨fun h => (h.mul_right t⁻¹).congr ?_,fun h => h.mul_right t⟩
  intro i
  rw [mul_assoc,mul_inv_cancel₀ ht,mul_one]

theorem square30_scale (t : ℝ) :
    Square28 highSpokes27 levels25 (fun k => f k * t) ↔
      t = 0 ∨ Square28 highSpokes27 levels25 f := by
  by_cases ht : t = 0
  · simp [ht,Square28]
  rw [or_iff_right ht]
  simp only [Square28,abs_mul,← mul_assoc,mul_pow,sq_abs]
  exact scale30_summable_iff _ _ (pow_ne_zero 2 ht)

theorem at30_weave :
    at30 (duoDir30 c e) (weave30 f g) p =
      weave30 (fun k => f k * (p c : ℂ).im) (fun k => g k * (p e : ℂ).im) := by
  funext n
  unfold at30 duoDir30 weave30
  split <;> rfl

theorem duo30_project :
    duo29.Ordered levels25 (at30 (duoDir30 c e) (weave30 f g) p) ↔
      ((p c : ℂ).im = 0 ∨ Square28 highSpokes27 levels25 f) ∧
      ((p e : ℂ).im = 0 ∨ Square28 highSpokes27 levels25 g) := by
  rw [at30_weave,duo30_weave,square30_scale,square30_scale]

variable {r β δ : ℝ}

theorem duo30_power_sum (hr : r ≠ 0) (hβ : 1 < β) (hδ : 1 < δ) :
    Summable fun n => |weave30 (plainAmp28 r β) (plainAmp28 r δ) n| :=
  (weave30_sum_iff _ _).mpr ⟨(plainAmp28_sum_iff hr β).mpr hβ,
    (plainAmp28_sum_iff hr δ).mpr hδ⟩

theorem duo30_power (hr : r ≠ 0) (β δ : ℝ) (q : Ang25 d) :
    duo29.Ordered levels25
      (at30 (duoDir30 c e) (weave30 (plainAmp28 r β) (plainAmp28 r δ)) q) ↔
      ((q c : ℂ).im = 0 ∨ 7/2 < β) ∧ ((q e : ℂ).im = 0 ∨ 7/2 < δ) := by
  rw [duo30_project,plainAmp28_square_iff hr,plainAmp28_square_iff hr]

theorem duo30_power_domain (hr : r ≠ 0) (hβ : 1 < β) (hδ : 1 < δ) (q : Ang25 d) :
    let T := duo29.multi30 (duoDir30 c e) _ (duo30_power_sum hr hβ hδ)
    (∀ x, InDom27 levels25 x → InDom27 levels25 (T.top q x)) ↔
      ((q c : ℂ).im = 0 ∨ 7/2 < β) ∧ ((q e : ℂ).im = 0 ∨ 7/2 < δ) :=
  (duo30_domain_iff _ _ _ q).trans (duo30_power c e hr β δ q)

theorem duo30_power_escape (hr : r ≠ 0) (hβ : 1 < β) (hδ : 1 < δ) (q : Ang25 d)
    (ho : ((q c : ℂ).im ≠ 0 ∧ β ≤ 7/2) ∨ ((q e : ℂ).im ≠ 0 ∧ δ ≤ 7/2)) :
    let T := duo29.multi30 (duoDir30 c e) _ (duo30_power_sum hr hβ hδ)
    ∃ j : ℕ, j < 2 ∧ ¬ InDom27 levels25 (T.bottom q (atom25 (start25 j))) ∧
      ∀ (ω : Frequency d) (C : ℕ → Ang25 d → Op26), (∀ n, Defect27 (T.link n) levels25 ω (C n)) →
        ∀ B, Tendsto (fun n => ‖prefixRem28 T C n q B (atom25 (start25 j))‖) atTop atTop := by
  apply duo30_vector_escape
  rw [duo30_power c e hr]
  rintro ⟨hA,hB⟩
  rcases ho with ⟨ha,ht⟩|⟨hb,ht⟩
  · exact (not_lt.mpr ht) (hA.resolve_left ha)
  exact (not_lt.mpr ht) (hB.resolve_left hb)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMulti.Main -/
section

/-! Passage to the same KAM selection. The internal frequency and
action are fixed before any of the direction schedules are chosen. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology


def Shared30 (ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ u : ℝ) (Z : Chart24 2),
    (ω,u) ∈ K ∧ 0 < δ ∧ Free18 (Fin.append ν ω) δ 6 ∧
    (∀ c : Fin 2, ω c ≠ 0) ∧
    ∀ (M : Mesh29) (σ : ℕ → Fin 2) (v : ℕ → ℝ) (hv : Summable fun n => |v n|),
      M.Split30 levels25 σ v →
      let T := M.multi30 σ v hv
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

theorem Witness28.shared30 {ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}
    (H : Witness28 ω K) : Shared30 ω K := by
  obtain ⟨Ψ,ν,δ,u,Z,hu,hd,hf,hw,hall⟩ := H
  refine ⟨Ψ,ν,δ,u,Z,hu,hd,hf,hw,fun M σ v hv ho => ?_⟩
  exact ⟨fun p => M.domain30_at σ v hv p levels25 (ho.at_angle p),
    fun p => M.inverse30_at σ v hv p levels25 (ho.at_angle p),
    hall _ ((M.regular30 levels25 σ v hv ω).mpr ho) (M.onStrip30 σ v hv _)⟩

theorem Witness28.separate30 {ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}
    (H : Witness28 ω K) : Separate30 ω := by
  obtain ⟨_,ν,δ,_,_,_,hd,hf,hw,_⟩ := H
  obtain ⟨hm,hp⟩ := diagonal30_freq hd hf
  have h : |ω 1| ≠ |ω 0| := by
    intro he
    rcases abs_eq_abs.mp he with he|he
    · exact hm (sub_eq_zero.mpr he)
    exact hp (by rw [he]; ring)
  refine ⟨hw,fun i j e => ?_⟩
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h e.symm).elim
  · exact (h e).elim
  · rfl

theorem test30_split {ω : Frequency 2} {P : Set (Ang25 2)} (ht : Test30 ω P)
    (M : Mesh29) (σ : ℕ → Fin 2) (u : ℕ → ℝ) (hu : Summable fun n => |u n|)
    (C : ℕ → Ang25 2 → Op26) (hc : ∀ n, Defect27 ((M.multi30 σ u hu).link n) levels25 ω (C n))
    (hp : ∀ p ∈ P, M.Success30 σ u hu C p) : M.Split30 levels25 σ u :=
  (M.uniform30 levels25 σ u hu ω C hc 0).mp (ht M σ u hu C hc hp 0)

theorem multi_example30 :
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss26 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ ω ∈ S, Ordered28 ω sizes20 (forcing amplitude20) repeats18 (G ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Shared30 ω K ∧ Separate30 ω ∧
        (∀ᶠ h in 𝓝[>] (0:ℝ), (∀ b, Test30 ω (probesAt30 ω b h 4)) ∧
          ∃ b, ¬Test30 ω (probesAt30 ω b h 3)) ∧
        ∀ (r s : ℝ), r ≠ 0 → ∀ hs : 0 < s, s ≤ 1/2 →
          let T := quartetTrain30 r hs
          quad29.Split30 levels25 quadDir30 (quartet29 r s) ∧
          ¬Summable (fun i => (quad29.weight levels25 (quartet29 r s) i)^2) ∧
          Regular28 T levels25 ω ∧ ¬Nonempty (Control27 T levels25 ω) ∧
          T.OnStrip (1/2) ∧ ¬T.Local ∧
          (∀ᶠ k in atTop, ¬Commute (T.stepOp (crest26 2) (4*k)) (T.stepOp (crest26 2) (4*k+1))) ∧
          ∀ (h l : ℝ), ¬Column27 (T.generator ω levels25 drive23 h l) ∧
            ∀ (m j : Fin 2) (k : ℕ),
              T.generator ω levels25 drive23 h l 0 m (atom25 (start25 j))
                (highSpokes27.leaf k) = symbol (midAmp28 r k * ω j) ∧
              T.generator ω levels25 drive23 h l 0 m (atom25 (start25 j))
                (highSpokes27.leaf k) ≠ 0 := by
  obtain ⟨S,hS,G,J,K,hR,hL,h⟩ := square_example28
  refine ⟨S,hS,G,J,K,hR,hL,fun ω hw => ?_⟩
  obtain ⟨hb,ht,_⟩ := h ω hw
  refine ⟨hb,ht.shared30,ht.separate30,grid30_sharp (by decide) ht.separate30,
    fun r s hr hs hs' => ?_⟩
  have hu := quartet29_sum r (show -2 < s by linarith)
  exact ⟨quartet30_split r hs,quartet29_no_square hr hs',
    (quad29.regular30 levels25 quadDir30 _ hu ω).mpr (quartet30_split r hs),
    mt (quad29.absolute30 levels25 quadDir30 _ hu ω).mp (quartet29_never_abs hr s),
    quad29.onStrip30 quadDir30 _ hu _,quartet30_not_local r hs,quartet30_noncommute hr hs,
    fun u l => ⟨quartet30_not_sparse hr hs ω u l (ht.coord 0),
      fun m j k => ⟨quartet30_entry r hs ω u l m j k,
        quartet30_nonzero hr hs ω u l m j k (ht.coord j)⟩⟩⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMMulti.Phase -/
section

/-! A proper coefficient subspace is hit by the sine map only on a null set.
A missing coordinate axis gives countable intersections on parallel lines.
Commuting the two almost-everywhere quantifiers then uses only translation
invariance of Lebesgue measure on the phase lifts. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology MeasureTheory
variable {d : ℕ}

theorem sine30_base (b : Fin d → ℝ) (i : Fin d) :
    sine30 (base25 b) i = Real.sin (b i) := by
  simp [sine30,base25,Circle.coe_exp]

theorem sine30_lift_continuous :
    Continuous (fun b : Fin d → ℝ => sine30 (base25 b)) := by
  apply continuous_pi
  intro i
  simp only [sine30_base]
  exact Real.continuous_sin.comp (continuous_apply i)

theorem sine30_shift_diff (b : Fin d → ℝ) (j : Fin d) (t v : ℝ) :
    sine30 (base25 (b + t • Pi.single j (1:ℝ))) -
      sine30 (base25 (b + v • Pi.single j (1:ℝ))) =
      (Real.sin (b j + t) - Real.sin (b j + v)) • Pi.single j (1:ℝ) := by
  funext i
  by_cases h : i = j
  · subst i
    simp [sine30_base]
  simp [sine30_base,Pi.single_eq_of_ne h]

theorem sine30_line_countable (V : Submodule ℝ (Fin d → ℝ)) (j : Fin d)
    (hj : Pi.single j (1:ℝ) ∉ V) (b : Fin d → ℝ) :
    {t : ℝ | sine30 (base25 (b + t • Pi.single j (1:ℝ))) ∈ V}.Countable := by
  by_cases h : ∃ v : ℝ, sine30 (base25 (b + v • Pi.single j (1:ℝ))) ∈ V
  · obtain ⟨v,hv⟩ := h
    let f : ℤ → ℝ := fun k => 2*k*Real.pi + v
    let g : ℤ → ℝ := fun k => (2*k+1)*Real.pi - 2*b j - v
    apply ((Set.countable_range f).union (Set.countable_range g)).mono
    intro t ht
    have h₀ := V.sub_mem hv ht
    rw [sine30_shift_diff] at h₀
    have he : Real.sin (b j + v) = Real.sin (b j + t) := by
      by_contra h₁
      exact hj ((V.smul_mem_iff (sub_ne_zero.mpr h₁)).mp h₀)
    obtain ⟨k,hk|hk⟩ := Real.sin_eq_sin_iff.mp he
    · exact Or.inl ⟨k,by unfold f; linarith⟩
    exact Or.inr ⟨k,by unfold g; linarith⟩
  apply Set.countable_empty.mono
  exact fun t ht => (h ⟨t,ht⟩).elim

theorem sine30_null (V : Submodule ℝ (Fin d → ℝ)) (hV : V ≠ ⊤) :
    volume {b : Fin d → ℝ | sine30 (base25 b) ∈ V} = 0 := by
  obtain ⟨j,hj⟩ := not_forall.mp (mt (submodule30_top V).mpr hV)
  let e : Fin d → ℝ := Pi.single j 1
  let P (b : Fin d → ℝ) (t : ℝ) := sine30 (base25 (b + t • e)) ∉ V
  have hm : MeasurableSet {x : (Fin d → ℝ) × ℝ | P x.1 x.2} := by
    have hcont : Continuous (fun x : (Fin d → ℝ) × ℝ => sine30 (base25 (x.1 + x.2 • e))) :=
      sine30_lift_continuous.comp (continuous_fst.add (continuous_snd.smul continuous_const))
    exact (V.closed_of_finiteDimensional.isOpen_compl.preimage hcont).measurableSet
  have he : ∀ᵐ b : Fin d → ℝ ∂volume, ∀ᵐ t : ℝ ∂volume, P b t := by
    refine Eventually.of_forall (fun b => ?_)
    rw [ae_iff]
    simpa only [P,e,not_not] using (sine30_line_countable V j hj b).measure_zero volume
  have he' : ∀ᵐ t : ℝ ∂volume, ∀ᵐ b : Fin d → ℝ ∂volume, P b t :=
    (Measure.ae_ae_comm (p := P) hm).mp he
  obtain ⟨t,ht⟩ := he'.exists
  rw [ae_iff] at ht
  simp only [P,not_not] at ht
  rw [← measure_preimage_add_right volume (t • e)]
  exact ht

namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (σ : ℕ → Fin d) (u : ℕ → ℝ)

theorem phase30_null (h : ¬M.Split30 a σ u) :
    volume {b : Fin d → ℝ | M.Ordered a (at30 σ u (base25 b))} = 0 :=
  sine30_null (M.good30 a σ u) (mt (M.good30_top a σ u).mp h)

variable (hu : Summable fun n => |u n|) (ω : Frequency d)
variable (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((M.multi30 σ u hu).link n) a ω (C n))
include hc

theorem prefix30_null (h : ¬M.Split30 a σ u) :
    volume {b : Fin d → ℝ | ∃ B R : Op26,
      Tendsto (fun n => prefixRem28 (M.multi30 σ u hu) C n (base25 b) B) atTop (𝓝 R)} = 0 := by
  apply measure_mono_null _ (M.phase30_null a σ u h)
  rintro b ⟨B,hB⟩
  exact (M.prefix30 a σ u hu ω C hc _ B).mp hB

theorem positive30_iff {E : Set (Fin d → ℝ)} (hE : 0 < volume E) :
    (∀ b ∈ E, ∃ B R : Op26,
      Tendsto (fun n => prefixRem28 (M.multi30 σ u hu) C n (base25 b) B) atTop (𝓝 R)) ↔
      M.Split30 a σ u := by
  constructor
  · intro h
    by_contra h'
    exact hE.ne' (measure_mono_null (fun b hb => h b hb) (M.prefix30_null a σ u hu ω C hc h'))
  intro h b _
  exact ⟨0,(M.prefix30 a σ u hu ω C hc _ 0).mpr (h.at_angle _)⟩

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMMulti.Estimates -/
section

/-! Quantitative truncation and spectral stability for arbitrary direction schedules. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}
namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (σ : ℕ → Fin d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d)

def Radius30 (n : ℕ) (r : ℝ) : Prop := ∀ p, M.Radius29 a (at30 σ u p) n r

theorem radius30_of_parts (n : ℕ) (b : Fin d → ℝ)
    (hb : ∀ j, M.Radius29 a (part30 σ u j) n (b j)) :
    M.Radius30 a σ u n (∑ j, b j) := by
  intro p m hm
  have ht (i : ℕ) : M.term a (at30 σ u p) i =
      ∑ j, ((p j : ℂ).im : ℂ) • M.term a (part30 σ u j) i := by
    rw [Finset.sum_eq_single (σ i)]
    · simp only [term,weight,at30,part30,if_true,Complex.ofReal_mul,smul_smul]
      congr 1
      ring
    · intro j _ hj
      simp [term,weight,part30,Ne.symm hj]
    · simp
  simp only [ht]
  rw [Finset.sum_comm]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [← Finset.smul_sum,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((Complex.abs_im_le_norm _).trans_eq
    (Circle.norm_coe _))).trans (hb j m hm)

variable (H : Control28 (M.multi30 σ u hu) a ω)

theorem interval30_le (p : Ang25 d) (n : ℕ) {r : ℝ} (hr : M.Radius30 a σ u n r)
    (m : ℕ) (hm : n ≤ m) :
    ‖∑ i ∈ Finset.Ico n m, H.C i p‖ ≤ r/2 + tail28 (fun i => |u i|) n * (‖ω‖ + 4*r) := by
  have hs : M.Radius29 a u n r := by
    simpa only [at30_crest] using hr (crest26 d)
  have hw (i : ℕ) (hi : n ≤ i) : |M.weight a u i| ≤ 2*r := by
    have e := norm_sub_le (∑ k ∈ Finset.Ico n (i+1), M.term a u k)
      (∑ k ∈ Finset.Ico n i, M.term a u k)
    apply (M.weight_le a u i).trans
    have b := e.trans (add_le_add (hs _ (Nat.le_succ_of_le hi)) (hs _ hi))
    rw [Finset.sum_Ico_succ_top hi,add_sub_cancel_left,← two_mul] at b
    exact b
  have herr : ‖∑ i ∈ Finset.Ico n m, M.error a (σ i) u H.C i p‖ ≤
      tail28 (fun i => |u i|) n * (‖ω‖ + 4*r) := by
    apply (norm_sum_le _ _).trans
    have hr0 := (norm_nonneg _).trans (hs n le_rfl)
    apply le_trans _ (mul_le_mul_of_nonneg_right (ico28_le hu (fun _ => abs_nonneg _) hm)
      (by positivity : 0 ≤ ‖ω‖ + 4*r))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    apply (M.error29 a (σ i) u hu ω i (H.defect i) p).trans
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith only [hw i (Finset.mem_Ico.mp hi).1]
  have he (i : ℕ) : scale29 (σ i) p • M.term a u i =
      (-(1:ℂ)/2) • M.term a (at30 σ u p) i := by
    simp only [term,weight,scale29,at30,Complex.ofReal_mul,smul_smul]
    congr 1
    ring
  simp only [error,he,Finset.sum_sub_distrib,← Finset.smul_sum] at herr
  have hh := norm_add_le_of_le herr ((norm_smul_le _ _).trans
    (mul_le_mul (show ‖-(1:ℂ)/2‖ ≤ 1/2 by norm_num) (hr p m hm)
      (norm_nonneg _) (by norm_num : 0 ≤ (1:ℝ)/2)))
  rw [sub_add_cancel] at hh
  exact hh.trans_eq (by ring)

/-- Drift error budget. The signed radius need not control any absolute sum. -/
def budget30 (n : ℕ) (r : ℝ) : ℝ :=
  (1 + tail28 (M.multi30 σ u hu).variation28 n) *
    (r/2 + tail28 (fun i => |u i|) n * (‖ω‖ + 4*r))

theorem drift30_le (p : Ang25 d) (n : ℕ) {r : ℝ} (hr : M.Radius30 a σ u n r) :
    ‖H.total p - H.drift n p‖ ≤ M.budget30 σ u hu ω n r := by
  let T := M.multi30 σ u hu
  have hb := M.interval30_le a σ u hu ω H p n hr
  apply H.increment_bare.tail n p
  intro m hm
  apply (T.abel28 p (fun i => H.C i p) hm (fun j hj _ => hb j hj)).trans
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (ico28_le T.var28_sum T.var28_nn hm)) ((norm_nonneg _).trans (hb m hm))

theorem total30_le (p : Ang25 d) {s : ℝ} (hs : M.Radius30 a σ u 0 s) :
    ‖H.total p‖ ≤ M.budget30 σ u hu ω 0 s := by
  simpa only [Control28.drift_zero,sub_zero] using M.drift30_le a σ u hu ω H p 0 hs

theorem truncation30_le (p : Ang25 d) (n : ℕ) (B : Op26) {s r : ℝ}
    (hs : M.Radius30 a σ u 0 s) (hr : M.Radius30 a σ u n r) :
    ‖H.truncation n p B - H.remainder p B‖ ≤
      2 * (‖B‖ + M.budget30 σ u hu ω 0 s) * (∑' j, |u (n+j)|) + M.budget30 σ u hu ω n r := by
  apply (H.truncation_tail n p B).trans
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (M.total30_le a σ u hu ω H p hs)) zero_le_two)
    (tsum_nonneg fun _ => abs_nonneg _)) (M.drift30_le a σ u hu ω H p n hr)

theorem budget30_zero {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => M.budget30 σ u hu ω n (r n)) atTop (𝓝 0) := by
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).add (tail28_zero (M.multi30 σ u hu).var28_sum)
  have h2 := (tendsto_const_nhds (x := ‖ω‖)).add (hr.const_mul 4)
  simpa only [budget30,zero_div,zero_mul,add_zero,mul_zero] using
    h1.mul ((hr.div_const 2).add ((tail28_zero hu).mul h2))

variable {a ω} {b : ℕ → ℝ} {ν : Frequency d} (K : Control28 (M.multi30 σ u hu) b ν)

def diff30 : Control28 (M.multi30 σ u hu) (a-b) (ω-ν) where
  C := H.C - K.C
  cont i := (H.cont i).sub (K.cont i)
  defect i := (H.defect i).sub_ripple (K.defect i) (c := σ i) (u := u i) rfl
  bare := by
    intro ε he
    obtain ⟨N,hN⟩ := H.bare _ (half_pos he)
    obtain ⟨L,hL⟩ := K.bare _ (half_pos he)
    refine ⟨max N L, fun n hn m hm p => ?_⟩
    simp only [Pi.sub_apply, Finset.sum_sub_distrib]
    exact (norm_sub_le _ _).trans ((add_le_add (hN n (le_trans (le_max_left ..) hn) m hm p)
      (hL n (le_trans (le_max_right ..) hn) m hm p)).trans_eq (add_halves ε))

theorem diff30_total (p : Ang25 d) :
    (M.diff30 σ u hu H K).total p = H.total p - K.total p := by
  apply tendsto_nhds_unique ((M.diff30 σ u hu H K).drift_uniform.tendsto_at p)
  apply ((H.drift_uniform.tendsto_at p).sub (K.drift_uniform.tendsto_at p)).congr'
  filter_upwards with n
  dsimp only [Control28.drift]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let T := M.multi30 σ u hu
  change T.wrap28 p i (H.C i p) - T.wrap28 p i (K.C i p) = T.wrap28 p i (H.C i p - K.C i p)
  simp only [Train26.wrap28,sub_mul,mul_sub]

/-- Simultaneously vary spectrum, frequency and bounded input at fixed train.
The spectral contribution uses the signed sums of the difference spectrum. -/
theorem rem_diff30 (p : Ang25 d) (A B : Op26) {r : ℝ} (hr : M.Radius30 (a-b) σ u 0 r) :
    ‖H.remainder p A - K.remainder p B‖ ≤ ‖A-B‖ + M.budget30 σ u hu (ω-ν) 0 r := by
  have ht := M.total30_le (a-b) σ u hu (ω-ν) (M.diff30 σ u hu H K) p hr
  rw [diff30_total] at ht
  let T := M.multi30 σ u hu
  have hb := norm_add_le_of_le (le_refl ‖A-B‖) ht
  rw [← add_sub_add_comm] at hb
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hb) fun x => ?_
  simp only [sub_apply,Control28.remainder,ContinuousLinearMap.comp_apply,← map_sub,
    Train26.top_norm]
  exact (((A + H.total p) - (B + K.total p)).le_of_opNorm_le hb (T.bottom p x)).trans_eq
    (by rw [T.bottom_norm])

end Mesh29
end KAMDrift.MatrixNF
end

end

/- KAMFourier.Phase -/
section

/-! A layer driven by a lattice character. Its rate uses the signed dot product
with the external frequency, while the uniform cost uses the dual ℓ¹ length. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

def char31 (k : Mode d) (p : Ang25 d) : Circle := ∏ j, p j ^ k j

theorem char31_cont (k : Mode d) : Continuous (char31 k) := by
  unfold char31
  fun_prop

theorem char31_base (k : Mode d) (b : Frequency d) :
    char31 k (base25 b) = Circle.exp (mode k b) := by
  unfold char31 base25 mode
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.prod_insert hj,Finset.sum_insert hj,Circle.exp_add,
      Circle.exp_intCast_mul,ih]

theorem char31_zero (k : Mode d) : char31 k (base25 0) = 1 := by
  simp [char31_base,mode]

theorem char31_one (k : Mode d) : char31 k 1 = 1 := by simp [char31]

theorem mode31_path (k : Mode d) (b ω : Frequency d) (t : ℝ) :
    mode k (b+t • ω) = mode k b + t * mode k ω := by
  simp only [mode, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

theorem mode31_deriv (k : Mode d) (ω b : Frequency d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mode k (b+s • ω)) (mode k ω) t := by
  simpa [mode31_path] using ((hasDerivAt_id' t).mul_const (mode k ω)).const_add (mode k b)

def ext31 (k : Mode d) (u : ℝ) (z : Point d) : ℂ :=
  Complex.exp ((u : ℂ) * Complex.sin (∑ j, (k j : ℂ) * z j) * Complex.I)

open scoped ContDiff in
theorem ext31_smooth (k : Mode d) (u : ℝ) : ContDiff ℂ ∞ (ext31 k u) := by
  unfold ext31
  fun_prop

theorem ext31_lift (k : Mode d) (u : ℝ) (b : Frequency d) :
    ext31 k u (lift b) = (Circle.exp (u * (char31 k (base25 b) : ℂ).im) : ℂ) := by
  rw [char31_base, Circle.coe_exp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  simp only [ext31, lift, mode, Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_sum,
    Complex.ofReal_intCast]

def ripple31 (k : Mode d) (u : ℝ) : Phase25 d where
  val p := Circle.exp (u * (char31 k p : ℂ).im)
  rate ω p := u * mode k ω * (char31 k p : ℂ).re
  cont := Circle.exp.continuous.comp
    (continuous_const.mul (Complex.continuous_im.comp (char31_cont k).subtype_val))
  deriv := by
    intro ω b t
    change HasDerivAt (fun s : ℝ =>
      (Circle.exp (u * (char31 k (base25 (b+s • ω)) : ℂ).im) : ℂ))
      (Complex.I * ((u * mode k ω * (char31 k (base25 (b+t • ω)) : ℂ).re : ℝ) : ℂ) *
        (Circle.exp (u * (char31 k (base25 (b+t • ω)) : ℂ).im) : ℂ)) t
    simp only [char31_base,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re]
    have h : HasDerivAt (fun s : ℝ => u * Real.sin (mode k (b+s • ω)))
        (u * mode k ω * Real.cos (mode k (b+t • ω))) t := by
      convert! (mode31_deriv k ω b t).sin.const_mul u using 1
      ring
    exact circle_deriv25 h

theorem ext31_real (k : Mode d) (u : ℝ) (b : Frequency d) :
    ext31 k u (lift b) = ((ripple31 k u).val (base25 b) : ℂ) :=
  ext31_lift k u b

theorem ripple31_small (k : Mode d) (u : ℝ) (p : Ang25 d) :
    ‖((ripple31 k u).val p : ℂ) - 1‖ ≤ |u| := by
  change ‖(Circle.exp (u * (char31 k p : ℂ).im) : ℂ) - 1‖ ≤ _
  rw [Circle.coe_exp, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_im_le_norm _).trans
    (Circle.norm_coe _).le)

theorem ripple31_rate (k : Mode d) (u : ℝ) (ω : Frequency d) :
    Continuous ((ripple31 k u).rate ω) ∧
      ∀ p, |(ripple31 k u).rate ω p| ≤ |u| * length₁ k * ‖ω‖ := by
  constructor
  · exact continuous_const.mul (Complex.continuous_re.comp (char31_cont k).subtype_val)
  intro p
  have h : |mode k ω| ≤ length₁ k * ‖ω‖ := by simpa [mode] using mode_sub_le k ω 0
  change |u * mode k ω * (char31 k p : ℂ).re| ≤ _
  rw [abs_mul,abs_mul,mul_assoc |u| (length₁ k)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  exact mul_le_of_le_one_right (by positivity)
    ((Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le)

theorem ripple31_entire (k : Mode d) (u : ℝ) : (ripple31 k u).Entire :=
  ⟨ext31 k u, (ext31_smooth k u).differentiable (by simp), ext31_lift k u⟩

end KAMDrift.MatrixNF

end
end

/- KAMFourier.Loss -/
section

/-! Weighted budgets for an ordered sequence of Fourier layers. The same
mode may occur arbitrarily many times. Passing to a smaller strip absorbs
all polynomial moments, including the factor from angular velocity. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ σ : ℝ} {k : ℕ → Mode d} {u : ℕ → ℝ}

def Weighted31 (ρ : ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ) : Prop :=
  Summable fun n => |u n| * stripWeight ρ (k n)

theorem length31_nonneg (v : Mode d) : 0 ≤ length₁ v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem Weighted31.mono (hw : Weighted31 ρ k u) (h : σ ≤ ρ) : Weighted31 σ k u := by
  unfold Weighted31 stripWeight at *
  exact hw.of_nonneg_of_le (fun _ => by positivity) (fun n =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h (length31_nonneg (k n)))) (abs_nonneg _))

theorem Weighted31.plain (hw : Weighted31 ρ k u) (hρ : 0 ≤ ρ) :
    Summable fun n => |u n| := by
  simpa only [Weighted31,stripWeight,zero_mul,Real.exp_zero,mul_one] using hw.mono hρ

theorem Weighted31.summable (hw : Weighted31 ρ k u) :
    Summable fun n => |u n| * stripWeight ρ (k n) := hw

theorem Weighted31.term_le (hw : Weighted31 ρ k u) (i : ℕ) :
    |u i| * stripWeight ρ (k i) ≤ ∑' n, |u n| * stripWeight ρ (k n) :=
  hw.summable.le_tsum i (fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)

theorem factorial31 (h : σ < ρ) (m : ℕ) (v : Mode d) :
    stripWeight σ v * length₁ v ^ m ≤
      ((m.factorial : ℝ) / (ρ - σ) ^ m) * stripWeight ρ v := by
  have hg : 0 < ρ - σ := sub_pos.mpr h
  have he := Real.pow_div_factorial_le_exp _ (mul_nonneg hg.le (length31_nonneg v)) m
  rw [mul_pow,div_le_iff₀ (by positivity : (0:ℝ) < m.factorial)] at he
  unfold stripWeight
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hg m)]
  calc
    _ = Real.exp (σ * length₁ v) * ((ρ-σ)^m * length₁ v^m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc,← Real.exp_add,show σ * length₁ v +
                    (ρ-σ) * length₁ v = ρ * length₁ v by ring,mul_comm]

theorem Weighted31.absorb (hw : Weighted31 ρ k u) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {A : ℝ} (hb : ∀ n, stripWeight σ (k n) * f n ≤ A * stripWeight ρ (k n)) :
    Summable (fun n => |u n| * stripWeight σ (k n) * f n) ∧
      (∑' n, |u n| * stripWeight σ (k n) * f n) ≤
        A * ∑' n, |u n| * stripWeight ρ (k n) := by
  have ha := hw.summable.mul_left A
  have h (n : ℕ) : |u n| * stripWeight σ (k n) * f n ≤ A * (|u n| * stripWeight ρ (k n)) := by
    rw [mul_assoc,mul_left_comm A]
    exact mul_le_mul_of_nonneg_left (hb n) (abs_nonneg _)
  have hh := ha.of_nonneg_of_le
    (fun n => mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (hf n)) h
  rw [← tsum_mul_left]
  exact ⟨hh,hh.tsum_le_tsum h ha⟩

theorem Weighted31.moment (hw : Weighted31 ρ k u) (h : σ < ρ) (m : ℕ) :
    Summable (fun n => |u n| * stripWeight σ (k n) * length₁ (k n) ^ m) ∧
      (∑' n, |u n| * stripWeight σ (k n) * length₁ (k n) ^ m) ≤
        ((m.factorial : ℝ) / (ρ-σ) ^ m) * ∑' n, |u n| * stripWeight ρ (k n) :=
  hw.absorb _ (fun n => pow_nonneg (length31_nonneg (k n)) m) (fun _ => factorial31 h m _)

/-- The smaller continuous optimum is also valid for nonintegral orders. -/
theorem Weighted31.realMoment (hw : Weighted31 ρ k u) (h : σ < ρ) {a : ℝ} (ha : 0 < a) :
    Summable (fun n => |u n| * stripWeight σ (k n) * length₁ (k n) ^ a) ∧
      (∑' n, |u n| * stripWeight σ (k n) * length₁ (k n) ^ a) ≤
        loss a (ρ-σ) * ∑' n, |u n| * stripWeight ρ (k n) := by
  refine hw.absorb _ (fun n => Real.rpow_nonneg (length31_nonneg (k n)) a) ?_
  intro n
  simpa only [sub_sub_cancel,stripWeight] using
    exp_absorption ρ (length31_nonneg (k n)) ha (sub_pos.mpr h)

theorem Weighted31.first (hw : Weighted31 ρ k u) (hρ : 0 < ρ) :
    Summable fun n => |u n| * length₁ (k n) := by
  simpa only [stripWeight,zero_mul,Real.exp_zero,mul_one,pow_one] using (hw.moment hρ 1).1

end KAMDrift.MatrixNF

end
end

/- KAMFourier.Basic -/
section

/-! Integral Fourier characters with no degree bound. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

def at31 (k : ℕ → Mode d) (u : ℕ → ℝ) (p : Ang25 d) (n : ℕ) : ℝ :=
  u n * (char31 (k n) p : ℂ).im

theorem at31_le (k : ℕ → Mode d) (u : ℕ → ℝ) (p : Ang25 d) (n : ℕ) :
    |at31 k u p n| ≤ |u n| := by
  rw [at31,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _))

theorem at31_sum (k : ℕ → Mode d) (u : ℕ → ℝ) (hu : Summable fun n => |u n|) (p : Ang25 d) :
    Summable fun n => |at31 k u p n| :=
  hu.of_nonneg_of_le (fun _ => abs_nonneg _) (at31_le k u p)

def Spokes27.mesh31 (S : Spokes27) : Mesh29 := ⟨fun _ => start25 0,S.leaf,S.sep⟩

theorem at31_base (k : ℕ → Mode d) (u : ℕ → ℝ) (b : Frequency d) (n : ℕ) :
    at31 k u (base25 b) n = u n * Real.sin (mode (k n) b) := by
  rw [at31,char31_base,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]

namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d)

def fourier31 : Train26 d where
  link n := ⟨.pair (M.hub n) (M.leaf n) (M.sep n),ripple31 (k n) (u n)⟩
  cost n := |u n|
  summable := hu
  bound n := ripple31_small (k n) (u n)

def Signed31 : Prop := Bare28 (fun n p => M.term a (at31 k u p) n)

theorem singles31 : (M.fourier31 k u hu).Singles := fun n => ⟨M.hub n,M.leaf n,M.sep n,rfl⟩

theorem defects31 :
    ∃ C : ℕ → Ang25 d → Op26, (∀ n, Continuous (C n)) ∧
      ∀ n, Defect27 ((M.fourier31 k u hu).link n) a ω (C n) := by
  choose C hc ht _ using fun i => defect27_exists ((M.fourier31 k u hu).link i) a ω
    |a (M.hub i)-a (M.leaf i)| (abs_nonneg _)
    (show Gap27 ((M.fourier31 k u hu).link i).mask a |a (M.hub i)-a (M.leaf i)| from le_rfl)
    (ripple31_rate (k i) (u i) ω).1
  exact ⟨C,ht,hc⟩

theorem tame31 (hv : Summable fun n => |u n| * length₁ (k n))
    (hg : Summable fun n => |a (M.hub n) - a (M.leaf n)| * |u n|) :
    Tame27 (M.fourier31 k u hu) a ω := by
  refine ⟨fun n => |a (M.hub n) - a (M.leaf n)|,fun n => |u n| * length₁ (k n) * ‖ω‖,
    fun _ => abs_nonneg _,fun _ => le_rfl,fun i => (ripple31_rate (k i) (u i) ω).1,
    fun i => (ripple31_rate (k i) (u i) ω).2,?_⟩
  apply ((hg.mul_right (1/2)).add (hv.mul_right ‖ω‖)).congr
  intro i
  simp only [fourier31]
  ring

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Linear -/
section

/-! Freezing the real phase keeps the full diagonal commutator.
Only the angular velocity has to be added back. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d)
variable (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((M.fourier31 k u hu).link n) a ω (C n))
include hc

theorem transfer31_le (p : Ang25 d) (D : ℕ → Ang25 1 → Op26)
    (hd : ∀ n, Defect27 ((M.train (0 : Fin 1) _ (at31_sum k u hu p)).link n) a 0 (D n)) (i : ℕ) :
    ‖C i p - D i (crest26 1)‖ ≤ |u i| * length₁ (k i) * ‖ω‖ := by
  let L := (M.fourier31 k u hu).link i
  have hg : Gap27 L.mask (fun _ => 0) 0 := by
    change |(0 : ℝ) - 0| ≤ 0
    simp
  obtain ⟨F,hf,_,hb⟩ := defect27_exists L (fun _ => 0) ω 0 le_rfl hg
    (ripple31_rate (k i) (u i) ω).1
  have he : C i p - D i (crest26 1) = F p := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext j
    have h₁ := hc i p x j
    have h₂ := hd i (crest26 1) x j
    have h₃ := hf p x j
    simp only [L,fourier31,train,Link25.coeff,Link25.act,Mask25.push,push25,avg25,free27,
      ripple31,at31] at h₁ h₂ h₃
    have hz : ((crest26 1 0) : ℂ).im = 1 := by simp [crest26,Circle.coe_exp]
    simp only [ripple25,hz,mul_one,Pi.zero_apply,symbol,Complex.ofReal_zero,mul_zero,zero_mul] at h₂
    simp only [symbol,Complex.ofReal_zero,mul_zero] at h₁ h₃
    change C i p x j - D i (crest26 1) x j = F p x j
    linear_combination -h₁ + h₂ + h₃
  rw [he]
  have ht := hb p
  rw [zero_div,zero_mul,zero_add] at ht
  exact ht.trans ((ripple31_rate (k i) (u i) ω).2 p)

theorem error31 (p : Ang25 d) (i : ℕ) :
    ‖C i p - (-(1:ℂ)/2) • M.term a (at31 k u p) i‖ ≤
      |u i| * length₁ (k i) * ‖ω‖ + |u i| * (2 * |M.weight a (at31 k u p) i|) := by
  obtain ⟨D,_,hd⟩ := M.defects a (0 : Fin 1) _ (at31_sum k u hu p) 0
  apply (norm_sub_le_norm_sub_add_norm_sub _ (D i (crest26 1)) _).trans
  refine add_le_add (M.transfer31_le a k u hu ω C hc p D hd i) ?_
  have h := M.error29 a (0 : Fin 1) _ (at31_sum k u hu p) 0 i (hd i) (crest26 1)
  have e : scale29 (0 : Fin 1) (crest26 1) = -(1:ℂ)/2 := by
    simp [scale29,crest26,Circle.coe_exp]
  rw [e,norm_zero,zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right (at31_le k u p i) (by positivity))

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Reverse -/
section

/-! Uniform reversal of both transports. No Fourier or diagonal assumption. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

theorem Bare28.of_uniform31 {C : ℕ → Ang25 d → Op26} {R : Ang25 d → Op26}
    (h : TendstoUniformly (partial28 C) R atTop) : Bare28 C := by
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.mp h _ (half_pos he))
  refine ⟨N,fun n hn m hm p => ?_⟩
  rw [Finset.sum_Ico_eq_sub _ hm]
  change ‖partial28 C m p - partial28 C n p‖ ≤ ε
  rw [← dist_eq_norm]
  exact (dist_triangle_left _ _ (R p)).trans ((add_le_add
    (by exact (hN m (hn.trans hm) p).le)
    (by exact (hN n hn p).le)).trans_eq (add_halves ε))

namespace Train26
variable (T : Train26 d) (C : ℕ → Ang25 d → Op26)

theorem routed31_iff : Bare28 (routed28 T C) ↔ Bare28 C := by
  refine ⟨?_,T.wrap28_bare⟩
  intro hc ε he
  let M := 1 + ∑' j, T.variation28 j
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg T.var28_nn)
  obtain ⟨N,hN⟩ := hc (ε/M) (div_pos he hM)
  refine ⟨N,fun n hn m hm p => ?_⟩
  have ht := T.abel29_inverse p (fun i => routed28 T C i p) hm
    (fun j hj _ => hN n hn j hj p)
  simp only [routed28,unwrap_wrap29] at ht
  apply ht.trans
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add (le_refl (1:ℝ))
    (T.var28_sum.sum_le_tsum _ (fun i _ => T.var28_nn i))) (div_pos he hM).le)
  exact (mul_div_cancel₀ ε hM.ne').le

theorem routed31_cont (hc : ∀ n, Continuous (C n)) (n : ℕ) :
    Continuous (partial28 (routed28 T C) n) :=
  continuous_finsetSum _ fun i _ =>
    (T.back_cont (i+1)).clm_comp ((hc i).clm_comp (T.front_cont i))

theorem prefix31_cont (hc : ∀ n, Continuous (C n)) (B : Op26) (n : ℕ) :
    Continuous (fun p => prefixRem28 T C n p B) :=
  (T.front_cont n).clm_comp ((continuous_const.add (T.routed31_cont C hc n)).clm_comp
    (T.back_cont n))

theorem uniform31_iff (hc : ∀ n, Continuous (C n)) (B : Op26) :
    (∃ R, TendstoUniformly (fun n p => prefixRem28 T C n p B) R atTop) ↔ Bare28 C := by
  rw [← T.routed31_iff C]
  constructor
  · rintro ⟨R,h⟩
    have hr := h.continuous (Eventually.of_forall (T.prefix31_cont C hc B)).frequently
    have hx := uniform_comp27 h T.front_uniform hr T.top_cont
    have hy := uniform_map27 T.back_uniform hx T.bottom_cont (hr.clm_comp T.top_cont)
      (fun q => q.1.comp q.2 - B) ((continuous_fst.clm_comp continuous_snd).sub continuous_const)
    have eq : (fun n p => (T.back p n).comp
        ((prefixRem28 T C n p B).comp (T.front p n)) - B) = partial28 (routed28 T C) := by
      funext n p
      rw [sub_eq_iff_eq_add',prefixRem28]
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.comp_apply,T.back_front]
    rw [eq] at hy
    exact Bare28.of_uniform31 hy
  intro ht
  have hh := ht.uniform.continuous (Eventually.of_forall (T.routed31_cont C hc)).frequently
  have hu := uniform_map27 ht.uniform T.back_uniform hh T.bottom_cont
    (fun q => (B + q.1).comp q.2) ((continuous_const.add continuous_fst).clm_comp continuous_snd)
  exact ⟨_,uniform_comp27 T.front_uniform hu T.top_cont
    ((continuous_const.add hh).clm_comp T.bottom_cont)⟩

end Train26
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Stability -/
section

/-! Equivalence of the signed real-angle criterion with uniform convergence.
The converse only uses a bound on the observed defects, even when some
frequencies are zero or many Fourier characters are dependent. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

namespace Bare28
variable {C D : ℕ → Ang25 d → Op26}

theorem small31 (h : Bare28 C) : ∀ᶠ n in atTop, ∀ p, ‖C n p‖ ≤ 1 := by
  obtain ⟨N,hN⟩ := h 1 zero_lt_one
  filter_upwards [eventually_ge_atTop N] with n hn p
  simpa using hN n hn (n+1) (Nat.le_succ n) p

theorem sub31 (h : Bare28 C) (h' : Bare28 D) : Bare28 (fun i p => C i p - D i p) := by
  intro ε he
  obtain ⟨N,hN⟩ := h _ (half_pos he)
  obtain ⟨L,hL⟩ := h' _ (half_pos he)
  refine ⟨max N L,fun n hn m hm p => ?_⟩
  rw [Finset.sum_sub_distrib]
  exact (norm_sub_le _ _).trans ((add_le_add (hN n ((le_max_left ..).trans hn) m hm p)
    (hL n ((le_max_right ..).trans hn) m hm p)).trans_eq (add_halves ε))

theorem scale31 (h : Bare28 C) (r : ℂ) : Bare28 (fun n p => r • C n p) := by
  intro ε he
  obtain ⟨N,hN⟩ := h _ (div_pos he (show 0 < ‖r‖+1 by positivity))
  refine ⟨N,fun n hn m hm p => ?_⟩
  rw [← Finset.smul_sum,norm_smul]
  have hh := (le_div_iff₀ (show 0 < ‖r‖+1 by positivity)).mp (hN n hn m hm p)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans hh

theorem of_tail31 {b : ℕ → ℝ} (hs : Summable b)
    (hb : ∀ᶠ n in atTop, ∀ p, ‖C n p‖ ≤ b n) : Bare28 C := by
  intro ε he
  obtain ⟨L,hL⟩ := eventually_atTop.1 hb
  obtain ⟨N,hN⟩ := (Metric.cauchySeq_iff.mp hs.hasSum.tendsto_sum_nat.cauchySeq) ε he
  refine ⟨max N L,fun n hn m hm p => ?_⟩
  have hx := (le_max_left N L).trans hn
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (s := Finset.Ico n m)
    (fun i hi => hL i (((le_max_right N L).trans hn).trans (Finset.mem_Ico.mp hi).1) p)).trans
  rw [Finset.sum_Ico_eq_sub _ hm]
  exact (le_abs_self _).trans (by simpa only [Real.dist_eq] using (hN m (hx.trans hm) n hx).le)

theorem perturb31 {u v : ℕ → ℝ} (hu : Summable fun n => |u n|) (hv : Summable v)
    (h : ∀ n p, ‖C n p - (-(1:ℂ)/2) • D n p‖ ≤ v n + |u n| * (2 * ‖D n p‖)) :
    Bare28 C ↔ Bare28 D := by
  let r := -(1:ℂ)/2
  have hr : r ≠ 0 := by norm_num [r]
  have aux (hd : ∀ᶠ n in atTop, ∀ p, ‖D n p‖ ≤ 8) :
      Bare28 (fun n p => C n p - r • D n p) := by
    apply of_tail31 (hv.add (hu.mul_right 16))
    filter_upwards [hd] with n hn p
    exact (h n p).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (by linarith only [hn p]) (abs_nonneg _)))
  constructor
  · intro hc
    have he : ∀ᶠ n in atTop, ∀ p, ‖D n p‖ ≤ 8 := by
      filter_upwards [hc.small31,hu.tendsto_atTop_zero.eventually
        (ge_mem_nhds (show (0:ℝ) < 1/8 by norm_num)),
        hv.tendsto_atTop_zero.eventually (ge_mem_nhds zero_lt_one)] with n hn h1 h2 p
      have ht := norm_sub_le (C n p) (C n p - (-(1:ℂ)/2) • D n p)
      rw [sub_sub_cancel,norm_smul,norm_div,norm_neg,norm_one,Complex.norm_ofNat] at ht
      linarith only [ht,hn p,h n p,h2,mul_le_mul_of_nonneg_right h1
        (show 0 ≤ 2 * ‖D n p‖ by positivity)]
    simpa only [sub_sub_cancel,inv_smul_smul₀ hr] using (hc.sub31 (aux he)).scale31 r⁻¹
  intro hd
  have he := aux (hd.small31.mono fun n hn p => (hn p).trans (by norm_num))
  simpa only [neg_one_smul,sub_neg_eq_add,sub_add_cancel] using he.sub31 ((hd.scale31 r).scale31 (-1))

end Bare28
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Point -/
section

/-! At fixed angle only the velocity contributes a summable difference. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}
namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d)

variable (hv : Summable fun n => |u n| * length₁ (k n)) (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((M.fourier31 k u hu).link n) a ω (C n))
include hc hv

theorem transfer31 (p : Ang25 d) (D : ℕ → Ang25 1 → Op26)
    (hd : ∀ n, Defect27 ((M.train (0 : Fin 1) _ (at31_sum k u hu p)).link n) a 0 (D n)) :
    Summable fun n => ‖C n p - D n (crest26 1)‖ := by
  exact (hv.mul_right ‖ω‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    (M.transfer31_le a k u hu ω C hc p D hd)

theorem point31 (p : Ang25 d) :
    CauchySeq (fun n => partial28 C n p) ↔ M.Ordered a (at31 k u p) := by
  have hw := at31_sum k u hu p
  obtain ⟨D,_,hd⟩ := M.defects a (0 : Fin 1) _ hw 0
  have hp : ((crest26 1 (0 : Fin 1)) : ℂ).im ≠ 0 := by simp [crest26,Circle.coe_exp]
  have he := M.transfer31 a k u hu ω hv C hc p D hd
  have ht := he.of_norm.hasSum.tendsto_sum_nat
  refine Iff.trans ?_ ((M.observation_iff a (0 : Fin 1) _ hw 0 D hd (crest26 1)).trans (or_iff_right hp))
  constructor
  · intro h
    simpa only [partial28,Finset.sum_sub_distrib,sub_sub_cancel] using
      (h.tendsto_limUnder.sub ht).cauchySeq
  intro h
  simpa only [partial28,Finset.sum_sub_distrib,sub_add_cancel] using
    (ht.add h.tendsto_limUnder).cauchySeq

theorem prefix31 (p : Ang25 d) (B : Op26) :
    (∃ R, Tendsto (fun n => prefixRem28 (M.fourier31 k u hu) C n p B) atTop (𝓝 R)) ↔
      M.Ordered a (at31 k u p) :=
  ((M.fourier31 k u hu).prefix_iff29 C p B).trans (M.point31 a k u hu ω hv C hc p)

theorem summable31 (p : Ang25 d) :
    Summable (fun i => routed28 (M.fourier31 k u hu) C i p) ↔ Summable (M.term a (at31 k u p)) := by
  have hw := at31_sum k u hu p
  obtain ⟨D,_,hd⟩ := M.defects a (0 : Fin 1) _ hw 0
  have hp : ((crest26 1 (0 : Fin 1)) : ℂ).im ≠ 0 := by simp [crest26,Circle.coe_exp]
  have he := M.transfer31 a k u hu ω hv C hc p D hd
  rw [← M.summable_iff a (0 : Fin 1) _ hw 0 D hd _ hp,Train26.summable_iff29,Train26.summable_iff29]
  exact ⟨fun h => (h.sub he.of_norm).congr (by intro i; simp),
    fun h => (he.of_norm.add h).congr (by intro i; simp)⟩

theorem abs31 (p : Ang25 d) :
    Summable (fun i => ‖routed28 (M.fourier31 k u hu) C i p‖) ↔
      Summable (fun i => |M.weight a (at31 k u p) i|) := by
  have hw := at31_sum k u hu p
  obtain ⟨D,_,hd⟩ := M.defects a (0 : Fin 1) _ hw 0
  have hp : ((crest26 1 (0 : Fin 1)) : ℂ).im ≠ 0 := by simp [crest26,Circle.coe_exp]
  have he := M.transfer31 a k u hu ω hv C hc p D hd
  rw [← M.abs_iff a (0 : Fin 1) _ hw 0 D hd _ hp]
  simp only [routed28,Train26.wrap28_norm]
  constructor
  · intro h
    apply (h.add he).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    simpa only [sub_sub_cancel] using norm_sub_le (C i p) (C i p-D i (crest26 1))
  intro h
  apply (he.add h).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro i
  simpa only [sub_add_cancel] using norm_add_le (C i p-D i (crest26 1)) (D i (crest26 1))

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Criterion -/
section

/-! Real-axis results require only a first Fourier moment. Ordered products
are kept in their original order, including in the converse implication. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

namespace Mesh29
variable (M : Mesh29) (a : ℕ → ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ)
  (hu : Summable fun n => |u n|) (ω : Frequency d)
variable (hv : Summable fun n => |u n| * length₁ (k n))
  (C : ℕ → Ang25 d → Op26) (hc : ∀ n, Defect27 ((M.fourier31 k u hu).link n) a ω (C n))
include hv hc

theorem bare31_iff : Bare28 C ↔ M.Signed31 a k u := by
  apply Bare28.perturb31 hu (hv.mul_right ‖ω‖)
  intro n p
  apply (M.error31 a k u hu ω C hc p n).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (M.weight_le a _ n) zero_le_two) (abs_nonneg _))

omit hc in
theorem control31 : Nonempty (Control28 (M.fourier31 k u hu) a ω) ↔ M.Signed31 a k u := by
  constructor
  · rintro ⟨H⟩
    exact (M.bare31_iff a k u hu ω hv H.C H.defect).mp H.bare
  intro hs
  obtain ⟨D,ht,hd⟩ := M.defects31 a k u hu ω
  exact ⟨⟨D,ht,hd,(M.bare31_iff a k u hu ω hv D hd).mpr hs⟩⟩

omit hc in
theorem regular31 : Regular28 (M.fourier31 k u hu) a ω ↔ M.Signed31 a k u := by
  refine ⟨fun h => (M.control31 a k u hu ω hv).mp h.1,fun h =>
    ⟨(M.control31 a k u hu ω hv).mpr h,?_⟩⟩
  exact (M.tame31 (fun _ => 0) k u hu ω hv (by simp)).regular28.1

theorem uniform31 (B : Op26) :
    (∃ R, TendstoUniformly (fun n p => prefixRem28 (M.fourier31 k u hu) C n p B) R atTop) ↔
      M.Signed31 a k u := by
  obtain ⟨D,ht,hd⟩ := M.defects31 a k u hu ω
  have he : C = D := funext fun n => (hc n).unique (hd n)
  exact ((M.fourier31 k u hu).uniform31_iff C (he.symm ▸ ht) B).trans
    (M.bare31_iff a k u hu ω hv C hc)

theorem compact31 (B : Op26) :
    (∃ R, TendstoUniformly (fun n p => prefixRem28 (M.fourier31 k u hu) C n p B) R atTop ∧
      ∀ p, IsCompactOperator (R p - B : Op26)) ↔ M.Signed31 a k u := by
  constructor
  · rintro ⟨R,hR,_⟩
    exact (M.uniform31 a k u hu ω hv C hc B).mp ⟨R,hR⟩
  intro hs
  obtain ⟨H⟩ := (M.control31 a k u hu ω hv).mpr hs
  rw [show C = H.C from funext fun i => (hc i).unique (H.defect i)]
  exact ⟨_,H.prefix_uniform B,fun p => H.rem_sub_compact (M.singles31 k u hu) p B⟩

omit hc hv in
theorem signed31_of_mass (hg : Summable fun n => |a (M.hub n) - a (M.leaf n)| * |u n|) :
    M.Signed31 a k u := by
  apply Bare28.of_abs (hg.mul_right 2)
  intro n p
  rw [term,norm_smul,Complex.norm_real,Real.norm_eq_abs,weight,abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (at31_le k u p n) (abs_nonneg _))
    (edge29_le _ _) (norm_nonneg _) (by positivity)

end Mesh29
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Leaf -/
section

/-! In a single-hub product with fresh leaves the diagonal entry at each
leaf retains the entire scalar phase, even when other layers do not commute.
Thus a holomorphic extension of the operator determines all these entries. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ : ℝ}

theorem coord31_hol {A : Point d → Op26} (ha : DifferentiableOn ℂ A (strip d ρ))
    (x : Space25) (j : ℕ) :
    DifferentiableOn ℂ (fun z => A z x j) (strip d ρ) :=
  (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 j).differentiable.comp_differentiableOn
    (ha.clm_apply (differentiableOn_const x))

namespace Spokes27
variable (S : Spokes27) (T : Train26 d)
  (hs : ∀ n, (T.link n).mask = Mask25.pair (start25 0) (S.leaf n) (S.sep n))
  (p : Ang25 d) (n : ℕ)
include hs

theorem step31 (m : ℕ) (x : Space25) :
    T.front p (m+1) x = turn25 (start25 0) (S.leaf m) ((T.link m).phase.val p)
      (T.front p m x) := by
  rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply,hs]
  rfl

theorem before31 (m : ℕ) (hm : m ≤ n) :
    T.front p m (atom25 (S.leaf n)) = atom25 (S.leaf n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [S.step31 T hs,ih (Nat.le_of_succ_le hm)]
    have hi : atom25 (S.leaf n) (start25 0) = 0 := lp.single_apply_ne _ _ _ (S.sep n)
    have hj : atom25 (S.leaf n) (S.leaf m) = 0 :=
      lp.single_apply_ne _ _ _ (S.inj.ne (Nat.ne_of_lt hm))
    simp [turn25,avg25,hi,hj]

theorem after31 (m : ℕ) (hm : n < m) :
    T.front p m (atom25 (S.leaf n)) (S.leaf n) =
      (1 + ((T.link n).phase.val p : ℂ)) / 2 := by
  induction m,hm using Nat.le_induction with
  | base =>
    have hi : atom25 (S.leaf n) (start25 0) = 0 := lp.single_apply_ne _ _ _ (S.sep n)
    have hj : atom25 (S.leaf n) (S.leaf n) = 1 := lp.single_apply_self _ _ _
    rw [S.step31 T hs,S.before31 T hs p n n le_rfl,turn25_apply,beam25_right (S.sep n),
      avg25,hi,hj]
    ring
  | succ m h ih =>
    rw [S.step31 T hs,turn25_off (S.sep n).symm (S.inj.ne (Nat.ne_of_lt h))]
    exact ih

theorem read31 : T.top p (atom25 (S.leaf n)) (S.leaf n) =
    (1 + ((T.link n).phase.val p : ℂ)) / 2 := by
  have ev : Continuous (fun x : Space25 => x (S.leaf n)) :=
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 (S.leaf n)).continuous
  refine tendsto_nhds_unique (ev.continuousAt.tendsto.comp
    (T.front_apply_lim p (atom25 (S.leaf n)))) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop n] with m hm
  exact (S.after31 T hs p n m hm).symm

variable {A : Point d → Op26} (ha : DifferentiableOn ℂ A (strip d ρ))
  (he : ∀ b, A (lift b) = T.top (base25 b))
  {k : ℕ → Mode d} {u : ℕ → ℝ} (hp : ∀ i, (T.link i).phase = ripple31 (k i) (u i))
include ha he hp

theorem read31_ext {z : Point d} (hz : z ∈ strip d ρ) :
    A z (atom25 (S.leaf n)) (S.leaf n) = (1 + ext31 (k n) (u n) z) / 2 := by
  have ht : Differentiable ℂ (fun z => (1 + ext31 (k n) (u n) z) / 2) :=
    by
      have hd : Differentiable ℂ (ext31 (k n) (u n)) :=
        (ext31_smooth _ _).differentiable (by simp)
      simp only [div_eq_mul_inv]
      fun_prop
  refine polystrip_identity (coord31_hol ha _ _) ht.differentiableOn ?_ hz
  intro b
  rw [he,S.read31 T hs,hp,ext31_real]

theorem read31_bound {z : Point d} (hz : z ∈ strip d ρ) :
    ‖ext31 (k n) (u n) z - 1‖ ≤ 2 * ‖A z‖ + 2 := by
  let x := atom25 (S.leaf n)
  have hb := (lp.norm_apply_le_norm (by norm_num) (A z x) (S.leaf n)).trans ((A z).le_opNorm x)
  unfold x at hb
  rw [atom25_norm,mul_one,S.read31_ext T hs n ha he hp hz,norm_div,Complex.norm_ofNat] at hb
  rw [show ext31 (k n) (u n) z - 1 = (1 + ext31 (k n) (u n) z) - 2 by ring]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_ofNat]
  linarith only [hb]

end Spokes27
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Glue -/
section

/-! Holomorphic extensions on successively wider polystrips glue uniquely.
A normal majorant on the whole open strip is not needed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ σ : ℝ}

theorem inner31 (hρ : 0 < ρ) {z : Point d} (hz : z ∈ strip d ρ) :
    ∃ σ, 0 < σ ∧ σ < ρ ∧ z ∈ strip d σ := by
  have h (s : Finset (Fin d)) : ∃ t, 0 < t ∧ t < ρ ∧ ∀ j ∈ s, |(z j).im| < t := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨t,h₁,h₂⟩ := exists_between hρ
      exact ⟨t,h₁,h₂,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨t,h₁,h₂,ht⟩ := ih
      obtain ⟨v,hv,hv'⟩ := exists_between (max_lt h₂ (hz i))
      obtain ⟨hl,hr⟩ := max_lt_iff.mp hv
      refine ⟨v,h₁.trans hl,hv',?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hr
      exact (ht _ hj).trans hl
  obtain ⟨t,h₁,h₂,ht⟩ := h Finset.univ
  exact ⟨t,h₁,h₂,fun j => ht j (Finset.mem_univ _)⟩

theorem op31_unique {A B : Point d → Op26} (ha : DifferentiableOn ℂ A (strip d ρ))
    (hb : DifferentiableOn ℂ B (strip d σ)) (he : ∀ b, A (lift b) = B (lift b))
    {z : Point d} (hz : z ∈ strip d ρ) (hz' : z ∈ strip d σ) : A z = B z := by
  have h₁ : strip d (min ρ σ) ⊆ strip d ρ := fun _ hw j => (hw j).trans_le (min_le_left _ _)
  have h₂ : strip d (min ρ σ) ⊆ strip d σ := fun _ hw j => (hw j).trans_le (min_le_right _ _)
  have hz₀ : z ∈ strip d (min ρ σ) := fun j => lt_min (hz j) (hz' j)
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  exact polystrip_identity (coord31_hol (ha.mono h₁) x j) (coord31_hol (hb.mono h₂) x j)
    (fun b => by rw [he]) hz₀

theorem Train26.hol31_glue {U : Ang25 d → Op26} (hρ : 0 < ρ)
    (h : ∀ σ, 0 < σ → σ < ρ → Train26.Hol σ U) : Train26.Hol ρ U := by
  classical
  choose A hd he using h
  let V (z : Point d) : Op26 := if hz : z ∈ strip d ρ then
    A (inner31 hρ hz).choose (inner31 hρ hz).choose_spec.1 (inner31 hρ hz).choose_spec.2.1 z
    else 0
  have hx (s : ℝ) (hs : 0 < s) (h' : s < ρ) : Set.EqOn V (A s hs h') (strip d s) := by
    intro z hz
    have h₀ : z ∈ strip d ρ := fun j => (hz j).trans h'
    unfold V
    rw [dif_pos h₀]
    exact op31_unique (hd _ _ _) (hd s hs h') (fun b => by rw [he,he])
      (inner31 hρ h₀).choose_spec.2.2 hz
  refine ⟨V,?_,?_⟩
  · intro z hz
    obtain ⟨s,hs,h',hz'⟩ := inner31 hρ hz
    have hn := (strip_open d s).mem_nhds hz'
    have eq : V =ᶠ[𝓝 z] A s hs h' := mem_of_superset hn (fun _ hy => hx s hs h' hy)
    exact (((hd s hs h').differentiableAt hn).congr_of_eventuallyEq eq).differentiableWithinAt
  intro b
  obtain ⟨s,hs,h'⟩ := exists_between hρ
  have hb : lift b ∈ strip d s := fun j => by simpa [lift] using hs
  exact (hx s hs h' hb).trans (he _ _ _ b)

end KAMDrift.MatrixNF

end
end

/- KAMFourier.Strip -/
section

/-! Uniform complex estimates including lattice modes equal to zero.
No cutoff in frequency or smallness assumption is imposed on a single layer. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
variable {d : ℕ}

theorem arg31_im (k : Mode d) {ρ : ℝ} {z : Point d} (hz : z ∈ strip d ρ) :
    |(∑ j, (k j : ℂ) * z j).im| ≤ ρ * length₁ k := by
  rw [Complex.im_sum, length₁, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero, abs_mul,
    mul_comm ρ]
  exact mul_le_mul_of_nonneg_left (hz j).le (abs_nonneg _)

theorem sin31_le (k : Mode d) {ρ : ℝ} {z : Point d} (hz : z ∈ strip d ρ) :
    ‖Complex.sin (∑ j, (k j : ℂ) * z j)‖ ≤ stripWeight ρ k := by
  have h := arg31_im k hz
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_two]
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((norm_sub_le _ _).trans ?_)
  rw [Complex.norm_exp,Complex.norm_exp,Complex.mul_I_re,Complex.mul_I_re,
    Complex.neg_im,neg_neg,mul_two,stripWeight]
  exact add_le_add (Real.exp_le_exp.mpr ((le_abs_self _).trans h))
    (Real.exp_le_exp.mpr ((neg_le_abs _).trans h))

theorem ext31_arg_le (k : Mode d) (u : ℝ) {ρ : ℝ} {z : Point d} (hz : z ∈ strip d ρ) :
    ‖(u : ℂ) * Complex.sin (∑ j, (k j : ℂ) * z j) * Complex.I‖ ≤ |u| * stripWeight ρ k := by
  rw [norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (sin31_le k hz) (abs_nonneg _)

theorem ext31_le (k : Mode d) (u : ℝ) {ρ : ℝ} {z : Point d} (hz : z ∈ strip d ρ) :
    ‖ext31 k u z - 1‖ ≤ |u| * stripWeight ρ k * Real.exp (|u| * stripWeight ρ k) := by
  let w := (u : ℂ) * Complex.sin (∑ j, (k j : ℂ) * z j) * Complex.I
  have h : ‖w‖ ≤ |u| * stripWeight ρ k := ext31_arg_le k u hz
  have h' : ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
    simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp w 1
  exact h'.trans (mul_le_mul h (Real.exp_le_exp.mpr h) (Real.exp_pos _).le
    ((norm_nonneg _).trans h))

end KAMDrift.MatrixNF

end
end

/- KAMFourier.Product -/
section

/-! Complex extensions of the direct factors and their reciprocals.
An intermediate summable bound controls the increments of each individual
factor. Norm.lean sharpens the product estimates by adding exponents. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology KAMGeneral.Band KAMGeneral.Divisor
open scoped ContDiff
variable {d : ℕ} {ρ : ℝ} {k : ℕ → Mode d} {u : ℕ → ℝ}

def charge31 (ρ : ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  |u n| * stripWeight ρ (k n)

def bump31 (ρ : ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  charge31 ρ k u n * Real.exp (∑' i, charge31 ρ k u i)

def forward31 (k : ℕ → Mode d) (u : ℕ → ℝ) (n : ℕ) := ext31 (k n) (u n)

def reverse31 (k : ℕ → Mode d) (u : ℕ → ℝ) (n : ℕ) := ext31 (k n) (-u n)

theorem charge31_nn (ρ : ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ) (n : ℕ) :
    0 ≤ charge31 ρ k u n := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

theorem Weighted31.bump (hw : Weighted31 ρ k u) : Summable (bump31 ρ k u) :=
  hw.summable.mul_right _

theorem Weighted31.forward (hw : Weighted31 ρ k u) (n : ℕ) (z : Point d) (hz : z ∈ strip d ρ) :
    ‖forward31 k u n z - 1‖ ≤ bump31 ρ k u n :=
  (ext31_le _ _ hz).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hw.term_le n))
    (charge31_nn ρ k u n))

theorem Weighted31.reverse (hw : Weighted31 ρ k u) (n : ℕ) (z : Point d) (hz : z ∈ strip d ρ) :
    ‖reverse31 k u n z - 1‖ ≤ bump31 ρ k u n := by
  have h := ext31_le (k n) (-u n) hz
  rw [abs_neg] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hw.term_le n))
    (charge31_nn ρ k u n))

theorem reciprocal31 (k : ℕ → Mode d) (u : ℕ → ℝ) (n : ℕ) (z : Point d) :
    forward31 k u n z * reverse31 k u n z = 1 := by
  rw [forward31, reverse31, ext31, ext31, ← Complex.exp_add, Complex.ofReal_neg,
    neg_mul, neg_mul, add_neg_cancel, Complex.exp_zero]

namespace Train26
variable (T : Train26 d)

theorem onStrip31 (hw : Weighted31 ρ k u)
    (hphase : ∀ n, (T.link n).phase = ripple31 (k n) (u n)) : T.OnStrip ρ := by
  refine ⟨forward31 k u, bump31 ρ k u, hw.bump, fun n => ext31_smooth _ _, ?_, hw.forward⟩
  intro n b
  rw [hphase n]
  exact ext31_real _ _ _

theorem jointBump31 (hρ : 0 < ρ) (hw : Weighted31 ρ k u)
    (hphase : ∀ n, (T.link n).phase = ripple31 (k n) (u n)) :
    T.JointStrip (forward31 k u) (reverse31 k u) (bump31 ρ k u) ρ := by
  refine T.jointStrip_of_reciprocal hρ hw.bump (fun _ => ext31_smooth _ _)
    (fun _ => ext31_smooth _ _) ?_ (fun n z _ => reciprocal31 k u n z) hw.forward hw.reverse
  intro n b
  rw [hphase n]
  exact ext31_real _ _ _

end Train26
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Norm -/
section

/-! Summing layer exponents before exponentiating gives a single-exponential
budget for the full complex product, its inverse and both truncation errors. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology Metric KAMGeneral.Band KAMGeneral.Divisor
open scoped ContDiff
variable {d : ℕ} {ρ : ℝ} {k : ℕ → Mode d} {u : ℕ → ℝ}

theorem ext31_exp (v : Mode d) (a : ℝ) {z : Point d} (hz : z ∈ strip d ρ) :
    ‖ext31 v a z - 1‖ ≤ Real.exp (|a| * stripWeight ρ v) - 1 := by
  let w := (a : ℂ) * Complex.sin (∑ j, (v j : ℂ) * z j) * Complex.I
  have h : ‖Complex.exp w - 1‖ ≤ Real.exp ‖w‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w 1
  exact h.trans (sub_le_sub (Real.exp_le_exp.mpr (ext31_arg_le v a hz)) le_rfl)

theorem Mask25.exp31 (M : Mask25) {z : ℂ} {b : ℝ} (h : ‖z - 1‖ ≤ Real.exp b - 1) :
    ‖M.clm z‖ ≤ Real.exp b := by
  have hi := ContinuousLinearMap.norm_id_le (𝕜:=ℂ) (E:=Space25)
  exact (norm_le_norm_sub_add _ _).trans
    ((add_le_add ((M.clm_estimate26 z).trans h) hi).trans_eq (sub_add_cancel _ _))

namespace Train26
variable (T : Train26 d) {z : Point d}

theorem finite31 (hz : z ∈ strip d ρ) (n : ℕ) :
    ‖T.complexFront (forward31 k u) n z‖ ≤
      Real.exp (∑ i ∈ Finset.range n, charge31 ρ k u i) ∧
    ‖T.complexBack (reverse31 k u) n z‖ ≤
      Real.exp (∑ i ∈ Finset.range n, charge31 ρ k u i) := by
  induction n with
  | zero =>
    simp only [complexFront,complexBack,Finset.range_zero,Finset.sum_empty,Real.exp_zero]
    exact ⟨ContinuousLinearMap.norm_id_le,ContinuousLinearMap.norm_id_le⟩
  | succ n ih =>
    have ha : ‖(T.link n).mask.clm (forward31 k u n z)‖ ≤ Real.exp (charge31 ρ k u n) :=
      (T.link n).mask.exp31 (ext31_exp _ _ hz)
    have hb : ‖(T.link n).mask.clm (reverse31 k u n z)‖ ≤ Real.exp (charge31 ρ k u n) := by
      apply (T.link n).mask.exp31
      simpa only [abs_neg] using! ext31_exp (k n) (-u n) hz
    rw [complexFront,complexBack,Finset.sum_range_succ,Real.exp_add]
    constructor
    · rw [mul_comm]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ha ih.1 (norm_nonneg _) (Real.exp_pos _).le)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ih.2 hb (norm_nonneg _) (Real.exp_pos _).le)

theorem step31 (hw : Weighted31 ρ k u) (hz : z ∈ strip d ρ) (n : ℕ) :
    dist (T.complexFront (forward31 k u) n z) (T.complexFront (forward31 k u) (n+1) z)
      ≤ bump31 ρ k u n ∧
    dist (T.complexBack (reverse31 k u) n z) (T.complexBack (reverse31 k u) (n+1) z)
      ≤ bump31 ρ k u n := by
  let X := T.complexFront (forward31 k u) n z
  let Y := T.complexBack (reverse31 k u) n z
  let A := (T.link n).mask.clm (forward31 k u n z)
  let B := (T.link n).mask.clm (reverse31 k u n z)
  let I₀ : Op26 := ContinuousLinearMap.id ℂ _
  have he : T.complexFront (forward31 k u) (n+1) z - X = (A - I₀).comp X :=
    ContinuousLinearMap.ext fun _ => rfl
  have hf : T.complexBack (reverse31 k u) (n+1) z - Y = Y.comp (B - I₀) := by
    apply ContinuousLinearMap.ext
    intro x
    change Y (B x) - Y x = Y (B x - x)
    rw [map_sub]
  let b := charge31 ρ k u
  have ha : ‖A - I₀‖ ≤ b n * Real.exp (b n) :=
    ((T.link n).mask.clm_estimate26 _).trans (ext31_le _ _ hz)
  have hb : ‖B - I₀‖ ≤ b n * Real.exp (b n) := by
    apply ((T.link n).mask.clm_estimate26 _).trans
    simpa only [abs_neg] using! ext31_le (k n) (-u n) hz
  have hs : Summable b := hw
  have hh : b n * Real.exp (b n) * Real.exp (∑ i ∈ Finset.range n, b i) ≤ bump31 ρ k u n := by
    rw [mul_assoc, ← Real.exp_add, add_comm, ← Finset.sum_range_succ]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (hs.sum_le_tsum _ (fun _ _ => charge31_nn _ _ _ _))) (charge31_nn _ _ _ _)
  have hc := T.finite31 (k:=k) (u:=u) hz n
  constructor
  · change dist X _ ≤ _
    rw [dist_comm,dist_eq_norm,he]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul ha hc.1 (norm_nonneg _) ((norm_nonneg _).trans ha)).trans hh)
  change dist Y _ ≤ _
  rw [dist_comm,dist_eq_norm,hf]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_comm]
  exact (mul_le_mul hb hc.2 (norm_nonneg _) ((norm_nonneg _).trans hb)).trans hh

theorem norm31 (hw : Weighted31 ρ k u) (hz : z ∈ strip d ρ) :
    ‖T.complexTop (forward31 k u) z‖ ≤ Real.exp (∑' i, charge31 ρ k u i) ∧
    ‖T.complexBottom (reverse31 k u) z‖ ≤ Real.exp (∑' i, charge31 ρ k u i) := by
  have hf := T.complexFront_lim hw.bump (fun i => hw.forward i z hz)
  have hg := T.complexBack_lim hw.bump (fun i => hw.reverse i z hz)
  have hs : Summable (charge31 ρ k u) := hw
  have h (n : ℕ) := Real.exp_le_exp.mpr <| hs.sum_le_tsum (Finset.range n)
    (fun _ _ => charge31_nn _ _ _ _)
  exact ⟨le_of_tendsto hf.norm (Eventually.of_forall fun n =>
    (T.finite31 hz n).1.trans (h n)), le_of_tendsto hg.norm (Eventually.of_forall fun n =>
    (T.finite31 hz n).2.trans (h n))⟩

theorem tail31 (hw : Weighted31 ρ k u) (hz : z ∈ strip d ρ) (n : ℕ) :
    ‖T.complexFront (forward31 k u) n z - T.complexTop (forward31 k u) z‖ ≤
      stripError (charge31 ρ k u) n ∧
    ‖T.complexBack (reverse31 k u) n z - T.complexBottom (reverse31 k u) z‖ ≤
      stripError (charge31 ρ k u) n := by
  rw [← dist_eq_norm,← dist_eq_norm,stripError,← tsum_mul_right]
  exact ⟨dist_le_tsum_of_dist_le_of_tendsto (f := fun m => T.complexFront (forward31 k u) m z)
      (bump31 ρ k u) (fun i => (T.step31 hw hz i).1) hw.bump
      (T.complexFront_lim hw.bump (fun i => hw.forward i z hz)) n,
    dist_le_tsum_of_dist_le_of_tendsto (f := fun m => T.complexBack (reverse31 k u) m z)
      (bump31 ρ k u) (fun i => (T.step31 hw hz i).2) hw.bump
      (T.complexBack_lim hw.bump (fun i => hw.reverse i z hz)) n⟩

theorem deriv31_tail {P Q : Point d → Op26} {B σ : ℝ}
    (hp : ContDiff ℂ ∞ P) (hq : ContDiffOn ℂ ∞ Q (strip d ρ))
    (hb : ∀ y ∈ strip d ρ, ‖P y - Q y‖ ≤ B) (hσ : 0 < σ) (hz : z ∈ strip d (ρ - σ)) :
    ‖fderiv ℂ P z - fderiv ℂ Q z‖ ≤ B / σ := by
  have hm : closedBall z σ ⊆ strip d ρ := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm] at hw
    simpa only [add_sub_cancel] using strip_shift hz hw
  have hz' := hm (mem_closedBall_self hσ.le)
  have ho := strip_open d ρ
  have h₁ := hp.differentiable (by simp)
  have h₂ := hq.differentiableOn (by simp)
  rw [← fderiv_sub (h₁ z) (h₂.differentiableAt (ho.mem_nhds hz'))]
  exact KAMGeneral.Ten.hol_derivative_bound ho (h₁.differentiableOn.sub h₂)
    hσ hm ((norm_nonneg _).trans (hb z hz')) hb

theorem joint31 (hρ : 0 < ρ) (hw : Weighted31 ρ k u)
    (hphase : ∀ n, (T.link n).phase = ripple31 (k n) (u n)) :
    T.JointStrip (forward31 k u) (reverse31 k u) (charge31 ρ k u) ρ := by
  have H := T.jointBump31 hρ hw hphase
  refine ⟨hw.summable, H.direct, H.reverse, H.slice, H.inverse,
    fun _ hz => T.norm31 hw hz, fun _ hz => T.tail31 hw hz, ?_⟩
  intro σ hσ z hz n
  exact ⟨deriv31_tail (T.complexFront_smooth (fun _ => ext31_smooth _ _) n)
      H.direct (fun _ hy => (T.tail31 hw hy n).1) hσ hz,
    deriv31_tail (T.complexBack_smooth (fun _ => ext31_smooth _ _) n)
      H.reverse (fun _ hy => (T.tail31 hw hy n).2) hσ hz⟩

end Train26
end KAMDrift.MatrixNF

end
end

/- KAMFourier.Bundle -/
section

/-! Working on every smaller strip suffices for the full open-strip
conjugacy. The choice of frequencies is made before choosing the layers. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

def Inside31 (ρ : ℝ) (k : ℕ → Mode d) (u : ℕ → ℝ) : Prop :=
  ∀ σ, 0 < σ → σ < ρ → Weighted31 σ k u

variable {ρ : ℝ} {k : ℕ → Mode d} {u : ℕ → ℝ}

theorem Weighted31.inside (hw : Weighted31 ρ k u) : Inside31 ρ k u :=
  fun _ _ hs => hw.mono hs.le

theorem Inside31.first (hw : Inside31 ρ k u) (hρ : 0 < ρ) :
    Summable fun n => |u n| * length₁ (k n) :=
  (hw _ (half_pos hρ) (half_lt_self hρ)).first (half_pos hρ)

theorem Inside31.plain (hw : Inside31 ρ k u) (hρ : 0 < ρ) :
    Summable fun n => |u n| :=
  (hw _ (half_pos hρ) (half_lt_self hρ)).plain (half_pos hρ).le

theorem Train26.inside31 (T : Train26 d) (hρ : 0 < ρ) (hw : Inside31 ρ k u)
    (hp : ∀ n, (T.link n).phase = ripple31 (k n) (u n)) :
    Hol ρ T.top ∧ Hol ρ T.bottom := by
  constructor
  · refine hol31_glue hρ fun s hs hs' => ?_
    exact T.hol_of_strip hs (T.onStrip31 (hw s hs hs') hp) _ T.front_lim
  refine hol31_glue hρ fun s hs hs' => ?_
  have ht := T.joint31 hs (hw s hs hs') hp
  exact ⟨_,ht.reverse.differentiableOn (by simp),fun b => (ht.slice b).2⟩

namespace TwoAngles
variable {ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}

def Outcome31 (T : Train26 2) (ω ν : Frequency 2) (Ψ : Flows24 2) (Z : Chart24 2)
    (v ρ : ℝ) : Prop :=
  Train26.Hol ρ T.top ∧ Train26.Hol ρ T.bottom ∧
  (∀ p x, InDom27 levels25 (T.top p x) ↔ InDom27 levels25 x) ∧
  (∀ p x, InDom27 levels25 (T.bottom p x) ↔ InDom27 levels25 x) ∧
  Dynamics26 T ω levels25 drive23 (T.family Ψ) ∧
  (∀ x : State25 2, TendstoUniformly (fun n (w : (ℝ × ℝ) × ℝ) =>
    (family25 (T.steps n) Ψ w.1 w.2 (net25 (T.steps n) x)).2)
    (fun w => (T.family Ψ w.1 w.2 (T.homeo x)).2) atTop) ∧
  ∀ h : ℝ × ℝ, Window24 h →
    Torus21 (T.family Ψ h) ω ν ρ (T.atlas Z (same21 v,h)) ∧
    (∀ t p q, Active24 h.1 h.2 (T.family Ψ h t (p,T.atlas Z (same21 v,h) p q)).2) ∧
    ∀ t p q,
      let e := ‖(T.family Ψ h t (p,T.atlas Z (same21 v,h) p q)).2 -
        (T.family Ψ 0 t (p,T.atlas Z (same21 v,0) p q)).2‖
      ‖h‖/40 ≤ e ∧ e ≤ 14*|h.1| + |h.2|

def Shared31 (ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ v : ℝ) (Z : Chart24 2),
    Dynamics24 ω levels25 drive23 Ψ ∧ (ω,v) ∈ K ∧ 0 < δ ∧ Free18 (Fin.append ν ω) δ 6 ∧
    ∀ (ρ : ℝ), 0 < ρ → ρ ≤ 1/2 →
    ∀ (M : Mesh29) (k : ℕ → Mode 2) (u : ℕ → ℝ) (hu : Summable fun n => |u n|),
      Inside31 ρ k u → M.Signed31 levels25 k u →
      Outcome31 (M.fourier31 k u hu) ω ν Ψ Z v ρ

theorem Witness24.shared31 (H : Witness24 ω K) : Shared31 ω K := by
  obtain ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,ht⟩ := H
  refine ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,fun ρ hρ hle M k u hs hw hm => ?_⟩
  let T := M.fourier31 k u hs
  have hh := T.inside31 hρ hw (fun _ => rfl)
  have hg := (M.regular31 levels25 k u hs ω (hw.first hρ)).mpr hm
  have hb : Train26.SameBase Ψ ω := fun p => (hΨ.flow p).base
  refine ⟨hh.1,hh.2,hg.domain,domain28_inv hg.1.some hg.2.some,
    hΨ.ordered28 drive_cont27 hg.1.some,T.time_uniform hΨ,fun h hx => ?_⟩
  obtain ⟨hc,ha,hy⟩ := ht h hx
  have hc' : Torus21 (Ψ h) ω ν ρ (Z (same21 v,h)) := by
    obtain ⟨F,hF,he⟩ := hc.analytic
    exact ⟨hc.embedding,⟨F,hF.mono (fun _ hz =>
      ⟨fun j => (hz.1 j).trans_le hle,hz.2⟩),he⟩,hc.rotate⟩
  refine ⟨T.torus hh.1 hc',?_,?_⟩
  · intro t p q
    rw [Train26.family,Train26.atlas,← Train26.graph,Train26.intertwine]
    exact T.active _ (ha t p q)
  intro t p q
  dsimp only [Train26.atlas]
  rw [Train26.track _ hb]
  exact hy t p q

end TwoAngles
end KAMDrift.MatrixNF

end
end
