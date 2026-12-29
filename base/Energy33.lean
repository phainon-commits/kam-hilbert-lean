import Series32

/- KAMEnergy.Basic -/
section

/-! Square-summable spectral cost on a star with fresh leaves. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ : ℝ}

def gap33 (S : Spokes27) (a : ℕ → ℝ) (n : ℕ) := |a (start25 0) - a (S.leaf n)|

structure Star33 (L : Layers32 d ρ) (S : Spokes27) : Prop where
  mask : ∀ n, L.mask n = Mask25.pair (start25 0) (S.leaf n) (S.sep n)

def energy33 (L : Layers32 d ρ) (S : Spokes27) (a : ℕ → ℝ) (n : ℕ) :=
  (gap33 S a n * L.b n)^2

def rateCost33 (L : Layers32 d ρ) (Ω : Frequency d) (σ : ℝ) (n : ℕ) :=
  L.b n * ‖Ω‖ / (ρ-σ)

def bareCost33 (L : Layers32 d ρ) (S : Spokes27) (a : ℕ → ℝ) (Ω : Frequency d) (σ : ℝ) (n : ℕ) :=
  Real.exp L.A * (Real.sqrt (tail28 (energy33 L S a) n) / 2 + tail28 (rateCost33 L Ω σ) n)

def BareStrip33 (C : ℕ → Point d → Op26) (σ : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ {n m : ℕ}, n ≤ m → ∀ {z}, z ∈ strip d σ → ‖∑ i ∈ Finset.Ico n m, C i z‖ ≤ w n

def abelCost33 (u w : ℕ → ℝ) (n : ℕ) :=
  genSize32 u ^ 2 * (1 + 2 * (∑' i, u i)) * w n
theorem bareCost33_zero (L : Layers32 d ρ) (S : Spokes27) (a : ℕ → ℝ) (Ω : Frequency d)
    (σ : ℝ) (he : Summable (energy33 L S a)) :
    Tendsto (bareCost33 L S a Ω σ) atTop (𝓝 0) := by
  have hr : Summable (rateCost33 L Ω σ) := (L.summable.mul_right ‖Ω‖).div_const _
  unfold bareCost33
  simpa only [Real.sqrt_zero,zero_div,add_zero,mul_zero] using
    ((((tail28_zero he).sqrt.div_const 2).add (tail28_zero hr)).const_mul (Real.exp L.A))

theorem abelCost33_zero (u w : ℕ → ℝ) (hw : Tendsto w atTop (𝓝 0)) :
    Tendsto (abelCost33 u w) atTop (𝓝 0) := by
  unfold abelCost33
  simpa only [mul_zero] using hw.const_mul (genSize32 u ^ 2 * (1 + 2 * (∑' i, u i)))
end KAMDrift.MatrixNF

end
end

/- KAMEnergy.Filter -/
section

/-! A phase-independent finite set of test angles. Translating both
coordinates preserves the first mode and filters the finite remainder.
The geometric tail estimate is uniform in the entire sequence of shifts. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

theorem pair33_sin (i : ℕ) (x y u : ℝ) :
    Real.sin ((i:ℝ)*(x+y)+u) + Real.sin ((i:ℝ)*(x-y)+u) =
      2 * Real.sin ((i:ℝ)*x+u) * Real.cos ((i:ℝ)*y) := by
  rw [show (i:ℝ)*(x+y)+u = ((i:ℝ)*x+u) + (i:ℝ)*y by ring,
    show (i:ℝ)*(x-y)+u = ((i:ℝ)*x+u) - (i:ℝ)*y by ring,
    Real.sin_add,Real.sin_sub]
  ring

theorem filter33_finite (n : ℕ) :
    ∃ T : Finset ℝ, ∀ w δ : ℕ → ℝ, ∃ x ∈ T,
      |w 0 * Real.sin (δ 0)| ≤
       |∑ i ∈ Finset.range (n+1), w i * Real.sin ((i:ℝ)*x+δ i)| := by
  classical
  induction n with
  | zero => exact ⟨{0},fun w δ => ⟨0,by simp,by simp⟩⟩
  | succ n ih =>
    obtain ⟨T,hT⟩ := ih
    let y := (Real.pi / 2) / ((n+1:ℕ):ℝ)
    have hy : ((n+1:ℕ):ℝ) * y = Real.pi / 2 := mul_div_cancel₀ _ (by positivity)
    refine ⟨T.image (fun x => x+y) ∪ T.image (fun x => x-y),?_⟩
    intro w δ
    obtain ⟨x,hx,h⟩ := hT (fun j => w j * Real.cos ((j:ℝ)*y)) δ
    simp only [Nat.cast_zero,zero_mul,Real.cos_zero,mul_one] at h
    let P (v : ℝ) (i : ℕ) := w i * Real.sin ((i:ℝ)*v+δ i)
    have he : (∑ i ∈ Finset.range (n+1+1), P (x+y) i) +
        (∑ i ∈ Finset.range (n+1+1), P (x-y) i) =
        2 * (∑ i ∈ Finset.range (n+1),
          w i * Real.cos ((i:ℝ)*y) * Real.sin ((i:ℝ)*x+δ i)) := by
      rw [← Finset.sum_add_distrib,Finset.sum_range_succ]
      simp only [P,← mul_add,pair33_sin,hy,Real.cos_pi_div_two,mul_zero,add_zero]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have ht := abs_add_le (∑ i ∈ Finset.range (n+1+1), P (x+y) i)
      (∑ i ∈ Finset.range (n+1+1), P (x-y) i)
    rw [he,abs_mul,abs_of_pos zero_lt_two] at ht
    by_cases hp : |w 0 * Real.sin (δ 0)| ≤ |∑ i ∈ Finset.range (n+1+1), P (x+y) i|
    · exact ⟨x+y,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩),hp⟩
    refine ⟨x-y,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩),?_⟩
    change |w 0 * Real.sin (δ 0)| ≤ |∑ i ∈ Finset.range (n+1+1), P (x-y) i|
    linarith only [h,ht,not_le.mp hp]

theorem quadrature33 (u : ℝ) :
    ∃ t ∈ ({0,Real.pi/2} : Finset ℝ), 1/2 ≤ |Real.sin (u+t)| := by
  by_cases hs : 1/2 ≤ |Real.sin u|
  · exact ⟨0,by simp,by simpa using hs⟩
  refine ⟨Real.pi/2,by simp,?_⟩
  rw [Real.sin_add_pi_div_two]
  apply le_of_sq_le_sq _ (abs_nonneg _)
  have ht := pow_le_pow_left₀ (abs_nonneg _) (not_le.mp hs).le 2
  rw [sq_abs] at ht
  rw [sq_abs]
  linarith only [Real.sin_sq_add_cos_sq u,ht]

def testAngle33 (v : ℝ × ℝ) : Frequency 2 := ![v.1,v.1-v.2]

theorem packet33_finite (R : ℝ) (n : ℕ) :
    ∃ T : Finset (Frequency 2), ∀ δ : ℕ → ℝ, ∃ b ∈ T,
      amp31 1 R 0 / 2 ≤
        |∑ i ∈ Finset.range (n+1), (packet32 1 R δ).wave i (base25 b)| := by
  classical
  obtain ⟨T,hT⟩ := filter33_finite n
  refine ⟨(T ×ˢ ({0,Real.pi/2} : Finset ℝ)).image testAngle33,?_⟩
  intro δ
  obtain ⟨t,ht,hs⟩ := quadrature33 (δ 0)
  obtain ⟨x,hx,h⟩ := hT (amp31 1 R) (fun i => δ i + t)
  refine ⟨testAngle33 (x,t),Finset.mem_image.mpr
    ⟨(x,t),Finset.mem_product.mpr ⟨hx,ht⟩,rfl⟩,?_⟩
  have he (i : ℕ) : (packet32 1 R δ).wave i (base25 (testAngle33 (x,t))) =
      amp31 1 R i * Real.sin ((i:ℝ)*x+(δ i+t)) := by
    rw [Signal32.wave_base]
    simp only [packet32,tower31_mode,testAngle33,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring_nf
  simp only [he]
  refine le_trans ?_ h
  have hp : 0 < amp31 1 R 0 := by unfold amp31; positivity
  rw [abs_mul,abs_of_pos hp,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hs hp.le

theorem packet33_test {R : ℝ} (hR : 0 < R) :
    ∃ (T : Finset (Frequency 2)) (c : ℝ), 0 < c ∧
      ∀ δ : ℕ → ℝ, ∃ b ∈ T, c ≤ |(packet32 1 R δ).val (base25 b)| := by
  let f (i : ℕ) (q : (ℕ → ℝ) × Frequency 2) :=
    (packet32 1 R q.1).wave i (base25 q.2)
  have hu := tendstoUniformly_tsum_nat (f := f) (amp31_sum 1 hR)
    (fun i q => (packet32 1 R q.1).wave_le i (base25 q.2))
  have hc : 0 < amp31 1 R 0 / 4 := by unfold amp31; positivity
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.mp hu) _ hc)
  obtain ⟨T,hT⟩ := packet33_finite R n
  refine ⟨T,_,hc,fun δ => ?_⟩
  obtain ⟨b,hb,hh⟩ := hT δ
  refine ⟨b,hb,?_⟩
  let a := ∑ i ∈ Finset.range (n+1), (packet32 1 R δ).wave i (base25 b)
  let v := (packet32 1 R δ).val (base25 b)
  have ht : dist v a < amp31 1 R 0 / 4 := hn (n+1) (Nat.le_succ _) (δ,b)
  rw [dist_comm,Real.dist_eq] at ht
  change amp31 1 R 0 / 2 ≤ |a| at hh
  change amp31 1 R 0 / 4 ≤ |v|
  linarith only [hh,ht,abs_sub_abs_le_abs_sub a v]

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMEnergy.Necessary -/
section

/-! Freeze each layer at one real angle. No smallness condition on
the first finitely many phase angles is necessary. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ : ℝ} {L : Layers32 d ρ} {S : Spokes27}

def value33 (L : Layers32 d ρ) (q : Ang25 d) (n : ℕ) := (L.signal n).val q

theorem value33_sum (L : Layers32 d ρ) (q : Ang25 d) :
    Summable (fun n => |value33 L q n|) :=
  L.summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => (L.good n).val_le L.pos q)

namespace Star33
variable (h : Star33 L S) (q : Ang25 d)
include h

theorem freeze (c : Fin d) :
    let T := star27 S c (value33 L q) (value33_sum L q)
    L.train.top q = T.top (crest26 d) ∧ L.train.bottom q = T.bottom (crest26 d) := by
  let T := star27 S c (value33 L q) (value33_sum L q)
  have he (n : ℕ) : L.train.front q n = T.front (crest26 d) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Train26.front,Train26.front,ih]
      have hm : (L.train.link n).mask = Mask25.pair (start25 0) (S.leaf n) (S.sep n) :=
        h.mask n
      have hp : (L.train.link n).phase.val q = Circle.exp (value33 L q n) := rfl
      rw [hm,hp]
      simp only [T,star27,ripple25,crest26,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,
        Real.sin_pi_div_two,mul_one]
  have hf : L.train.top q = T.top (crest26 d) :=
    tendsto_nhds_unique (L.train.front_lim q)
      ((T.front_lim _).congr' (Eventually.of_forall fun n => (he n).symm))
  refine ⟨hf,ContinuousLinearMap.ext fun x => ?_⟩
  calc
    _ = T.bottom (crest26 d) (T.top (crest26 d) (L.train.bottom q x)) :=
      (T.bottom_top _ _).symm
    _ = _ := by rw [← hf,L.train.top_bottom]

theorem angle_domain (c : Fin d) (a : ℕ → ℝ) :
    ((∀ x, InDom27 a x → InDom27 a (L.train.top q x)) ↔ Square28 S a (value33 L q)) ∧
    (InDom27 a (L.train.bottom q (atom25 (start25 0))) ↔ Square28 S a (value33 L q)) := by
  have hm : (crest26 d c : ℂ).im ≠ 0 := by
    simp [crest26,Circle.coe_exp]
  rw [(h.freeze q c).1,(h.freeze q c).2,star28_domain_iff,or_iff_right hm]
  exact ⟨Iff.rfl,star28_inverse_test _ _ _ _ _ _ hm⟩

theorem sparse_domain (c : Fin d) (a : ℕ → ℝ) :
    (∀ x : Space25, Sparse27 x → InDom27 a (L.train.top q x)) ↔
      Square28 S a (value33 L q) := by
  refine ⟨fun hx => ?_,fun hs x hx => ((h.angle_domain q c a).1.mpr hs) x (hx.inDom28 a)⟩
  rw [(h.freeze q c).1] at hx
  exact square28_of_crest_sparse S a c _ _ hx

end Star33

namespace TwoAngles
variable {r p R : ℝ} {δ : ℕ → ℝ} {L : Layers32 2 ρ}

theorem packet33_scale (r R : ℝ) (δ : ℕ → ℝ) (q : Ang25 2) :
    (packet32 r R δ).val q = r * (packet32 1 R δ).val q := by
  rw [Signal32.val,Signal32.val,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Signal32.wave,Signal32.circle,packet32,amp31,one_mul,mul_assoc]

theorem power33_square (he : L.signal = packetPower32 r R p (fun _ => δ))
    (hr : r ≠ 0) (q : Ang25 2) :
    Square28 highSpokes27 levels25 (value33 L q) ↔
      (packet32 1 R δ).val q = 0 ∨ 7/2 < p := by
  have heq : value33 L q = plainAmp28 (r * (packet32 1 R δ).val q) p := by
    funext n
    rw [value33,he,packetPower32,packet33_scale,plainAmp28,plainAmp28]
    ring
  rw [heq]
  by_cases ht : (packet32 1 R δ).val q = 0
  · simp [ht,Square28,plainAmp28]
  rw [or_iff_right ht,plainAmp28_square_iff (mul_ne_zero hr ht)]

theorem power33_phase_domain (h : Star33 L highSpokes27)
    (he : L.signal = packetPower32 r R p (fun _ => δ)) (hr : r ≠ 0) (q : Ang25 2) :
    ((∀ x, InDom27 levels25 x → InDom27 levels25 (L.train.top q x)) ↔
      (packet32 1 R δ).val q = 0 ∨ 7/2 < p) ∧
    (InDom27 levels25 (L.train.bottom q (atom25 (start25 0))) ↔
      (packet32 1 R δ).val q = 0 ∨ 7/2 < p) := by
  rw [← power33_square he hr q]
  exact h.angle_domain q 0 levels25

theorem power33_crest_ne (hR : 0 < R) : (packet32 1 R 0).val crest31 ≠ 0 := by
  rw [crest31,packet32_crest zero_le_one hR,one_mul]
  exact (factor32_pos hR).ne'

theorem power33_domain (h : Star33 L highSpokes27)
    (he : L.signal = packetPower32 r R p 0) (hr : r ≠ 0) (hR : 0 < R) (_hp : 1 < p) :
    ((∀ x, InDom27 levels25 x → InDom27 levels25 (L.train.top crest31 x)) ↔ 7/2 < p) ∧
    (InDom27 levels25 (L.train.bottom crest31 (atom25 (start25 0))) ↔ 7/2 < p) := by
  have ht := power33_phase_domain (δ := 0) h he hr crest31
  rwa [or_iff_right (power33_crest_ne hR)] at ht

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMEnergy.Escape -/
section

/-! A single fixed input detects divergence of the actual finite
generators. The bounded source may be arbitrary and need not vanish. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ : ℝ} {L : Layers32 d ρ} {S : Spokes27}

theorem Layers32.zeroControl33 (L : Layers32 d ρ) (Ω : Frequency d) :
    Nonempty (Control28 L.train (fun _ => 0) Ω) := by
  have h : L.Gaps (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun _ => le_rfl,fun n => ?_,by simp⟩
    cases L.mask n <;> simp [Gap27]
  exact ⟨(h.tame Ω).control.some.relax⟩

namespace Star33
variable (h : Star33 L S)
include h

theorem defects (a : ℕ → ℝ) (Ω : Frequency d) :
    ∃ C : ℕ → Ang25 d → Op26, ∀ n, Defect27 (L.train.link n) a Ω (C n) := by
  have hg (n : ℕ) : Gap27 (L.train.link n).mask a (gap33 S a n) := by
    change Gap27 (L.mask n) a (gap33 S a n)
    rw [h.mask]
    exact le_rfl
  choose C hc _ _ using fun n => defect27_exists (L.train.link n) a Ω (gap33 S a n)
    (abs_nonneg _) (hg n) ((L.good n).rate_cont L.pos Ω)
  exact ⟨C,hc⟩

theorem escape (c : Fin d) (q : Ang25 d) {a : ℕ → ℝ} {Ω : Frequency d}
    (hs : ¬Square28 S a (value33 L q)) {C : ℕ → Ang25 d → Op26}
    (hc : ∀ n, Defect27 (L.train.link n) a Ω (C n)) (B : Op26) :
    Tendsto (fun n => ‖prefixRem28 L.train C n q B‖) atTop atTop ∧
    Tendsto (fun n => ‖prefixRem28 L.train C n q B (atom25 (start25 0))‖) atTop atTop := by
  have hx := mt (h.angle_domain q c a).2.mp hs
  have he := vector28_escape C hc (L.zeroControl33 Ω).some q B _ (hub_atom28 a) hx
  refine ⟨tendsto_atTop_mono (fun n => ?_) he,he⟩
  exact ((prefixRem28 L.train C n q B).le_opNorm _).trans_eq
    (by rw [atom25_norm,mul_one])

/-- The free diagonal at the hub is a fixed vector. Restoring it to the
diverging remainder still gives divergence in the original state norm. -/
theorem generator_escape (c : Fin d) (b : Frequency d) {a : ℕ → ℝ}
    (hs : ¬Square28 S a (value33 L (base25 b))) (Ω : Frequency d)
    (P : Point d → HS) (u l : ℝ) (j : Fin 2) :
    ∃ Y : ℕ → Space25,
      (∀ n k, Y n k = generator25 (L.train.steps n) Ω a P u l b j (atom25 (start25 0)) k) ∧
      Tendsto (fun n => ‖Y n‖) atTop atTop := by
  obtain ⟨C,hc⟩ := h.defects a Ω
  obtain ⟨v,hv⟩ := hub_atom28 a
  let B := boundedPart25 P (blocks25 u l) b j
  let Z (n : ℕ) := prefixRem28 L.train C n (base25 b) B (atom25 (start25 0))
  have hz : Tendsto (fun n => ‖Z n‖) atTop atTop := (h.escape c _ hs hc B).2
  refine ⟨fun n => v + Z n,fun n k => ?_,?_⟩
  · rw [lp.coeFn_add,Pi.add_apply,hv,generator25,prefix_split28 C hc]
  rw [tendsto_atTop]
  intro t
  filter_upwards [hz.eventually (eventually_ge_atTop (t + ‖v‖))] with n hn
  have hb := norm_sub_le (v + Z n) v
  rw [add_sub_cancel_left] at hb
  exact le_of_add_le_add_right (hn.trans hb)

end Star33

namespace TwoAngles
variable {r p R : ℝ} {L : Layers32 2 ρ}

theorem power33_escape (h : Star33 L highSpokes27) (he : L.signal = packetPower32 r R p 0)
    (hr : r ≠ 0) (hR : 0 < R) (hp : p ≤ 7/2) (Ω : Frequency 2)
    (P : Point 2 → HS) (u l : ℝ) (j : Fin 2) :
    ∃ Y : ℕ → Space25,
      (∀ n k, Y n k = generator25 (L.train.steps n) Ω levels25 P u l ![0,-(Real.pi/2)] j
        (atom25 (start25 0)) k) ∧ Tendsto (fun n => ‖Y n‖) atTop atTop := by
  have hn : ¬Square28 highSpokes27 levels25 (value33 L crest31) := by
    rw [power33_square (δ := 0) he hr,or_iff_right (power33_crest_ne hR)]
    exact not_lt.mpr hp
  exact h.generator_escape 0 _ hn Ω P u l j

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMEnergy.Sampling -/
section

/-! Finite tests for arbitrary amplitudes, spectra and independent shifts. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ R : ℝ} {L : Layers32 2 ρ} {α : ℕ → ℝ} {δ : ℕ → ℕ → ℝ}
  {S : Spokes27} {a : ℕ → ℝ}

def Tests33 (R : ℝ) (T : Finset (Frequency 2)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ η : ℕ → ℝ, ∃ b ∈ T, c ≤ |(packet32 1 R η).val (base25 b)|

theorem tests33_exist (hR : 0 < R) : ∃ T, Tests33 R T := packet33_test hR

theorem packet33_energy (hr : ρ < R) (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) :
    Summable (energy33 L S a) ↔ Square28 S a α := by
  have hm : energy33 L S a = (fun n => (gap33 S a n * |α n|)^2 * (factor32 ρ R)^2) := by
    funext n
    rw [energy33,Layers32.b,he,packet32_cost _ hr,← mul_assoc,mul_pow]
  rw [hm,summable_mul_right_iff (pow_ne_zero 2 (factor32_pos hr).ne')]
  rfl

theorem angle33_of_energy (hs : Summable (energy33 L S a)) (q : Ang25 2) :
    Square28 S a (value33 L q) := by
  apply hs.of_nonneg_of_le (fun n => sq_nonneg _)
  intro n
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((L.good n).val_le L.pos q) (abs_nonneg _)) 2

theorem Tests33.square {T : Finset (Frequency 2)} (ht : Tests33 R T)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n))
    (hs : ∀ b ∈ T, Square28 S a (value33 L (base25 b))) : Square28 S a α := by
  obtain ⟨c,hc,H⟩ := ht
  have hsum : Summable (fun n => ∑ b ∈ T, (gap33 S a n * |value33 L (base25 b) n|)^2) :=
    summable_sum (s := T) (fun b hb => hs b hb)
  unfold Square28
  apply (summable_mul_right_iff (pow_ne_zero 2 hc.ne')).mp
  refine hsum.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  intro n
  obtain ⟨b,hb,hv⟩ := H (δ n)
  refine le_trans ?_ (Finset.single_le_sum (f := fun y =>
    (gap33 S a n * |value33 L (base25 y) n|)^2) (fun _ _ => sq_nonneg _) hb)
  rw [← mul_pow,value33,he,packet33_scale,abs_mul,← mul_assoc]
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hc.le)
    (mul_le_mul_of_nonneg_left hv (mul_nonneg (abs_nonneg _) (abs_nonneg _))) 2

theorem Tests33.detect {T : Finset (Frequency 2)} (ht : Tests33 R T) (hr : ρ < R)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) :
    (∀ b ∈ T, Square28 S a (value33 L (base25 b))) ↔ Summable (energy33 L S a) :=
  ⟨fun hs => (packet33_energy hr he).mpr (ht.square he hs),
    fun hs b _ => angle33_of_energy hs (base25 b)⟩

theorem Tests33.domains {T : Finset (Frequency 2)} (ht : Tests33 R T) (hr : ρ < R)
    (h : Star33 L S) (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) (a : ℕ → ℝ) :
    ((∀ b ∈ T, ∀ x, InDom27 a x → InDom27 a (L.train.top (base25 b) x)) ↔ Square28 S a α) ∧
    ((∀ b ∈ T, InDom27 a (L.train.bottom (base25 b) (atom25 (start25 0)))) ↔
      Square28 S a α) := by
  rw [← packet33_energy (L := L) hr he,← ht.detect hr he]
  exact ⟨forall_congr' fun b => forall_congr' fun _ => (h.angle_domain (base25 b) 0 a).1,
    forall_congr' fun b => forall_congr' fun _ => (h.angle_domain (base25 b) 0 a).2⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMEnergy.Abel -/
section

/-! Two moving factors on an open strip. We use only ordered interval sums
of the untransported defects. No absolute summability of their norms is used. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band
variable {d : ℕ} {σ : ℝ} {T : Train26 d} {F G : ℕ → Point d → ℂ}
  {u w : ℕ → ℝ} {C : ℕ → Point d → Op26} {z : Point d}

def Train26.wrap33 (T : Train26 d) (F G : ℕ → Point d → ℂ) (z : Point d)
    (i : ℕ) (X : Op26) : Op26 :=
  T.complexBack G (i+1) z * (X * T.complexFront F i z)

namespace Frame32
variable (J : Frame32 T σ F G u)
include J

theorem wrap33_le (hz : z ∈ strip d σ) (i : ℕ) (X : Op26) :
    ‖T.wrap33 F G z i X‖ ≤ genSize32 u ^ 2 * ‖X‖ := by
  refine (norm_mul_le_of_le (J.size hz (i+1)).2
    (norm_mul_le_of_le (le_refl ‖X‖) (J.size hz i).1)).trans_eq ?_
  unfold genSize32
  ring

theorem wrap33_step (hz : z ∈ strip d σ) (i : ℕ) (X : Op26) :
    ‖T.wrap33 F G z i X - T.wrap33 F G z (i+1) X‖ ≤
      (u (i+1) + u i) * (genSize32 u ^ 2 * ‖X‖) := by
  have hb := (J.step hz (i+1)).2
  have hf := (J.step hz i).1
  rw [dist_eq_norm] at hb hf
  have he : T.wrap33 F G z i X - T.wrap33 F G z (i+1) X =
      (T.complexBack G (i+1) z - T.complexBack G (i+2) z) * (X * T.complexFront F i z) +
      T.complexBack G (i+2) z * (X * (T.complexFront F i z - T.complexFront F (i+1) z)) := by
    simp only [Train26.wrap33,sub_mul,mul_sub]
    abel
  rw [he]
  refine (norm_add_le_of_le (norm_mul_le_of_le hb (norm_mul_le_of_le
    (le_refl ‖X‖) (J.size hz i).1)) (norm_mul_le_of_le (J.size hz (i+2)).2
    (norm_mul_le_of_le (le_refl ‖X‖) hf))).trans_eq ?_
  unfold genSize32
  ring

theorem abelResidual33 (H : BareStrip33 C σ w) {n m : ℕ} (hm : n ≤ m)
    (hz : z ∈ strip d σ) :
    ‖(∑ i ∈ Finset.Ico n m, T.wrap33 F G z i (C i z)) -
      T.wrap33 F G z m (∑ i ∈ Finset.Ico n m, C i z)‖ ≤
    (∑ i ∈ Finset.Ico n m, (u (i+1) + u i)) * (genSize32 u ^ 2 * w n) := by
  induction m,hm using Nat.le_induction with
  | base => simp [Train26.wrap33]
  | succ m hm ih =>
    have h := (J.wrap33_step hz m (∑ i ∈ Finset.Ico n (m+1), C i z)).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (H (Nat.le_succ_of_le hm) hz) (sq_nonneg _))
        (add_nonneg (J.nonneg _) (J.nonneg _)))
    have hsum := norm_add_le_of_le ih h
    rw [Finset.sum_Ico_succ_top hm,Finset.sum_Ico_succ_top hm,Finset.sum_Ico_succ_top hm,add_mul]
    rw [Finset.sum_Ico_succ_top hm] at hsum
    refine le_trans (le_of_eq ?_) hsum
    congr 1
    simp only [Train26.wrap33,add_mul,mul_add]
    abel

theorem variation33_le (s : Finset ℕ) :
    (∑ i ∈ s, (u (i+1) + u i)) ≤ 2 * (∑' i, u i) := by
  have h := J.summable.sum_le_tsum (s.image Nat.succ) (fun i _ => J.nonneg i)
  rw [Finset.sum_image Nat.succ_injective.injOn] at h
  rw [Finset.sum_add_distrib,two_mul]
  exact add_le_add h (J.summable.sum_le_tsum _ (fun i _ => J.nonneg i))

theorem abel33 (H : BareStrip33 C σ w) :
    BareStrip33 (T.routed32 F G C) σ (abelCost33 u w) := by
  intro n m hm z hz
  have h := H hm hz
  have ha := (J.abelResidual33 H hm hz).trans
    (mul_le_mul_of_nonneg_right (J.variation33_le _)
      (mul_nonneg (sq_nonneg _) ((norm_nonneg _).trans h)))
  have hb := (J.wrap33_le hz m _).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  have hsum := norm_add_le_of_le ha hb
  rw [sub_add_cancel] at hsum
  refine hsum.trans_eq ?_
  unfold abelCost33
  ring

end Frame32
end KAMDrift.MatrixNF

end
end

/- KAMEnergy.Ordered -/
section

/-! Complex convergence in the original order.  We only take limits over
the prefix lengths, without assuming unconditional convergence. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {T : Train26 d} {F G : ℕ → Point d → ℂ}
  {C : ℕ → Point d → Op26} {u w : ℕ → ℝ} {ρ M : ℝ}
  {S : Point d → Op26} {z : Point d}

def core33 (u w : ℕ → ℝ) (M : ℝ) : ℝ := M + abelCost33 u w 0
def bound33 (u w : ℕ → ℝ) (M : ℝ) : ℝ := genSize32 u * (core33 u w M * genSize32 u)
def tail33 (u w : ℕ → ℝ) (M : ℝ) (n : ℕ) : ℝ :=
  2 * genSize32 u * core33 u w M * Train26.stripError u n +
    genSize32 u * (abelCost33 u w n * genSize32 u)

theorem tail33_zero (u : ℕ → ℝ) (hw : Tendsto w atTop (𝓝 0)) (M : ℝ) :
    Tendsto (tail33 u w M) atTop (𝓝 0) := by
  simpa only [mul_zero,zero_mul,add_zero] using!
    ((Train26.stripError_zero u).const_mul (2 * genSize32 u * core33 u w M)).add
      (((abelCost33_zero u w hw).mul_const (genSize32 u)).const_mul (genSize32 u))

namespace Train26
variable (T : Train26 d) (F G : ℕ → Point d → ℂ) (C : ℕ → Point d → Op26)

def ordered33 (z : Point d) : Op26 := limUnder atTop (fun n => T.drift32 F G C n z)

def rem33 (S : Point d → Op26) (z : Point d) : Op26 :=
  (T.complexTop F z).comp ((S z + T.ordered33 F G C z).comp (T.complexBottom G z))

end Train26

structure Routing33 (T : Train26 d) (ρ : ℝ) (F G : ℕ → Point d → ℂ)
    (C : ℕ → Point d → Op26) (u w : ℕ → ℝ) : Prop where
  frame : Frame32 T ρ F G u
  smooth : ∀ n, ContDiffOn ℂ ∞ (C n) (strip d ρ)
  zero : Tendsto w atTop (𝓝 0)
  bare : BareStrip33 C ρ w

namespace Routing33
variable (D : Routing33 T ρ F G C u w)
include D

theorem step (hz : z ∈ strip d ρ) {n m : ℕ} (hm : n ≤ m) :
    ‖T.drift32 F G C m z - T.drift32 F G C n z‖ ≤ abelCost33 u w n := by
  rw [Train26.drift32,Train26.drift32,← Finset.sum_Ico_eq_sub _ hm]
  exact D.frame.abel33 D.bare hm hz

theorem limit (hz : z ∈ strip d ρ) :
    Tendsto (fun n => T.drift32 F G C n z) atTop (𝓝 (T.ordered33 F G C z)) := by
  apply CauchySeq.tendsto_limUnder
  refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := ((abelCost33_zero u w D.zero).eventually (gt_mem_nhds he)).exists
  refine ⟨N,fun n hn => ?_⟩
  rw [dist_eq_norm]
  exact (D.step hz hn).trans_lt hN

theorem tail (hz : z ∈ strip d ρ) (n : ℕ) :
    ‖T.drift32 F G C n z - T.ordered33 F G C z‖ ≤ abelCost33 u w n := by
  rw [norm_sub_rev]
  apply le_of_tendsto ((D.limit hz).sub (tendsto_const_nhds (x := T.drift32 F G C n z))).norm
  filter_upwards [eventually_ge_atTop n] with m hm
  exact D.step hz hm

theorem uniform : TendstoUniformlyOn (T.drift32 F G C) (T.ordered33 F G C) atTop (strip d ρ) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [(abelCost33_zero u w D.zero).eventually (gt_mem_nhds he)] with n hn z hz
  rw [dist_comm,dist_eq_norm]
  exact (D.tail hz n).trans_lt hn

theorem ordered_size (hz : z ∈ strip d ρ) : ‖T.ordered33 F G C z‖ ≤ abelCost33 u w 0 := by
  simpa only [Train26.drift32,Finset.range_zero,Finset.sum_empty,zero_sub,norm_neg] using
    (D.tail hz 0)

theorem drift_smooth (n : ℕ) :
    ContDiffOn ℂ ∞ (T.drift32 F G C n) (strip d ρ) := by
  unfold Train26.drift32
  apply ContDiffOn.sum
  intro i _
  exact (D.frame.back (i+1)).clm_comp ((D.smooth i).clm_comp (D.frame.front i))

theorem total_smooth : ContDiffOn ℂ ∞ (T.ordered33 F G C) (strip d ρ) :=
  KAMGeneral.Ten.hol_limit (strip_open d ρ) D.drift_smooth D.uniform

theorem rem_smooth (hs : ContDiffOn ℂ ∞ S (strip d ρ)) :
    ContDiffOn ℂ ∞ (T.rem33 F G C S) (strip d ρ) :=
  D.frame.joint.direct.clm_comp ((hs.add D.total_smooth).clm_comp D.frame.joint.reverse)

theorem prefix_smooth (hs : ContDiffOn ℂ ∞ S (strip d ρ)) (n : ℕ) :
    ContDiffOn ℂ ∞ (T.remPrefix32 F G C S n) (strip d ρ) :=
  (D.frame.front n).clm_comp ((hs.add (D.drift_smooth n)).clm_comp (D.frame.back n))

theorem core_bound (hz : z ∈ strip d ρ) (hb : ‖S z‖ ≤ M) :
    ‖S z + T.ordered33 F G C z‖ ≤ core33 u w M :=
  norm_add_le_of_le hb (D.ordered_size hz)

theorem rem_bound (hz : z ∈ strip d ρ) (hb : ‖S z‖ ≤ M) :
    ‖T.rem33 F G C S z‖ ≤ bound33 u w M :=
  norm_mul_le_of_le (D.frame.joint.size z hz).1
    (norm_mul_le_of_le (D.core_bound hz hb) (D.frame.joint.size z hz).2)

theorem rem_tail (hz : z ∈ strip d ρ) (hb : ‖S z‖ ≤ M) (n : ℕ) :
    ‖T.remPrefix32 F G C S n z - T.rem33 F G C S z‖ ≤ tail33 u w M n := by
  have hp := D.frame.size hz n
  have hq := D.frame.joint.tail z hz n
  refine sandwich32 (D := S z + T.drift32 F G C n z)
    hp.1 hp.2 (D.frame.joint.size z hz).1 hq.1 hq.2 (D.core_bound hz hb) ?_
  rw [add_sub_add_left_eq_sub]
  exact D.tail hz n

theorem routed_real {a : ℕ → ℝ} {Ω : Frequency d} (H : Control28 T a Ω)
    (he : ∀ n b, C n (lift b) = H.C n (base25 b)) (b : Frequency d) (i : ℕ) :
    T.routed32 F G C i (lift b) = H.increment i (base25 b) := by
  rw [Train26.routed32, (D.frame.slice b (i+1)).2, he, (D.frame.slice b i).1]
  rfl

theorem rem_real {a : ℕ → ℝ} {Ω : Frequency d} (H : Control28 T a Ω)
    (he : ∀ n b, C n (lift b) = H.C n (base25 b)) (b : Frequency d) :
    T.rem33 F G C S (lift b) = H.remainder (base25 b) (S (lift b)) := by
  have ht : T.ordered33 F G C (lift b) = H.total (base25 b) := by
    apply congrArg (limUnder atTop)
    funext n
    exact Finset.sum_congr rfl fun i _ => D.routed_real H he b i
  rw [Train26.rem33,ht,(D.frame.joint.slice b).1,(D.frame.joint.slice b).2]
  rfl

theorem prefix_real {a : ℕ → ℝ} {Ω : Frequency d} (H : Control28 T a Ω)
    (he : ∀ n b, C n (lift b) = H.C n (base25 b)) (b : Frequency d) (n : ℕ) :
    T.remPrefix32 F G C S n (lift b) = H.truncation n (base25 b) (S (lift b)) := by
  have ht : T.drift32 F G C n (lift b) = H.drift n (base25 b) :=
    Finset.sum_congr rfl fun i _ => D.routed_real H he b i
  rw [Train26.remPrefix32,ht,(D.frame.slice b n).1,(D.frame.slice b n).2]
  rfl

end Routing33
end KAMDrift.MatrixNF

end
end

/- KAMEnergy.Generator -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {T : Train26 d} {F G : ℕ → Point d → ℂ}
  {C : ℕ → Point d → Op26} {u v : ℕ → ℝ} {ρ M : ℝ}
  {a : ℕ → ℝ} {Ω : Frequency d}

def Generator33 (T : Train26 d) (a : ℕ → ℝ) (Ω : Frequency d)
    (P : Point d → HS) (h l ρ : ℝ) (u v : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ j, ∃ (Q : Point d → Op26) (W : ℕ → Point d → Op26),
    GenJets32 ρ (bound33 u v M) (tail33 u v M) Q W ∧
    (∀ b x k, T.generator Ω a P h l b j x k = free27 a x k + Q (lift b) x k) ∧
    (∀ n b x k, generator25 (T.steps n) Ω a P h l b j x k =
      free27 a x k + W n (lift b) x k)

theorem Routing33.generator (D : Routing33 T ρ F G C u v) (H : Control28 T a Ω)
    (he : ∀ n b, C n (lift b) = H.C n (base25 b)) {P : Point d → HS} {h l : ℝ}
    (hs : ∀ j, ContDiffOn ℂ ∞ (source32 P h l j) (strip d ρ))
    (hb : ∀ j z, z ∈ strip d ρ → ‖source32 P h l j z‖ ≤ M) :
    Generator33 T a Ω P h l ρ u v M := by
  intro j
  refine ⟨T.rem33 F G C (source32 P h l j),T.remPrefix32 F G C (source32 P h l j),
    genJets32_of_tail (tail33_zero u D.zero M) (D.rem_smooth (hs j)) (D.prefix_smooth (hs j))
      (fun z hz => D.rem_bound hz (hb j z hz))
      (fun z hz => D.rem_tail hz (hb j z hz)),?_,?_⟩
  · intro b x k
    rw [D.rem_real H he b]
    exact H.split P (blocks25 h l) b j x k
  intro n b x k
  rw [D.prefix_real H he b n]
  exact H.split_prefix P (blocks25 h l) n b j x k

theorem Routing33.wiener (D : Routing33 T ρ F G C u v) (H : Control28 T a Ω)
    (he : ∀ n b, C n (lift b) = H.C n (base25 b))
    {r : ℝ} (hr : ρ ≤ r) {f : MatrixData d} (hf : Wiener r f) (hm : size r f ≤ M)
    {h l : ℝ} (hw : Window24 (h,l)) :
    Generator33 T a Ω (synth (twin23 ∘ f)) h l ρ u v (2*M + 1/32) :=
  D.generator H he (source32_smooth (synth32_smooth ((twin_wiener23 hf).restrict hr)) h l)
    (fun j z hz => source32_bound hf hm hw j z (mem_larger hz hr))

end KAMDrift.MatrixNF

end
end

/- KAMEnergy.Graph -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {Ω : Frequency d} {P : Point d → HS}
  {h l ρ M : ℝ} {u v : ℕ → ℝ}

theorem full33_jets (hv : Tendsto v atTop (𝓝 0)) {Q : Point d → Op26} {W : ℕ → Point d → Op26}
    (a : ℕ → ℝ) (J : GenJets32 ρ (bound33 u v M) (tail33 u v M) Q W) :
    GenJets32 ρ (1 + bound33 u v M) (tail33 u v M)
      (fun z => full32 a (Q z)) (fun n z => full32 a (W n z)) :=
  genJets32_of_tail (tail33_zero u hv M) (full32_smooth a J.smooth)
    (fun n => full32_smooth a (J.finite n))
    (fun z hz => (full32_norm a _).trans (add_le_add le_rfl (J.size z hz)))
    (fun z hz n => (full32_dist a _ _).trans (J.tail z hz n))

/-- The time-independent unbounded diagonal has zero angular derivatives
of positive order. Their bound therefore needs no additive unit. -/
theorem full33_positive {Q : Point d → Op26} {W : ℕ → Point d → Op26}
    (a : ℕ → ℝ) (J : GenJets32 ρ (bound33 u v M) (tail33 u v M) Q W) {τ : ℝ} (hτ : τ < ρ)
    {m : ℕ} (hm : m ≠ 0) {z : Point d} (hz : z ∈ strip d τ) :
    ‖iteratedFDeriv ℂ m (fun y => full32 a (Q y)) z‖ ≤
      bound33 u v M * (m / (ρ - τ)) ^ m := by
  let A := fun y => full32 a (Q y)
  let D := fun _ : Point d => full32 a 0
  have ha : ContDiffOn ℂ ∞ A (strip d ρ) := full32_smooth a J.smooth
  have hd : ContDiffOn ℂ ∞ D (strip d ρ) := contDiffOn_const
  have hb (y : Point d) (hy : y ∈ strip d ρ) : ‖(A - D) y‖ ≤ bound33 u v M := by
    refine (full32_dist a (Q y) 0).trans ?_
    rw [sub_zero]
    exact J.size y hy
  have hx := (strip_open d ρ).mem_nhds (mem_larger hz hτ.le)
  have h := cauchy31_inner (ha.sub hd) ((norm_nonneg ((A-D) z)).trans (hb z (mem_larger hz hτ.le)))
    hb hτ m hz
  change ‖iteratedFDeriv ℂ m (A - D) z‖ ≤ _ at h
  have hzero : iteratedFDeriv ℂ m D = 0 := iteratedFDeriv_const_of_ne hm (full32 a 0)
  rw [iteratedFDeriv_sub_apply (((contDiffOn_infty.mp ha) m).contDiffAt hx)
    (((contDiffOn_infty.mp hd) m).contDiffAt hx),hzero,Pi.zero_apply,sub_zero] at h
  exact h

theorem Generator33.domain (g : Generator33 T a Ω P h l ρ u v M)
    (j : Fin 2) (b : Frequency d) (x : Space25) :
    (MaxDom32 (T.generator Ω a P h l b j) x ↔ InDom27 a x) ∧
    ∀ n, MaxDom32 (generator25 (T.steps n) Ω a P h l b j) x ↔ InDom27 a x := by
  obtain ⟨Q,W,_,hq,hw⟩ := g j
  exact ⟨maxDom32_iff x (hq b x),fun n => maxDom32_iff x (hw n b x)⟩

theorem Generator33.closed (g : Generator33 T a Ω P h l ρ u v M)
    (j : Fin 2) (b : Frequency d) :
    ClosedGen32 (T.generator Ω a P h l b j) ∧
    ∀ n, ClosedGen32 (generator25 (T.steps n) Ω a P h l b j) := by
  obtain ⟨Q,W,_,hq,hw⟩ := g j
  exact ⟨closedGen32_of_split (hq b),fun n => closedGen32_of_split (hw n b)⟩

theorem Generator33.graph (hv : Tendsto v atTop (𝓝 0)) (g : Generator33 T a Ω P h l ρ u v M) (j : Fin 2) :
    ∃ (R : Point d → graph32 a →L[ℂ] Space25) (U : ℕ → Point d → graph32 a →L[ℂ] Space25),
      GenJets32 ρ (1 + bound33 u v M) (tail33 u v M) R U ∧
      (∀ τ < ρ, ∀ m : ℕ, m ≠ 0 → ∀ z ∈ strip d τ,
        ‖iteratedFDeriv ℂ m R z‖ ≤ bound33 u v M * (m / (ρ - τ)) ^ m) ∧
      (∀ b x k, R (lift b) x k = T.generator Ω a P h l b j (state32 a x) k) ∧
      (∀ n b x k, U n (lift b) x k =
        generator25 (T.steps n) Ω a P h l b j (state32 a x) k) := by
  obtain ⟨Q,W,J,hq,hw⟩ := g j
  exact ⟨_,_,full33_jets hv a J,fun _ ht _ hm _ hz => full33_positive a J ht hm hz,
    fun b x k => (full32_apply x (Q (lift b)) k).trans
    (hq b _ k).symm,fun n b x k => (full32_apply x (W n (lift b)) k).trans (hw n b _ k).symm⟩

end KAMDrift.MatrixNF

end
end

/- KAMEnergy.StarEdge -/
section

/-! A single hub and pairwise distinct leaves yield a complex row and column.
The velocity term is kept separate, since it is absolutely summable. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

def Mask25.swing33 (M : Mask25) (D : Op26) (z : ℂ) : Op26 :=
  ((z-1)/2 * Complex.I) •
    D.comp (parPerm25 M.peer27 M.peer27_inv).toContinuousLinearMap

def Mask25.motion33 (M : Mask25) (z w : ℂ) : Op26 :=
  (Complex.I * w * z) • (1-M.clm 0)

theorem Mask25.motion33_le (M : Mask25) (z w : ℂ) :
    ‖M.motion33 z w‖ ≤ ‖w‖ * ‖z‖ := by
  have hp : ‖1-M.clm 0‖ ≤ 1 := by
    rw [norm_sub_rev]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [sub_apply,one_apply_eq_self,Mask25.clm_apply]
    simpa using M.close 0 x
  rw [motion33,norm_smul,norm_mul,norm_mul,Complex.norm_I,one_mul]
  exact mul_le_of_le_one_right (by positivity) hp

namespace Spokes27
variable (S : Spokes27) (a : ℕ → ℝ)

def coeff33 (n : ℕ) (z : ℂ) := (z-1)/2 * symbol (a (start25 0) - a (S.leaf n))

theorem coeff33_norm (n : ℕ) (z : ℂ) :
    ‖S.coeff33 a n z‖ = ‖z - 1‖ / 2 * gap33 S a n := by
  rw [coeff33,norm_mul,norm_div,Complex.norm_ofNat,norm_symbol,gap33]

theorem swing33_apply (n : ℕ) (M : Mask25)
    (hm : M = Mask25.pair (start25 0) (S.leaf n) (S.sep n)) (D : Op26)
    (hd : Diag23 D (fun k => a k - a (M.peer27 k))) (z : ℂ) (x : Space25) :
    M.swing33 D z x = S.edge28 n (S.coeff33 a n z) x := by
  apply lp.ext
  funext k
  change ((z-1)/2 * Complex.I) * D (parPerm25 M.peer27 M.peer27_inv x) k =
    S.coeff33 a n z * x (S.leaf n) * atom25 (start25 0) k -
      S.coeff33 a n z * x (start25 0) * atom25 (S.leaf n) k
  rw [hd,parPerm25_apply,hm]
  simp only [Mask25.peer27,coeff33,atom25,symbol,Complex.ofReal_sub]
  by_cases hk : k = start25 0
  · rw [hk,Equiv.swap_apply_left,lp.single_apply_self,lp.single_apply_ne _ _ _ (S.sep n)]
    ring
  by_cases hj : k = S.leaf n
  · rw [hj,Equiv.swap_apply_right,lp.single_apply_self,lp.single_apply_ne _ _ _ (S.sep n).symm]
    ring
  rw [Equiv.swap_apply_of_ne_of_ne hk hj,lp.single_apply_ne _ _ _ hk,
    lp.single_apply_ne _ _ _ hj]
  ring

theorem swing33_norm (M : ℕ → Mask25)
    (hm : ∀ n, M n = Mask25.pair (start25 0) (S.leaf n) (S.sep n))
    (D : ℕ → Op26) (hd : ∀ n, Diag23 (D n) (fun k => a k - a ((M n).peer27 k)))
    (z : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ i ∈ s, (M i).swing33 (D i) (z i)‖ =
      Real.sqrt (∑ i ∈ s, ‖S.coeff33 a i (z i)‖ ^ 2) := by
  have he (x : Space25) : (∑ i ∈ s, (M i).swing33 (D i) (z i)) x =
      ∑ i ∈ s, S.edge28 i (S.coeff33 a i (z i)) x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,add_apply,ih,
        S.swing33_apply a i _ (hm i) _ (hd i)]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    rw [he]
    exact S.edge_sum_bound28 s (fun i => S.coeff33 a i (z i)) x
  have hb := (∑ i ∈ s, (M i).swing33 (D i) (z i)).le_opNorm (atom25 (start25 0))
  rw [he,atom25_norm,mul_one] at hb
  refine le_trans (le_of_eq ?_) hb
  rw [← Real.sqrt_sq (norm_nonneg (∑ i ∈ s,
    S.edge28 i (S.coeff33 a i (z i)) (atom25 (start25 0)))),
    S.edge_sum_sq28 s (fun i => S.coeff33 a i (z i))]
  have hf (i : ℕ) : atom25 (start25 0) (S.leaf i) = 0 :=
    lp.single_apply_ne _ _ _ (S.sep i).symm
  have hg : atom25 (start25 0) (start25 0) = 1 := lp.single_apply_self _ _ _
  simp only [hf,mul_zero,Finset.sum_const_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
    hg,norm_one,one_pow,mul_one,zero_add]

end Spokes27
end KAMDrift.MatrixNF

end
end

/- KAMEnergy.Star -/
section

/-! Bounds on complex bare sums of the true one-step defects. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {ρ σ : ℝ} {L : Layers32 d ρ} {S : Spokes27} {a : ℕ → ℝ}

namespace Star33
variable (h : Star33 L S)
include h

theorem gap (a : ℕ → ℝ) (n : ℕ) :
    Gap27 (L.mask n) a (gap33 S a n) := by
  rw [h.mask]
  exact le_rfl

def diag (a : ℕ → ℝ) (n : ℕ) : Op26 :=
  diagOp23 (fun k => a k - a ((L.mask n).peer27 k)) ((h.gap a n).diff (abs_nonneg _))

theorem diag_spec (a : ℕ → ℝ) (n : ℕ) :
    Diag23 (h.diag a n) (fun k => a k - a ((L.mask n).peer27 k)) :=
  diagOp23_diag _ _

def correction (a : ℕ → ℝ) (Ω : Frequency d) (n : ℕ) (z : Point d) : Op26 :=
  (L.mask n).drift32 (h.diag a n) (L.F n z) ((L.signal n).vel Ω z)

theorem swing_bound (he : Summable (energy33 L S a)) {n m : ℕ} (hm : n ≤ m)
    {z : Point d} (hz : z ∈ strip d ρ) :
    ‖∑ i ∈ Finset.Ico n m, (L.mask i).swing33 (h.diag a i) (L.F i z)‖ ≤
      Real.exp L.A * (Real.sqrt (tail28 (energy33 L S a) n) / 2) := by
  rw [S.swing33_norm a L.mask h.mask (h.diag a) (h.diag_spec a) (fun i => L.F i z)]
  have ht := Real.sqrt_le_sqrt (ico28_le he (fun i => sq_nonneg _) hm)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht zero_le_two)
    (Real.exp_pos L.A).le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_pow,div_pow,
    Real.sq_sqrt (by unfold energy33; positivity),
    Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hb : ‖L.F i z - 1‖ ≤ L.b i * Real.exp L.A :=
    ((L.good i).front_sub hz).trans ((exp32_sub _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (L.le_A i)) (L.nn i)))
  rw [S.coeff33_norm]
  refine (pow_le_pow_left₀ (mul_nonneg (div_nonneg (norm_nonneg _) zero_le_two)
    (abs_nonneg _)) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hb zero_le_two) (show 0 ≤ gap33 S a i from abs_nonneg _)) 2).trans_eq ?_
  unfold energy33 gap33
  ring

omit h in
theorem motion_bound (hs : σ < ρ) (Ω : Frequency d) {n m : ℕ} (hm : n ≤ m)
    {z : Point d} (hz : z ∈ strip d σ) :
    ‖∑ i ∈ Finset.Ico n m, (L.mask i).motion33 (L.F i z) ((L.signal i).vel Ω z)‖ ≤
      Real.exp L.A * tail28 (rateCost33 L Ω σ) n := by
  have hr : Summable (rateCost33 L Ω σ) := (L.summable.mul_right ‖Ω‖).div_const _
  have hn (i : ℕ) : 0 ≤ rateCost33 L Ω σ i :=
    div_nonneg (mul_nonneg (L.nn i) (norm_nonneg _)) (sub_nonneg.mpr hs.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ico28_le hr hn hm) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hf : ‖L.F i z‖ ≤ Real.exp L.A :=
    ((L.good i).front_norm (fun j => (hz j).trans hs)).trans (Real.exp_le_exp.mpr (L.le_A i))
  rw [mul_comm (Real.exp L.A)]
  exact ((L.mask i).motion33_le _ _).trans
    (mul_le_mul ((L.good i).vel_le hs Ω hz) hf (norm_nonneg _) (hn i))

theorem bare (he : Summable (energy33 L S a)) (Ω : Frequency d) (hs : σ < ρ) :
    BareStrip33 (h.correction a Ω) σ (bareCost33 L S a Ω σ) := by
  intro n m hm z hz
  have hb := norm_add_le_of_le (h.swing_bound he hm (mem_larger hz hs.le))
    (motion_bound (L := L) hs Ω hm hz)
  rw [← Finset.sum_add_distrib,← mul_add] at hb
  exact hb

theorem control (he : Summable (energy33 L S a)) (Ω : Frequency d)
    (hp : 0 < σ) (hs : σ < ρ) :
    ∃ (H : Control28 L.train a Ω) (C : ℕ → Point d → Op26),
      (∀ n, ContDiffOn ℂ ∞ (C n) (strip d σ)) ∧
      (∀ n b, C n (lift b) = H.C n (base25 b)) ∧
      BareStrip33 C σ (bareCost33 L S a Ω σ) := by
  let D (n : ℕ) (p : Ang25 d) := (L.mask n).drift27 (h.diag a n)
    (Circle.exp ((L.signal n).val p)) ((L.signal n).rate Ω p)
  have ht (n : ℕ) : Continuous (D n) :=
    (L.mask n).drift27_cont (h.diag a n) ((L.good n).phase L.pos) Ω
      ((L.good n).rate_cont L.pos Ω)
  have hd (n : ℕ) : Defect27 (L.train.link n) a Ω (D n) :=
    fun _ => (L.mask n).drift27_identity a _ (h.diag_spec a n) _ _
  have heq (n : ℕ) (b : Frequency d) : h.correction a Ω n (lift b) = D n (base25 b) := by
    rw [correction,Layers32.F,Signal32.front_lift,Signal32.vel_lift]
    rfl
  have hc : BareStrip33 (h.correction a Ω) σ (bareCost33 L S a Ω σ) := h.bare he Ω hs
  have hb : Bare28 D := by
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((bareCost33_zero L S a Ω σ he).eventually
      (gt_mem_nhds hε))
    refine ⟨N,fun n hn m hm p => ?_⟩
    obtain ⟨b,rfl⟩ := (show Function.Surjective (@base25 d) from baseCircle19_surj d) p
    simp only [← heq]
    exact (hc hm ((real_lift b).mem hp)).trans (hN n hn).le
  refine ⟨⟨D,ht,hd,hb⟩,h.correction a Ω,fun n => ?_,heq,hc⟩
  exact (L.mask n).drift32_smooth _ ((L.good n).front_smooth.mono
    (fun _ hz j => (hz j).trans hs)) ((L.good n).vel_smooth hs Ω)

end Star33
end KAMDrift.MatrixNF

end
end

/- KAMEnergy.Dynamics -/
section

/-! The same real angles, original Wiener source and maximal domain as before.
The free spectrum is unrestricted. The only summability hypothesis added to
Layers32 is the square sum of the gap times the layer cost. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ σ r : ℝ}

namespace Star33
variable {L : Layers32 d ρ} {S : Spokes27} {a : ℕ → ℝ}

theorem regular (h : Star33 L S) (he : Summable (energy33 L S a)) (Ω : Frequency d) :
    Regular28 L.train a Ω := by
  have hp := half_pos L.pos
  have hs := half_lt_self L.pos
  obtain ⟨H,_⟩ := h.control he Ω hp hs
  exact ⟨⟨H⟩, L.zeroControl33 Ω⟩

theorem wiener (h : Star33 L S) (he : Summable (energy33 L S a)) (Ω : Frequency d)
    (hp : 0 < σ) (hs : σ < ρ) (hr : σ ≤ r)
    {f : MatrixData d} (hf : Wiener r f) {M : ℝ} (hm : size r f ≤ M)
    {u l : ℝ} (hw : Window24 (u,l)) :
    Generator33 L.train a Ω (synth (twin23 ∘ f)) u l σ L.b
      (bareCost33 L S a Ω σ) (2*M + 1/32) := by
  obtain ⟨H,C,hc,ht,hb⟩ := h.control he Ω hp hs
  have D : Routing33 L.train σ L.F L.G C L.b (bareCost33 L S a Ω σ) :=
    ⟨L.frame.narrow hp hs.le,hc,bareCost33_zero L S a Ω σ he,hb⟩
  exact D.wiener H ht hr hf hm hw

theorem compact (h : Star33 L S) (he : Summable (energy33 L S a)) (Ω : Frequency d) :
    ∃ H : Control28 L.train a Ω, ∀ (p : Ang25 d) (B : Op26),
      IsCompactOperator (H.remainder p B - B : Op26) := by
  let H := (h.regular he Ω).1.some
  have hm : L.train.Singles := fun n => ⟨_,_,_,h.mask n⟩
  exact ⟨H,H.rem_sub_compact hm⟩

end Star33

namespace TwoAngles
variable {Ω ν : Frequency 2} {K : Set (Frequency 2 × ℝ)}

def Result33 (L : Layers32 2 ρ) (S : Spokes27) (Ω ν : Frequency 2)
    (Ψ : Flows24 2) (Z : Chart24 2) (v : ℝ) : Prop :=
  Outcome31 L.train Ω ν Ψ Z v ρ ∧
  (∀ N, Extends25 (L.train.steps N) ρ) ∧
  Jets31 ρ L.b (L.train.complexFront L.F) (L.train.complexTop L.F) ∧
  Jets31 ρ L.b (L.train.complexBack L.G) (L.train.complexBottom L.G) ∧
  ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ h l, Window24 (h,l) →
    Generator33 L.train levels25 Ω drive23 h l σ L.b (bareCost33 L S levels25 Ω σ)
      (2 * mass 1 amplitude20 + 1/32)

def Family33 (Ω ν : Frequency 2) (Ψ : Flows24 2) (Z : Chart24 2) (v : ℝ) : Prop :=
  ∀ ρ : ℝ, ρ ≤ 1/2 → ∀ (L : Layers32 2 ρ) (S : Spokes27),
    Star33 L S → Summable (energy33 L S levels25) → Result33 L S Ω ν Ψ Z v

def Shared33 (Ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) : Prop :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ v : ℝ) (Z : Chart24 2),
    Dynamics24 Ω levels25 drive23 Ψ ∧ (Ω,v) ∈ K ∧ 0 < δ ∧ Free18 (Fin.append ν Ω) δ 6 ∧
    Family33 Ω ν Ψ Z v

theorem Witness24.shared33 (H : Witness24 Ω K) : Shared33 Ω K := by
  obtain ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,ht⟩ := H
  refine ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,fun ρ hle L S hg he => ?_⟩
  let T := L.train
  have hh := L.frame.hol
  have ha := hg.regular he Ω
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
  exact hg.wiener he Ω hp hs (r := 1) (by linarith)
    (small 1 cross_example24.1).1 (small 1 cross_example24.1).2.2 hw

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMEnergy.Criterion -/
section

/-! A sharp real convergence criterion. The good and bad directions both
refer to the same physical prefixes and the same initial vector. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ R : ℝ} {L : Layers32 2 ρ} {α : ℕ → ℝ} {δ : ℕ → ℕ → ℝ}
  {S : Spokes27} {a : ℕ → ℝ} {T : Finset (Frequency 2)} {Ω : Frequency 2}

theorem Tests33.bad (ht : Tests33 R T)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) (hn : ¬Square28 S a α) :
    ∃ b ∈ T, ¬Square28 S a (value33 L (base25 b)) := by
  by_contra! hh
  exact hn (ht.square he hh)

theorem uniform33_iff (hr : ρ < R) (h : Star33 L S)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n))
    {C : ℕ → Ang25 2 → Op26} (hc : ∀ n, Defect27 (L.train.link n) a Ω (C n)) (B : Op26) :
    (∃ Q, TendstoUniformly (fun n p => prefixRem28 L.train C n p B) Q atTop) ↔
      Square28 S a α := by
  constructor
  · rintro ⟨Q,hQ⟩
    by_contra hn
    obtain ⟨_,ht⟩ := tests33_exist (L.pos.trans hr)
    obtain ⟨b,_,hb⟩ := ht.bad he hn
    have h₁ := (h.escape 0 _ hb hc B).1
    have h₂ := (hQ.tendsto_at (base25 b)).norm
    have h₃ := h₁.eventually (eventually_gt_atTop (‖Q (base25 b)‖+1))
    obtain ⟨n,h₄,h₅⟩ := (h₃.and (h₂.eventually (gt_mem_nhds
      (lt_add_one ‖Q (base25 b)‖)))).exists
    exact lt_asymm h₄ h₅
  intro hs
  obtain ⟨H⟩ := (h.regular ((packet33_energy hr he).mpr hs) Ω).1
  rw [show C = H.C from funext fun i => (hc i).unique (H.defect i)]
  exact ⟨_,H.prefix_uniform B⟩

theorem compact33_iff (hr : ρ < R) (h : Star33 L S)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n))
    {C : ℕ → Ang25 2 → Op26} (hc : ∀ n, Defect27 (L.train.link n) a Ω (C n)) (B : Op26) :
    (∃ Q, TendstoUniformly (fun n p => prefixRem28 L.train C n p B) Q atTop ∧
      ∀ q, IsCompactOperator (Q q - B : Op26)) ↔ Square28 S a α := by
  constructor
  · rintro ⟨Q,hQ,_⟩
    exact (uniform33_iff hr h he hc B).mp ⟨Q,hQ⟩
  intro hs
  obtain ⟨H,ht⟩ := h.compact ((packet33_energy hr he).mpr hs) Ω
  rw [show C = H.C from funext fun i => (hc i).unique (H.defect i)]
  exact ⟨_,H.prefix_uniform B,fun q => ht q B⟩

theorem regular33_iff (hr : ρ < R) (h : Star33 L S)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) (a : ℕ → ℝ) (Ω : Frequency 2) :
    Regular28 L.train a Ω ↔ Square28 S a α := by
  refine ⟨fun H => ?_, fun hα => h.regular ((packet33_energy hr he).mpr hα) Ω⟩
  obtain ⟨_,ht⟩ := tests33_exist (L.pos.trans hr)
  exact (ht.domains hr h he a).1.mp fun b _ x => (H.domain (base25 b) x).mpr

theorem Family33.packet_iff {ν : Frequency 2} {Ψ : Flows24 2} {Z : Chart24 2} {v : ℝ}
    (H : Family33 Ω ν Ψ Z v) (hle : ρ ≤ 1/2) (hr : ρ < R) (h : Star33 L S)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) :
    Result33 L S Ω ν Ψ Z v ↔ Square28 S levels25 α := by
  refine ⟨fun H' => ?_, fun hs => H ρ hle L S h ((packet33_energy hr he).mpr hs)⟩
  obtain ⟨_,ht⟩ := tests33_exist (L.pos.trans hr)
  exact (ht.domains hr h he levels25).1.mp fun b _ x =>
    (H'.1.2.2.1 (base25 b) x).mpr

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMEnergy.Power -/
section

/-! The construction itself only needs p > 1, so the bad regime is nonvacuous. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ R r p : ℝ} (hr : r ≠ 0) (hρ : 0 < ρ) (hR : ρ < R) (hp : 1 < p) (δ : ℕ → ℕ → ℝ)

def powerLayers33 : Layers32 2 ρ where
  mask n := .pair (start25 0) (highSpokes27.leaf n) (highSpokes27.sep n)
  signal := packetPower32 r R p δ
  pos := hρ
  good := (packetPower32_good hr p δ).mpr hR
  summable := (packetPower32_sum hr hR p δ).mpr hp

theorem powerStar33 : Star33 (powerLayers33 hr hρ hR hp δ) highSpokes27 := ⟨fun _ => rfl⟩

theorem powerPacket33 (n : ℕ) :
    (powerLayers33 hr hρ hR hp δ).signal n = packet32 (plainAmp28 r p n) R (δ n) := rfl

theorem powerEnergy33 :
    Summable (energy33 (powerLayers33 hr hρ hR hp δ) highSpokes27 levels25) ↔ 7/2 < p :=
  (packet33_energy hR (powerPacket33 hr hρ hR hp δ)).trans (plainAmp28_square_iff hr p)

theorem powerAbsolute33 :
    (∃ g, (powerLayers33 hr hρ hR hp δ).Gaps levels25 g) ↔ 4 < p := by
  let L := powerLayers33 hr hρ hR hp δ
  have hh : (Summable fun n => highGap27 n * L.b n) ↔ 4 < p := by
    have hm := packetPower32_moment hr hR p δ 1
    simp only [pow_one,Nat.cast_one,mul_one] at hm
    exact hm.trans (by constructor <;> intro <;> linarith)
  constructor
  · rintro ⟨g,hg⟩
    refine hh.mp (hg.finite.of_nonneg_of_le (fun n =>
      mul_nonneg (highGap27_pos n).le (L.nn n)) (fun n => ?_))
    exact mul_le_mul_of_nonneg_right ((highGap27_exact n).symm.le.trans (hg.gap n)) (L.nn n)
  exact fun h => ⟨highGap27,fun n => (highGap27_pos n).le,
    fun n => (highGap27_exact n).le,hh.mpr h⟩

theorem powerRegular33 (Ω : Frequency 2) :
    Regular28 (powerLayers33 hr hρ hR hp δ).train levels25 Ω ↔ 7/2 < p :=
  (regular33_iff hR (powerStar33 hr hρ hR hp δ) (powerPacket33 hr hρ hR hp δ)
    levels25 Ω).trans (plainAmp28_square_iff hr p)

theorem powerTests33 {T : Finset (Frequency 2)} (ht : Tests33 R T) :
    let L := powerLayers33 hr hρ hR hp δ
    ((∀ b ∈ T, ∀ x, InDom27 levels25 x → InDom27 levels25 (L.train.top (base25 b) x)) ↔
      7/2 < p) ∧
    ((∀ b ∈ T, InDom27 levels25 (L.train.bottom (base25 b) (atom25 (start25 0)))) ↔
      7/2 < p) := by
  have hh := ht.domains hR (powerStar33 hr hρ hR hp δ) (powerPacket33 hr hρ hR hp δ) levels25
  exact ⟨hh.1.trans (plainAmp28_square_iff hr p),hh.2.trans (plainAmp28_square_iff hr p)⟩

variable {Ω ν : Frequency 2} {Ψ : Flows24 2} {Z : Chart24 2} {v : ℝ}

theorem Family33.power (H : Family33 Ω ν Ψ Z v) (hle : ρ ≤ 1/2) :
    Result33 (powerLayers33 hr hρ hR hp δ) highSpokes27 Ω ν Ψ Z v ↔ 7/2 < p :=
  (H.packet_iff hle hR (powerStar33 hr hρ hR hp δ)
    (powerPacket33 hr hρ hR hp δ)).trans (plainAmp28_square_iff hr p)

theorem Family33.strict (H : Family33 Ω ν Ψ Z v) (hle : ρ ≤ 1/2) :
    (Result33 (powerLayers33 hr hρ hR hp δ) highSpokes27 Ω ν Ψ Z v ∧
      ¬∃ g, (powerLayers33 hr hρ hR hp δ).Gaps levels25 g) ↔
      7/2 < p ∧ p ≤ 4 := by
  rw [H.power hr hρ hR hp δ hle,powerAbsolute33,not_lt]

theorem Family33.threeQuarters (H : Family33 Ω ν Ψ Z v) :
    let L := powerLayers33 hr (show (0:ℝ) < 1/2 by norm_num)
      packet32_log_half (show (1:ℝ) < 15/4 by norm_num) δ
    Result33 L highSpokes27 Ω ν Ψ Z v ∧ ¬∃ g, L.Gaps levels25 g :=
  (H.strict hr (show (0:ℝ) < 1/2 by norm_num)
    packet32_log_half (show (1:ℝ) < 15/4 by norm_num) δ le_rfl).mpr (by norm_num)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMEnergy.Maximal -/
section

/-! Recover the exact domain of the infinite coordinate generator even
when the spectral square sum diverges. A fresh leaf stabilizes forever.
For two input jets with equal output there is therefore no residual
on each leaf after its step. This forces summable hub increments. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

theorem hub33_sum {u e : ℕ → ℂ} {b : ℕ → ℝ} (hb : Summable b) (hn : ∀ i, 0 ≤ b i)
    (hs : ∀ i, u (i+1) = u i + e i)
    (he : ∀ i, ‖e i‖ ≤ b i * ((‖u i‖ + ‖e i‖)/2)) :
    Summable (fun i => ‖e i‖) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hb.tendsto_atTop_zero.eventually (ge_mem_nhds zero_lt_one))
  have hk (i : ℕ) (hi : N ≤ i) : ‖e i‖ ≤ b i * ‖u i‖ := by
    linarith only [he i,mul_le_of_le_one_left (norm_nonneg (e i)) (hN i hi)]
  have h₁ (i : ℕ) (hi : N ≤ i) :
      ‖u i‖ ≤ Real.exp (∑ j ∈ Finset.range i, b j) * ‖u N‖ := by
    induction i, hi using Nat.le_induction with
    | base =>
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr
        (Finset.sum_nonneg fun j _ => hn j))
    | succ i hi ih =>
      rw [hs,Finset.sum_range_succ,add_comm _ (b i),Real.exp_add,mul_assoc]
      refine (norm_add_le_of_le le_rfl (hk i hi)).trans ?_
      rw [← one_add_mul]
      exact mul_le_mul (by rw [add_comm]; exact Real.add_one_le_exp _) ih
        (norm_nonneg _) (Real.exp_pos _).le
  apply (hb.mul_right (Real.exp (∑' j, b j) * ‖u N‖)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop N] with i hi
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact (hk i hi).trans (mul_le_mul_of_nonneg_left ((h₁ i hi).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (hb.sum_le_tsum _ fun j _ => hn j)) (norm_nonneg _))) (hn i))

namespace Star33
variable {d : ℕ} {ρ : ℝ} {L : Layers32 d ρ} {S : Spokes27}
  (h : Star33 L S) (Ω : Frequency d) (q : Ang25 d) (x : Space25)
include h

theorem leaf_final (v : ℕ → ℂ) (n : ℕ) :
    L.train.velocity Ω q x v (S.leaf n) = L.train.jet Ω q x v (n+1) (S.leaf n) := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hm' : (L.train.link m).mask = Mask25.pair (start25 0) (S.leaf m) (S.sep m) :=
      h.mask m
    conv_rhs => rw [Train26.jet,hm']
    simp only [Mask25.push,push25,beam25_off (S.sep n).symm (S.inj.ne (Nat.ne_of_lt hm)),
      mul_zero,add_zero,ih]

theorem residual (v w : ℕ → ℂ) (he : L.train.velocity Ω q x v = L.train.velocity Ω q x w) :
    ∃ D : ℕ → Space25, Summable D ∧ ∀ n k,
      L.train.jet Ω q x v n k - L.train.jet Ω q x w n k =
        v k - w k + (∑ i ∈ Finset.range n, D i : Space25) k := by
  let r (n k : ℕ) := L.train.jet Ω q x v n k - L.train.jet Ω q x w n k
  let z (n : ℕ) : ℂ := (L.train.link n).phase.val q
  let e (n : ℕ) := (z n - 1) * ((r n (start25 0) + r n (S.leaf n))/2)
  have step (n k : ℕ) :
      r (n+1) k = r n k + e n * beam25 (start25 0) (S.leaf n) k := by
    have hm : (L.train.link n).mask = Mask25.pair (start25 0) (S.leaf n) (S.sep n) := h.mask n
    simp only [r,Train26.jet,hm,Mask25.push,push25,avg25,e,z]
    ring
  have hz (n : ℕ) : r n (S.leaf n) = -e n := by
    have h0 : r (n+1) (S.leaf n) = 0 := by
      unfold r
      rw [← h.leaf_final,← h.leaf_final,he,sub_self]
    rw [step,beam25_right (S.sep n),mul_one] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hd : Summable (fun n => ‖e n‖) := by
    refine hub33_sum (u := fun n => r n (start25 0)) L.train.summable L.train.cost_nn
      (fun n => ?_) (fun n => ?_)
    · rw [step,beam25_left (S.sep n),mul_one]
    calc
      _ = ‖z n - 1‖ * (‖r n (start25 0) + r n (S.leaf n)‖ / 2) := by
        rw [← Complex.norm_ofNat 2,← norm_div,← norm_mul]
      _ ≤ _ := by
        rw [hz]
        refine mul_le_mul (L.train.bound n q) (div_le_div_of_nonneg_right ?_ zero_le_two)
          (by positivity) (L.train.cost_nn n)
        simpa only [norm_neg] using norm_add_le (r n (start25 0)) (-e n)
  refine ⟨fun i => e i • beam25 (start25 0) (S.leaf i),?_,fun n k => ?_⟩
  · apply (hd.mul_right 2).of_norm_bounded
    intro n
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (by rw [atom25_norm,atom25_norm]; norm_num)) (norm_nonneg _)
  change r n k = _
  induction n with
  | zero => simp [r,Train26.jet]
  | succ n ih =>
    rw [step,ih,Finset.sum_range_succ,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,
      Pi.smul_apply,smul_eq_mul,add_assoc]

theorem velocity_input (v : ℕ → ℂ) (Y : Space25)
    (hY : ∀ k, Y k = L.train.velocity Ω q x v k) : ∃ V : Space25, ∀ k, V k = v k := by
  let Z := (L.zeroControl33 Ω).some
  let w := L.train.bottom q Y - Z.total q x
  have hw : w + Z.total q x = L.train.bottom q Y := sub_add_cancel ..
  have he : L.train.velocity Ω q x v = L.train.velocity Ω q x w := by
    funext k
    have hz := Z.velocity q x w k
    simp only [zero_free27,zero_add,hw,L.train.top_bottom] at hz
    exact (hY k).symm.trans hz.symm
  obtain ⟨D,hD,hR⟩ := h.residual Ω q x v w he
  refine ⟨w - ∑' i,D i,fun k => ?_⟩
  have ev := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).continuous
  have ht : Tendsto (fun n => L.train.jet Ω q x w n k) atTop (𝓝 (Y k)) := by
    have hj (n : ℕ) := Z.jet_eq n q x w
    simp only [zero_free27,zero_add] at hj
    simp only [hj]
    have hcon : Tendsto (fun n => L.train.front q n (w + Z.drift n q x) k)
        atTop (𝓝 (L.train.top q (w + Z.total q x) k)) :=
      ev.continuousAt.tendsto.comp (op26_tendsto (L.train.front_lim q)
        ((tendsto_const_nhds (x := w)).add
          (op26_tendsto (Z.drift_uniform.tendsto_at q) (tendsto_const_nhds (x := x)))))
    rwa [hw,L.train.top_bottom] at hcon
  have hs : Tendsto (fun n => (∑ i ∈ Finset.range n,D i : Space25) k) atTop
      (𝓝 ((∑' i,D i : Space25) k)) := ev.continuousAt.tendsto.comp hD.hasSum.tendsto_sum_nat
  have ha : L.train.velocity Ω q x v k = v k - w k + (∑' i,D i : Space25) k + Y k := by
    apply Tendsto.limUnder_eq
    apply (((tendsto_const_nhds (x := v k - w k)).add hs).add ht).congr'
    exact Eventually.of_forall fun n => (eq_sub_iff_add_eq.mp (hR n k).symm)
  rw [← hY] at ha
  rw [lp.coeFn_sub,Pi.sub_apply]
  linear_combination ha

/-- Exact maximal domain at every amplitude, including the regime of
non-summable spectral gap energy. -/
theorem maxDomain (a : ℕ → ℝ) (P : Point d → HS) (u l : ℝ) (b : Frequency d)
    (j : Fin 2) (y : Space25) :
    MaxDom32 (L.train.generator Ω a P u l b j) y ↔ InDom27 a (L.train.bottom (base25 b) y) := by
  let q := base25 b
  let x := L.train.bottom q y
  let B := boundedPart25 P (blocks25 u l) b j
  change (∃ Y : Space25, ∀ k, Y k = L.train.velocity Ω q x
    (source25 a P (blocks25 u l) b j x) k) ↔ InDom27 a x
  rw [source27]
  constructor
  · rintro ⟨Y,hY⟩
    obtain ⟨w,hw⟩ := h.velocity_input Ω q x _ Y hY
    refine ⟨w-B x,fun k => ?_⟩
    rw [lp.coeFn_sub,Pi.sub_apply,hw]
    exact add_sub_cancel_right ..
  · rintro ⟨w,hw⟩
    let Z := (L.zeroControl33 Ω).some
    refine ⟨L.train.top q ((w+B x) + Z.total q x),fun k => ?_⟩
    have hv := Z.velocity q x (w+B x) k
    simp only [zero_free27,zero_add,lp.coeFn_add,Pi.add_apply,hw] at hv
    exact hv.symm

end Star33
end KAMDrift.MatrixNF

end
end

/- KAMEnergy.Closed -/
section

/-! The maximal graph is closed even when a fixed domain is lost. -/
noncomputable section
namespace KAMDrift.MatrixNF.Star33
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ρ : ℝ} {L : Layers32 d ρ} {S : Spokes27} (h : Star33 L S) (Ω : Frequency d)
include h

theorem velocity_graph (q : Ang25 d) (x : Space25) (Z : Control28 L.train (fun _ => 0) Ω)
    (v : ℕ → ℂ) (Y : Space25) :
    (∀ k, Y k = L.train.velocity Ω q x v k) ↔
    (∀ k, L.train.bottom q Y k = v k + Z.total q x k) := by
  constructor
  · intro hy k
    obtain ⟨w,hw⟩ := h.velocity_input Ω q x v Y hy
    have he : Y = L.train.top q (w + Z.total q x) := by
      ext i
      have hd := Z.velocity q x w i
      simp only [zero_free27,zero_add,hw] at hd
      exact (hy i).trans hd
    rw [he,L.train.bottom_top,lp.coeFn_add,Pi.add_apply,hw]
  intro hy k
  have hw (i : ℕ) : (L.train.bottom q Y - Z.total q x : Space25) i = v i := by
    rw [lp.coeFn_sub,Pi.sub_apply,hy,add_sub_cancel_right]
  have hd := Z.velocity q x (L.train.bottom q Y - Z.total q x) k
  simp only [zero_free27,zero_add,sub_add_cancel,L.train.top_bottom,hw] at hd
  exact hd.symm

theorem closed (a : ℕ → ℝ) (P : Point d → HS) (u l : ℝ) (b : Frequency d) (j : Fin 2) :
    ClosedGen32 (L.train.generator Ω a P u l b j) := by
  let Z := (L.zeroControl33 Ω).some
  let q := base25 b
  let Q := boundedPart25 P (blocks25 u l) b j + Z.total q
  let D (x : Space25) (k : ℕ) := free27 a x k + Q x k
  have hD : ClosedGen32 D := closedGen32_of_split (Q := Q) (a := a) (fun _ _ => rfl)
  let Φ (p : Space25 × Space25) := (L.train.bottom q p.1,L.train.bottom q p.2)
  have hΦ : Continuous Φ := ((L.train.bottom q).continuous.comp continuous_fst).prodMk
      ((L.train.bottom q).continuous.comp continuous_snd)
  unfold ClosedGen32 at hD ⊢
  convert hD.preimage hΦ using 1
  ext p
  change (∀ k, p.2 k = L.train.velocity Ω q (L.train.bottom q p.1)
    (source25 a P (blocks25 u l) b j (L.train.bottom q p.1)) k) ↔
    (∀ k, L.train.bottom q p.2 k = D (L.train.bottom q p.1) k)
  rw [h.velocity_graph Ω q _ Z,source27]
  simp only [D,Q,add_apply,lp.coeFn_add,Pi.add_apply,add_assoc]

end KAMDrift.MatrixNF.Star33

end
end

/- KAMEnergy.Sharp -/
section

/-! Tests of the infinite generator, with all sources and both channels
tested at the very same bad angle. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ R : ℝ} {L : Layers32 2 ρ} {α : ℕ → ℝ} {δ : ℕ → ℕ → ℝ}
  {S : Spokes27} {a : ℕ → ℝ} {T : Finset (Frequency 2)} {b : Frequency 2}

def Fails33 (L : Layers32 2 ρ) (a : ℕ → ℝ) (b : Frequency 2) : Prop :=
  (¬InDom27 a (L.train.bottom (base25 b) (atom25 (start25 0)))) ∧
  (∃ x, InDom27 a x ∧ ¬InDom27 a (L.train.top (base25 b) x)) ∧
  ∀ (Ω : Frequency 2) (P : Point 2 → HS) (u l : ℝ) (j : Fin 2),
    ClosedGen32 (L.train.generator Ω a P u l b j) ∧
    (¬MaxDom32 (L.train.generator Ω a P u l b j) (atom25 (start25 0))) ∧
    ∃ Y : ℕ → Space25,
      (∀ n k, Y n k =
        generator25 (L.train.steps n) Ω a P u l b j (atom25 (start25 0)) k) ∧
      Tendsto (fun n => ‖Y n‖) atTop atTop

theorem failure33 (h : Star33 L S) (hb : ¬Square28 S a (value33 L (base25 b))) :
    Fails33 L a b := by
  have hi := mt (h.angle_domain _ 0 a).2.mp hb
  have hf := mt (h.angle_domain _ 0 a).1.mp hb
  push Not at hf
  exact ⟨hi,hf,fun Ω P u l j => ⟨h.closed Ω a P u l b j,
    mt (h.maxDomain Ω a P u l b j _).mp hi,h.generator_escape 0 b hb Ω P u l j⟩⟩

theorem Tests33.failure_iff (ht : Tests33 R T) (hR : ρ < R) (h : Star33 L S)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) :
    (∃ b ∈ T, Fails33 L a b) ↔ ¬Square28 S a α := by
  constructor
  · rintro ⟨b,hb,H⟩ hs
    exact H.1 ((ht.domains hR h he a).2.mpr hs b hb)
  intro hs
  obtain ⟨b,hb,H⟩ := ht.bad he hs
  exact ⟨b,hb,failure33 h H⟩

theorem Tests33.hub_iff (ht : Tests33 R T) (hR : ρ < R) (h : Star33 L S)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) (Ω : Frequency 2)
    (P : Point 2 → HS) (u l : ℝ) (j : Fin 2) :
    (∀ b ∈ T, MaxDom32 (L.train.generator Ω a P u l b j) (atom25 (start25 0))) ↔
      Square28 S a α :=
  (forall_congr' fun b => forall_congr' fun _ => h.maxDomain Ω a P u l b j _).trans
    (ht.domains hR h he a).2

theorem generator33_iff (hR : ρ < R) (h : Star33 L S)
    (he : ∀ n, L.signal n = packet32 (α n) R (δ n)) (Ω : Frequency 2)
    {σ r : ℝ} (hp : 0 < σ) (hs : σ < ρ) (hr : σ ≤ r)
    {f : MatrixData 2} (hf : Wiener r f) {M : ℝ} (hm : size r f ≤ M)
    {u l : ℝ} (hw : Window24 (u,l)) :
    Generator33 L.train a Ω (synth (twin23 ∘ f)) u l σ L.b
      (bareCost33 L S a Ω σ) (2*M + 1/32) ↔ Square28 S a α := by
  refine ⟨fun G => ?_, fun H => h.wiener ((packet33_energy hR he).mpr H) Ω hp hs hr hf hm hw⟩
  obtain ⟨T,ht⟩ := tests33_exist (L.pos.trans hR)
  exact (ht.hub_iff hR h he Ω (synth (twin23 ∘ f)) u l 0).mp
    fun b _ => (G.domain 0 b _).1.mpr (hub_atom28 a)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMEnergy.Main -/
section

/-! Choose dynamics first and test angles second, before the power,
amplitude, and entire array of phase shifts. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

def Complete33 (Ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) : Prop :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (γ v : ℝ) (Z : Chart24 2),
    Dynamics24 Ω levels25 drive23 Ψ ∧ (Ω,v) ∈ K ∧ 0 < γ ∧ Free18 (Fin.append ν Ω) γ 6 ∧
    Family33 Ω ν Ψ Z v ∧
    ∀ R : ℝ, 0 < R → ∃ T, Tests33 R T ∧
      ∀ (ρ r p : ℝ) (hr : r ≠ 0) (hρ : 0 < ρ) (hR : ρ < R) (hp : 1 < p)
        (δ : ℕ → ℕ → ℝ), ρ ≤ 1/2 →
        let L := powerLayers33 hr hρ hR hp δ
        (Result33 L highSpokes27 Ω ν Ψ Z v ↔ 7/2 < p) ∧
        ((∃ g, L.Gaps levels25 g) ↔ 4 < p) ∧
        ((∃ b ∈ T, Fails33 L levels25 b) ↔ p ≤ 7/2) ∧
        ∀ (P : Point 2 → HS) (u l : ℝ) (j : Fin 2),
          (∀ b ∈ T, MaxDom32 (L.train.generator Ω levels25 P u l b j) (atom25 (start25 0))) ↔
            7/2 < p

theorem Shared33.complete {Ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}
    (H : Shared33 Ω K) : Complete33 Ω K := by
  obtain ⟨Ψ,ν,γ,v,Z,hΨ,hu,hd,hf,f⟩ := H
  refine ⟨Ψ,ν,γ,v,Z,hΨ,hu,hd,hf,f,fun R h => ?_⟩
  obtain ⟨T,ht⟩ := tests33_exist h
  refine ⟨T,ht,fun ρ r p hr hρ hR hp δ hle => ?_⟩
  have hS := powerStar33 hr hρ hR hp δ
  have he := powerPacket33 hr hρ hR hp δ
  refine ⟨f.power hr hρ hR hp δ hle,powerAbsolute33 hr hρ hR hp δ,?_,fun P u l j => ?_⟩
  · rw [ht.failure_iff hR hS he,plainAmp28_square_iff hr,not_lt]
  exact (ht.hub_iff hR hS he Ω P u l j).trans (plainAmp28_square_iff hr p)

theorem energy_example33 :
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss26 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ Ω ∈ S, Ordered28 Ω sizes20 (forcing amplitude20) repeats18 (G Ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Complete31 Ω K ∧ Complete32 Ω K ∧ Complete33 Ω K := by
  obtain ⟨_,_,_,_,_,S,hS,_,G,J,K,hR,hL,h⟩ := cross_example24
  refine ⟨S,hS,G,J,K,hR,hL.wave.limit,fun Ω hw => ?_⟩
  obtain ⟨hb,ht⟩ := h Ω hw
  exact ⟨hb.ordered28 (by norm_num) drive_cont27,ht.shared31.complete,ht.shared32.complete,ht.shared33.complete⟩

end KAMDrift.MatrixNF.TwoAngles

end
end
