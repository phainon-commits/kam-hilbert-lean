import Cancel35
import Mathlib.Analysis.Complex.Hadamard

/- KAMReverse.Scale -/
section

/-! One new mixed mode and a new high leaf at every step. The free cubic
spectrum is fixed. The index of the leaf absorbs the entire strip weight
before one inserts any decay into the gap-weighted amplitude. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ σ R : ℝ} {u : ℕ → ℝ}

def borderIndex36 (ρ : ℝ) (n : ℕ) :=
  ⌈Real.exp ((ρ+1) * (n+2:ℝ))⌉₊ + n

def borderMesh36 (ρ : ℝ) : Mesh29 where
  hub _ := start25 0
  leaf n := highSpokes27.leaf (borderIndex36 ρ n)
  sep _ := highSpokes27.sep _

theorem border36_injective (hρ : 0 < ρ) : Function.Injective (borderMesh36 ρ).leaf := by
  have hm : StrictMono (borderIndex36 ρ) := by
    intro i j h
    unfold borderIndex36
    apply Nat.add_lt_add_of_le_of_lt _ h
    apply Nat.ceil_mono
    apply Real.exp_le_exp.mpr
    gcongr
  exact highSpokes27.inj.comp hm.injective

def borderGap36 (ρ : ℝ) (n : ℕ) := highGap27 (borderIndex36 ρ n)

theorem borderGap36_pos (ρ : ℝ) (n : ℕ) : 0 < borderGap36 ρ n :=
  highGap27_pos _

theorem borderGap36_eq (ρ : ℝ) (n : ℕ) :
    gap34 (borderMesh36 ρ) levels25 n = borderGap36 ρ n :=
  highGap27_exact _

theorem borderGap36_lower (ρ : ℝ) (n : ℕ) :
    Real.exp ((ρ+1) * (n+2:ℝ)) ≤ borderGap36 ρ n := by
  refine (Nat.le_ceil _).trans (le_trans ?_ (highGap27_lower _))
  unfold borderIndex36
  rw [Nat.cast_add]
  exact (le_add_of_nonneg_right (Nat.cast_nonneg n)).trans (le_add_of_nonneg_right zero_le_one)

def oneMode36 (ρ : ℝ) (u : ℕ → ℝ) (n : ℕ) : Signal32 2 where
  k _ := tower31 n
  u i := if i = 0 then u n / borderGap36 ρ n else 0
  shift _ := 0

theorem oneMode36_good (ρ : ℝ) (u : ℕ → ℝ) (n : ℕ) (σ : ℝ) :
    (oneMode36 ρ u n).Good σ := by
  unfold Signal32.Good Weighted31
  apply summable_of_ne_finset_zero (s := {0})
  intro i hi
  simp only [Finset.mem_singleton] at hi
  simp [oneMode36,hi]

theorem oneMode36_cost (ρ : ℝ) (u : ℕ → ℝ) (n : ℕ) (σ : ℝ) :
    (oneMode36 ρ u n).cost σ = |u n| * stripWeight σ (tower31 n) / borderGap36 ρ n := by
  unfold Signal32.cost
  rw [tsum_eq_single 0]
  · simp only [oneMode36,if_true,abs_div,abs_of_pos (borderGap36_pos _ _)]
    ring
  · intro i hi
    simp [oneMode36,hi]

theorem oneMode36_total (ρ : ℝ) (hu : ∀ i, |u i| ≤ 1) :
    Summable (fun n => (oneMode36 ρ u n).cost ρ) := by
  apply (amp31_sum 1 zero_lt_one).of_nonneg_of_le (fun n => Signal32.cost_nonneg _ ρ)
  intro n
  rw [oneMode36_cost,div_le_iff₀ (borderGap36_pos _ _)]
  refine (mul_le_mul_of_nonneg_right (hu n) (Real.exp_pos _).le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (borderGap36_lower ρ n) (abs_nonneg _))
  rw [tower31_length,amp31,one_mul,one_mul,Real.abs_exp,← Real.exp_add]
  exact (congrArg Real.exp (by ring)).le

def scaleLayers36 (hρ : 0 < ρ) (hu : ∀ i, |u i| ≤ 1) : Layers32 2 ρ where
  mask n := .pair ((borderMesh36 ρ).hub n) ((borderMesh36 ρ).leaf n) ((borderMesh36 ρ).sep n)
  signal := oneMode36 ρ u
  pos := hρ
  good n := oneMode36_good ρ u n ρ
  summable := oneMode36_total ρ hu

theorem scale36_mesh (hρ : 0 < ρ) (hu : ∀ i, |u i| ≤ 1) :
    Mesh34 (scaleLayers36 hρ hu) (borderMesh36 ρ) := ⟨fun _ => rfl⟩

theorem scale36_norm (hρ : 0 < ρ) (hu : ∀ i, |u i| ≤ 1) (n : ℕ) (z : Point 2) :
    ‖lin35 (scaleLayers36 hρ hu) (borderMesh36 ρ) levels25 n z‖ =
      ‖(oneMode36 ρ u n).ext z‖ / 2 * borderGap36 ρ n *
        ‖edge29 ((borderMesh36 ρ).hub n) ((borderMesh36 ρ).leaf n)‖ := by
  rw [lin35,norm_smul,norm_mul,norm_div,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_ofNat,norm_symbol,← borderGap36_eq]
  rfl

theorem scale36_le (hρ : 0 < ρ) (hu : ∀ i, |u i| ≤ 1) (n : ℕ)
    {z : Point 2} (hz : z ∈ strip 2 σ) :
    ‖lin35 (scaleLayers36 hρ hu) (borderMesh36 ρ) levels25 n z‖ ≤
      |u n| * stripWeight σ (tower31 n) := by
  rw [scale36_norm]
  have hp := borderGap36_pos ρ n
  refine le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      ((oneMode36_good ρ u n σ).ext_le hz) zero_le_two) hp.le)
    (edge29_le _ _) (norm_nonneg _) (mul_nonneg (div_nonneg
      (Signal32.cost_nonneg _ _) zero_le_two) hp.le)) ?_
  rw [oneMode36_cost]
  apply le_of_eq
  field_simp

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMReverse.Border -/
section

/-! Sharp strip radius of the linear tails. The obstruction is obtained by
approaching a boundary corner using only points in the open strip. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ σ R : ℝ} {u : ℕ → ℝ}

theorem scale36_upper (hρ : 0 < ρ) (hu : ∀ i, |u i| ≤ 1)
    (hs : Weighted31 σ tower31 u) :
    ∃ (v : ℕ → ℝ) (B : ℝ),
      BareStrip33 (lin35 (scaleLayers36 hρ hu) (borderMesh36 ρ) levels25) σ v ∧
      Tendsto v atTop (𝓝 0) ∧ (∀ i, v i ≤ B) ∧ 0 ≤ B := by
  let d := fun n => |u n| * stripWeight σ (tower31 n)
  have hd : Summable d := hs.summable
  have hn (n) : 0 ≤ d n := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  refine ⟨tail28 d,∑' n, d n,?_,tail28_zero hd,?_,tsum_nonneg hn⟩
  · intro n m hm z hz
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      scale36_le hρ hu i hz).trans (ico28_le hd hn hm))
  intro i
  exact sub_le_self _ (Finset.sum_nonneg (fun n _ => hn n))

theorem oneMode36_ext (ρ : ℝ) (u : ℕ → ℝ) (n : ℕ) (z : Point 2) :
    (oneMode36 ρ u n).ext z =
      (↑(u n / borderGap36 ρ n) : ℂ) * Complex.sin ((packet32 1 0 0).arg n z) := by
  rw [Signal32.ext,tsum_eq_single 0]
  · simp only [Signal32.cwave,Signal32.arg,oneMode36,if_true,packet32,Pi.zero_apply]
  intro i hi
  simp [Signal32.cwave,oneMode36,hi]

theorem scale36_lower (hρ : 0 < ρ) (hu : ∀ i, |u i| ≤ 1) (n : ℕ)
    (hm : |amp31 1 R n| ≤ |u n|) (t : ℝ) :
    growth32 1 R n t / 2 ≤
      ‖lin35 (scaleLayers36 hρ hu) (borderMesh36 ρ) levels25 n (corner31 t)‖ := by
  rw [scale36_norm]
  refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg
    (div_nonneg (norm_nonneg _) zero_le_two) (borderGap36_pos ρ n).le)
    (edge29_ge ((borderMesh36 ρ).sep n)))
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Signal32.cwave,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,oneMode36_ext,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_of_pos (borderGap36_pos _ _),mul_right_comm _ _ (borderGap36 ρ n),
    div_mul_cancel₀ _ (borderGap36_pos _ _).ne']
  exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)

theorem scale36_obstruction (hρ : 0 < ρ) (hu : ∀ i, |u i| ≤ 1) (hR : 0 < R)
    (hm : ∀ᶠ n in atTop, |amp31 1 R n| ≤ |u n|) (hs : R ≤ σ)
    {v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (hb : BareStrip33 (lin35 (scaleLayers36 hρ hu) (borderMesh36 ρ) levels25) σ v) :
    False := by
  have hc : 0 < 1 * (1 - Real.exp (-(4*R))) / 2 / 2 := by
    have hh := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -(4*R) < 0))
    positivity
  obtain ⟨n,hn,h⟩ := (hm.and (hv.eventually (gt_mem_nhds hc))).exists
  apply (show v n < _ from h).not_ge
  refine (div_le_div_of_nonneg_right (growth32_edge zero_le_one hR n) zero_le_two).trans ?_
  have ht : Continuous fun t => growth32 1 R n t / 2 :=
    (growth32_cont 1 R n).div_const _
  refine le_of_tendsto (ht.continuousWithinAt (x := R) (s := Set.Iio R)) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hR)]
    with t ht ht0
  refine (scale36_lower hρ hu n hn t).trans ?_
  have hz := corner31_inside ht0 (lt_of_lt_of_le ht hs)
  simpa only [Finset.sum_Ico_eq_sub _ (Nat.le_succ n),Finset.sum_range_succ,
    add_sub_cancel_left] using hb (Nat.le_succ n) hz

theorem border36_bound (hR : 0 < R) (n : ℕ) : |amp31 1 R n| ≤ 1 := by
  rw [amp31,one_mul,Real.abs_exp,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) (by positivity)

def borderLayers36 (hρ : 0 < ρ) (hR : 0 < R) : Layers32 2 ρ :=
  scaleLayers36 hρ (border36_bound hR)

theorem border36_mesh (hρ : 0 < ρ) (hR : 0 < R) :
    Mesh34 (borderLayers36 hρ hR) (borderMesh36 ρ) :=
  scale36_mesh hρ (border36_bound hR)

theorem border36_iff (hρ : 0 < ρ) (hR : 0 < R) (_hs : 0 < σ) :
    (∃ (v : ℕ → ℝ) (B : ℝ),
      BareStrip33 (lin35 (borderLayers36 hρ hR) (borderMesh36 ρ) levels25) σ v ∧
      Tendsto v atTop (𝓝 0) ∧ (∀ i, v i ≤ B) ∧ 0 ≤ B) ↔ σ < R := by
  constructor
  · rintro ⟨v,_,hb,hv,_⟩
    exact lt_of_not_ge fun hs => scale36_obstruction hρ (border36_bound hR) hR
      (Eventually.of_forall fun _ => le_rfl) hs hv hb
  exact fun hs => scale36_upper hρ (border36_bound hR) (amp31_weighted 1 hs)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMReverse.RealOnly -/
section

/-! A real, uniformly convergent generator correction that cannot satisfy
the ordered linear condition on any strip of positive width. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ σ R : ℝ} {u : ℕ → ℝ}

theorem scale36_control (hρ : 0 < ρ) (hu : ∀ i, |u i| ≤ 1) (hs : Summable fun n => |u n|)
    (Ω : Frequency 2) : Nonempty (Control27 (scaleLayers36 hρ hu).train levels25 Ω) := by
  let L := scaleLayers36 hρ hu
  have hg (n : ℕ) : Gap27 (L.train.link n).mask levels25 (borderGap36 ρ n) :=
    (borderGap36_eq ρ n).le
  choose C hd hc hb using fun n => defect27_exists (L.train.link n) levels25 Ω
    (borderGap36 ρ n) (borderGap36_pos _ _).le (hg n) ((L.good n).rate_cont L.pos Ω)
  refine ⟨⟨C,_,(hs.div_const 2).add ((L.summable.mul_right ‖Ω‖).div_const ρ),
    fun n p => (hb n p).trans (add_le_add ?_ ((L.good n).rate_le L.pos Ω p)),hc,hd⟩⟩
  have hv : |(L.signal n).val p| ≤ (L.signal n).cost 0 := by
    rw [← Real.norm_eq_abs,Signal32.cost_zero]
    exact Signal32.majorize ((L.good n).weighted.plain hρ.le) (fun i => (L.signal n).wave_le i p)
  change borderGap36 ρ n / 2 * ‖(Circle.exp ((L.signal n).val p) : ℂ) - 1‖ ≤ |u n| / 2
  rw [Circle.coe_exp,mul_comm _ Complex.I]
  refine (mul_le_mul_of_nonneg_left (Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    ((Real.norm_eq_abs _).le.trans hv)) (div_nonneg (borderGap36_pos _ _).le zero_le_two)).trans ?_
  change borderGap36 ρ n / 2 * (oneMode36 ρ u n).cost 0 ≤ _
  rw [oneMode36_cost,stripWeight,zero_mul,Real.exp_zero,mul_one]
  apply le_of_eq
  field_simp [(borderGap36_pos ρ n).ne']

theorem scale36_regular (hρ : 0 < ρ) (hu : ∀ i, |u i| ≤ 1) (hs : Summable fun n => |u n|)
    (Ω : Frequency 2) : Regular28 (scaleLayers36 hρ hu).train levels25 Ω :=
  ⟨⟨(scale36_control hρ hu hs Ω).some.relax⟩,(scaleLayers36 hρ hu).zeroControl33 Ω⟩

theorem border36_regular (hρ : 0 < ρ) (hR : 0 < R) (Ω : Frequency 2) :
    Regular28 (borderLayers36 hρ hR).train levels25 Ω :=
  scale36_regular hρ (border36_bound hR) (amp31_sum 1 hR) Ω

def inverseSquare36 (n : ℕ) := 1 / (n+2 : ℝ)^2

theorem inverseSquare36_sum : Summable (fun n => |inverseSquare36 n|) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  apply ((summable_nat_add_iff 2).mpr h).congr
  intro n
  simp only [inverseSquare36,Nat.cast_add,Nat.cast_ofNat,abs_div,abs_one,
    abs_of_nonneg (sq_nonneg ((n:ℝ)+2))]

theorem inverseSquare36_bound (n : ℕ) : |inverseSquare36 n| ≤ 1 := by
  unfold inverseSquare36
  rw [abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) (by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]) |>.trans (by norm_num)

theorem inverseSquare36_slow (hR : 0 < R) :
    ∀ᶠ n in atTop, |amp31 1 R n| ≤ |inverseSquare36 n| := by
  have hs := (summable_nat_add_iff 2).mpr (Real.summable_pow_mul_exp_neg_nat_mul 2 hR)
  filter_upwards [hs.tendsto_atTop_zero.eventually (ge_mem_nhds zero_lt_one)] with n hn
  rw [amp31,one_mul,Real.abs_exp,inverseSquare36,abs_of_pos (by positivity),
    le_div_iff₀ (by positivity),mul_comm]
  simpa only [Nat.cast_add,Nat.cast_ofNat] using hn

def realOnly36 (hρ : 0 < ρ) : Layers32 2 ρ := scaleLayers36 hρ inverseSquare36_bound

theorem realOnly36_mesh (hρ : 0 < ρ) : Mesh34 (realOnly36 hρ) (borderMesh36 ρ) :=
  scale36_mesh hρ inverseSquare36_bound

theorem realOnly36_regular (hρ : 0 < ρ) (Ω : Frequency 2) :
    Regular28 (realOnly36 hρ).train levels25 Ω :=
  scale36_regular hρ inverseSquare36_bound inverseSquare36_sum Ω

theorem realOnly36_fails (hρ : 0 < ρ) (hs : 0 < σ) :
    ¬∃ (v : ℕ → ℝ) (B : ℝ),
      BareStrip33 (lin35 (realOnly36 hρ) (borderMesh36 ρ) levels25) σ v ∧
      Tendsto v atTop (𝓝 0) ∧ (∀ i, v i ≤ B) ∧ 0 ≤ B := by
  rintro ⟨v,_,hb,hv,_⟩
  exact scale36_obstruction hρ inverseSquare36_bound hs (inverseSquare36_slow hs) le_rfl hv hb

theorem realOnly36_no_finite (hρ : 0 < ρ) (T : Finset (Frequency 2)) :
    ¬Reconstruct35 (realOnly36 hρ) T := by
  intro H
  have ho : Observed35 (realOnly36 hρ) (borderMesh36 ρ) levels25 T :=
    (realOnly36_mesh hρ).of_regular35 0 (realOnly36_regular hρ 0)
  obtain ⟨v,B,h⟩ := H.cancel ho
  exact realOnly36_fails hρ hρ ⟨v,B,h.tail,h.zero,h.bound,h.nn⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMReverse.Independent -/
section

/-! Dedekind independence for the actual real traces. Two evaluations in
the second angle recover one complex character of the first angle. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ R : ℝ} {u : ℕ → ℝ}

def modeHom36 (n : ℕ) : Multiplicative ℝ →* ℂ where
  toFun t := Complex.exp (↑(((n:ℝ)+1)*t.toAdd) * Complex.I)
  map_one' := by simp
  map_mul' := by
    intro x y
    rw [toAdd_mul,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem modeHom36_injective : Function.Injective modeHom36 := by
  intro i j h
  have he : (fun x : ℝ => Real.sin (((i:ℝ)+1)*x)) = fun x : ℝ => Real.sin (((j:ℝ)+1)*x) := by
    funext x
    have hx := congrArg (fun f : Multiplicative ℝ →* ℂ => (f (Multiplicative.ofAdd x)).im) h
    simpa only [modeHom36,MonoidHom.coe_mk,OneHom.coe_mk,toAdd_ofAdd,
      Complex.exp_ofReal_mul_I_im] using hx
  have hd (n : ℕ) : HasDerivAt (fun x : ℝ => Real.sin (((n:ℝ)+1)*x)) ((n:ℝ)+1) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul ((n:ℝ)+1)).sin
  have hi := hd i
  rw [he] at hi
  exact_mod_cast add_right_cancel (hi.unique (hd j))

def modeRead36 : (Frequency 2 → ℂ) →ₗ[ℂ] (Multiplicative ℝ → ℂ) where
  toFun f t := f ![t.toAdd,-(Real.pi/2)] + f ![t.toAdd,0] * Complex.I
  map_add' := by
    intro f g
    funext t
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro c f
    funext t
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem oneMode36_val (ρ : ℝ) (u : ℕ → ℝ) (n : ℕ) (x : Frequency 2) :
    (oneMode36 ρ u n).val (base25 x) =
      u n / borderGap36 ρ n * Real.sin (((n:ℝ)+1)*x 0 - x 1) := by
  rw [Signal32.val,tsum_eq_single 0]
  · rw [Signal32.wave_base]
    simp only [oneMode36,if_true,add_zero,tower31_mode]
  intro i hi
  simp [Signal32.wave,oneMode36,hi]

theorem scale36_independent (hρ : 0 < ρ) (hu : ∀ i, |u i| ≤ 1) (hne : ∀ n, u n ≠ 0) :
    LinearIndependent ℂ (fun n => fun b : Frequency 2 =>
      (value33 (scaleLayers36 hρ hu) (base25 b) n : ℂ)) := by
  have hd := (linearIndependent_monoidHom (Multiplicative ℝ) ℂ).comp
    modeHom36 modeHom36_injective
  let c (n : ℕ) : ℂˣ := Units.mk0 (↑(u n / borderGap36 ρ n))
    (Complex.ofReal_ne_zero.mpr (div_ne_zero (hne n) (borderGap36_pos ρ n).ne'))
  apply LinearIndependent.of_comp modeRead36
  convert! hd.units_smul c using 1
  funext n t
  change modeRead36 (fun b => ((oneMode36 ρ u n).val (base25 b) : ℂ)) t =
    (↑(u n / borderGap36 ρ n) : ℂ) * modeHom36 n t
  simp only [modeRead36,LinearMap.coe_mk,AddHom.coe_mk,oneMode36_val,Matrix.cons_val_zero,
    Matrix.cons_val_one,sub_neg_eq_add,Real.sin_add_pi_div_two,sub_zero,modeHom36,
    MonoidHom.coe_mk,OneHom.coe_mk]
  rw [Complex.exp_ofReal_mul_I,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

theorem border36_independent (hρ : 0 < ρ) (hR : 0 < R) :
    LinearIndependent ℂ (fun n => fun b : Frequency 2 =>
      (value33 (borderLayers36 hρ hR) (base25 b) n : ℂ)) :=
  scale36_independent hρ (border36_bound hR) (amp31_ne one_ne_zero R)

theorem realOnly36_independent (hρ : 0 < ρ) :
    LinearIndependent ℂ (fun n => fun b : Frequency 2 =>
      (value33 (realOnly36 hρ) (base25 b) n : ℂ)) :=
  scale36_independent hρ inverseSquare36_bound (fun n => by unfold inverseSquare36; positivity)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMReverse.Trace -/
section

/-! An order-zero test on a single physical channel. No assumptions on the
infinite generator, the derivatives of the limit, or a finite phase span. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {σ ρ M : ℝ} {L : Layers32 d ρ} {T : Train26 d} {S : Mesh29}
  {Ω : Frequency d} {P : Point d → HS} {u l : ℝ} {a v w : ℕ → ℝ}

def Physical36 (T : Train26 d) (a : ℕ → ℝ) (Ω : Frequency d) (P : Point d → HS)
    (u l σ : ℝ) (j : Fin 2) : Prop :=
  ∃ (W : ℕ → Point d → Op26) (K : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
    (∀ n, DifferentiableOn ℂ (W n) (strip d σ)) ∧
    (∀ n b x k, generator25 (T.steps n) Ω a P u l b j x k =
      free27 a x k + W n (lift b) x k) ∧
    (∀ n, ∀ z ∈ strip d σ, ‖W n z‖ ≤ K) ∧
    (∀ n m, n ≤ m → ∀ z ∈ strip d σ, ‖W m z - W n z‖ ≤ e n)

theorem majorant36 {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 0) ∧ ∀ n m, n ≤ m → e m ≤ v n := by
  let A (n : ℕ) := {x : ℝ | ∃ m, n ≤ m ∧ x = |e m|}
  have hn (n : ℕ) : |e n| ∈ A n := ⟨n,le_rfl,rfl⟩
  obtain ⟨K,hK⟩ := he.abs.bddAbove_range
  have hb (n : ℕ) : BddAbove (A n) := by
    refine ⟨K,?_⟩
    rintro _ ⟨m,_,rfl⟩
    exact hK (Set.mem_range_self m)
  refine ⟨fun n => sSup (A n),?_,fun n m h => (le_abs_self _).trans
    (le_csSup (hb n) (show _ ∈ A n from ⟨m,h,rfl⟩))⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < ε/2 by simpa using half_pos hε)))
  filter_upwards [eventually_ge_atTop N] with n h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ((abs_nonneg _).trans (le_csSup (hb n) (hn n)))]
  refine lt_of_le_of_lt (csSup_le ⟨_,hn n⟩ ?_) (half_lt_self hε)
  rintro _ ⟨m,hm,rfl⟩
  exact (hN m (h.trans hm)).le

theorem Generator33.physical36 (hg : Generator33 T a Ω P u l σ v w M)
    (hw : Tendsto w atTop (𝓝 0)) (j : Fin 2) : Physical36 T a Ω P u l σ j := by
  obtain ⟨Q,W,hJ,_,hW⟩ := hg j
  have h₀ := tail33_zero v hw M
  obtain ⟨K,hK⟩ := h₀.bddAbove_range
  obtain ⟨e,he,h⟩ := majorant36 h₀
  refine ⟨W,K + bound33 v w M,fun n => e n + e n,by simpa using he.add he,
    fun n => (hJ.finite n).differentiableOn (by simp),hW,?_,?_⟩
  · intro n z hz
    exact (norm_le_norm_sub_add _ (Q z)).trans (add_le_add
      ((hJ.tail z hz n).trans (hK (Set.mem_range_self n))) (hJ.size z hz))
  intro n m hm z hz
  rw [← sub_sub_sub_cancel_right (W m z) (W n z) (Q z)]
  exact (norm_sub_le _ _).trans (add_le_add ((hJ.tail z hz m).trans (h n m hm))
    ((hJ.tail z hz n).trans (h n n le_rfl)))

end KAMDrift.MatrixNF

end
end

/- KAMReverse.Transport -/
section

/-! A finite-step identity for physical (already conjugated) corrections.
The unbounded diagonal is removed on the real trace. Holomorphic uniqueness
then recovers the same recurrence for bounded operators on the entire band. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {ρ σ M : ℝ} {L : Layers32 d ρ} {S : Mesh29} {a : ℕ → ℝ}
  {Ω : Frequency d} {P : Point d → HS} {u l : ℝ} {v w : ℕ → ℝ}

theorem Train26.prefix_step36 (T : Train26 d) (C : ℕ → Ang25 d → Op26)
    (n : ℕ) (p : Ang25 d) (B : Op26) :
    C n p = prefixRem28 T C (n+1) p B * T.stepOp p n -
      T.stepOp p n * prefixRem28 T C n p B := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ : ∃ x, T.front p n x = y := ⟨_,T.front_back p n y⟩
  change C n p (T.front p n x) =
    prefixRem28 T C (n+1) p B (T.front p (n+1) x) -
    T.stepOp p n (prefixRem28 T C n p B (T.front p n x))
  simp only [prefixRem28,ContinuousLinearMap.comp_apply,T.back_front,add_apply]
  rw [advance28,stepOp,Mask25.clm_apply]
  change _ = (T.link n).act p _ + C n p (T.front p n x) - (T.link n).act p _
  rw [add_sub_cancel_left]

theorem Mesh34.trace_step36 (h : Mesh34 L S) {W : ℕ → Point d → Op26} {j : Fin 2}
    (hw : ∀ n b x k, generator25 (L.train.steps n) Ω a P u l b j x k =
      free27 a x k + W n (lift b) x k) (n : ℕ) (b : Frequency d) :
    h.correction a Ω n (lift b) =
      W (n+1) (lift b) * (L.mask n).clm (L.F n (lift b)) -
      (L.mask n).clm (L.F n (lift b)) * W n (lift b) := by
  let D (i : ℕ) (p : Ang25 d) := (L.mask i).drift27 (h.diag a i)
    (Circle.exp ((L.signal i).val p)) ((L.signal i).rate Ω p)
  have hd (i : ℕ) : Defect27 (L.train.link i) a Ω (D i) :=
    fun _ => (L.mask i).drift27_identity a _ (h.diag_spec a i) _ _
  let B := boundedPart25 P (blocks25 u l) b j
  have he (i : ℕ) : W i (lift b) = prefixRem28 L.train D i (base25 b) B := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext k
    have H := hw i b x k
    rw [generator25,prefix_split28 D hd] at H
    exact (add_left_cancel H).symm
  rw [he,he,correction,Layers32.F,Signal32.front_lift,Signal32.vel_lift]
  exact L.train.prefix_step36 D n (base25 b) B

theorem Mesh34.recur36 (h : Mesh34 L S) (_hp : 0 < σ) (hs : σ < ρ)
    {W : ℕ → Point d → Op26} {j : Fin 2}
    (hd : ∀ n, DifferentiableOn ℂ (W n) (strip d σ))
    (he : ∀ n b x k, generator25 (L.train.steps n) Ω a P u l b j x k =
      free27 a x k + W n (lift b) x k) (n : ℕ) (z : Point d) (hz : z ∈ strip d σ) :
    h.correction a Ω n z =
      W (n+1) z * (L.mask n).clm (L.F n z) - (L.mask n).clm (L.F n z) * W n z := by
  have hF : ContDiffOn ℂ ∞ (L.F n) (strip d σ) :=
    (L.good n).front_smooth.mono (fun _ hy j => (hy j).trans hs)
  have hc : ContDiffOn ℂ ∞ (h.correction a Ω n) (strip d σ) :=
    (L.mask n).drift32_smooth _ hF ((L.good n).vel_smooth hs Ω)
  let V := fun y => (L.mask n).clm (L.F n y)
  have hv : DifferentiableOn ℂ V (strip d σ) :=
    ((L.mask n).clm_contDiff26.comp_contDiffOn hF).differentiableOn (by simp)
  exact op31_unique (hc.differentiableOn (by simp))
    (((hd (n+1)).mul hv).sub (hv.mul (hd n))) (h.trace_step36 he n) hz hz

theorem Mesh34.transport36 (h : Mesh34 L S) (hp : 0 < σ) (hs : σ < ρ)
    (hg : Generator33 L.train a Ω P u l σ v w M) :
    ∃ (Q : Point d → Op26) (W : ℕ → Point d → Op26),
      GenJets32 σ (bound33 v w M) (tail33 v w M) Q W ∧
      ∀ n, ∀ z ∈ strip d σ, h.correction a Ω n z =
        W (n+1) z * (L.mask n).clm (L.F n z) - (L.mask n).clm (L.F n z) * W n z := by
  obtain ⟨Q,W,hj,_,hw⟩ := hg 0
  exact ⟨Q,W,hj,h.recur36 hp hs (fun n => (hj.finite n).differentiableOn (by simp)) hw⟩

end KAMDrift.MatrixNF

end
end

/- KAMReverse.Extract -/
section

/-! Remove the summable velocity term and invert the exponential
linearization on the tail. No smallness is imposed on the first steps. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ σ : ℝ} {L : Layers32 d ρ} {S : Mesh29}
  {a w : ℕ → ℝ} {Ω : Frequency d}

namespace Mesh34

theorem strip_swing36 (h : Mesh34 L S) (hs : σ < ρ)
    (hc : BareStrip33 (h.correction a Ω) σ w) :
    BareStrip33 (fun i z => (L.mask i).swing33 (h.diag a i) (L.F i z)) σ
      (fun n => w n + Real.exp L.A * tail28 (rateCost33 L Ω σ) n) := by
  intro n m hm z hz
  let f i := (L.mask i).swing33 (h.diag a i) (L.F i z)
  let g i := (L.mask i).motion33 (L.F i z) ((L.signal i).vel Ω z)
  have hfg : ‖∑ i ∈ Finset.Ico n m, (f i + g i)‖ ≤ w n := hc hm hz
  rw [Finset.sum_add_distrib] at hfg
  have hg : ‖∑ i ∈ Finset.Ico n m, g i‖ ≤ Real.exp L.A * tail28 (rateCost33 L Ω σ) n :=
    Star33.motion_bound hs Ω hm hz
  have hh := norm_add_le_of_le hfg ((norm_neg _).trans_le hg)
  rw [← sub_eq_add_neg,add_sub_cancel_right] at hh
  exact hh

theorem absorb36 (h : Mesh34 L S) (hs : σ ≤ ρ)
    (hw : Tendsto w atTop (𝓝 0))
    (hc : BareStrip33 (fun i z => (L.mask i).swing33 (h.diag a i) (L.F i z)) σ w) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i, ∀ z ∈ strip d σ, ‖lin35 L S a i z‖ ≤ D := by
  have hb : Tendsto (fun i => 3 * Real.exp L.A * L.b i) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (show Summable L.b from L.summable).tendsto_atTop_zero.const_mul (3 * Real.exp L.A)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hw.eventually (ge_mem_nhds zero_lt_one)).and
    (hb.eventually (ge_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))))
  let e (i : ℕ) := L.b i / 2 * ‖symbol (a (S.hub i)-a (S.leaf i))‖ *
    ‖edge29 (S.hub i) (S.leaf i)‖
  have he (i : ℕ) : 0 ≤ e i :=
    mul_nonneg (mul_nonneg (div_nonneg (L.nn i) zero_le_two) (norm_nonneg _)) (norm_nonneg _)
  refine ⟨max 2 (∑ j ∈ Finset.range N, e j),le_max_of_le_left zero_le_two,fun i z hz => ?_⟩
  have hz' := mem_larger hz hs
  rcases lt_or_ge i N with hi|hi
  · refine le_max_of_le_right (le_trans ?_ (Finset.single_le_sum (f := e)
      (fun j _ => he j) (Finset.mem_range.mpr hi)))
    unfold lin35 e
    rw [norm_smul,norm_mul,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat]
    gcongr
    exact (L.good i).ext_le hz'
  refine le_max_of_le_left ?_
  have hf : ‖(L.mask i).swing33 (h.diag a i) (L.F i z)‖ ≤ 1 := by
    apply le_trans _ (show w i ≤ 1 from (hN i hi).1)
    simpa only [Finset.sum_Ico_eq_sub _ (Nat.le_succ i),Finset.sum_range_succ,
      add_sub_cancel_left] using hc (Nat.le_succ i) hz
  have hq := (h.quad35 a i hz').trans (mul_le_mul_of_nonneg_right
    (show 3 * Real.exp L.A * L.b i ≤ 1/2 from (hN i hi).2) (norm_nonneg _))
  rw [norm_sub_rev] at hq
  have hh := (norm_le_norm_sub_add (lin35 L S a i z) _).trans (add_le_add hq hf)
  linarith only [hh]

theorem extract36 (h : Mesh34 L S) (hs : σ < ρ) (hw : Tendsto w atTop (𝓝 0))
    (hc : BareStrip33 (h.correction a Ω) σ w) :
    ∃ (v : ℕ → ℝ) (B : ℝ), BareStrip33 (lin35 L S a) σ v ∧
      Tendsto v atTop (𝓝 0) ∧ (∀ i, v i ≤ B) ∧ 0 ≤ B := by
  have hr : Summable (rateCost33 L Ω σ) := (L.summable.mul_right ‖Ω‖).div_const _
  let u n := w n + Real.exp L.A * tail28 (rateCost33 L Ω σ) n
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using hw.add ((tail28_zero hr).const_mul (Real.exp L.A))
  have hF : BareStrip33 (fun i z => (L.mask i).swing33 (h.diag a i) (L.F i z)) σ u :=
    h.strip_swing36 hs hc
  obtain ⟨D,hD,hd⟩ := h.absorb36 hs.le hu hF
  let v n := u n + 3 * Real.exp L.A * D * tail28 L.b n
  have hb : Summable L.b := L.summable
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using hu.add ((tail28_zero hb).const_mul (3 * Real.exp L.A * D))
  obtain ⟨B,hB⟩ := hv.bddAbove_range
  refine ⟨v,max 0 B,?_,hv,fun i => le_max_of_le_right (hB (Set.mem_range_self i)),le_max_left _ _⟩
  intro n m hm z hz
  let F i := (L.mask i).swing33 (h.diag a i) (L.F i z)
  let X i := lin35 L S a i z
  have he : ‖∑ i ∈ Finset.Ico n m, (X i - F i)‖ ≤ 3 * Real.exp L.A * D * tail28 L.b n := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (ico28_le hb L.nn hm) (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_sub_rev,mul_right_comm _ D]
    exact (h.quad35 a i (mem_larger hz hs.le)).trans
      (mul_le_mul_of_nonneg_left (hd i z hz) (mul_nonneg (by positivity) (L.nn i)))
  rw [Finset.sum_sub_distrib] at he
  have hh := norm_add_le_of_le (hF hm hz) he
  unfold F at hh
  rw [add_sub_cancel] at hh
  exact hh

end Mesh34
end KAMDrift.MatrixNF

end
end

/- KAMReverse.Forward -/
section

/-! The cancellation width may now be strictly smaller than the phase width.
All estimates refer to ordered intervals, including incomplete blocks. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {ρ σ B : ℝ} {L : Layers32 d ρ} {S : Mesh29} {a v : ℕ → ℝ}

def Strip36 (L : Layers32 d ρ) (S : Mesh29) (a : ℕ → ℝ) (σ : ℝ) : Prop :=
  ∃ (v : ℕ → ℝ) (B : ℝ), BareStrip33 (lin35 L S a) σ v ∧
    Tendsto v atTop (𝓝 0) ∧ (∀ i, v i ≤ B) ∧ 0 ≤ B

def Interior36 (L : Layers32 d ρ) (S : Mesh29) (a : ℕ → ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < ρ → Strip36 L S a σ

theorem Strip36.mono {τ : ℝ} (H : Strip36 L S a σ) (ht : τ ≤ σ) : Strip36 L S a τ := by
  obtain ⟨w,K,hw,h⟩ := H
  exact ⟨w,K,fun {_ _} hm {_} hz => hw hm (mem_larger hz ht),h⟩

theorem Cancel35.inner36 (H : Cancel35 L S a v B) : Interior36 L S a := by
  have h : Strip36 L S a ρ := ⟨v,B,H.tail,H.zero,H.bound,H.nn⟩
  exact fun _ _ hs => h.mono hs.le

theorem cost36_zero (L : Layers32 d ρ) (Ω : Frequency d) (σ B : ℝ)
    (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (cost35 L Ω σ v B) atTop (𝓝 0) := by
  have hr : Summable (rateCost33 L Ω σ) := (L.summable.mul_right ‖Ω‖).div_const _
  have hb : Summable L.b := L.summable
  unfold cost35
  simpa only [mul_zero,add_zero] using (hv.add
    ((tail28_zero hb).const_mul (3 * Real.exp L.A * B))).add
      ((tail28_zero hr).const_mul (Real.exp L.A))

namespace Mesh34
variable (h : Mesh34 L S) (H : BareStrip33 (lin35 L S a) σ v)
    (hK : ∀ n, v n ≤ B) (hnn : 0 ≤ B)
include h H hK hnn

theorem bare36 (Ω : Frequency d) (hs : σ < ρ) :
    BareStrip33 (h.correction a Ω) σ (cost35 L Ω σ v B) := by
  intro n m hm z hz
  have hz' := mem_larger hz hs.le
  let F i := (L.mask i).swing33 (h.diag a i) (L.F i z)
  let D i := lin35 L S a i z
  have he : ‖∑ i ∈ Finset.Ico n m, (F i - D i)‖ ≤ 3 * Real.exp L.A * B * tail28 L.b n := by
    have hB := hnn
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (ico28_le (show Summable L.b from L.summable) L.nn hm) (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (h.quad35 a i hz').trans ?_
    have hd : ‖lin35 L S a i z‖ ≤ B := by
      apply le_trans _ (hK i)
      simpa only [Finset.sum_Ico_eq_sub _ (Nat.le_succ i), Finset.sum_range_succ,add_sub_cancel_left] using H (Nat.le_succ i) hz
    rw [mul_right_comm _ B]
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg (by positivity) (L.nn i))
  rw [Finset.sum_sub_distrib] at he
  have hh := norm_add_le_of_le (H hm hz) he
  unfold D at hh
  rw [add_sub_cancel] at hh
  have hb := norm_add_le_of_le hh (Star33.motion_bound (L := L) hs Ω hm hz)
  rw [← Finset.sum_add_distrib] at hb
  exact hb

theorem control36 (hv : Tendsto v atTop (𝓝 0)) (Ω : Frequency d)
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
  have hc : BareStrip33 (h.correction a Ω) σ (cost35 L Ω σ v B) := h.bare36 H hK hnn Ω hs
  have hb : Bare28 D := by
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((cost36_zero L Ω σ B hv).eventually
      (gt_mem_nhds hε))
    refine ⟨N,fun n hn m hm p => ?_⟩
    obtain ⟨b,rfl⟩ := (show Function.Surjective (@base25 d) from baseCircle19_surj d) p
    simp only [← heq]
    exact (hc hm ((real_lift b).mem hp)).trans (hN n hn).le
  refine ⟨⟨D,htD,hd,hb⟩,h.correction a Ω,fun n => ?_,heq,hc⟩
  exact (L.mask n).drift32_smooth _ ((L.good n).front_smooth.mono
    (fun _ hz j => (hz j).trans hs)) ((L.good n).vel_smooth hs Ω)

omit H hK hnn in
theorem regular36 (Hc : Strip36 L S a σ) (Ω : Frequency d) (hp : 0 < σ) (hs : σ < ρ) :
    Regular28 L.train a Ω := by
  obtain ⟨_,_,hv,hz,hb,hn⟩ := Hc
  obtain ⟨D,_⟩ := h.control36 hv hb hn hz Ω hp hs
  exact ⟨⟨D⟩, L.zeroControl33 Ω⟩

omit H hK hnn in
theorem wiener36 (Hc : Strip36 L S a σ) (Ω : Frequency d)
    (hp : 0 < σ) (hs : σ < ρ) {r : ℝ} (hr : σ ≤ r)
    {f : MatrixData d} (hf : Wiener r f) {M : ℝ} (hm : size r f ≤ M)
    {u l : ℝ} (hw : Window24 (u,l)) :
    ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) ∧
      Generator33 L.train a Ω (synth (twin23 ∘ f)) u l σ L.b w (2*M + 1/32) := by
  obtain ⟨w,K,hv,hz,hb,hn⟩ := Hc
  obtain ⟨A,C,hc,ht,hsum⟩ := h.control36 hv hb hn hz Ω hp hs
  have h₀ := cost36_zero L Ω σ K hz
  have D : Routing33 L.train σ L.F L.G C L.b (cost35 L Ω σ w K) :=
    ⟨L.frame.narrow hp hs.le,hc,h₀,hsum⟩
  exact ⟨_,h₀,D.wiener A ht hr hf hm hw⟩

end Mesh34
end KAMDrift.MatrixNF

end
end

/- KAMReverse.Backward -/
section

/-! Undo the physical recurrence. Subtract the telescoping part before
estimating the error so that no sum of absolute spectral gaps is needed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {σ ρ K M : ℝ} {L : Layers32 d ρ} {S : Mesh29}
  {Ω : Frequency d} {P : Point d → HS} {u l : ℝ} {a v w : ℕ → ℝ}
  {W : ℕ → Point d → Op26} {j : Fin 2}

theorem Layers32.step36 (L : Layers32 d ρ) (i : ℕ) {z : Point d} (hz : z ∈ strip d ρ) :
    ‖(L.mask i).clm (L.F i z) - 1‖ ≤ Real.exp L.A * L.b i := by
  rw [mul_comm]
  exact ((L.mask i).clm_estimate26 _).trans (((L.good i).front_sub hz).trans
    ((exp32_sub _).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (L.le_A i)) (L.nn i))))

theorem delta36 {X Y U : Op26} {r : ℝ} (hx : ‖X‖ ≤ K) (hy : ‖Y‖ ≤ K)
    (hu : ‖U - 1‖ ≤ r) :
    ‖(Y*U - U*X) - (Y-X)‖ ≤ 2*K*r := by
  rw [show (Y*U - U*X) - (Y-X) = Y*(U-1) - (U-1)*X by
    rw [mul_sub,sub_mul,mul_one,one_mul]; abel]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le_of_le hy hu)
    (norm_mul_le_of_le hu hx)).trans_eq (by ring))

namespace Mesh34

theorem telescope36 (h : Mesh34 L S) (hp : 0 < σ) (hs : σ < ρ)
    (hd : ∀ n, DifferentiableOn ℂ (W n) (strip d σ))
    (he : ∀ n b x k, generator25 (L.train.steps n) Ω a P u l b j x k =
      free27 a x k + W n (lift b) x k)
    (hb : ∀ n, ∀ z ∈ strip d σ, ‖W n z‖ ≤ K)
    (hc : ∀ n m, n ≤ m → ∀ z ∈ strip d σ, ‖W m z - W n z‖ ≤ v n) :
    BareStrip33 (h.correction a Ω) σ (fun n => v n + 2*K*Real.exp L.A * tail28 L.b n) := by
  intro n m hm z hz
  have hk := (norm_nonneg _).trans (hb n z hz)
  let D (i : ℕ) := W (i+1) z - W i z
  have hsD : ‖∑ i ∈ Finset.Ico n m, D i‖ ≤ v n := by
    unfold D
    rw [Finset.sum_Ico_eq_sub _ hm,Finset.sum_range_sub (fun i => W i z) m,
      Finset.sum_range_sub (fun i => W i z) n,
      sub_sub_sub_cancel_right]
    exact hc n m hm z hz
  have herr : ‖∑ i ∈ Finset.Ico n m, (h.correction a Ω i z - D i)‖ ≤
      2*K*Real.exp L.A * tail28 L.b n := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (ico28_le (show Summable L.b from L.summable) L.nn hm) (by positivity)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [h.recur36 hp hs hd he i z hz,mul_assoc (2*K)]
    exact delta36 (hb i z hz) (hb (i+1) z hz) (L.step36 i (mem_larger hz hs.le))
  rw [Finset.sum_sub_distrib] at herr
  have H := norm_add_le_of_le hsD herr
  rwa [add_sub_cancel] at H

theorem necessary36 (h : Mesh34 L S) (hp : 0 < σ) (hs : σ < ρ)
    (H : Physical36 L.train a Ω P u l σ j) : Strip36 L S a σ := by
  obtain ⟨W,B,e,hz,hd,he,hb,hc⟩ := H
  have ht := (tail28_zero (show Summable L.b from L.summable)).const_mul (2*B*Real.exp L.A)
  have hw : Tendsto (fun n => e n + 2*B*Real.exp L.A * tail28 L.b n) atTop (𝓝 0) := by
    simpa using hz.add ht
  exact h.extract36 hs hw (h.telescope36 hp hs hd he hb hc)

theorem needs36 (h : Mesh34 L S) (hp : 0 < σ) (hs : σ < ρ)
    (hw : Tendsto w atTop (𝓝 0)) (G : Generator33 L.train a Ω P u l σ v w M) :
    Strip36 L S a σ := h.necessary36 hp hs (G.physical36 hw 0)

end Mesh34
end KAMDrift.MatrixNF

end
end

/- KAMReverse.Source -/
section

/-! Separate the input regularity, which can already be read off at prefix
zero. Only the trace of the supplied source on real angles is prescribed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {σ ρ K M : ℝ} {L : Layers32 d ρ} {S : Mesh29} {T : Train26 d}
  {Ω : Frequency d} {P : Point d → HS} {u l : ℝ} {a v w : ℕ → ℝ} {j : Fin 2}

def Source36 (P : Point d → HS) (σ : ℝ) : Prop :=
  ∃ (X : Point d → Op26) (B : ℝ), ContDiffOn ℂ ∞ X (strip d σ) ∧
    (∀ z ∈ strip d σ, ‖X z‖ ≤ B) ∧ ∀ b, X (lift b) = mv (P (lift b))

def Full36 (T : Train26 d) (a : ℕ → ℝ) (Ω : Frequency d)
    (P : Point d → HS) (u l σ : ℝ) (v : ℕ → ℝ) : Prop :=
  ∃ (w : ℕ → ℝ) (M : ℝ), Tendsto w atTop (𝓝 0) ∧ Generator33 T a Ω P u l σ v w M

theorem Source36.mono {τ : ℝ} (H : Source36 P σ) (ht : τ ≤ σ) : Source36 P τ := by
  obtain ⟨X,B,hd,hb,he⟩ := H
  exact ⟨X,B,hd.mono (fun _ hz => mem_larger hz ht),fun z hz => hb z (mem_larger hz ht),he⟩

theorem Mesh34.zero36 (h : Mesh34 L S) (Ω : Frequency d) (a : ℕ → ℝ)
    (P : Point d → HS) (u l : ℝ) (j : Fin 2) (b : Frequency d) (x : Space25) (k : ℕ) :
    generator25 (L.train.steps 0) Ω a P u l b j x k =
      free27 a x k + boundedPart25 P (blocks25 u l) b j x k := by
  obtain ⟨C,hc⟩ := h.defects a Ω
  rw [generator25,prefix_split28 C hc]
  simp [prefixRem28,Train26.front,Train26.back,partial28]

theorem Mesh34.source36 (h : Mesh34 L S) (G : Generator33 L.train a Ω P u l σ v w M) :
    Source36 P σ := by
  obtain ⟨Q,W,hJ,_,hW⟩ := G 0
  let D := Complex.I • blocks25 u l 0
  refine ⟨fun z => W 0 z - D,tail33 v w M 0 + bound33 v w M + ‖D‖,
    (hJ.finite 0).sub contDiffOn_const,fun z hz => ?_,fun b => ?_⟩
  · exact (norm_sub_le _ _).trans (add_le_add ((norm_le_norm_sub_add _ (Q z)).trans
      (add_le_add (hJ.tail z hz 0) (hJ.size z hz))) le_rfl)
  have he : W 0 (lift b) = boundedPart25 P (blocks25 u l) b 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext k
    exact add_left_cancel ((hW 0 b x k).symm.trans (h.zero36 Ω a P u l 0 b x k))
  dsimp only
  rw [he,boundedPart25]
  exact add_sub_cancel_right _ _

theorem Source36.blocks (H : Source36 P σ) (u l : ℝ) :
    ∃ (Y : Fin 2 → Point d → Op26) (B : ℝ),
    (∀ j, ContDiffOn ℂ ∞ (Y j) (strip d σ)) ∧
    (∀ j z, z ∈ strip d σ → ‖Y j z‖ ≤ B) ∧
    ∀ j b, Y j (lift b) = boundedPart25 P (blocks25 u l) b j := by
  obtain ⟨X,B,hd,hb,he⟩ := H
  let D (j : Fin 2) := Complex.I • blocks25 u l j
  refine ⟨fun j z => X z + D j,B + ∑ j, ‖D j‖,
    fun _ => hd.add contDiffOn_const,?_,fun j b => ?_⟩
  · intro j z hz
    exact norm_add_le_of_le (hb z hz) (Finset.single_le_sum
      (f := fun i => ‖D i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j))
  dsimp only
  rw [he]
  rfl

theorem Routing33.source36 {F G : ℕ → Point d → ℂ} {C : ℕ → Point d → Op26}
    (D : Routing33 T σ F G C v w) (H : Control28 T a Ω)
    (he : ∀ n b, C n (lift b) = H.C n (base25 b)) (hs : Source36 P σ) (u l : ℝ) :
    Full36 T a Ω P u l σ v := by
  obtain ⟨Y,B,hd,hb,hy⟩ := hs.blocks u l
  refine ⟨w,B,D.zero,fun j => ?_⟩
  refine ⟨T.rem33 F G C (Y j),T.remPrefix32 F G C (Y j),
    genJets32_of_tail (tail33_zero v D.zero B) (D.rem_smooth (hd j)) (D.prefix_smooth (hd j))
      (fun z hz => D.rem_bound hz (hb j z hz))
      (fun z hz => D.rem_tail hz (hb j z hz)),?_,?_⟩
  · intro b x k
    rw [D.rem_real H he b,hy]
    exact H.split P (blocks25 u l) b j x k
  intro n b x k
  rw [D.prefix_real H he b n,hy]
  exact H.split_prefix P (blocks25 u l) n b j x k

end KAMDrift.MatrixNF

end
end

/- KAMReverse.Exact -/
section

/-! At each admissible width this is an equivalence, without shrinking.
The two independent requirements concern the input and the layers. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {σ ρ M : ℝ} {L : Layers32 d ρ} {S : Mesh29} {T : Train26 d}
  {Ω : Frequency d} {P : Point d → HS} {u l : ℝ} {a v w : ℕ → ℝ} {j : Fin 2}

theorem Full36.physical (H : Full36 T a Ω P u l σ v) (j : Fin 2) :
    Physical36 T a Ω P u l σ j := by
  obtain ⟨_,_,hw,h⟩ := H
  exact h.physical36 hw j

namespace Mesh34
variable (h : Mesh34 L S) (hp : 0 < σ) (hs : σ < ρ)
include h hp hs

theorem exact36 (a : ℕ → ℝ) (Ω : Frequency d) (P : Point d → HS) (u l : ℝ) :
    Full36 L.train a Ω P u l σ L.b ↔ Source36 P σ ∧ Strip36 L S a σ := by
  constructor
  · rintro ⟨_,_,hw,g⟩
    exact ⟨h.source36 g,h.needs36 hp hs hw g⟩
  rintro ⟨hx,w,K,hv,hz,hb,hn⟩
  obtain ⟨A,C,hc,ht,hsum⟩ := h.control36 hv hb hn hz Ω hp hs
  have D : Routing33 L.train σ L.F L.G C L.b (cost35 L Ω σ w K) :=
    ⟨L.frame.narrow hp hs.le,hc,cost36_zero L Ω σ K hz,hsum⟩
  exact D.source36 A ht hx u l

theorem physical_iff36 (a : ℕ → ℝ) (Ω : Frequency d) (u l : ℝ) (j : Fin 2)
    (hx : Source36 P σ) : Physical36 L.train a Ω P u l σ j ↔ Strip36 L S a σ :=
  ⟨h.necessary36 hp hs,fun hc => ((h.exact36 hp hs a Ω P u l).mpr ⟨hx,hc⟩).physical j⟩

theorem upgrade36 (H : Physical36 L.train a Ω P u l σ j) {P' : Point d → HS}
    (hx : Source36 P' σ) (Ω' : Frequency d) (u' l' : ℝ) :
    Full36 L.train a Ω' P' u' l' σ L.b :=
  (h.exact36 hp hs a Ω' P' u' l').mpr ⟨hx,h.necessary36 hp hs H⟩

theorem wiener_iff36 (a : ℕ → ℝ) (Ω : Frequency d) {r : ℝ} (hr : σ ≤ r)
    {f : MatrixData d} (hf : Wiener r f) (hm : size r f ≤ M) (hw : Window24 (u,l)) :
    (∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) ∧
      Generator33 L.train a Ω (synth (twin23 ∘ f)) u l σ L.b w (2*M + 1/32)) ↔
    Strip36 L S a σ := by
  refine ⟨?_,fun hv => h.wiener36 hv Ω hp hs hr hf hm hw⟩
  rintro ⟨_,hz,g⟩
  exact h.needs36 hp hs hz g

omit hp in
theorem bare_iff36 (a : ℕ → ℝ) (Ω : Frequency d) :
    (∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) ∧ BareStrip33 (h.correction a Ω) σ w) ↔
    Strip36 L S a σ := by
  constructor
  · rintro ⟨_,hz,hb⟩
    exact h.extract36 hs hz hb
  rintro ⟨v,B,hb,hz,hk,hn⟩
  exact ⟨_,cost36_zero L Ω σ B hz,h.bare36 hb hk hn Ω hs⟩

end Mesh34
end KAMDrift.MatrixNF

end
end

/- KAMReverse.Dense -/
section

/-! Uniform real Cauchy control from a dense family of real observations.
The finite net depends on the error tolerance. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {σ B : ℝ} {W : ℕ → Point d → Op26} {D : Set (Frequency d)}

theorem dense36_net (hdense : Dense D) {r : ℝ} (hr : 0 < r) :
    ∃ T : Finset D, ∀ x : Frequency d, ∃ p ∈ T, ∃ y : Frequency d,
      base25 y = base25 x ∧ ‖y - (p : Frequency d)‖ < r := by
  let U (p : D) := baseCircle19 '' Metric.ball (p : Frequency d) r
  have ho (p : D) : IsOpen (U p) :=
    (baseCircle19_quotient d).isOpenMap _ Metric.isOpen_ball
  have cover : (Set.univ : Set (Ang25 d)) ⊆ ⋃ p : D, U p := by
    intro q _
    obtain ⟨x,rfl⟩ := baseCircle19_surj d q
    obtain ⟨y,hy,hD⟩ := Metric.dense_iff.mp hdense x r hr
    exact Set.mem_iUnion.mpr ⟨⟨y,hD⟩,x,Metric.mem_ball.mpr
      ((dist_comm x y).trans_lt (Metric.mem_ball.mp hy)),rfl⟩
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover U ho cover
  refine ⟨T,fun x => ?_⟩
  obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ (baseCircle19 x)))
  obtain ⟨ht,y,hy,hq⟩ := Set.mem_iUnion.mp hp
  exact ⟨p,ht,y,hq,by rwa [Metric.mem_ball,dist_eq_norm] at hy⟩

theorem dense36_lip (hp : 0 < σ) (hd : ∀ n, DifferentiableOn ℂ (W n) (strip d σ))
    (hb : ∀ n, ∀ z ∈ strip d σ, ‖W n z‖ ≤ B)
    (n : ℕ) (x y : Frequency d) :
    ‖W n (lift y) - W n (lift x)‖ ≤ B / (σ/2) * ‖y-x‖ := by
  have hB := (norm_nonneg _).trans (hb n _ ((real_lift x).mem hp))
  have hh : 0 < σ - σ/2 := sub_pos.mpr (half_lt_self hp)
  have ho := strip_open d σ
  have hD (z) (hz : z ∈ strip d (σ - σ/2)) : DifferentiableAt ℂ (W n) z :=
    (hd n).differentiableAt (ho.mem_nhds (mem_larger hz (sub_le_self _ (half_pos hp).le)))
  have hF (z) (hz : z ∈ strip d (σ - σ/2)) :
      ‖fderiv ℂ (W n) z‖ ≤ B / (σ/2) :=
    KAMGeneral.Ten.hol_derivative_bound ho (hd n) (half_pos hp) (ball31_strip hz) hB (hb n)
  refine ((strip_convex _ _).norm_image_sub_le_of_norm_fderiv_le hD hF
    ((real_lift x).mem hh) ((real_lift y).mem hh)).trans
      (mul_le_mul_of_nonneg_left ?_ (div_nonneg hB (half_pos hp).le))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  simpa only [lift,Pi.sub_apply,← Complex.ofReal_sub,Complex.norm_real,dist_eq_norm]
    using dist_le_pi_dist y x j

theorem dense36_uniform (hp : 0 < σ) (hd : ∀ n, DifferentiableOn ℂ (W n) (strip d σ))
    (hb : ∀ n, ∀ z ∈ strip d σ, ‖W n z‖ ≤ B)
    (hper : ∀ n x y, base25 x = base25 y → W n (lift x) = W n (lift y))
    (hdense : Dense D) (hc : ∀ x ∈ D, CauchySeq (fun n => W n (lift x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m, N ≤ m → ∀ n, N ≤ n → ∀ x, ‖W m (lift x) - W n (lift x)‖ < ε := by
  have hB := (norm_nonneg _).trans (hb 0 _ ((real_lift 0).mem hp))
  let K := B / (σ/2)
  have hK : 0 ≤ K := div_nonneg hB (half_pos hp).le
  have he : 0 < ε/3 := by positivity
  obtain ⟨T,hT⟩ := dense36_net hdense (show 0 < ε/3/(K+1) by positivity)
  have c (p : D) := Metric.cauchySeq_iff.mp (hc p p.property) _ he
  choose N hN using c
  refine ⟨T.sup N,fun m hm n hn x => ?_⟩
  obtain ⟨p,ht,y,hy,hr⟩ := hT x
  have hg : N p ≤ T.sup N := Finset.le_sup ht
  have hn' := hN p m (hg.trans hm) n (hg.trans hn)
  rw [dist_eq_norm] at hn'
  have hl (k : ℕ) : ‖W k (lift x) - W k (lift p)‖ < ε/3 := by
    rw [← hper k y x hy]
    refine (dense36_lip hp hd hb k p y).trans_lt ?_
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : K ≤ K+1)
      (norm_nonneg _)).trans_lt ((lt_div_iff₀' (by positivity : 0 < K+1)).mp hr)
  have hi := hl n
  rw [norm_sub_rev] at hi

  have h := dist_triangle (W m (lift x)) (W m (lift p)) (W n (lift x))
  have h' := dist_triangle (W m (lift p)) (W n (lift p)) (W n (lift x))
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at h h'
  exact h.trans_lt ((add_lt_add (hl m) (h'.trans_lt (add_lt_add hn' hi))).trans_eq (by ring))

theorem dense36 (hp : 0 < σ) (hd : ∀ n, DifferentiableOn ℂ (W n) (strip d σ))
    (hb : ∀ n, ∀ z ∈ strip d σ, ‖W n z‖ ≤ B)
    (hper : ∀ n x y, base25 x = base25 y → W n (lift x) = W n (lift y))
    (hdense : Dense D) (hc : ∀ x ∈ D, CauchySeq (fun n => W n (lift x))) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 0) ∧
      ∀ n m, n ≤ m → ∀ x, ‖W m (lift x) - W n (lift x)‖ ≤ v n := by
  let E (n : ℕ) := {t : ℝ | ∃ m, n ≤ m ∧ ∃ x : Frequency d,
    t = ‖W m (lift x) - W n (lift x)‖}
  have hn (n : ℕ) : 0 ∈ E n := ⟨n,le_rfl,0,by simp⟩
  have hE (n : ℕ) : BddAbove (E n) := by
    refine ⟨B+B,?_⟩
    rintro _ ⟨m,_,x,rfl⟩
    have hx := (real_lift x).mem hp
    exact (norm_sub_le _ _).trans (add_le_add (hb m _ hx) (hb n _ hx))
  refine ⟨fun n => sSup (E n),?_,fun n m h x =>
    le_csSup (hE n) (show _ ∈ E n from ⟨m,h,x,rfl⟩)⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := dense36_uniform hp hd hb hper hdense hc (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with n h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_csSup (hE n) (hn n))]
  refine lt_of_le_of_lt (csSup_le ⟨_,hn n⟩ ?_) (half_lt_self hε)
  rintro _ ⟨m,hm,x,rfl⟩
  exact (hN m (h.trans hm) n h x).le

end KAMDrift.MatrixNF

end
end

/- KAMReverse.ThreeLines -/
section

/-! Interpolation from a real trace to a polystrip. A single complex line
uses up the full ratio of widths only once, independently of dimension.
Every point on the two boundary lines still maps into the open outer strip. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open Complex.HadamardThreeLines
variable {d : ℕ} {σ τ a b B : ℝ}

theorem threeLinesVector36 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Point d → E} (hp : 0 < τ) (hs : τ < σ) (hd : DifferentiableOn ℂ F (strip d σ))
    (ha : ∀ x, ‖F (lift x)‖ ≤ a) (hb : ∀ z ∈ strip d σ, ‖F z‖ ≤ b)
    (z : Point d) (hz : z ∈ strip d τ) :
    ‖F z‖ ≤ a ^ (1 - τ/σ) * b ^ (τ/σ) := by
  have hσ := hp.trans hs
  let x : Frequency d := fun j => (z j).re
  let y : Frequency d := fun j => (z j).im / τ
  let L : ℂ → Point d := fun t => lift x + (t * Complex.I) • lift y
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  have hI (t : ℂ) (j : Fin d) : (L t j).im = t.re * y j := by
    simp [L,lift,Complex.mul_im]
  have hm : Set.MapsTo L (verticalClosedStrip 0 σ) (strip d σ) := by
    intro t ht j
    change t.re ∈ Set.Icc (0:ℝ) σ at ht
    rw [hI,abs_mul,abs_of_nonneg ht.1]
    have hy : |y j| < 1 := by
      unfold y
      rw [abs_div,abs_of_pos hp,div_lt_one hp]
      exact hz j
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _))
      (mul_lt_of_lt_one_right hσ hy)
  have hc : DiffContOnCl ℂ (F ∘ L) (verticalStrip 0 σ) := by
    apply DifferentiableOn.diffContOnCl
    rw [verticalStrip,Complex.closure_preimage_re,closure_Ioo hσ.ne]
    exact hd.comp hL.differentiableOn hm
  have hB : BddAbove ((norm ∘ (F ∘ L)) '' verticalClosedStrip 0 σ) := by
    refine ⟨b,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hb _ (hm ht)
  have ha' : ∀ t ∈ Complex.re ⁻¹' {(0:ℝ)}, ‖(F ∘ L) t‖ ≤ a := by
    intro t ht
    change t.re = 0 at ht
    have he : L t = lift (fun j => (L t j).re) := by
      funext j
      apply Complex.ext
      · exact (Complex.ofReal_re _).symm
      rw [hI,ht,zero_mul,lift,Complex.ofReal_im]
    rw [Function.comp_apply,he]
    exact ha _
  have hb' : ∀ t ∈ Complex.re ⁻¹' {σ}, ‖(F ∘ L) t‖ ≤ b := by
    intro t ht
    change t.re = σ at ht
    exact hb _ (hm (show t ∈ verticalClosedStrip 0 σ from ⟨hσ.le.trans_eq ht.symm,ht.le⟩))
  have ht : (τ:ℂ) ∈ verticalClosedStrip 0 σ := ⟨hp.le,hs.le⟩
  have he : L (τ:ℂ) = z := by
    funext j
    apply Complex.ext
    · simp [L,lift,x,Complex.mul_re]
    rw [hI,Complex.ofReal_re]
    exact mul_div_cancel₀ _ hp.ne'
  have h := norm_le_interp_of_mem_verticalClosedStrip' hσ ht hc hB ha' hb'
  simpa only [Function.comp_apply,he,Complex.ofReal_re,sub_zero] using h

theorem threeLines36 {F : Point d → Op26} (hp : 0 < τ) (hs : τ < σ)
    (hd : DifferentiableOn ℂ F (strip d σ)) (ha : ∀ x, ‖F (lift x)‖ ≤ a)
    (hb : ∀ z ∈ strip d σ, ‖F z‖ ≤ b) (z : Point d) (hz : z ∈ strip d τ) :
    ‖F z‖ ≤ a ^ (1 - τ/σ) * b ^ (τ/σ) :=
  threeLinesVector36 hp hs hd ha hb z hz

variable {W : ℕ → Point d → Op26} {v : ℕ → ℝ}

theorem interpolate36_bound (hp : 0 < τ) (hs : τ < σ)
    (hd : ∀ n, DifferentiableOn ℂ (W n) (strip d σ))
    (ha : ∀ n m, n ≤ m → ∀ x, ‖W m (lift x) - W n (lift x)‖ ≤ v n)
    (hb : ∀ n, ∀ z ∈ strip d σ, ‖W n z‖ ≤ B)
    (n m : ℕ) (hnm : n ≤ m) (z : Point d) (hz : z ∈ strip d τ) :
    ‖W m z - W n z‖ ≤ v n ^ (1 - τ/σ) * (2 * B) ^ (τ/σ) := by
  refine threeLines36 (F := fun y => W m y - W n y) hp hs ((hd m).sub (hd n))
    (ha n m hnm) (fun y hy => ?_) z hz
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb m y hy) (hb n y hy))

theorem interpolate36 (hp : 0 < τ) (hs : τ < σ)
    (hd : ∀ n, DifferentiableOn ℂ (W n) (strip d σ))
    (ha : ∀ n m, n ≤ m → ∀ x, ‖W m (lift x) - W n (lift x)‖ ≤ v n)
    (hb : ∀ n, ∀ z ∈ strip d σ, ‖W n z‖ ≤ B) (hv : Tendsto v atTop (𝓝 0)) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ n m, n ≤ m → ∀ z ∈ strip d τ, ‖W m z - W n z‖ ≤ e n := by
  refine ⟨_,?_,interpolate36_bound hp hs hd ha hb⟩
  have ht : 0 < 1 - τ/σ := sub_pos.mpr ((div_lt_one (hp.trans hs)).mpr hs)
  simpa only [zero_mul] using (hv.rpow_const_nhds_zero ht).mul_const ((2 * B) ^ (τ/σ))

end KAMDrift.MatrixNF

end
end

/- KAMReverse.Sampling -/
section

/-! Finite physical corrections need only be bounded on complex strips.
On the real locus require convergence on a dense set, with no uniform rate.
Periodicizing the bare corrections avoids a periodicity hypothesis on P. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {σ τ ρ : ℝ} {L : Layers32 d ρ} {S : Mesh29}
  {Ω : Frequency d} {P : Point d → HS} {u l : ℝ} {a v : ℕ → ℝ} {j : Fin 2}
  {D : Set (Frequency d)} {T : Train26 d}

def Bounded36 (T : Train26 d) (a : ℕ → ℝ) (Ω : Frequency d) (P : Point d → HS)
    (u l σ : ℝ) (j : Fin 2) : Prop :=
  ∃ (W : ℕ → Point d → Op26) (K : ℝ),
    (∀ n, DifferentiableOn ℂ (W n) (strip d σ)) ∧
    (∀ n b x k, generator25 (T.steps n) Ω a P u l b j x k =
      free27 a x k + W n (lift b) x k) ∧
    ∀ n, ∀ z ∈ strip d σ, ‖W n z‖ ≤ K

def Sample36 (T : Train26 d) (a : ℕ → ℝ) (Ω : Frequency d) (P : Point d → HS)
    (u l ρ : ℝ) (j : Fin 2) (D : Set (Frequency d)) : Prop :=
  (∀ σ : ℝ, 0 < σ → σ < ρ → Bounded36 T a Ω P u l σ j) ∧
  ∀ b ∈ D, Prefix35 T a Ω P u l b j

theorem Physical36.bounded (H : Physical36 T a Ω P u l σ j) :
    Bounded36 T a Ω P u l σ j := by
  obtain ⟨W,B,_,_,hd,he,hb,_⟩ := H
  exact ⟨W,B,hd,he,hb⟩

theorem Physical36.prefix (H : Physical36 T a Ω P u l σ j) (hp : 0 < σ) (b : Frequency d) :
    Prefix35 T a Ω P u l b j := by
  obtain ⟨W,B,e,hz,_,he,_,hc⟩ := H
  have h : CauchySeq (fun n => W n (lift b)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds hε))
    refine ⟨N,fun n hn m hm => ?_⟩
    rcases le_total m n with h|h
    · rw [dist_eq_norm]
      exact (hc m n h _ ((real_lift b).mem hp)).trans_lt (hN _ hm)
    rw [dist_comm,dist_eq_norm]
    exact (hc n m h _ ((real_lift b).mem hp)).trans_lt (hN _ hn)
  exact ⟨_,_,h.tendsto_limUnder,fun n => he n b⟩

theorem Prefix35.bare36 {b : Frequency d} (H : Prefix35 T a Ω P u l b j)
    {C : ℕ → Ang25 d → Op26} (hc : ∀ i, Defect27 (T.link i) a Ω (C i)) :
    CauchySeq (fun n => partial28 C n (base25 b)) := by
  obtain ⟨W,Q,hw,he⟩ := H
  apply (T.prefix_iff29 C (base25 b) (boundedPart25 P (blocks25 u l) b j)).mp
  refine ⟨Q,hw.congr' (Eventually.of_forall fun n => ?_)⟩
  apply ContinuousLinearMap.ext
  intro y
  apply lp.ext
  funext k
  have H := he n y k
  rw [generator25,prefix_split28 C hc] at H
  exact (add_left_cancel H).symm

namespace Mesh34

theorem fromDense36 (h : Mesh34 L S) (hp : 0 < τ) (ht : τ < σ) (hs : σ < ρ)
    (hb : Bounded36 L.train a Ω P u l σ j) (hdense : Dense D)
    (hc : ∀ x ∈ D, Prefix35 L.train a Ω P u l x j) : Strip36 L S a τ := by
  obtain ⟨W,K,hd,he,hw⟩ := hb
  let U (n : ℕ) (z : Point d) := ∑ i ∈ Finset.range n, h.correction a Ω i z
  have huv : ∀ n, DifferentiableOn ℂ (U n) (strip d σ) := by
    intro n
    refine DifferentiableOn.fun_sum (A := h.correction a Ω) (fun i _ => ?_)
    exact ((L.mask i).drift32_smooth (h.diag a i) ((L.good i).front_smooth.mono
      (fun _ hz j => (hz j).trans hs)) ((L.good i).vel_smooth hs Ω)).differentiableOn (by simp)
  have hv (m : ℕ) := h.telescope36 (v := fun _ => K+K) (hp.trans ht) hs hd he hw
    (fun n m _ z hz => (norm_sub_le _ _).trans (add_le_add (hw m z hz) (hw n z hz)))
    (n := 0) (m := m)
  have hub (n : ℕ) (z : Point d) (hz : z ∈ strip d σ) :
      ‖U n z‖ ≤ K+K+2*K*Real.exp L.A * tail28 L.b 0 := by
    simpa only [U,Finset.sum_Ico_eq_sub _ (Nat.zero_le n),Finset.range_zero,Finset.sum_empty,sub_zero] using hv n (Nat.zero_le n) hz
  let A (i : ℕ) (p : Ang25 d) := (L.mask i).drift27 (h.diag a i)
    (Circle.exp ((L.signal i).val p)) ((L.signal i).rate Ω p)
  have hA (i : ℕ) : Defect27 (L.train.link i) a Ω (A i) :=
    fun _ => (L.mask i).drift27_identity a _ (h.diag_spec a i) _ _
  have hu (n : ℕ) (b : Frequency d) : U n (lift b) = partial28 A n (base25 b) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [correction,Layers32.F,Signal32.front_lift,Signal32.vel_lift]
    rfl
  have hper (n : ℕ) (x y : Frequency d) (hxy : base25 x = base25 y) :
      U n (lift x) = U n (lift y) := by rw [hu,hu,hxy]
  have htD (x) (hx : x ∈ D) : CauchySeq (fun n => U n (lift x)) := by
    simp_rw [hu]
    exact (hc x hx).bare36 hA
  obtain ⟨v,hv₀,hv⟩ := dense36 (hp.trans ht) huv hub hper hdense htD
  obtain ⟨e,he₀,hef⟩ := interpolate36 hp ht huv hv hub hv₀
  refine h.extract36 (a := a) (Ω := Ω) (ht.trans hs) he₀ ?_
  intro n m hm z hz
  rw [Finset.sum_Ico_eq_sub _ hm]
  exact hef n m hm z hz

end Mesh34
end KAMDrift.MatrixNF

end
end

/- KAMReverse.Criteria -/
section

/-! Equivalent single-channel tests in every interior width. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {σ τ ρ : ℝ} {L : Layers32 d ρ} {S : Mesh29}
  {Ω : Frequency d} {P : Point d → HS} {u l : ℝ} {a : ℕ → ℝ} {j : Fin 2}
  {D : Set (Frequency d)} {T : Train26 d}

theorem physical36_mono (hp : Physical36 T a Ω P u l σ j) (ht : τ ≤ σ) :
    Physical36 T a Ω P u l τ j := by
  obtain ⟨W,K,e,hz,hd,he,hb,hc⟩ := hp
  exact ⟨W,K,e,hz,fun n => (hd n).mono (fun _ h => mem_larger h ht),he,
    fun n z h => hb n z (mem_larger h ht),fun n m hm z h => hc n m hm z (mem_larger h ht)⟩

theorem sample36_of_physical (hρ : 0 < ρ)
    (h : ∀ σ : ℝ, 0 < σ → σ < ρ → Physical36 T a Ω P u l σ j) :
    Sample36 T a Ω P u l ρ j D :=
  ⟨fun σ hp hs => (h σ hp hs).bounded,
    fun b _ => (h _ (half_pos hρ) (half_lt_self hρ)).prefix (half_pos hρ) b⟩

theorem Sample36.interior (H : Sample36 L.train a Ω P u l ρ j D) (h : Mesh34 L S)
    (hd : Dense D) : Interior36 L S a := by
  intro τ hp ht
  obtain ⟨σ,hs,hρ⟩ := exists_between ht
  exact h.fromDense36 hp hs hρ (H.1 σ (hp.trans hs) hρ) hd H.2

theorem Mesh34.sample_iff36 (h : Mesh34 L S) (a : ℕ → ℝ) (Ω : Frequency d) (u l : ℝ)
    (j : Fin 2) (hd : Dense D) (hx : ∀ σ, 0 < σ → σ < ρ → Source36 P σ) :
    Sample36 L.train a Ω P u l ρ j D ↔ Interior36 L S a := by
  refine ⟨fun H => H.interior h hd,fun H => sample36_of_physical L.pos (fun σ hp hs => ?_)⟩
  exact (h.physical_iff36 hp hs a Ω u l j (hx σ hp hs)).mpr (H σ hp hs)

theorem Mesh34.sample_full36 (h : Mesh34 L S) (a : ℕ → ℝ) (Ω : Frequency d) (u l : ℝ)
    (j : Fin 2) (hd : Dense D) :
    (∀ σ, 0 < σ → σ < ρ → Full36 L.train a Ω P u l σ L.b) ↔
      (∀ σ, 0 < σ → σ < ρ → Source36 P σ) ∧ Sample36 L.train a Ω P u l ρ j D := by
  constructor
  · intro H
    exact ⟨fun σ hp hs => ((h.exact36 hp hs a Ω P u l).mp (H σ hp hs)).1,
      sample36_of_physical L.pos (fun σ hp hs => (H σ hp hs).physical j)⟩
  rintro ⟨hx,hc⟩ σ hp hs
  exact (h.exact36 hp hs a Ω P u l).mpr ⟨hx σ hp hs,hc.interior h hd σ hp hs⟩

namespace TwoAngles
variable {L : Layers32 2 ρ} {Ω ν : Frequency 2} {Ψ : Flows24 2} {Z : Chart24 2}
  {v : ℝ} {D : Set (Frequency 2)}

theorem drive36_iff (h : Mesh34 L S) (hp : 0 < σ) (hs : σ < ρ) (hσ : σ ≤ 1)
    (Ω : Frequency 2) (hw : Window24 (u,l)) :
    (∃ w : ℕ → ℝ, Tendsto w atTop (𝓝 0) ∧
      Generator33 L.train levels25 Ω drive23 u l σ L.b w (2 * mass 1 amplitude20 + 1/32))
      ↔ Strip36 L S levels25 σ :=
  h.wiener_iff36 hp hs levels25 Ω hσ (small 1 cross_example24.1).1
    (small 1 cross_example24.1).2.2 hw

theorem drive36_physical (h : Mesh34 L S) (hp : 0 < σ) (hs : σ < ρ) (hσ : σ ≤ 1)
    (Ω : Frequency 2) (hw : Window24 (u,l)) (j : Fin 2) :
    Physical36 L.train levels25 Ω drive23 u l σ j ↔ Strip36 L S levels25 σ := by
  refine ⟨h.necessary36 hp hs,fun H => ?_⟩
  obtain ⟨_,hz,g⟩ := (drive36_iff h hp hs hσ Ω hw).mpr H
  exact g.physical36 hz j

theorem drive36_sample (hle : ρ ≤ 1) (h : Mesh34 L S) (Ω : Frequency 2)
    (hw : Window24 (u,l)) (j : Fin 2) (hd : Dense D) :
    Sample36 L.train levels25 Ω drive23 u l ρ j D ↔ Interior36 L S levels25 := by
  refine ⟨fun H => H.interior h hd,fun H => sample36_of_physical L.pos (fun σ hp hs => ?_)⟩
  exact (drive36_physical h hp hs (hs.le.trans hle) Ω hw j).mpr (H σ hp hs)

theorem result35_needs36 (h : Mesh34 L S) (g : Result35 L Ω ν Ψ Z v) :
    Interior36 L S levels25 := by
  intro σ hp hs
  obtain ⟨_,hz,G⟩ := g.2.2.2.2 σ hp hs 0 0 window24_zero
  exact h.needs36 hp hs hz G

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMReverse.Dynamics -/
section

/-! The real dynamics only need Regular28. The stronger analytic conclusion
has an exact all-interior criterion, with no finite-rank assumption. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {ρ σ : ℝ} {L : Layers32 2 ρ} {S : Mesh29} {Ω ν : Frequency 2}
  {K : Set (Frequency 2 × ℝ)} {Ψ : Flows24 2} {Z : Chart24 2} {v u l : ℝ}

def Family36 (Ω ν : Frequency 2) (Ψ : Flows24 2) (Z : Chart24 2) (v : ℝ) : Prop :=
  ∀ ρ : ℝ, ρ ≤ 1/2 → ∀ L : Layers32 2 ρ,
    Regular28 L.train levels25 Ω → Outcome31 L.train Ω ν Ψ Z v ρ

def Shared36 (Ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) : Prop :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ v : ℝ) (Z : Chart24 2),
    Dynamics24 Ω levels25 drive23 Ψ ∧ (Ω,v) ∈ K ∧ 0 < δ ∧ Free18 (Fin.append ν Ω) δ 6 ∧
    Family36 Ω ν Ψ Z v

theorem Witness24.shared36 (H : Witness24 Ω K) : Shared36 Ω K := by
  obtain ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,ht⟩ := H
  refine ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,fun ρ hle L ha => ?_⟩
  let T := L.train
  have hh := L.frame.hol
  have hb : Train26.SameBase Ψ Ω := fun p => (hΨ.flow p).base
  refine ⟨hh.1,hh.2,ha.domain,domain28_inv ha.1.some ha.2.some,
    hΨ.ordered28 drive_cont27 ha.1.some,T.time_uniform hΨ,fun h hx => ?_⟩
  obtain ⟨hc,hA,hy⟩ := ht h hx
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

theorem Family36.result (f : Family36 Ω ν Ψ Z v) (hle : ρ ≤ 1/2) (h : Mesh34 L S) :
    Result35 L Ω ν Ψ Z v ↔ Interior36 L S levels25 := by
  refine ⟨result35_needs36 h,fun H => ?_⟩
  have hp := half_pos L.pos
  have hs := half_lt_self L.pos
  have ha := h.regular36 (H _ hp hs) Ω hp hs
  refine ⟨f ρ hle L ha,L.finite,L.frame.jets.1,L.frame.jets.2,?_⟩
  intro σ hp hs u l hw
  exact (drive36_iff h hp hs (by linarith) Ω hw).mpr (H σ hp hs)

theorem Family36.dense {D : Set (Frequency 2)} (f : Family36 Ω ν Ψ Z v)
    (hle : ρ ≤ 1/2) (h : Mesh34 L S) (hd : Dense D)
    (Ω' : Frequency 2) (hw : Window24 (u,l)) (j : Fin 2) :
    Result35 L Ω ν Ψ Z v ↔ Sample36 L.train levels25 Ω' drive23 u l ρ j D :=
  (f.result hle h).trans (drive36_sample (by linarith : ρ ≤ 1) h Ω' hw j hd).symm

theorem Family36.single (f : Family36 Ω ν Ψ Z v)
    (hle : ρ ≤ 1/2) (h : Mesh34 L S) (Ω' : Frequency 2) (hw : Window24 (u,l)) (j : Fin 2) :
    Result35 L Ω ν Ψ Z v ↔
      ∀ σ : ℝ, 0 < σ → σ < ρ → Physical36 L.train levels25 Ω' drive23 u l σ j := by
  rw [f.result hle h]
  exact forall_congr' fun σ => forall_congr' fun hp => forall_congr' fun hs =>
    (drive36_physical h hp hs (by linarith) Ω' hw j).symm

theorem Family36.previous (f : Family36 Ω ν Ψ Z v) : Family35 Ω ν Ψ Z v :=
  fun _ hle _ _ _ _ h H => (f.result hle h).mpr H.inner36

theorem countable36 :
    ∃ D : Set (Frequency 2), D.Countable ∧ Dense D ∧
      ∀ Ω ν Ψ Z v, Family36 Ω ν Ψ Z v → ∀ ρ : ℝ, ρ ≤ 1/2 →
      ∀ (L : Layers32 2 ρ) (S : Mesh29), Mesh34 L S →
        (Result35 L Ω ν Ψ Z v ↔ Sample36 L.train levels25 0 drive23 0 0 ρ 0 D) := by
  obtain ⟨D,hc,hd⟩ := TopologicalSpace.exists_countable_dense (Frequency 2)
  exact ⟨D,hc,hd,fun _ _ _ _ _ f _ hle _ _ h => f.dense hle h hd 0 window24_zero 0⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMReverse.Radius -/
section

/-! The same physical operators allow phase budgets wider than the
threshold. This lets us test the critical width itself on an open strip. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ R σ : ℝ} {L : Layers32 d ρ} {S : Mesh29}
  {Ω : Frequency d} {P : Point d → HS} {u l : ℝ} {a : ℕ → ℝ} {j : Fin 2}

theorem physical36_congr {T T' : Train26 d} (he : T.link = T'.link) :
    Physical36 T a Ω P u l σ j ↔ Physical36 T' a Ω P u l σ j := by
  have ht (n : ℕ) : T.steps n = T'.steps n := by
    induction n with
    | zero => rfl
    | succ i ih => rw [Train26.steps,Train26.steps,he,ih]
  simp only [Physical36,ht]

theorem Layers32.real36 (hr : Regular28 L.train a Ω)
    (P : Point d → HS) (u l : ℝ) (b : Frequency d) (j : Fin 2) :
    Prefix35 L.train a Ω P u l b j := by
  obtain ⟨⟨H⟩,_⟩ := hr
  let B := boundedPart25 P (blocks25 u l) b j
  exact ⟨_,_,(H.prefix_uniform B).tendsto_at (base25 b),
    fun n y k => prefix_split28 H.C H.defect P (blocks25 u l) n b j y k⟩

namespace TwoAngles
variable {Ω : Frequency 2} {P : Point 2 → HS}

def wide36 (hρ : 0 < ρ) (hR : 0 < R) : Layers32 2 (ρ+R) where
  mask := (borderLayers36 hρ hR).mask
  signal := (borderLayers36 hρ hR).signal
  pos := add_pos hρ hR
  good n := oneMode36_good ρ (amp31 1 R) n (ρ+R)
  summable := by
    refine Summable.congr (oneMode36_total ρ (u:=fun _ => (1:ℝ)) (fun _ => by simp)) ?_
    intro n
    change (oneMode36 ρ (fun _ => 1) n).cost ρ = (oneMode36 ρ (amp31 1 R) n).cost (ρ+R)
    rw [oneMode36_cost,oneMode36_cost,stripWeight,stripWeight,amp31,one_mul,
      Real.abs_exp,← Real.exp_add,tower31_length,abs_one,one_mul]
    congr 2
    ring

theorem wide36_sum (hρ : 0 < ρ) (hR : 0 < R) :
    Summable fun n => ((borderLayers36 hρ hR).signal n).cost (ρ+R) := (wide36 hρ hR).summable

theorem wide36_mesh (hρ : 0 < ρ) (hR : 0 < R) :
    Mesh34 (wide36 hρ hR) (borderMesh36 ρ) := ⟨fun _ => rfl⟩

theorem border36_needs (hρ : 0 < ρ) (hR : 0 < R)
    (H : Physical36 (borderLayers36 hρ hR).train levels25 Ω P u l σ j) :
    σ < R := by
  by_contra! hh
  have he : (borderLayers36 hρ hR).train.link = (wide36 hρ hR).train.link := rfl
  have h := (wide36_mesh hρ hR).necessary36 hR (lt_add_of_pos_left _ hρ)
    ((physical36_congr he).mp (physical36_mono H hh))
  exact (lt_irrefl R) ((border36_iff hρ hR hR).mp h)

theorem border36_exact (hρ : 0 < ρ) (hR : 0 < R) (hp : 0 < σ) (Ω : Frequency 2)
    (hw : Window24 (u,l)) (j : Fin 2) :
    Physical36 (borderLayers36 hρ hR).train levels25 Ω drive23 u l σ j ↔ σ < R := by
  refine ⟨border36_needs hρ hR,fun hs => ?_⟩
  have he : (borderLayers36 hρ hR).train.link = (wide36 hρ hR).train.link := rfl
  have hx : Strip36 (wide36 hρ hR) (borderMesh36 ρ) levels25 σ :=
    (border36_iff hρ hR hp).mpr hs
  obtain ⟨_,hz,g⟩ := (wide36_mesh hρ hR).wiener36 hx Ω hp
    (hs.trans (lt_add_of_pos_left _ hρ)) le_rfl (small σ cross_example24.1).1
      (small σ cross_example24.1).2.2 hw
  exact (physical36_congr he).mpr (g.physical36 hz j)

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMReverse.Main -/
section

/-! Interior characterization and two strict separations on a common parameter set. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

variable {ρ σ R : ℝ} {Ω ν : Frequency 2} {Ψ : Flows24 2} {Z : Chart24 2} {v : ℝ}

theorem Family36.radius (f : Family36 Ω ν Ψ Z v) (hρ : 0 < ρ)
    (hR : 0 < R) (hle : ρ ≤ 1/2) :
    Result35 (borderLayers36 hρ hR) Ω ν Ψ Z v ↔ ρ ≤ R := by
  rw [f.result hle (border36_mesh hρ hR)]
  constructor
  · intro H
    by_contra! h
    exact (lt_irrefl R) ((border36_iff hρ hR hR).mp (H R hR h))
  exact fun h σ hp hs => (border36_iff hρ hR hp).mpr (hs.trans_le h)

theorem Family36.endpoint (f : Family36 Ω ν Ψ Z v) (hρ : 0 < ρ) (hle : ρ ≤ 1/2) :
    let L := borderLayers36 hρ hρ
    Result35 L Ω ν Ψ Z v ∧
    LinearIndependent ℂ (fun n => fun b : Frequency 2 => (value33 L (base25 b) n : ℂ)) ∧
    (¬∃ w B, Cancel35 L (borderMesh36 ρ) levels25 w B) ∧
    (∀ T, ¬Reconstruct35 L T) ∧
    (∀ Ω' P u l j, ¬Physical36 L.train levels25 Ω' P u l ρ j) := by
  have hn : ¬∃ w B, Cancel35 (borderLayers36 hρ hρ) (borderMesh36 ρ) levels25 w B := by
    rintro ⟨w,B,H⟩
    exact (lt_irrefl ρ) ((border36_iff hρ hρ hρ).mp ⟨w,B,H.tail,H.zero,H.bound,H.nn⟩)
  exact ⟨(f.radius hρ hρ hle).mpr le_rfl,border36_independent hρ hρ,hn,
    fun _ H => hn (H.cancel ((border36_mesh hρ hρ).of_regular35 0 (border36_regular hρ hρ Ω))),
    fun _ _ _ _ _ H => (lt_irrefl ρ) (border36_needs hρ hρ H)⟩

theorem realOnly36_unbounded (hρ : 0 < ρ) (hp : 0 < σ) (Ω : Frequency 2)
    (P : Point 2 → HS) (u l : ℝ) (j : Fin 2) :
    ¬Bounded36 (realOnly36 hρ).train levels25 Ω P u l σ j := by
  rintro ⟨W,K,hd,he,hb⟩
  let t := min σ (ρ/2)
  have ht : 0 < t := lt_min hp (half_pos hρ)
  have htρ : t < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hs : t ≤ σ := min_le_left _ _
  have hw : Bounded36 (realOnly36 hρ).train levels25 Ω P u l t j :=
    ⟨W,K,fun n => (hd n).mono (fun _ h => mem_larger h hs),he,
      fun n z h => hb n z (mem_larger h hs)⟩
  exact realOnly36_fails hρ (half_pos ht) ((realOnly36_mesh hρ).fromDense36
    (half_pos ht) (half_lt_self ht) htρ hw dense_univ
    (fun x _ => Layers32.real36 (realOnly36_regular hρ Ω) P u l x j))

theorem Family36.separation (f : Family36 Ω ν Ψ Z v) (hρ : 0 < ρ) (hle : ρ ≤ 1/2) :
    let L := realOnly36 hρ
    Outcome31 L.train Ω ν Ψ Z v ρ ∧ ¬Result35 L Ω ν Ψ Z v ∧
    LinearIndependent ℂ (fun n => fun b : Frequency 2 => (value33 L (base25 b) n : ℂ)) ∧
    (∀ Ω' P u l b j, Prefix35 L.train levels25 Ω' P u l b j) ∧
    (∀ σ : ℝ, 0 < σ → ∀ Ω' P u l j, ¬Bounded36 L.train levels25 Ω' P u l σ j) := by
  exact ⟨f ρ hle _ (realOnly36_regular hρ Ω),fun G => realOnly36_fails hρ (half_pos hρ)
    (result35_needs36 (realOnly36_mesh hρ) G _ (half_pos hρ) (half_lt_self hρ)),
    realOnly36_independent hρ,fun Ω' => Layers32.real36 (realOnly36_regular hρ Ω'),
    fun _ hp => realOnly36_unbounded hρ hp⟩

def Complete36 (Ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) : Prop :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (γ v : ℝ) (Z : Chart24 2),
    Dynamics24 Ω levels25 drive23 Ψ ∧ (Ω,v) ∈ K ∧ 0 < γ ∧ Free18 (Fin.append ν Ω) γ 6 ∧
    Family36 Ω ν Ψ Z v ∧
    ∀ ρ : ℝ, ρ ≤ 1/2 → ∀ (L : Layers32 2 ρ) (S : Mesh29), Mesh34 L S →
      (Result35 L Ω ν Ψ Z v ↔ Interior36 L S levels25) ∧
      (∀ D, Dense D →
        (Result35 L Ω ν Ψ Z v ↔ Sample36 L.train levels25 0 drive23 0 0 ρ 0 D))

theorem Shared36.complete {K : Set (Frequency 2 × ℝ)} (H : Shared36 Ω K) :
    Complete36 Ω K := by
  obtain ⟨Ψ,ν,γ,v,Z,hΨ,hu,hd,hf,f⟩ := H
  exact ⟨Ψ,ν,γ,v,Z,hΨ,hu,hd,hf,f,fun _ hle _ _ h =>
    ⟨f.result hle h,fun _ hD => f.dense hle h hD 0 window24_zero 0⟩⟩

theorem reverse_example36 :
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss26 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ Ω ∈ S, Ordered28 Ω sizes20 (forcing amplitude20) repeats18 (G Ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Complete31 Ω K ∧ Complete32 Ω K ∧ Complete33 Ω K ∧ Complete34 Ω K ∧ Complete35 Ω K ∧ Complete36 Ω K := by
  obtain ⟨_,_,_,_,_,S,hS,_,G,J,K,hR,hL,h⟩ := cross_example24
  refine ⟨S,hS,G,J,K,hR,hL.wave.limit,fun Ω hw => ?_⟩
  obtain ⟨hb,ht⟩ := h Ω hw
  exact ⟨hb.ordered28 (by norm_num) drive_cont27,ht.shared31.complete,ht.shared32.complete,ht.shared33.complete,
    ht.shared34.complete,ht.shared35.complete,ht.shared36.complete⟩

end KAMDrift.MatrixNF.TwoAngles

end
end
