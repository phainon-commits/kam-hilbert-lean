import Fourier32

/- KAMSeries.Harmonic -/
section

/-! One summand of a real Fourier phase. A shift of π/2 gives cosine, and
a zero mode includes arbitrary constants. The shift is real, hence does
not affect the strip weight, even when the shifts are unbounded. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
open scoped ContDiff
variable {d : ℕ}

structure Signal32 (d : ℕ) where
  k : ℕ → Mode d
  u : ℕ → ℝ
  shift : ℕ → ℝ

namespace Signal32
variable (S : Signal32 d) (i : ℕ)

def circle (p : Ang25 d) : Circle := char31 (S.k i) p * Circle.exp (S.shift i)

def arg (z : Point d) : ℂ := (∑ j, (S.k i j : ℂ) * z j) + S.shift i

def wave (p : Ang25 d) : ℝ := S.u i * (S.circle i p : ℂ).im

def speed (ν : Frequency d) (p : Ang25 d) : ℝ :=
  S.u i * mode (S.k i) ν * (S.circle i p : ℂ).re

def cwave (z : Point d) : ℂ := (S.u i : ℂ) * Complex.sin (S.arg i z)

def cspeed (ν : Frequency d) (z : Point d) : ℂ :=
  ((S.u i * mode (S.k i) ν : ℝ) : ℂ) * Complex.cos (S.arg i z)

theorem circle_cont : Continuous (S.circle i) :=
  (char31_cont _).mul continuous_const

theorem wave_cont : Continuous (S.wave i) :=
  continuous_const.mul (Complex.continuous_im.comp (S.circle_cont i).subtype_val)

theorem speed_cont (ν : Frequency d) : Continuous (S.speed i ν) :=
  continuous_const.mul (Complex.continuous_re.comp (S.circle_cont i).subtype_val)

theorem circle_base (b : Frequency d) :
    S.circle i (base25 b) = Circle.exp (mode (S.k i) b + S.shift i) := by
  rw [circle,char31_base,Circle.exp_add]

theorem wave_base (b : Frequency d) :
    S.wave i (base25 b) = S.u i * Real.sin (mode (S.k i) b + S.shift i) := by
  rw [wave,circle_base,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]

theorem speed_base (ν b : Frequency d) :
    S.speed i ν (base25 b) =
      S.u i * mode (S.k i) ν * Real.cos (mode (S.k i) b + S.shift i) := by
  rw [speed,circle_base,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]

theorem arg_lift (b : Frequency d) :
    S.arg i (lift b) = ((mode (S.k i) b + S.shift i : ℝ) : ℂ) := by
  simp only [arg,mode,lift,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_intCast]

theorem cwave_lift (b : Frequency d) :
    S.cwave i (lift b) = (S.wave i (base25 b) : ℂ) := by
  rw [cwave,arg_lift,wave_base,Complex.ofReal_mul,Complex.ofReal_sin]

theorem cspeed_lift (ν b : Frequency d) :
    S.cspeed i ν (lift b) = (S.speed i ν (base25 b) : ℂ) := by
  simp only [cspeed,arg_lift,speed_base,Complex.ofReal_mul,Complex.ofReal_cos]

theorem wave_deriv (ν b : Frequency d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => S.wave i (base25 (b+s • ν)))
      (S.speed i ν (base25 (b+t • ν))) t := by
  simp only [wave_base,speed_base]
  convert! ((mode31_deriv (S.k i) ν b t).add_const (S.shift i)).sin.const_mul (S.u i) using 1
  ring

theorem wave_le (p : Ang25 d) : ‖S.wave i p‖ ≤ |S.u i| := by
  rw [Real.norm_eq_abs,wave,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((Complex.abs_im_le_norm _).trans (Circle.norm_coe _).le)

theorem speed_le (ν : Frequency d) (p : Ang25 d) :
    ‖S.speed i ν p‖ ≤ |S.u i| * length₁ (S.k i) * ‖ν‖ := by
  have hm : |mode (S.k i) ν| ≤ length₁ (S.k i) * ‖ν‖ := by
    simpa [mode] using mode_sub_le (S.k i) ν 0
  rw [Real.norm_eq_abs,speed,abs_mul,abs_mul,mul_assoc |S.u i| (length₁ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
  exact mul_le_of_le_one_right (by positivity)
    ((Complex.abs_re_le_norm _).trans (Circle.norm_coe _).le)

theorem cwave_smooth : ContDiff ℂ ∞ (S.cwave i) := by
  unfold cwave arg
  fun_prop

theorem cspeed_smooth (ν : Frequency d) : ContDiff ℂ ∞ (S.cspeed i ν) := by
  unfold cspeed arg
  fun_prop

variable {ρ : ℝ} {z : Point d}

theorem arg_bound (hz : z ∈ strip d ρ) : |(S.arg i z).im| ≤ ρ * length₁ (S.k i) := by
  rw [arg,Complex.add_im,Complex.ofReal_im,add_zero]
  exact arg31_im (S.k i) hz

theorem sin_bound (hz : z ∈ strip d ρ) : ‖Complex.sin (S.arg i z)‖ ≤ stripWeight ρ (S.k i) := by
  have h := S.arg_bound i hz
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_two]
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((norm_sub_le _ _).trans ?_)
  rw [Complex.norm_exp,Complex.norm_exp,Complex.mul_I_re,Complex.mul_I_re,
    Complex.neg_im,neg_neg,mul_two,stripWeight]
  exact add_le_add (Real.exp_le_exp.mpr ((le_abs_self _).trans h))
    (Real.exp_le_exp.mpr ((neg_le_abs _).trans h))

theorem cos_bound (hz : z ∈ strip d ρ) : ‖Complex.cos (S.arg i z)‖ ≤ stripWeight ρ (S.k i) := by
  have h := S.arg_bound i hz
  rw [Complex.cos,norm_div,Complex.norm_two]
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((norm_add_le _ _).trans ?_)
  rw [Complex.norm_exp,Complex.norm_exp,Complex.mul_I_re,Complex.mul_I_re,
    Complex.neg_im,neg_neg,mul_two,stripWeight]
  exact add_le_add (Real.exp_le_exp.mpr ((neg_le_abs _).trans h))
    (Real.exp_le_exp.mpr ((le_abs_self _).trans h))

theorem cwave_le (hz : z ∈ strip d ρ) :
    ‖S.cwave i z‖ ≤ |S.u i| * stripWeight ρ (S.k i) := by
  rw [cwave,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (S.sin_bound i hz) (abs_nonneg _)

theorem cspeed_le (ν : Frequency d) (hz : z ∈ strip d ρ) :
    ‖S.cspeed i ν z‖ ≤ |S.u i| * stripWeight ρ (S.k i) * length₁ (S.k i) * ‖ν‖ := by
  have hm : |mode (S.k i) ν| ≤ length₁ (S.k i) * ‖ν‖ := by
    simpa [mode] using mode_sub_le (S.k i) ν 0
  rw [cspeed,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hm (abs_nonneg (S.u i))) (S.cos_bound i hz)
    (norm_nonneg _) (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hm))).trans_eq ?_
  ring

end Signal32
end KAMDrift.MatrixNF

end
end

/- KAMSeries.Signal -/
section

/-! A full countable Fourier series in each layer. The hypothesis only uses
one weighted Wiener sum. A smaller strip pays for the first derivative. -/
noncomputable section
namespace KAMDrift.MatrixNF.Signal32
open KAMGeneral.Band KAMGeneral.Divisor
variable {d : ℕ} (S : Signal32 d)

def cost (ρ : ℝ) : ℝ := ∑' i, |S.u i| * stripWeight ρ (S.k i)

def Good (ρ : ℝ) : Prop := Weighted31 ρ S.k S.u

def val (p : Ang25 d) : ℝ := ∑' i, S.wave i p

def rate (ω : Frequency d) (p : Ang25 d) : ℝ := ∑' i, S.speed i ω p

def ext (z : Point d) : ℂ := ∑' i, S.cwave i z

def vel (ω : Frequency d) (z : Point d) : ℂ := ∑' i, S.cspeed i ω z

theorem cost_nonneg (ρ : ℝ) : 0 ≤ S.cost ρ :=
  tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

theorem cost_zero : S.cost 0 = ∑' i, |S.u i| := by
  simp only [cost,stripWeight,zero_mul,Real.exp_zero,mul_one]

theorem ext_lift (b : Frequency d) : S.ext (lift b) = (S.val (base25 b) : ℂ) := by
  rw [ext,val,Complex.ofReal_tsum]
  exact tsum_congr fun i => S.cwave_lift i b

theorem vel_lift (ω b : Frequency d) :
    S.vel ω (lift b) = (S.rate ω (base25 b) : ℂ) := by
  rw [vel,rate,Complex.ofReal_tsum]
  exact tsum_congr fun i => S.cspeed_lift i ω b

theorem majorize {E : Type} [NormedAddCommGroup E] {f : ℕ → E} {b : ℕ → ℝ}
    (hs : Summable b) (hb : ∀ i, ‖f i‖ ≤ b i) :
    ‖∑' i, f i‖ ≤ ∑' i, b i := by
  exact tsum_of_norm_bounded hs.hasSum hb

variable {S} {ρ σ : ℝ}

theorem Good.weighted (h : S.Good ρ) : Weighted31 ρ S.k S.u := h

theorem Good.mono (h : S.Good ρ) (h' : σ ≤ ρ) : S.Good σ :=
  h.weighted.mono h'

theorem Good.cost_mono (h : S.Good ρ) (h' : σ ≤ ρ) : S.cost σ ≤ S.cost ρ :=
  (h.mono h').weighted.summable.tsum_le_tsum (fun i =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h' (length31_nonneg (S.k i)))) (abs_nonneg _))
    h.weighted.summable

theorem Good.moment (h : S.Good ρ) (hs : σ < ρ) (ω : Frequency d) :
    Summable (fun i => |S.u i| * stripWeight σ (S.k i) * length₁ (S.k i) * ‖ω‖) ∧
    (∑' i, |S.u i| * stripWeight σ (S.k i) * length₁ (S.k i) * ‖ω‖)
      ≤ S.cost ρ * ‖ω‖ / (ρ-σ) := by
  have hm := h.weighted.moment hs 1
  simp only [pow_one,Nat.factorial_one,Nat.cast_one] at hm
  refine ⟨hm.1.mul_right _,?_⟩
  rw [tsum_mul_right]
  refine (mul_le_mul_of_nonneg_right hm.2 (norm_nonneg ω)).trans_eq ?_
  unfold cost
  ring

theorem Good.real_moment (h : S.Good ρ) (hρ : 0 < ρ) (ω : Frequency d) :
    Summable (fun i => |S.u i| * length₁ (S.k i) * ‖ω‖) ∧
    (∑' i, |S.u i| * length₁ (S.k i) * ‖ω‖) ≤ S.cost ρ * ‖ω‖ / ρ := by
  simpa only [stripWeight,zero_mul,Real.exp_zero,mul_one,sub_zero] using h.moment hρ ω

theorem Good.val_cont (h : S.Good ρ) (hρ : 0 < ρ) : Continuous S.val :=
  continuous_tsum S.wave_cont (h.weighted.plain hρ.le) S.wave_le

theorem Good.rate_cont (h : S.Good ρ) (hρ : 0 < ρ) (ω : Frequency d) :
    Continuous (S.rate ω) :=
  continuous_tsum (fun i => S.speed_cont i ω) (h.real_moment hρ ω).1 (fun i => S.speed_le i ω)

theorem Good.val_le (h : S.Good ρ) (hρ : 0 < ρ) (p : Ang25 d) :
    |S.val p| ≤ S.cost ρ := by
  rw [← Real.norm_eq_abs]
  refine le_trans ?_ (h.cost_mono hρ.le)
  rw [cost_zero]
  exact majorize (h.weighted.plain hρ.le) (fun i => S.wave_le i p)

theorem Good.rate_le (h : S.Good ρ) (hρ : 0 < ρ) (ω : Frequency d) (p : Ang25 d) :
    |S.rate ω p| ≤ S.cost ρ * ‖ω‖ / ρ := by
  rw [← Real.norm_eq_abs]
  have hm := h.real_moment hρ ω
  exact (majorize hm.1 (fun i => S.speed_le i ω p)).trans hm.2

theorem Good.wave_sum (h : S.Good ρ) (hρ : 0 < ρ) (p : Ang25 d) :
    Summable (fun i => S.wave i p) :=
  Summable.of_norm_bounded (h.weighted.plain hρ.le) fun i => S.wave_le i p

theorem Good.speed_sum (h : S.Good ρ) (hρ : 0 < ρ) (ω : Frequency d) (p : Ang25 d) :
    Summable (fun i => S.speed i ω p) :=
  Summable.of_norm_bounded (h.real_moment hρ ω).1 fun i => S.speed_le i ω p

theorem Good.deriv (h : S.Good ρ) (hρ : 0 < ρ) (ω b : Frequency d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => S.val (base25 (b+s • ω)))
      (S.rate ω (base25 (b+t • ω))) t :=
  hasDerivAt_tsum
    (g := fun i (s : ℝ) => S.wave i (base25 (b+s • ω)))
    (g' := fun i (s : ℝ) => S.speed i ω (base25 (b+s • ω)))
    (y₀ := t) (h.real_moment hρ ω).1 (fun i => S.wave_deriv i ω b)
    (fun i _ => S.speed_le i ω _) (h.wave_sum hρ _) t

end KAMDrift.MatrixNF.Signal32

end
end

/- KAMSeries.Scalar -/
section

/-! Normal convergence and the complex extension of the angular velocity.
The sum and its velocity have consistent real traces. -/
noncomputable section
namespace KAMDrift.MatrixNF.Signal32
open KAMGeneral.Band KAMGeneral.Divisor Filter Topology
open scoped ContDiff
variable {d : ℕ} {ρ σ : ℝ} {S : Signal32 d} {z : Point d}

theorem smooth_tsum {f : ℕ → Point d → ℂ} {v : ℕ → ℝ}
    (hs : Summable v) (hf : ∀ i, ContDiff ℂ ∞ (f i))
    (hb : ∀ i z, z ∈ strip d ρ → ‖f i z‖ ≤ v i) :
    ContDiffOn ℂ ∞ (fun z => ∑' i, f i z) (strip d ρ) := by
  refine KAMGeneral.Ten.hol_limit (strip_open d ρ) ?_ (tendstoUniformlyOn_tsum_nat hs hb)
  intro n
  exact (ContDiff.sum (s := Finset.range n) fun i _ => hf i).contDiffOn

theorem Good.ext_le (h : S.Good ρ) (hz : z ∈ strip d ρ) :
    ‖S.ext z‖ ≤ S.cost ρ :=
  majorize h.weighted.summable (fun i => S.cwave_le i hz)

theorem Good.vel_le (h : S.Good ρ) (hs : σ < ρ) (ν : Frequency d)
    (hz : z ∈ strip d σ) : ‖S.vel ν z‖ ≤ S.cost ρ * ‖ν‖ / (ρ-σ) := by
  have hm := h.moment hs ν
  exact (majorize hm.1 (fun i => S.cspeed_le i ν hz)).trans hm.2

theorem Good.ext_smooth (h : S.Good ρ) :
    ContDiffOn ℂ ∞ S.ext (strip d ρ) :=
  smooth_tsum h.weighted.summable S.cwave_smooth (fun i _ hz => S.cwave_le i hz)

theorem Good.vel_smooth (h : S.Good ρ) (hs : σ < ρ) (ν : Frequency d) :
    ContDiffOn ℂ ∞ (S.vel ν) (strip d σ) :=
  smooth_tsum (h.moment hs ν).1 (fun i => S.cspeed_smooth i ν)
    (fun i _ hz => S.cspeed_le i ν hz)

theorem Good.ext_diff (h : S.Good ρ) :
    DifferentiableOn ℂ S.ext (strip d ρ) :=
  h.ext_smooth.differentiableOn (by simp)

theorem Good.vel_diff (h : S.Good ρ) (hs : σ < ρ) (ν : Frequency d) :
    DifferentiableOn ℂ (S.vel ν) (strip d σ) :=
  (h.vel_smooth hs ν).differentiableOn (by simp)

end KAMDrift.MatrixNF.Signal32

end
end

/- KAMSeries.Packet -/
section

/-! Every layer can already contain the whole unbounded mixed ladder.
Its weighted cost is a geometric sum, independently of the shifts. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor Filter Topology
variable {r R ρ : ℝ}

def packet32 (r R : ℝ) (δ : ℕ → ℝ) : Signal32 2 := ⟨tower31, amp31 r R, δ⟩

def factor32 (ρ R : ℝ) := Real.exp (2 * (ρ-R)) / (1 - Real.exp (ρ-R))

theorem packet32_iff (hr : r ≠ 0) (δ : ℕ → ℝ) :
    (packet32 r R δ).Good ρ ↔ ρ < R :=
  amp31_iff hr

theorem packet32_good (r : ℝ) (h : ρ < R) (δ : ℕ → ℝ) :
    (packet32 r R δ).Good ρ :=
  amp31_weighted r h

theorem factor32_pos (h : ρ < R) : 0 < factor32 ρ R :=
  div_pos (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr h)))

theorem packet32_cost (r : ℝ) (h : ρ < R) (δ : ℕ → ℝ) :
    (packet32 r R δ).cost ρ = |r| * factor32 ρ R := by
  have he (n : ℕ) : |amp31 r R n| * stripWeight ρ (tower31 n) =
      |r| * (Real.exp (2 * (ρ-R)) * Real.exp (ρ-R) ^ n) := by
    rw [amp31_weight,← Real.exp_nat_mul,← Real.exp_add]
    push_cast
    ring_nf
  simp only [Signal32.cost,packet32,he]
  rw [tsum_mul_left,tsum_mul_left,tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (sub_neg.mpr h)),factor32,div_eq_mul_inv]

theorem packet32_active (hr : r ≠ 0) (R : ℝ) (δ : ℕ → ℝ) :
    let S := packet32 r R δ
    Function.Injective S.k ∧ Tendsto (fun i => length₁ (S.k i)) atTop atTop ∧
      ∀ i, S.u i ≠ 0 ∧ 0 < S.k i 0 ∧ S.k i 1 < 0 :=
  ⟨tower31_injective,tower31_unbounded,fun i => ⟨amp31_ne hr R i,tower31_mixed i⟩⟩

theorem packet32_origin (r R : ℝ) :
    (packet32 r R 0).val (base25 0) = 0 := by
  simp [Signal32.val,Signal32.wave_base,packet32,mode]

theorem packet32_crest (hr : 0 ≤ r) (hR : 0 < R) :
    (packet32 r R 0).val (base25 ![0,-(Real.pi/2)]) = r * factor32 0 R := by
  rw [← abs_of_nonneg hr,← packet32_cost r hR 0,Signal32.cost_zero,Signal32.val]
  refine tsum_congr fun i => ?_
  rw [Signal32.wave_base]
  simp [packet32,tower31_mode,amp31,abs_of_nonneg hr]

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMSeries.Power -/
section

/-! Both indices in the interactive example range over all natural numbers.
The estimate accounts for every shift and keeps the weighted summability
hypothesis explicit, so a divergent scalar tsum cannot masquerade as zero. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
variable {r R ρ p : ℝ}

def packetPower32 (r R p : ℝ) (δ : ℕ → ℕ → ℝ) (n : ℕ) :=
  packet32 (plainAmp28 r p n) R (δ n)

theorem packetPower32_good (hr : r ≠ 0) (p : ℝ) (δ : ℕ → ℕ → ℝ) :
    (∀ n, (packetPower32 r R p δ n).Good ρ) ↔ ρ < R := by
  refine ⟨fun h => ?_,fun h n => packet32_good _ h _⟩
  have hn : plainAmp28 r p 0 ≠ 0 := by
    unfold plainAmp28
    exact div_ne_zero hr (by positivity)
  exact (packet32_iff hn (δ 0)).mp (h 0)

theorem packetPower32_sum (hr : r ≠ 0) (h : ρ < R) (p : ℝ) (δ : ℕ → ℕ → ℝ) :
    (Summable fun n => (packetPower32 r R p δ n).cost ρ) ↔ 1 < p := by
  have he : (fun n => (packetPower32 r R p δ n).cost ρ) =
      fun n => |plainAmp28 r p n| * factor32 ρ R :=
    funext fun _ => packet32_cost _ h _
  rw [he,summable_mul_right_iff (factor32_pos h).ne',plainAmp28_sum_iff hr]

theorem packetPower32_moment (hr : r ≠ 0) (h : ρ < R) (p : ℝ) (δ : ℕ → ℕ → ℝ) (k : ℕ) :
    (Summable fun n => (highGap27 n * (packetPower32 r R p δ n).cost ρ)^k) ↔
      1 < (p-3)*(k:ℝ) := by
  have he : (fun n => (highGap27 n * (packetPower32 r R p δ n).cost ρ)^k) =
      fun n => (highGap27 n * |plainAmp28 r p n|)^k * factor32 ρ R ^ k := by
    funext n
    rw [packetPower32,packet32_cost _ h,← mul_assoc,mul_pow]
  rw [he,summable_mul_right_iff (pow_ne_zero k (factor32_pos h).ne'),
    plainAmp28_weighted_pow hr]

theorem packetPower32_iff (hr : r ≠ 0) (δ : ℕ → ℕ → ℝ) :
    ((∀ n, (packetPower32 r R p δ n).Good ρ) ∧
      (Summable fun n => (packetPower32 r R p δ n).cost ρ) ∧
      Summable (fun n => highGap27 n * (packetPower32 r R p δ n).cost ρ)) ↔
      ρ < R ∧ 4 < p := by
  rw [packetPower32_good hr]
  by_cases h : ρ < R
  · have hg := packetPower32_moment hr h p δ 1
    simp only [pow_one,Nat.cast_one,mul_one] at hg
    rw [packetPower32_sum hr h,hg]
    constructor
    · rintro ⟨_,_,hp⟩
      exact ⟨h,by linarith⟩
    rintro ⟨_,hp⟩
    exact ⟨h,by linarith,by linarith⟩
  simp only [h,false_and]

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMSeries.Frame -/
section

/-! A reciprocal pair of scalar factors for each link. Both complex extensions
are required only on the indicated strip. The budget bounds their exponential
sizes before multiplication, so the full product has a single exponential. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology KAMGeneral.Band KAMGeneral.Divisor
open scoped ContDiff
variable {d : ℕ}

structure Frame32 (T : Train26 d) (ρ : ℝ) (F G : ℕ → Point d → ℂ)
    (b : ℕ → ℝ) : Prop where
  pos : 0 < ρ
  nonneg : ∀ n, 0 ≤ b n
  summable : Summable b
  forward : ∀ n, ContDiffOn ℂ ∞ (F n) (strip d ρ)
  backward : ∀ n, ContDiffOn ℂ ∞ (G n) (strip d ρ)
  real : ∀ n x, F n (lift x) = ((T.link n).phase.val (base25 x) : ℂ)
  inv : ∀ n z, z ∈ strip d ρ → F n z * G n z = 1
  left : ∀ n z, z ∈ strip d ρ → ‖F n z - 1‖ ≤ Real.exp (b n) - 1
  right : ∀ n z, z ∈ strip d ρ → ‖G n z - 1‖ ≤ Real.exp (b n) - 1

theorem exp32_sub (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
  linarith

namespace Frame32
variable {T : Train26 d} {ρ : ℝ} {F G : ℕ → Point d → ℂ} {b : ℕ → ℝ}
  (H : Frame32 T ρ F G b) {z : Point d}
include H

theorem narrow {σ : ℝ} (hσ : 0 < σ) (hs : σ ≤ ρ) : Frame32 T σ F G b := by
  have sub : strip d σ ⊆ strip d ρ := fun _ hz i => (hz i).trans_le hs
  exact ⟨hσ,H.nonneg,H.summable,fun n => (H.forward n).mono sub,
    fun n => (H.backward n).mono sub,H.real,fun n w hw => H.inv n w (sub hw),
    fun n w hw => H.left n w (sub hw), fun n w hw => H.right n w (sub hw)⟩

theorem front (n : ℕ) : ContDiffOn ℂ ∞ (T.complexFront F n) (strip d ρ) := by
  induction n with
  | zero => exact contDiffOn_const
  | succ n ih =>
    rw [Train26.complexFront]
    exact ((T.link n).mask.clm_contDiff26.comp_contDiffOn (H.forward n)).clm_comp ih

theorem back (n : ℕ) : ContDiffOn ℂ ∞ (T.complexBack G n) (strip d ρ) := by
  induction n with
  | zero => exact contDiffOn_const
  | succ n ih =>
    rw [Train26.complexBack]
    exact ih.clm_comp ((T.link n).mask.clm_contDiff26.comp_contDiffOn (H.backward n))

theorem slice (x : Frequency d) (n : ℕ) :
    T.complexFront F n (lift x) = T.front (base25 x) n ∧
    T.complexBack G n (lift x) = T.back (base25 x) n := by
  have hx : lift x ∈ strip d ρ := fun _ => by simpa [lift] using H.pos
  refine ⟨T.complexFront_real H.real x n,ContinuousLinearMap.ext fun y => ?_⟩
  have e := T.complexFront_back (fun i => H.inv i _ hx) n y
  rw [T.complexFront_real H.real] at e
  exact (T.back_front _ _ _).symm.trans (congrArg (T.back _ n) e)

theorem finite (hz : z ∈ strip d ρ) (n : ℕ) :
    ‖T.complexFront F n z‖ ≤ Real.exp (∑ i ∈ Finset.range n, b i) ∧
    ‖T.complexBack G n z‖ ≤ Real.exp (∑ i ∈ Finset.range n, b i) := by
  induction n with
  | zero =>
    simp only [Train26.complexFront,Train26.complexBack,Finset.range_zero,Finset.sum_empty,
      Real.exp_zero]
    exact ⟨ContinuousLinearMap.norm_id_le,ContinuousLinearMap.norm_id_le⟩
  | succ n ih =>
    have ha := (T.link n).mask.exp31 (H.left n z hz)
    have hb := (T.link n).mask.exp31 (H.right n z hz)
    rw [Train26.complexFront,Train26.complexBack,Finset.sum_range_succ,Real.exp_add]
    constructor
    · rw [mul_comm]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ha ih.1 (norm_nonneg _) (Real.exp_pos _).le)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ih.2 hb (norm_nonneg _) (Real.exp_pos _).le)

theorem size (hz : z ∈ strip d ρ) (n : ℕ) :
    ‖T.complexFront F n z‖ ≤ Real.exp (∑' i, b i) ∧
    ‖T.complexBack G n z‖ ≤ Real.exp (∑' i, b i) := by
  have e := Real.exp_le_exp.mpr (H.summable.sum_le_tsum (Finset.range n)
    (fun i _ => H.nonneg i))
  exact ⟨(H.finite hz n).1.trans e,(H.finite hz n).2.trans e⟩

theorem one (n : ℕ) : Real.exp (b n) - 1 ≤ b n * Real.exp (∑' i, b i) :=
  (exp32_sub _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (H.summable.le_tsum n (fun i _ => H.nonneg i))) (H.nonneg n))

theorem incF (n : ℕ) (z : Point d) (hz : z ∈ strip d ρ) :
    ‖F n z - 1‖ ≤ b n * Real.exp (∑' i, b i) :=
  (H.left n z hz).trans (H.one n)

theorem incG (n : ℕ) (z : Point d) (hz : z ∈ strip d ρ) :
    ‖G n z - 1‖ ≤ b n * Real.exp (∑' i, b i) :=
  (H.right n z hz).trans (H.one n)

theorem direct : ContDiffOn ℂ ∞ (T.complexTop F) (strip d ρ) :=
  KAMGeneral.Ten.hol_limit (strip_open d ρ) H.front
    (T.complexFront_uniform (H.summable.mul_right _) H.incF)

theorem reverse : ContDiffOn ℂ ∞ (T.complexBottom G) (strip d ρ) :=
  KAMGeneral.Ten.hol_limit (strip_open d ρ) H.back
    (T.complexBack_uniform (H.summable.mul_right _) H.incG)

theorem inverse (z : Point d) (hz : z ∈ strip d ρ) (x : Space25) :
    T.complexTop F z (T.complexBottom G z x) = x ∧
    T.complexBottom G z (T.complexTop F z x) = x :=
  T.complexTop_bottom (H.summable.mul_right _) (fun i => H.incF i z hz)
    (fun i => H.incG i z hz) (fun i => H.inv i z hz) x

theorem realLim (x : Frequency d) : T.complexTop F (lift x) = T.top (base25 x) ∧
    T.complexBottom G (lift x) = T.bottom (base25 x) := by
  have hx : lift x ∈ strip d ρ := fun _ => by simpa [lift] using H.pos
  refine ⟨T.complexTop_real H.real x,ContinuousLinearMap.ext fun y => ?_⟩
  have e := (H.inverse _ hx y).1
  rw [T.complexTop_real H.real] at e
  exact (T.bottom_top _ _).symm.trans (congrArg (T.bottom _) e)

theorem hol : Train26.Hol ρ T.top ∧ Train26.Hol ρ T.bottom :=
  ⟨⟨_,H.direct.differentiableOn (by simp),fun x => (H.realLim x).1⟩,
    ⟨_,H.reverse.differentiableOn (by simp),fun x => (H.realLim x).2⟩⟩

end Frame32
end KAMDrift.MatrixNF

end
end

/- KAMSeries.FrameBounds -/
section

/-! Prefix estimates use only earlier exponential factors. The difference
introduced at each step costs its own exponent once. This recovers the sharp
single exponential in the operator tail and all its angular derivatives. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology Metric KAMGeneral.Band KAMGeneral.Divisor
open scoped ContDiff
variable {d : ℕ} {ρ : ℝ} {z : Point d}

theorem deriv32_tail {P Q : Point d → Op26} {B σ : ℝ}
    (hp : ContDiffOn ℂ ∞ P (strip d ρ)) (hq : ContDiffOn ℂ ∞ Q (strip d ρ))
    (hb : ∀ y ∈ strip d ρ, ‖P y - Q y‖ ≤ B) (hσ : 0 < σ) (hz : z ∈ strip d (ρ - σ)) :
    ‖fderiv ℂ P z - fderiv ℂ Q z‖ ≤ B / σ := by
  have hm : closedBall z σ ⊆ strip d ρ := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm] at hw
    simpa only [add_sub_cancel] using strip_shift hz hw
  have hz' := hm (mem_closedBall_self hσ.le)
  have ho := strip_open d ρ
  have h₁ := hp.differentiableOn (by simp)
  have h₂ := hq.differentiableOn (by simp)
  have hn := ho.mem_nhds hz'
  rw [← fderiv_sub (h₁.differentiableAt hn) (h₂.differentiableAt hn)]
  exact KAMGeneral.Ten.hol_derivative_bound ho (h₁.sub h₂)
    hσ hm ((norm_nonneg _).trans (hb z hz')) hb

namespace Frame32
variable {T : Train26 d} {F G : ℕ → Point d → ℂ} {b : ℕ → ℝ}
  (H : Frame32 T ρ F G b)
include H

theorem step (hz : z ∈ strip d ρ) (n : ℕ) :
    dist (T.complexFront F n z) (T.complexFront F (n+1) z) ≤ b n * Real.exp (∑' i, b i) ∧
    dist (T.complexBack G n z) (T.complexBack G (n+1) z) ≤ b n * Real.exp (∑' i, b i) := by
  let X := T.complexFront F n z
  let Y := T.complexBack G n z
  let A := (T.link n).mask.clm (F n z)
  let B := (T.link n).mask.clm (G n z)
  let I₀ : Op26 := ContinuousLinearMap.id ℂ _
  have he : T.complexFront F (n+1) z - X = (A - I₀).comp X :=
    ContinuousLinearMap.ext fun _ => rfl
  have hf : T.complexBack G (n+1) z - Y = Y.comp (B - I₀) := by
    apply ContinuousLinearMap.ext
    intro x
    change Y (B x) - Y x = Y (B x - x)
    rw [map_sub]
  have ha : ‖A - I₀‖ ≤ b n * Real.exp (b n) :=
    ((T.link n).mask.clm_estimate26 _).trans ((H.left n z hz).trans (exp32_sub _))
  have hb : ‖B - I₀‖ ≤ b n * Real.exp (b n) :=
    ((T.link n).mask.clm_estimate26 _).trans ((H.right n z hz).trans (exp32_sub _))
  have hh : b n * Real.exp (b n) * Real.exp (∑ i ∈ Finset.range n, b i) ≤
      b n * Real.exp (∑' i, b i) := by
    rw [mul_assoc, ← Real.exp_add, add_comm, ← Finset.sum_range_succ]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (H.summable.sum_le_tsum _ (fun i _ => H.nonneg i))) (H.nonneg n)
  have hc := H.finite hz n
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

theorem limit (hz : z ∈ strip d ρ) :
    Tendsto (fun n => T.complexFront F n z) atTop (𝓝 (T.complexTop F z)) ∧
    Tendsto (fun n => T.complexBack G n z) atTop (𝓝 (T.complexBottom G z)) :=
  ⟨T.complexFront_lim (H.summable.mul_right _) (fun i => H.incF i z hz),
    T.complexBack_lim (H.summable.mul_right _) (fun i => H.incG i z hz)⟩

theorem norm (hz : z ∈ strip d ρ) :
    ‖T.complexTop F z‖ ≤ Real.exp (∑' i, b i) ∧
    ‖T.complexBottom G z‖ ≤ Real.exp (∑' i, b i) := by
  obtain ⟨hf,hg⟩ := H.limit hz
  exact ⟨le_of_tendsto hf.norm (Eventually.of_forall fun n => (H.size hz n).1),
    le_of_tendsto hg.norm (Eventually.of_forall fun n => (H.size hz n).2)⟩

theorem tail (hz : z ∈ strip d ρ) (n : ℕ) :
    ‖T.complexFront F n z - T.complexTop F z‖ ≤ Train26.stripError b n ∧
    ‖T.complexBack G n z - T.complexBottom G z‖ ≤ Train26.stripError b n := by
  rw [← dist_eq_norm,← dist_eq_norm,Train26.stripError,← tsum_mul_right]
  exact ⟨dist_le_tsum_of_dist_le_of_tendsto (f := fun m => T.complexFront F m z)
      (fun i => b i * Real.exp (∑' j, b j)) (fun i => (H.step hz i).1)
      (H.summable.mul_right _) (H.limit hz).1 n,
    dist_le_tsum_of_dist_le_of_tendsto (f := fun m => T.complexBack G m z)
      (fun i => b i * Real.exp (∑' j, b j)) (fun i => (H.step hz i).2)
      (H.summable.mul_right _) (H.limit hz).2 n⟩

theorem joint : T.JointStrip F G b ρ := by
  refine ⟨H.summable,H.direct,H.reverse,H.realLim,H.inverse,
    fun _ hz => H.norm hz,fun _ hz => H.tail hz,?_⟩
  intro σ hσ w hw n
  exact ⟨deriv32_tail (H.front n) H.direct (fun _ hy => (H.tail hy n).1) hσ hw,
    deriv32_tail (H.back n) H.reverse (fun _ hy => (H.tail hy n).2) hσ hw⟩

end Frame32
end KAMDrift.MatrixNF

end
end

/- KAMSeries.FrameJets -/
section

/-! Local angular derivative bounds. The prefixes themselves need only
extend to the given open strip, as for a convergent series in each link. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology Metric KAMGeneral.Band KAMGeneral.Divisor
open scoped ContDiff
variable {d : ℕ} {ρ : ℝ}

theorem jets32_of_tail {P : ℕ → Point d → Op26} {Q : Point d → Op26} {b : ℕ → ℝ}
    (hp : ∀ n, ContDiffOn ℂ ∞ (P n) (strip d ρ)) (hq : ContDiffOn ℂ ∞ Q (strip d ρ))
    (hb : ∀ z ∈ strip d ρ, ‖Q z‖ ≤ Real.exp (∑' i, b i))
    (he : ∀ z ∈ strip d ρ, ∀ n, ‖P n z - Q z‖ ≤ Train26.stripError b n) :
    Jets31 ρ b P Q := by
  intro σ hσ m
  have h (z : Point d) (hz : z ∈ strip d σ) (n : ℕ) :
      ‖iteratedFDeriv ℂ m (P n) z - iteratedFDeriv ℂ m Q z‖ ≤
        Train26.stripError b n * (m / (ρ - σ)) ^ m := by
    have hz' : z ∈ strip d ρ := fun j => (hz j).trans hσ
    have hx := (strip_open d ρ).mem_nhds hz'
    have hp' : ContDiffAt ℂ m (P n) z := ((contDiffOn_infty.mp (hp n)) m).contDiffAt hx
    have hq' := ((contDiffOn_infty.mp hq) m).contDiffAt hx
    rw [← iteratedFDeriv_sub_apply hp' hq']
    exact cauchy31_inner ((hp n).sub hq) ((norm_nonneg _).trans (he z hz' n))
      (fun y hy => he y hy n) hσ m hz
  refine ⟨?_,fun z hz => ⟨cauchy31_inner hq (Real.exp_pos _).le hb hσ m hz,h z hz⟩⟩
  have h₀ : Tendsto (fun n => Train26.stripError b n * (m / (ρ - σ)) ^ m)
      atTop (𝓝 0) := by simpa only [zero_mul] using
    (Train26.stripError_zero b).mul_const ((m / (ρ - σ)) ^ m)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [h₀.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm,dist_eq_norm]
  exact (h z hz n).trans_lt hn

theorem Frame32.jets {T : Train26 d} {F G : ℕ → Point d → ℂ} {b : ℕ → ℝ}
    (H : Frame32 T ρ F G b) :
    Jets31 ρ b (T.complexFront F) (T.complexTop F) ∧
    Jets31 ρ b (T.complexBack G) (T.complexBottom G) :=
  ⟨jets32_of_tail H.front H.direct (fun _ hy => (H.norm hy).1)
      (fun _ hy n => (H.tail hy n).1),
    jets32_of_tail H.back H.reverse (fun _ hy => (H.norm hy).2)
      (fun _ hy n => (H.tail hy n).2)⟩

end KAMDrift.MatrixNF

end
end

/- KAMSeries.Layer -/
section

/-! Each infinite signal supplies its own strip extension. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff
variable {d : ℕ} {ρ : ℝ}

namespace Signal32
variable (S : Signal32 d)

def front (z : Point d) : ℂ := Complex.exp (S.ext z * Complex.I)
def back (z : Point d) : ℂ := Complex.exp (-(S.ext z * Complex.I))

theorem reciprocal (z : Point d) : S.front z * S.back z = 1 := by
  rw [front,back,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]

theorem front_lift (b : Frequency d) :
    S.front (lift b) = (Circle.exp (S.val (base25 b)) : ℂ) := by
  rw [front,ext_lift,Circle.coe_exp]

variable {S} {z : Point d}

theorem Good.front_sub (h : S.Good ρ) (hz : z ∈ strip d ρ) :
    ‖S.front z - 1‖ ≤ Real.exp (S.cost ρ) - 1 := by
  have he : ‖Complex.exp (S.ext z * Complex.I) - 1‖ ≤ Real.exp ‖S.ext z * Complex.I‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (S.ext z * Complex.I) 1
  rw [norm_mul,Complex.norm_I,mul_one] at he
  exact he.trans (sub_le_sub (Real.exp_le_exp.mpr (h.ext_le hz)) le_rfl)

theorem Good.back_sub (h : S.Good ρ) (hz : z ∈ strip d ρ) :
    ‖S.back z - 1‖ ≤ Real.exp (S.cost ρ) - 1 := by
  have he : ‖Complex.exp (-(S.ext z * Complex.I)) - 1‖ ≤ Real.exp ‖-(S.ext z * Complex.I)‖ - 1 := by
    simpa using Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (-(S.ext z * Complex.I)) 1
  rw [norm_neg,norm_mul,Complex.norm_I,mul_one] at he
  exact he.trans (sub_le_sub (Real.exp_le_exp.mpr (h.ext_le hz)) le_rfl)

theorem Good.front_norm (h : S.Good ρ) (hz : z ∈ strip d ρ) :
    ‖S.front z‖ ≤ Real.exp (S.cost ρ) :=
  (norm_le_norm_sub_add (S.front z) 1).trans
    ((add_le_add (h.front_sub hz) (norm_one (α := ℂ)).le).trans_eq (sub_add_cancel _ _))

theorem Good.front_smooth (h : S.Good ρ) : ContDiffOn ℂ ∞ S.front (strip d ρ) :=
  (h.ext_smooth.mul contDiffOn_const).cexp

theorem Good.back_smooth (h : S.Good ρ) : ContDiffOn ℂ ∞ S.back (strip d ρ) :=
  (h.ext_smooth.mul contDiffOn_const).neg.cexp

def Good.phase (h : S.Good ρ) (hp : 0 < ρ) : Phase25 d where
  val p := Circle.exp (S.val p)
  rate := S.rate
  cont := Circle.exp.continuous.comp (h.val_cont hp)
  deriv Ω b t := circle_deriv25 (h.deriv hp Ω b t)

theorem Good.phase_extends (h : S.Good ρ) (hp : 0 < ρ) : (h.phase hp).Extends ρ :=
  ⟨S.front,h.front_smooth.differentiableOn (by simp),S.front_lift⟩

theorem Good.phase_bound (h : S.Good ρ) (hp : 0 < ρ) (p : Ang25 d) :
    ‖((h.phase hp).val p : ℂ) - 1‖ ≤ S.cost ρ := by
  change ‖(Circle.exp (S.val p) : ℂ) - 1‖ ≤ _
  rw [Circle.coe_exp,mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    ((Real.norm_eq_abs _).le.trans (h.val_le hp p))

end Signal32

/-- No restrictions on revisiting endpoints, ordering, or signs. -/
structure Layers32 (d : ℕ) (ρ : ℝ) where
  mask : ℕ → Mask25
  signal : ℕ → Signal32 d
  pos : 0 < ρ
  good : ∀ n, (signal n).Good ρ
  summable : Summable (fun n => (signal n).cost ρ)

namespace Layers32
variable (L : Layers32 d ρ)
def b (n : ℕ) := (L.signal n).cost ρ
def A := ∑' n, L.b n
def F (n : ℕ) := (L.signal n).front
def G (n : ℕ) := (L.signal n).back

def train : Train26 d where
  link n := ⟨L.mask n,(L.good n).phase L.pos⟩
  cost := L.b
  summable := L.summable
  bound n := (L.good n).phase_bound L.pos

theorem nn (n : ℕ) : 0 ≤ L.b n := (L.signal n).cost_nonneg ρ

theorem le_A (n : ℕ) : L.b n ≤ L.A :=
  L.summable.le_tsum n (fun j _ => L.nn j)

theorem frame : Frame32 L.train ρ L.F L.G L.b :=
  ⟨L.pos,L.nn,L.summable,fun n => (L.good n).front_smooth,
    fun n => (L.good n).back_smooth,fun n => (L.signal n).front_lift,
    fun n z _ => (L.signal n).reciprocal z,
    fun n _ hz => (L.good n).front_sub hz,fun n _ hz => (L.good n).back_sub hz⟩

theorem finite (N : ℕ) : Extends25 (L.train.steps N) ρ := by
  induction N with
  | zero => intro l hl; simp [Train26.steps] at hl
  | succ n ih =>
    intro l hl
    rw [Train26.steps,List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact (L.good n).phase_extends L.pos
    exact ih l hl

end Layers32
end KAMDrift.MatrixNF

end
end

/- KAMSeries.Drift -/
section

/-! A complexified drift on the full Hilbert space. Only the bounded
difference of the diagonal and its permutation is used as an operator. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff
variable {d : ℕ} {ρ σ : ℝ}

def Mask25.drift32 (M : Mask25) (D : Op26) (z w : ℂ) : Op26 :=
  ((z-1)/2 * Complex.I) •
    D.comp (parPerm25 M.peer27 M.peer27_inv).toContinuousLinearMap +
    (Complex.I * w * z) • (1-M.clm 0)

theorem Mask25.drift32_le (M : Mask25) (D : Op26) {g : ℝ} (hg : ‖D‖ ≤ g) (z w : ℂ) :
    ‖M.drift32 D z w‖ ≤ g/2 * ‖z-1‖ + ‖w‖ * ‖z‖ := by
  have hp : ‖1-M.clm 0‖ ≤ 1 := by
    rw [norm_sub_rev]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [sub_apply,one_apply_eq_self,Mask25.clm_apply]
    simpa using M.close 0 x
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,norm_mul,norm_div,Complex.norm_I,mul_one,Complex.norm_ofNat]
    have hd : ‖D.comp (parPerm25 M.peer27 M.peer27_inv).toContinuousLinearMap‖ ≤ g := by
      refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hg) ?_
      intro x
      exact (D.le_of_opNorm_le hg (parPerm25 M.peer27 M.peer27_inv x)).trans_eq
        (by rw [LinearIsometry.norm_map])
    exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ ‖z-1‖ / 2)).trans_eq (by ring)
  rw [norm_smul,norm_mul,norm_mul,Complex.norm_I,one_mul]
  exact mul_le_of_le_one_right (by positivity) hp

theorem Mask25.drift32_smooth (M : Mask25) (D : Op26) {f w : Point d → ℂ}
    (hf : ContDiffOn ℂ ∞ f (strip d σ)) (hw : ContDiffOn ℂ ∞ w (strip d σ)) :
    ContDiffOn ℂ ∞ (fun z => M.drift32 D (f z) (w z)) (strip d σ) := by
  unfold drift32
  apply ContDiffOn.add
  · exact ((((hf.sub contDiffOn_const).div_const 2).mul contDiffOn_const).smul contDiffOn_const)
  exact ((contDiffOn_const.mul hw).mul hf).smul contDiffOn_const

namespace Layers32

structure Gaps (L : Layers32 d ρ) (a g : ℕ → ℝ) : Prop where
  nn : ∀ n, 0 ≤ g n
  gap : ∀ n, Gap27 (L.mask n) a (g n)
  finite : Summable (fun n => g n * L.b n)

variable {L : Layers32 d ρ} {a g : ℕ → ℝ}

def price (L : Layers32 d ρ) (g : ℕ → ℝ) (Ω : Frequency d) (σ : ℝ) (n : ℕ) :=
  (g n / 2 * L.b n + L.b n * ‖Ω‖ / (ρ - σ)) * Real.exp L.A

namespace Gaps
variable (H : L.Gaps a g)
include H

theorem budget (Ω : Frequency d) (t : ℝ) :
    Summable (fun n => g n / 2 * L.b n + L.b n * ‖Ω‖ / t) := by
  have hh : Summable (fun n => g n / 2 * L.b n) := by
    convert! H.finite.div_const 2 using 1
    ext n
    ring
  exact hh.add ((L.summable.mul_right ‖Ω‖).div_const t)

theorem summable (Ω : Frequency d) (σ : ℝ) : Summable (L.price g Ω σ) :=
  (H.budget Ω (ρ-σ)).mul_right _

theorem tame (Ω : Frequency d) : Tame27 L.train a Ω :=
  ⟨g,fun n => L.b n * ‖Ω‖ / ρ,H.nn,H.gap,
    fun n => (L.good n).rate_cont L.pos Ω,
    fun n => (L.good n).rate_le L.pos Ω,H.budget Ω ρ⟩

def diag (n : ℕ) : Op26 :=
  diagOp23 (fun k => a k - a ((L.mask n).peer27 k)) ((H.gap n).diff (H.nn n))

theorem diag_spec (n : ℕ) : Diag23 (H.diag n) (fun k => a k - a ((L.mask n).peer27 k)) :=
  diagOp23_diag _ _

theorem diag_le (n : ℕ) : ‖H.diag n‖ ≤ g n :=
  ((H.diag_spec n).norm_le_iff _).mpr ((H.gap n).diff (H.nn n))

def correction (Ω : Frequency d) (n : ℕ) (z : Point d) : Op26 :=
  (L.mask n).drift32 (H.diag n) (L.F n z) ((L.signal n).vel Ω z)

theorem smooth (hs : σ < ρ) (Ω : Frequency d) (n : ℕ) :
    ContDiffOn ℂ ∞ (H.correction Ω n) (strip d σ) :=
  (L.mask n).drift32_smooth _ ((L.good n).front_smooth.mono
    (fun _ hz j => (hz j).trans hs)) ((L.good n).vel_smooth hs Ω)

theorem trace (Ω : Frequency d) (h : Control27 L.train a Ω) (n : ℕ) (x : Frequency d) :
    H.correction Ω n (lift x) = h.C n (base25 x) := by
  have he : Defect27 (L.train.link n) a Ω (fun p =>
      (L.mask n).drift27 (H.diag n) (Circle.exp ((L.signal n).val p))
        ((L.signal n).rate Ω p)) :=
    fun p => (L.mask n).drift27_identity a _ (H.diag_spec n) _ _
  rw [correction,F,Signal32.front_lift,Signal32.vel_lift]
  exact congrFun (he.unique (h.defect n)) (base25 x)

theorem bound (hs : σ < ρ) (Ω : Frequency d) (n : ℕ) (z : Point d)
    (hz : z ∈ strip d σ) :
    ‖H.correction Ω n z‖ ≤ L.price g Ω σ n := by
  have hx : z ∈ strip d ρ := fun j => (hz j).trans hs
  have hf : ‖L.F n z‖ ≤ Real.exp L.A :=
    ((L.good n).front_norm hx).trans (Real.exp_le_exp.mpr (L.le_A n))
  have he : ‖L.F n z - 1‖ ≤ L.b n * Real.exp L.A :=
    ((L.good n).front_sub hx).trans ((exp32_sub _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (L.le_A n)) (L.nn n)))
  refine ((L.mask n).drift32_le _ (H.diag_le n) _ _).trans ?_
  rw [price,add_mul,mul_assoc (g n / 2)]
  exact add_le_add (mul_le_mul_of_nonneg_left he (div_nonneg (H.nn n) zero_le_two))
    (mul_le_mul ((L.good n).vel_le hs Ω hz) hf (norm_nonneg _)
      ((norm_nonneg _).trans ((L.good n).vel_le hs Ω hz)))

end Gaps
end Layers32
end KAMDrift.MatrixNF

end
end

/- KAMSeries.Routed -/
section

/-! Complex conjugation of a bounded source and summable moving-frame errors.
The free diagonal is never multiplied as an element of the bounded operators. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ}

def genSize32 (u : ℕ → ℝ) : ℝ := Real.exp (∑' i, u i)

def genBudget32 (u v : ℕ → ℝ) (i : ℕ) : ℝ :=
  genSize32 u * (v i * genSize32 u)

def genCore32 (u v : ℕ → ℝ) (M : ℝ) : ℝ :=
  M + genSize32 u * ((∑' i, v i) * genSize32 u)

def genBound32 (u v : ℕ → ℝ) (M : ℝ) : ℝ :=
  genSize32 u * (genCore32 u v M * genSize32 u)

def genTail32 (u v : ℕ → ℝ) (M : ℝ) (n : ℕ) : ℝ :=
  2 * genSize32 u * genCore32 u v M * Train26.stripError u n +
  genSize32 u * ((∑' i, genBudget32 u v (n+i)) * genSize32 u)

theorem genBudget32_sum (u : ℕ → ℝ) {v : ℕ → ℝ} (hv : Summable v) :
    Summable (genBudget32 u v) :=
  (hv.mul_right _).mul_left _

theorem genTail32_zero (u v : ℕ → ℝ) (M : ℝ) :
    Tendsto (genTail32 u v M) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∑' i, genBudget32 u v (n+i)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add (genBudget32 u v)
  simpa only [mul_zero,zero_mul,add_zero] using!
    ((Train26.stripError_zero u).const_mul (2 * genSize32 u * genCore32 u v M)).add
      ((h.mul_const (genSize32 u)).const_mul (genSize32 u))

theorem sandwich32 {A B U D E V : Op26} {r s m L : ℝ}
    (hA : ‖A‖ ≤ L) (hB : ‖B‖ ≤ L) (hU : ‖U‖ ≤ L)
    (hL : ‖A - U‖ ≤ r) (hR : ‖B - V‖ ≤ r)
    (hE : ‖E‖ ≤ m) (hD : ‖D - E‖ ≤ s) :
    ‖A * (D * B) - U * (E * V)‖ ≤ 2 * L * m * r + L * (s * L) := by
  have he : A * (D * B) - U * (E * V) =
      (A - U) * (E * B) + U * (E * (B - V)) + A * ((D - E) * B) := by
    simp only [mul_sub,sub_mul]
    abel
  rw [he]
  refine (norm_add_le_of_le (norm_add_le_of_le
    (norm_mul_le_of_le hL (norm_mul_le_of_le hE hB))
    (norm_mul_le_of_le hU (norm_mul_le_of_le hE hR)))
    (norm_mul_le_of_le hA (norm_mul_le_of_le hD hB))).trans_eq ?_
  ring

namespace Train26
variable (T : Train26 d) (F G : ℕ → Point d → ℂ) (C : ℕ → Point d → Op26)

/-- The inverse has one more factor than the forward prefix. -/
def routed32 (n : ℕ) (z : Point d) : Op26 :=
  (T.complexBack G (n+1) z).comp ((C n z).comp (T.complexFront F n z))

def drift32 (n : ℕ) (z : Point d) : Op26 :=
  ∑ i ∈ Finset.range n, T.routed32 F G C i z

def total32 (z : Point d) : Op26 := ∑' i, T.routed32 F G C i z

def rem32 (S : Point d → Op26) (z : Point d) : Op26 :=
  (T.complexTop F z).comp ((S z + T.total32 F G C z).comp (T.complexBottom G z))

def remPrefix32 (S : Point d → Op26) (n : ℕ) (z : Point d) : Op26 :=
  (T.complexFront F n z).comp ((S z + T.drift32 F G C n z).comp (T.complexBack G n z))

theorem drift32_tail {u v : ℕ → ℝ} (hv : Summable v) {z : Point d}
    (hb : ∀ n, ‖T.routed32 F G C n z‖ ≤ genBudget32 u v n) (n : ℕ) :
    ‖T.drift32 F G C n z - T.total32 F G C z‖ ≤ ∑' i, genBudget32 u v (n+i) := by
  have he (i : ℕ) : dist (T.drift32 F G C i z) (T.drift32 F G C (i+1) z) ≤
      genBudget32 u v i := by
    rw [drift32,drift32,Finset.sum_range_succ,dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact hb i
  have hs := genBudget32_sum u hv
  rw [← dist_eq_norm]
  exact dist_le_tsum_of_dist_le_of_tendsto _ he hs
    (Summable.of_norm_bounded hs hb).hasSum.tendsto_sum_nat n

theorem total32_bound {u v : ℕ → ℝ} (hv : Summable v) {z : Point d}
    (hb : ∀ n, ‖T.routed32 F G C n z‖ ≤ genBudget32 u v n) :
    ‖T.total32 F G C z‖ ≤ genSize32 u * ((∑' i, v i) * genSize32 u) := by
  refine (tsum_of_norm_bounded (genBudget32_sum u hv).hasSum hb).trans_eq ?_
  simp only [genBudget32,tsum_mul_left,tsum_mul_right]

end Train26
end KAMDrift.MatrixNF

end
end

/- KAMSeries.Residue -/
section

/-! Holomorphy and quantitative convergence for the full bounded remainder.
Each term of the series is evaluated in its own pair of moving frames. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {T : Train26 d} {F G : ℕ → Point d → ℂ}
  {C : ℕ → Point d → Op26} {u v : ℕ → ℝ} {ρ M : ℝ}
  {S : Point d → Op26} {z : Point d}

structure Routing32 (T : Train26 d) (ρ : ℝ) (F G : ℕ → Point d → ℂ)
    (C : ℕ → Point d → Op26) (u v : ℕ → ℝ) : Prop where
  frame : Frame32 T ρ F G u
  smooth : ∀ n, ContDiffOn ℂ ∞ (C n) (strip d ρ)
  summable : Summable v
  bound : ∀ n z, z ∈ strip d ρ → ‖C n z‖ ≤ v n

namespace Routing32
variable (D : Routing32 T ρ F G C u v)
include D

theorem routed_bound (hz : z ∈ strip d ρ) (n : ℕ) :
    ‖T.routed32 F G C n z‖ ≤ genBudget32 u v n :=
  norm_mul_le_of_le (D.frame.size hz (n+1)).2
    (norm_mul_le_of_le (D.bound n z hz) (D.frame.size hz n).1)

theorem drift_smooth (n : ℕ) :
    ContDiffOn ℂ ∞ (T.drift32 F G C n) (strip d ρ) := by
  unfold Train26.drift32
  apply ContDiffOn.sum
  intro i _
  exact (D.frame.back (i+1)).clm_comp ((D.smooth i).clm_comp (D.frame.front i))

theorem total_smooth : ContDiffOn ℂ ∞ (T.total32 F G C) (strip d ρ) := by
  apply KAMGeneral.Ten.hol_limit (strip_open d ρ) D.drift_smooth
  exact tendstoUniformlyOn_tsum_nat (genBudget32_sum u D.summable)
    (fun n _ hz => D.routed_bound hz n)

theorem rem_smooth (hs : ContDiffOn ℂ ∞ S (strip d ρ)) :
    ContDiffOn ℂ ∞ (T.rem32 F G C S) (strip d ρ) :=
  D.frame.joint.direct.clm_comp ((hs.add D.total_smooth).clm_comp D.frame.joint.reverse)

theorem prefix_smooth (hs : ContDiffOn ℂ ∞ S (strip d ρ)) (n : ℕ) :
    ContDiffOn ℂ ∞ (T.remPrefix32 F G C S n) (strip d ρ) :=
  (D.frame.front n).clm_comp ((hs.add (D.drift_smooth n)).clm_comp (D.frame.back n))

theorem core_bound (hz : z ∈ strip d ρ) (hb : ‖S z‖ ≤ M) :
    ‖S z + T.total32 F G C z‖ ≤ genCore32 u v M :=
  norm_add_le_of_le hb (T.total32_bound F G C D.summable (D.routed_bound hz))

theorem rem_bound (hz : z ∈ strip d ρ) (hb : ‖S z‖ ≤ M) :
    ‖T.rem32 F G C S z‖ ≤ genBound32 u v M :=
  norm_mul_le_of_le (D.frame.joint.size z hz).1
    (norm_mul_le_of_le (D.core_bound hz hb) (D.frame.joint.size z hz).2)

theorem rem_tail (hz : z ∈ strip d ρ) (hb : ‖S z‖ ≤ M) (n : ℕ) :
    ‖T.remPrefix32 F G C S n z - T.rem32 F G C S z‖ ≤ genTail32 u v M n := by
  have hp := D.frame.size hz n
  have hq := D.frame.joint.tail z hz n
  refine sandwich32 (D := S z + T.drift32 F G C n z)
    hp.1 hp.2 (D.frame.joint.size z hz).1 hq.1 hq.2 (D.core_bound hz hb) ?_
  rw [add_sub_add_left_eq_sub]
  exact T.drift32_tail F G C D.summable (D.routed_bound hz) n

theorem routed_real {a : ℕ → ℝ} {Ω : Frequency d} (H : Control27 T a Ω)
    (he : ∀ n b, C n (lift b) = H.C n (base25 b)) (b : Frequency d) (i : ℕ) :
    T.routed32 F G C i (lift b) = H.increment i (base25 b) := by
  rw [Train26.routed32, (D.frame.slice b (i+1)).2, he, (D.frame.slice b i).1]
  rfl

theorem rem_real {a : ℕ → ℝ} {Ω : Frequency d} (H : Control27 T a Ω)
    (he : ∀ n b, C n (lift b) = H.C n (base25 b)) (b : Frequency d) :
    T.rem32 F G C S (lift b) = H.remainder (base25 b) (S (lift b)) := by
  have ht : T.total32 F G C (lift b) = H.total (base25 b) :=
    tsum_congr (D.routed_real H he b)
  rw [Train26.rem32,ht,(D.frame.joint.slice b).1,(D.frame.joint.slice b).2]
  rfl

theorem prefix_real {a : ℕ → ℝ} {Ω : Frequency d} (H : Control27 T a Ω)
    (he : ∀ n b, C n (lift b) = H.C n (base25 b)) (b : Frequency d) (n : ℕ) :
    T.remPrefix32 F G C S n (lift b) = H.truncation n (base25 b) (S (lift b)) := by
  have ht : T.drift32 F G C n (lift b) = H.drift n (base25 b) :=
    Finset.sum_congr rfl fun i _ => D.routed_real H he b i
  rw [Train26.remPrefix32,ht,(D.frame.slice b n).1,(D.frame.slice b n).2]
  rfl

end Routing32
end KAMDrift.MatrixNF

end
end

/- KAMSeries.Generator -/
section

/-! All angular jets of the exact physical correction. The splitting
identities hold at every input, not only on the selected trajectories. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {T : Train26 d} {F G : ℕ → Point d → ℂ}
  {C : ℕ → Point d → Op26} {u v : ℕ → ℝ} {ρ M : ℝ}
  {a : ℕ → ℝ} {Ω : Frequency d}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure GenJets32 (ρ B : ℝ) (e : ℕ → ℝ)
    (Q : Point d → E) (P : ℕ → Point d → E) : Prop where
  smooth : ContDiffOn ℂ ∞ Q (strip d ρ)
  finite : ∀ n, ContDiffOn ℂ ∞ (P n) (strip d ρ)
  size : ∀ z ∈ strip d ρ, ‖Q z‖ ≤ B
  tail : ∀ z ∈ strip d ρ, ∀ n, ‖P n z - Q z‖ ≤ e n
  jets : ∀ τ < ρ, ∀ m : ℕ, ∀ z ∈ strip d τ,
    ‖iteratedFDeriv ℂ m Q z‖ ≤ B * (m / (ρ - τ)) ^ m ∧
    ∀ n, ‖iteratedFDeriv ℂ m (P n) z - iteratedFDeriv ℂ m Q z‖ ≤
      e n * (m / (ρ - τ)) ^ m
  uniform : ∀ τ < ρ, ∀ m : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℂ m (P n))
    (iteratedFDeriv ℂ m Q) atTop (strip d τ)

theorem genJets32_of_tail {B : ℝ} {e : ℕ → ℝ} (hzero : Tendsto e atTop (𝓝 0))
    {Q : Point d → E} {P : ℕ → Point d → E}
    (hq : ContDiffOn ℂ ∞ Q (strip d ρ)) (hp : ∀ n, ContDiffOn ℂ ∞ (P n) (strip d ρ))
    (hb : ∀ z ∈ strip d ρ, ‖Q z‖ ≤ B)
    (he : ∀ z ∈ strip d ρ, ∀ n, ‖P n z - Q z‖ ≤ e n) :
    GenJets32 ρ B e Q P := by
  have hj (τ : ℝ) (hτ : τ < ρ) (m : ℕ) (z : Point d) (hz : z ∈ strip d τ) (n : ℕ) :
      ‖iteratedFDeriv ℂ m (P n) z - iteratedFDeriv ℂ m Q z‖ ≤
        e n * (m / (ρ - τ)) ^ m := by
    have h₁ := mem_larger hz hτ.le
    have hx := (strip_open d ρ).mem_nhds h₁
    have hp' := ((contDiffOn_infty.mp (hp n)) m).contDiffAt hx
    have hq' := ((contDiffOn_infty.mp hq) m).contDiffAt hx
    rw [← iteratedFDeriv_sub_apply hp' hq']
    exact cauchy31_inner ((hp n).sub hq) ((norm_nonneg _).trans (he z h₁ n))
      (fun y hy => he y hy n) hτ m hz
  refine ⟨hq,hp,hb,he,?_,?_⟩
  · intro τ hτ m z hz
    exact ⟨cauchy31_inner hq ((norm_nonneg _).trans (hb z (mem_larger hz hτ.le)))
      hb hτ m hz,hj τ hτ m z hz⟩
  intro τ hτ m
  have h₀ : Tendsto (fun n => e n * (m / (ρ - τ)) ^ m)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using hzero.mul_const ((m / (ρ - τ)) ^ m)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [h₀.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm,dist_eq_norm]
  exact (hj τ hτ m z hz n).trans_lt hn

abbrev RemJets32 (ρ : ℝ) (u v : ℕ → ℝ) (M : ℝ)
    (Q : Point d → Op26) (P : ℕ → Point d → Op26) : Prop :=
  GenJets32 ρ (genBound32 u v M) (genTail32 u v M) Q P

def source32 (P : Point d → HS) (h l : ℝ) (j : Fin 2) (z : Point d) : Op26 :=
  mv (P z) + Complex.I • blocks25 h l j

def Generator32 (T : Train26 d) (a : ℕ → ℝ) (Ω : Frequency d)
    (P : Point d → HS) (h l ρ : ℝ) (u v : ℕ → ℝ) (M : ℝ) : Prop :=
  ∀ j, ∃ (Q : Point d → Op26) (W : ℕ → Point d → Op26),
    RemJets32 ρ u v M Q W ∧
    (∀ b x k, T.generator Ω a P h l b j x k = free27 a x k + Q (lift b) x k) ∧
    (∀ n b x k, generator25 (T.steps n) Ω a P h l b j x k =
      free27 a x k + W n (lift b) x k)

theorem Routing32.generator (D : Routing32 T ρ F G C u v) (H : Control27 T a Ω)
    (he : ∀ n b, C n (lift b) = H.C n (base25 b)) {P : Point d → HS} {h l : ℝ}
    (hs : ∀ j, ContDiffOn ℂ ∞ (source32 P h l j) (strip d ρ))
    (hb : ∀ j z, z ∈ strip d ρ → ‖source32 P h l j z‖ ≤ M) :
    Generator32 T a Ω P h l ρ u v M := by
  intro j
  refine ⟨T.rem32 F G C (source32 P h l j),T.remPrefix32 F G C (source32 P h l j),
    genJets32_of_tail (genTail32_zero u v M) (D.rem_smooth (hs j)) (D.prefix_smooth (hs j))
      (fun z hz => D.rem_bound hz (hb j z hz))
      (fun z hz => D.rem_tail hz (hb j z hz)),?_,?_⟩
  · intro b x k
    rw [D.rem_real H he b]
    exact H.split P (blocks25 h l) b j x k
  intro n b x k
  rw [D.prefix_real H he b n]
  exact H.split_prefix P (blocks25 h l) n b j x k

end KAMDrift.MatrixNF

end
end

/- KAMSeries.GraphNorm -/
section

/-! The whole generator in a fixed graph norm, including its unbounded part.
We identify a state in the maximal domain with the pair (x,Dx) carrying
the maximum norm. No boundedness of the spectrum or of D on ℓ² is used. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {T : Train26 d} {a : ℕ → ℝ} {Ω : Frequency d} {P : Point d → HS}
  {h l ρ M : ℝ} {u v : ℕ → ℝ}

def graph32 (a : ℕ → ℝ) : Submodule ℂ (Space25 × Space25) where
  carrier := {p | ∀ k, p.2 k = free27 a p.1 k}
  zero_mem' := by intro k; simp [free27]
  add_mem' := by
    intro x y hx hy k
    change ∀ i, x.2 i = free27 a x.1 i at hx
    change ∀ i, y.2 i = free27 a y.1 i at hy
    change (x.2 + y.2 : Space25) k = free27 a (x.1 + y.1) k
    simp only [lp.coeFn_add,Pi.add_apply,hx,hy,free27,mul_add]
  smul_mem' := by
    intro c x hx k
    change ∀ i, x.2 i = free27 a x.1 i at hx
    change (c • x.2 : Space25) k = free27 a (c • x.1) k
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,hx,free27]
    exact mul_left_comm _ _ _

theorem graph32_closed (a : ℕ → ℝ) : IsClosed (graph32 a : Set (Space25 × Space25)) := by
  change IsClosed {p : Space25 × Space25 | ∀ k, p.2 k = free27 a p.1 k}
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun k => ?_
  have e := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).continuous
  exact isClosed_eq (e.comp continuous_snd) ((continuous_const (y := -symbol (a k))).mul
    (e.comp continuous_fst))

def state32 (a : ℕ → ℝ) : graph32 a →L[ℂ] Space25 :=
  (ContinuousLinearMap.fst ℂ Space25 Space25).comp (graph32 a).subtypeL

def freeOp32 (a : ℕ → ℝ) : graph32 a →L[ℂ] Space25 :=
  (ContinuousLinearMap.snd ℂ Space25 Space25).comp (graph32 a).subtypeL

theorem graph32_range (x : Space25) :
    x ∈ Set.range (state32 a) ↔ InDom27 a x := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w.val.2,w.property⟩
  rintro ⟨y,hy⟩
  exact ⟨⟨(x,y),hy⟩,rfl⟩

theorem state32_injective (a : ℕ → ℝ) : Function.Injective (state32 a) := by
  intro x y h
  apply Subtype.ext
  have he : x.val.1 = y.val.1 := h
  refine Prod.ext he ?_
  apply lp.ext
  funext k
  have hx : ∀ i, x.val.2 i = free27 a x.val.1 i := x.property
  have hy : ∀ i, y.val.2 i = free27 a y.val.1 i := y.property
  exact (hx k).trans ((congrArg (fun v => free27 a v k) he).trans (hy k).symm)

def full32 (a : ℕ → ℝ) (Q : Op26) : graph32 a →L[ℂ] Space25 :=
  freeOp32 a + Q.comp (state32 a)

theorem full32_apply (x : graph32 a) (Q : Op26) (k : ℕ) :
    full32 a Q x k = free27 a (state32 a x) k + Q (state32 a x) k :=
  congrArg (fun c : ℂ => c + Q (state32 a x) k)
    ((show ∀ i, x.val.2 i = free27 a x.val.1 i from x.property) k)

theorem full32_norm (a : ℕ → ℝ) (Q : Op26) : ‖full32 a Q‖ ≤ 1 + ‖Q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [add_mul,one_mul]
  exact norm_add_le_of_le (le_max_right ‖x.val.1‖ ‖x.val.2‖)
    ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (le_max_left ‖x.val.1‖ ‖x.val.2‖) (norm_nonneg _)))

theorem full32_dist (a : ℕ → ℝ) (A B : Op26) : ‖full32 a A - full32 a B‖ ≤ ‖A-B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A-B)) fun x => ?_
  change ‖freeOp32 a x + A (state32 a x) - (freeOp32 a x + B (state32 a x))‖ ≤ _
  rw [add_sub_add_left_eq_sub]
  exact ((A-B).le_opNorm (state32 a x)).trans
    (mul_le_mul_of_nonneg_left (le_max_left ‖x.val.1‖ ‖x.val.2‖) (norm_nonneg (A-B)))

theorem full32_smooth (a : ℕ → ℝ) {Q : Point d → Op26}
    (hq : ContDiffOn ℂ ∞ Q (strip d ρ)) :
    ContDiffOn ℂ ∞ (fun z => full32 a (Q z)) (strip d ρ) :=
  (contDiffOn_const (c := freeOp32 a)).add
    (hq.clm_comp (contDiffOn_const (c := state32 a)))

theorem full32_jets {Q : Point d → Op26} {W : ℕ → Point d → Op26}
    (a : ℕ → ℝ) (J : RemJets32 ρ u v M Q W) :
    GenJets32 ρ (1 + genBound32 u v M) (genTail32 u v M)
      (fun z => full32 a (Q z)) (fun n z => full32 a (W n z)) :=
  genJets32_of_tail (genTail32_zero u v M) (full32_smooth a J.smooth)
    (fun n => full32_smooth a (J.finite n))
    (fun z hz => (full32_norm a _).trans (add_le_add le_rfl (J.size z hz)))
    (fun z hz n => (full32_dist a _ _).trans (J.tail z hz n))

/-- The time-independent unbounded diagonal has zero angular derivatives
of positive order. Their bound therefore needs no additive unit. -/
theorem full32_positive {Q : Point d → Op26} {W : ℕ → Point d → Op26}
    (a : ℕ → ℝ) (J : RemJets32 ρ u v M Q W) {τ : ℝ} (hτ : τ < ρ)
    {m : ℕ} (hm : m ≠ 0) {z : Point d} (hz : z ∈ strip d τ) :
    ‖iteratedFDeriv ℂ m (fun y => full32 a (Q y)) z‖ ≤
      genBound32 u v M * (m / (ρ - τ)) ^ m := by
  let A := fun y => full32 a (Q y)
  let D := fun _ : Point d => full32 a 0
  have ha : ContDiffOn ℂ ∞ A (strip d ρ) := full32_smooth a J.smooth
  have hd : ContDiffOn ℂ ∞ D (strip d ρ) := contDiffOn_const
  have hb (y : Point d) (hy : y ∈ strip d ρ) : ‖(A - D) y‖ ≤ genBound32 u v M := by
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

def MaxDom32 (g : Space25 → ℕ → ℂ) (x : Space25) : Prop :=
  ∃ y : Space25, ∀ k, y k = g x k

theorem maxDom32_iff {g : Space25 → ℕ → ℂ} {Q : Op26} (x : Space25)
    (hg : ∀ k, g x k = free27 a x k + Q x k) :
    MaxDom32 g x ↔ InDom27 a x := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨y - Q x, fun k => ?_⟩
    rw [lp.coeFn_sub,Pi.sub_apply,hy,hg,add_sub_cancel_right]
  rintro ⟨y,hy⟩
  refine ⟨y + Q x, fun k => ?_⟩
  rw [lp.coeFn_add,Pi.add_apply,hy,hg]

def ClosedGen32 (g : Space25 → ℕ → ℂ) : Prop :=
  IsClosed {p : Space25 × Space25 | ∀ k, p.2 k = g p.1 k}

theorem closedGen32_of_split {g : Space25 → ℕ → ℂ} {Q : Op26}
    (hg : ∀ x k, g x k = free27 a x k + Q x k) : ClosedGen32 g := by
  unfold ClosedGen32
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun k => ?_
  have e := (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).continuous
  simp only [hg]
  exact isClosed_eq (e.comp continuous_snd) (((continuous_const (y := -symbol (a k))).mul
    (e.comp continuous_fst)).add
    (e.comp (Q.continuous.comp continuous_fst)))

theorem Generator32.domain (g : Generator32 T a Ω P h l ρ u v M)
    (j : Fin 2) (b : Frequency d) (x : Space25) :
    (MaxDom32 (T.generator Ω a P h l b j) x ↔ InDom27 a x) ∧
    ∀ n, MaxDom32 (generator25 (T.steps n) Ω a P h l b j) x ↔ InDom27 a x := by
  obtain ⟨Q,W,_,hq,hw⟩ := g j
  exact ⟨maxDom32_iff x (hq b x),fun n => maxDom32_iff x (hw n b x)⟩

theorem Generator32.closed (g : Generator32 T a Ω P h l ρ u v M)
    (j : Fin 2) (b : Frequency d) :
    ClosedGen32 (T.generator Ω a P h l b j) ∧
    ∀ n, ClosedGen32 (generator25 (T.steps n) Ω a P h l b j) := by
  obtain ⟨Q,W,_,hq,hw⟩ := g j
  exact ⟨closedGen32_of_split (hq b),fun n => closedGen32_of_split (hw n b)⟩

theorem Generator32.graph (g : Generator32 T a Ω P h l ρ u v M) (j : Fin 2) :
    ∃ (R : Point d → graph32 a →L[ℂ] Space25) (U : ℕ → Point d → graph32 a →L[ℂ] Space25),
      GenJets32 ρ (1 + genBound32 u v M) (genTail32 u v M) R U ∧
      (∀ τ < ρ, ∀ m : ℕ, m ≠ 0 → ∀ z ∈ strip d τ,
        ‖iteratedFDeriv ℂ m R z‖ ≤ genBound32 u v M * (m / (ρ - τ)) ^ m) ∧
      (∀ b x k, R (lift b) x k = T.generator Ω a P h l b j (state32 a x) k) ∧
      (∀ n b x k, U n (lift b) x k =
        generator25 (T.steps n) Ω a P h l b j (state32 a x) k) := by
  obtain ⟨Q,W,J,hq,hw⟩ := g j
  exact ⟨_,_,full32_jets a J,fun _ ht _ hm _ hz => full32_positive a J ht hm hz,
    fun b x k => (full32_apply x (Q (lift b)) k).trans
    (hq b _ k).symm,fun n b x k => (full32_apply x (W n (lift b)) k).trans (hw n b _ k).symm⟩

end KAMDrift.MatrixNF

end
end

/- KAMSeries.Drive -/
section

/-! The original Wiener source supplies the analytic input on every common
strip. The same estimates work simultaneously for both fixed channels. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {T : Train26 d} {F G : ℕ → Point d → ℂ}
  {C : ℕ → Point d → Op26} {u v : ℕ → ℝ} {ρ M : ℝ}
  {a : ℕ → ℝ} {Ω : Frequency d}

/-- Uniform convergence of smooth finite Fourier sums directly at the
available strip width. No additional differentiation loss here. -/
theorem synth32_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : Mode d → E} (hf : Wiener ρ f) :
    ContDiffOn ℂ ∞ (synth f) (strip d ρ) := by
  let g (k : Mode d) (z : Point d) := plane k z • f k
  have h : TendstoUniformlyOn (fun t : Finset (Mode d) => fun z => ∑ i ∈ t, g i z)
      (synth f) atTop (strip d ρ) :=
    tendstoUniformlyOn_tsum hf (fun i _ hz => term_bound f hz i)
  refine KAMGeneral.Ten.hol_limit (strip_open d ρ) (fun t => ?_) h
  apply ContDiffOn.sum
  intro i _
  have hi : ContDiff ℂ ∞ (g i) := by
    unfold g plane
    fun_prop
  exact hi.contDiffOn

theorem source32_smooth {P : Point d → HS} (hp : ContDiffOn ℂ ∞ P (strip d ρ))
    (h l : ℝ) (j : Fin 2) :
    ContDiffOn ℂ ∞ (source32 P h l j) (strip d ρ) :=
  (mv.contDiff.comp_contDiffOn hp).add contDiffOn_const

theorem source32_bound {f : MatrixData d} (hf : Wiener ρ f) (hm : size ρ f ≤ M)
    {h l : ℝ} (hw : Window24 (h,l)) (j : Fin 2) (z : Point d) (hz : z ∈ strip d ρ) :
    ‖source32 (synth (twin23 ∘ f)) h l j z‖ ≤ 2*M + 1/32 := by
  unfold source32
  rw [twin_synth23 hf hz]
  refine norm_add_le_of_le ((mv_norm_le _).trans ((twin_bound23 _).trans
    (mul_le_mul_of_nonneg_left ((hf.norm_synth hz).trans hm) (by norm_num)))) ?_
  rw [norm_smul,Complex.norm_I,one_mul]
  exact blocks_bound27 hw j

theorem Routing32.wiener (D : Routing32 T ρ F G C u v) (H : Control27 T a Ω)
    (he : ∀ n b, C n (lift b) = H.C n (base25 b))
    {r : ℝ} (hr : ρ ≤ r) {f : MatrixData d} (hf : Wiener r f) (hm : size r f ≤ M)
    {h l : ℝ} (hw : Window24 (h,l)) :
    Generator32 T a Ω (synth (twin23 ∘ f)) h l ρ u v (2*M + 1/32) :=
  D.generator H he (source32_smooth (synth32_smooth ((twin_wiener23 hf).restrict hr)) h l)
    (fun j z hz => source32_bound hf hm hw j z (mem_larger hz hr))

namespace TwoAngles

theorem generator32 {T : Train26 2} {Ω : Frequency 2}
    {F G : ℕ → Point 2 → ℂ} {C : ℕ → Point 2 → Op26}
    (J : Frame32 T ρ F G u) (H : Control27 T levels25 Ω)
    (hc : ∀ n, ContDiffOn ℂ ∞ (C n) (strip 2 ρ))
    (he : ∀ n b, C n (lift b) = H.C n (base25 b))
    (hv : Summable v) (hd : ∀ n z, z ∈ strip 2 ρ → ‖C n z‖ ≤ v n)
    (hr : ρ < 1) {h l : ℝ} (hw : Window24 (h,l)) :
    Generator32 T levels25 Ω drive23 h l ρ u v (2 * mass 1 amplitude20 + 1/32) := by
  have D : Routing32 T ρ F G C u v := ⟨J,hc,hv,hd⟩
  exact D.wiener H he hr.le (small 1 cross_example24.1).1
    (small 1 cross_example24.1).2.2 hw

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMSeries.Join -/
section

/-! Coupling a strip of complete Fourier signals to a prescribed source.
No bound on the free diagonal or on the individual gaps is needed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ρ σ r : ℝ}

namespace Layers32.Gaps
variable {L : Layers32 d ρ} {a g : ℕ → ℝ}

theorem routed (H : L.Gaps a g) (Ω : Frequency d) (hp : 0 < σ) (hs : σ < ρ) :
    Routing32 L.train σ L.F L.G (H.correction Ω) L.b (L.price g Ω σ) :=
  ⟨L.frame.narrow hp hs.le,H.smooth hs Ω,H.summable Ω σ,H.bound hs Ω⟩

theorem wiener (H : L.Gaps a g) (Ω : Frequency d) (hp : 0 < σ) (hs : σ < ρ)
    (hr : σ ≤ r) {f : MatrixData d} (hf : Wiener r f) {M : ℝ} (hm : size r f ≤ M)
    {h l : ℝ} (hw : Window24 (h,l)) :
    Generator32 L.train a Ω (synth (twin23 ∘ f)) h l σ L.b (L.price g Ω σ)
      (2*M + 1/32) := by
  let hc := (H.tame Ω).control.some
  exact (H.routed Ω hp hs).wiener hc (H.trace Ω hc) hr hf hm hw

end Layers32.Gaps

namespace TwoAngles
variable {Ω ν : Frequency 2} {K : Set (Frequency 2 × ℝ)}

def Result32 (L : Layers32 2 ρ) (g : ℕ → ℝ) (Ω ν : Frequency 2)
    (Ψ : Flows24 2) (Z : Chart24 2) (v : ℝ) : Prop :=
  Outcome31 L.train Ω ν Ψ Z v ρ ∧
  (∀ N, Extends25 (L.train.steps N) ρ) ∧
  Jets31 ρ L.b (L.train.complexFront L.F) (L.train.complexTop L.F) ∧
  Jets31 ρ L.b (L.train.complexBack L.G) (L.train.complexBottom L.G) ∧
  ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ h l, Window24 (h,l) →
    Generator32 L.train levels25 Ω drive23 h l σ L.b (L.price g Ω σ)
      (2 * mass 1 amplitude20 + 1/32)

def Family32 (Ω ν : Frequency 2) (Ψ : Flows24 2) (Z : Chart24 2) (v : ℝ) : Prop :=
  ∀ ρ : ℝ, ρ ≤ 1/2 → ∀ (L : Layers32 2 ρ) (g : ℕ → ℝ),
    L.Gaps levels25 g → Result32 L g Ω ν Ψ Z v

def Shared32 (Ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) : Prop :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ v : ℝ) (Z : Chart24 2),
    Dynamics24 Ω levels25 drive23 Ψ ∧ (Ω,v) ∈ K ∧ 0 < δ ∧ Free18 (Fin.append ν Ω) δ 6 ∧
    Family32 Ω ν Ψ Z v

theorem Witness24.shared32 (H : Witness24 Ω K) : Shared32 Ω K := by
  obtain ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,ht⟩ := H
  refine ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,fun ρ hle L g hg => ?_⟩
  let T := L.train
  have hh := L.frame.hol
  have ha := hg.tame Ω
  have hb : Train26.SameBase Ψ Ω := fun p => (hΨ.flow p).base
  refine ⟨⟨hh.1,hh.2,ha.domain,ha.domain_inv,hΨ.live drive_cont27 ha,T.time_uniform hΨ,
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
  let Hc := ha.control.some
  exact generator32 (L.frame.narrow hp hs.le) Hc (hg.smooth hs Ω)
    (hg.trace Ω Hc) (hg.summable Ω σ) (hg.bound hs Ω) (by linarith) hw

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMSeries.Barrier -/
section

/-! A single layer with a full Fourier packet can have a finite maximal
holomorphic strip. The obstruction is already visible on one imaginary ray.
The finite partial-sum lower bound passes to its endpoint without assigning
a value to a divergent Fourier sum there. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor Filter Topology
variable {r R ρ t : ℝ}

def spin32 (r R : ℝ) (z : Point 2) : ℂ :=
  Complex.exp ((packet32 r R 0).ext z * Complex.I)

def growth32 (r R : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((packet32 r R 0).cwave n (corner31 t) * Complex.I).re

theorem spin32_lift (r R : ℝ) (b : Frequency 2) :
    spin32 r R (lift b) = (Circle.exp ((packet32 r R 0).val (base25 b)) : ℂ) := by
  rw [spin32,Signal32.ext_lift,Circle.coe_exp]

theorem spin32_diff (r : ℝ) (hR : 0 < R) : DifferentiableOn ℂ (spin32 r R) (strip 2 R) := by
  intro z hz
  obtain ⟨s,_,hs,hz'⟩ := inner31 hR hz
  have hd := (packet32_good r hs 0).ext_diff.differentiableAt ((strip_open 2 s).mem_nhds hz')
  exact (hd.mul_const Complex.I).cexp.differentiableWithinAt

theorem growth32_cont (r R : ℝ) (n : ℕ) : Continuous (growth32 r R n) := by
  exact Complex.continuous_re.comp
    ((((packet32 r R 0).cwave_smooth n).continuous.comp
      (show Continuous corner31 by unfold corner31; fun_prop)).mul continuous_const)

theorem growth32_exp (r R : ℝ) (n : ℕ) (t : ℝ) :
    Real.exp (growth32 r R n t) = ‖ext31 (tower31 n) (amp31 r R n) (corner31 t)‖ := by
  rw [growth32,← Complex.norm_exp]
  simp only [Signal32.cwave,Signal32.arg,packet32,Pi.zero_apply,Complex.ofReal_zero,add_zero,ext31]

theorem growth32_nonneg (hr : 0 ≤ r) (R : ℝ) (n : ℕ) (ht : 0 ≤ t) :
    0 ≤ growth32 r R n t := by
  have hp : polarity (tower31 0) = polarity (tower31 n) := by
    funext i
    fin_cases i <;> simp [polarity,tower31]
    exact fun h => ((by positivity : 0 ≤ (n:ℝ) + 1).not_gt h).elim
  rw [← Real.one_le_exp_iff,growth32_exp,corner31,hp,ext31_ray,
    Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,Real.one_le_exp_iff]
  refine mul_nonneg (mul_nonneg hr (Real.exp_pos _).le) ?_
  rw [Real.sinh_eq]
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr
    (neg_le_self (mul_nonneg ht (length31_nonneg _))))) (by norm_num)

theorem growth32_edge (hr : 0 ≤ r) (hR : 0 < R) (n : ℕ) :
    r * (1 - Real.exp (-(4*R))) / 2 ≤ growth32 r R n R := by
  rw [← Real.exp_le_exp,growth32_exp,corner31_value,Complex.norm_real,
    Real.norm_eq_abs,Real.abs_exp,Real.exp_le_exp]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left (Real.exp_le_exp.mpr ?_) _) hr
  nlinarith only [mul_nonneg hR.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem spin32_bound (hr : 0 ≤ r) (ht : 0 < t) (ht' : t < R) (N : ℕ) :
    (∑ i ∈ Finset.range N, growth32 r R i t) ≤ ‖spin32 r R (corner31 t)‖ := by
  let S := packet32 r R 0
  obtain ⟨s,hs,hs'⟩ := exists_between ht'
  have hz := corner31_inside ht hs
  have hc : Summable (fun i => S.cwave i (corner31 t)) :=
    Summable.of_norm_bounded (packet32_good r hs' 0).weighted.summable
      (fun i => S.cwave_le i hz)
  have hm := hc.mul_right Complex.I
  rw [spin32,Complex.norm_exp,Signal32.ext,← tsum_mul_right,Complex.re_tsum hm]
  exact ((Complex.hasSum_re hm.hasSum).summable.sum_le_tsum (Finset.range N) (fun i _ =>
    growth32_nonneg hr R i ht.le)).trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _))

theorem packet32_maximal (hr : 0 < r) (hR : 0 < R) :
    (∃ F : Point 2 → ℂ, DifferentiableOn ℂ F (strip 2 ρ) ∧
      ∀ b, F (lift b) = (Circle.exp ((packet32 r R 0).val (base25 b)) : ℂ)) ↔ ρ ≤ R := by
  refine ⟨?_,fun h => ⟨spin32 r R,(spin32_diff r hR).mono
    (fun _ hz j => (hz j).trans_le h),spin32_lift r R⟩⟩
  rintro ⟨F,hF,he⟩
  by_contra! h
  have hsame : Set.EqOn F (spin32 r R) (strip 2 R) :=
    polystrip_identity (hF.mono fun _ hz j => (hz j).trans h) (spin32_diff r hR)
      (fun b => (he b).trans (spin32_lift r R b).symm)
  have hc : ContinuousAt (fun t => ‖F (corner31 t)‖) R :=
    ((hF.continuousOn.continuousAt ((strip_open 2 ρ).mem_nhds (corner31_inside hR h))).comp
      (show Continuous corner31 by unfold corner31; fun_prop).continuousAt).norm
  let c := r * (1 - Real.exp (-(4*R))) / 2
  have hpos : 0 < c := by
    have hh := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -(4*R) < 0))
    unfold c
    positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (‖F (corner31 R)‖ / c)
  have hb : (∑ i ∈ Finset.range N, growth32 r R i R) ≤ ‖F (corner31 R)‖ := by
    have hp : Continuous (fun t => ∑ i ∈ Finset.range N, growth32 r R i t) :=
      continuous_finsetSum _ fun i _ => growth32_cont r R i
    refine le_of_tendsto_of_tendsto
      (hp.continuousWithinAt (x := R) (s := Set.Iio R))
      (hc.continuousWithinAt (s := Set.Iio R)) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hR)]
      with t ht ht0
    rw [hsame (corner31_inside ht0 ht)]
    exact spin32_bound hr.le ht0 ht N
  apply ((div_lt_iff₀ hpos).mp hN).not_ge
  refine le_trans ?_ hb
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.range N) (fun i _ => growth32_edge hr.le hR i)

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMSeries.Example -/
section

/-! Each of infinitely many noncommuting links carries infinitely many
mixed frequencies. The spectral gaps along the spoke graph grow cubically. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {r R ρ : ℝ}

def forest32 (r : ℝ) (hp : 0 < ρ) (hr : ρ < R) (δ : ℕ → ℕ → ℝ) :
    Layers32 2 ρ where
  mask n := .pair (start25 0) (highSpokes27.leaf n) (highSpokes27.sep n)
  signal n := packet32 (highAmp27 r n) R (δ n)
  pos := hp
  good n := packet32_good _ hr _
  summable := by
    simp only [packet32_cost _ hr]
    exact (highAmp27_sum r).mul_right _

variable (hp : 0 < ρ) (hr : ρ < R)

theorem forest32_cost (r : ℝ) (δ : ℕ → ℕ → ℝ) (n : ℕ) :
    (forest32 r hp hr δ).b n = |highAmp27 r n| * factor32 ρ R :=
  packet32_cost _ hr _

theorem forest32_profile (r : ℝ) (δ : ℕ → ℕ → ℝ) :
    (fun n => highGap27 n * (forest32 r hp hr δ).b n) =
      (fun n => |geometric26 r n| * factor32 ρ R) := by
  funext n
  rw [forest32_cost,← mul_assoc,congrFun (highAmp27_cost r) n]

theorem forest32_gaps (r : ℝ) (δ : ℕ → ℕ → ℝ) :
    (forest32 r hp hr δ).Gaps levels25 highGap27 := by
  refine ⟨fun n => (highGap27_pos n).le,fun n => (highGap27_exact n).le,?_⟩
  rw [forest32_profile]
  exact (geometric26_sum r).mul_right _

theorem forest32_sum (r : ℝ) (δ : ℕ → ℕ → ℝ) :
    (∑' n, highGap27 n * (forest32 r hp hr δ).b n) = 2 * |r| * factor32 ρ R := by
  rw [forest32_profile,tsum_mul_right,geometric26_cost]

theorem forest32_full (h : r ≠ 0) (δ : ℕ → ℕ → ℝ) (n : ℕ) :
    let S := (forest32 r hp hr δ).signal n
    Function.Injective S.k ∧ Tendsto (fun i => length₁ (S.k i)) atTop atTop ∧
      ∀ i, S.u i ≠ 0 ∧ 0 < S.k i 0 ∧ S.k i 1 < 0 := by
  have hn : highAmp27 r n ≠ 0 := by
    unfold highAmp27 geometric26
    exact div_ne_zero (mul_ne_zero h (by positivity)) (highGap27_pos n).ne'
  exact packet32_active hn R (δ n)

theorem forest32_width (h : 0 < r) (n : ℕ) (s : ℝ) :
    ((forest32 r hp hr 0).train.link n).phase.Extends s ↔ s ≤ R := by
  have hn : 0 < highAmp27 r n := by
    unfold highAmp27 geometric26
    exact div_pos (by positivity) (highGap27_pos n)
  exact packet32_maximal hn (hp.trans hr)

theorem forest32_step (h : 0 < r) (n : ℕ) :
    (forest32 r hp hr 0).train.stepOp crest31 n =
      (highStar27 (0 : Fin 2) (r * factor32 0 R)).stepOp (crest26 2) n := by
  apply ContinuousLinearMap.ext
  intro x
  rw [highStar27,star27_step,Train26.stepOp,Mask25.clm_apply]
  change turn25 (start25 0) (highSpokes27.leaf n)
    (Circle.exp ((packet32 (highAmp27 r n) R 0).val (base25 ![0,-(Real.pi/2)]))) x = _
  have hn : 0 < highAmp27 r n := by
    unfold highAmp27 geometric26
    exact div_pos (by positivity) (highGap27_pos n)
  rw [packet32_crest hn.le (hp.trans hr)]
  have he : highAmp27 r n * factor32 0 R = highAmp27 (r * factor32 0 R) n := by
    unfold highAmp27 geometric26
    ring
  rw [he]

theorem forest32_noncommute (h : 0 < r) (hs : r * factor32 0 R < Real.pi)
    {i j : ℕ} (hij : i ≠ j) :
    ¬ Commute ((forest32 r hp hr 0).train.stepOp crest31 i)
      ((forest32 r hp hr 0).train.stepOp crest31 j) := by
  rw [forest32_step hp hr h,forest32_step hp hr h]
  apply star27_noncommute _ _ _ _ _ hij
  exact highAmp27_small (mul_pos h (factor32_pos (hp.trans hr))) hs

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMSeries.Visible -/
section

/-! In a fresh-leaf product the analytic obstruction of any one full packet
is inherited by both operator limits. The other phases are unrestricted. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor
variable {r R ρ : ℝ}

theorem packet32_odd (r R : ℝ) (b : Frequency 2) :
    (packet32 r R 0).val (base25 (-b)) = -(packet32 r R 0).val (base25 b) := by
  rw [Signal32.val,Signal32.val,← tsum_neg]
  refine tsum_congr fun i => ?_
  simp only [Signal32.wave_base,packet32,Pi.zero_apply,add_zero,mode,Pi.neg_apply,mul_neg,
    Finset.sum_neg_distrib,Real.sin_neg]

theorem packet32_diagonal {A : Point 2 → Op26} (hr : 0 < r) (hR : 0 < R)
    (hd : DifferentiableOn ℂ A (strip 2 ρ)) (i : ℕ)
    (he : ∀ b, A (lift b) (atom25 i) i =
      (1 + (Circle.exp ((packet32 r R 0).val (base25 b)) : ℂ)) / 2) :
    ρ ≤ R := by
  apply (packet32_maximal hr hR).mp
  refine ⟨fun z => 2 * A z (atom25 i) i - 1,
    ((differentiableOn_const _).mul (coord31_hol hd _ _)).sub (differentiableOn_const _),?_⟩
  intro b
  refine (congrArg (fun z : ℂ => 2*z-1) (he b)).trans ?_
  dsimp only
  ring

theorem packet32_ceiling (S : Spokes27) (T : Train26 2)
    (hm : ∀ n, (T.link n).mask = Mask25.pair (start25 0) (S.leaf n) (S.sep n))
    (hr : 0 < r) (hR : 0 < R) (n : ℕ)
    (hp : ∀ p, (T.link n).phase.val p = Circle.exp ((packet32 r R 0).val p))
    (h : Train26.Hol ρ T.top ∨ Train26.Hol ρ T.bottom) :
    ρ ≤ R := by
  rcases h with ⟨A,hd,he⟩ | ⟨A,hd,he⟩
  · apply packet32_diagonal hr hR hd (S.leaf n)
    intro b
    rw [he,S.read31 T hm,hp]
  have hneg : DifferentiableOn ℂ (fun z => A (-z)) (strip 2 ρ) := by
    refine hd.comp differentiableOn_id.neg ?_
    intro z hz j
    change |(-z j).im| < ρ
    rw [Complex.neg_im,abs_neg]
    exact hz j
  apply packet32_diagonal hr hR hneg (S.leaf n)
  intro b
  have hb : -lift b = lift (-b) := by funext i; simp [lift]
  change A (-lift b) (atom25 (S.leaf n)) (S.leaf n) = _
  rw [hb,he,Train26.inverse31_diag,S.read31 T hm,hp,packet32_odd,Circle.exp_neg,
    Circle.coe_inv_eq_conj]
  simp

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMSeries.Sharp -/
section

/-! One fixed train, including its fixed real cost field, works on every
inner strip. Only the complex majorant varies in the gluing argument. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {r R ρ σ : ℝ} (hp : 0 < ρ) (hr : ρ < R)

theorem forest32_inner (r : ℝ) (δ : ℕ → ℕ → ℝ) (hs : 0 < σ) (hs' : σ < R) :
    let L := forest32 r hp hr δ
    Frame32 L.train σ L.F L.G (forest32 r hs hs' δ).b := by
  let J := (forest32 r hs hs' δ).frame
  exact ⟨hs,J.nonneg,J.summable,J.forward,J.backward,J.real,J.inv,J.left,J.right⟩

theorem forest32_sharp (h : 0 < r) (hs : 0 < σ) :
    let T := (forest32 r hp hr 0).train
    (Train26.Hol σ T.top ↔ σ ≤ R) ∧ (Train26.Hol σ T.bottom ↔ σ ≤ R) := by
  let T := (forest32 r hp hr 0).train
  have hn : 0 < highAmp27 r 0 := by
    unfold highAmp27 geometric26
    exact div_pos (by positivity) (highGap27_pos 0)
  have hc : Train26.Hol σ T.top ∨ Train26.Hol σ T.bottom → σ ≤ R :=
    packet32_ceiling highSpokes27 T (fun _ => rfl) hn (hp.trans hr) 0 (fun _ => rfl)
  exact ⟨⟨fun hx => hc (.inl hx),fun he => Train26.hol31_glue hs fun _ h₁ h₂ =>
      (forest32_inner hp hr r 0 h₁ (h₂.trans_le he)).hol.1⟩,
    ⟨fun hx => hc (.inr hx),fun he => Train26.hol31_glue hs fun _ h₁ h₂ =>
      (forest32_inner hp hr r 0 h₁ (h₂.trans_le he)).hol.2⟩⟩

/-- The boundary of the weighted coefficient test need not be excluded
from the set of admissible open strips. No individual phase is entire. -/
theorem forest32_endpoint (h : 0 < r) :
    let L := forest32 r hp hr 0
    (∀ n, ¬ (L.signal n).Good R ∧ (L.train.link n).phase.Extends R ∧
      ¬ (L.train.link n).phase.Entire) ∧
      Train26.Hol R L.train.top ∧ Train26.Hol R L.train.bottom := by
  have hx := forest32_sharp hp hr h (hp.trans hr)
  refine ⟨fun n => ?_,hx.1.mpr le_rfl,hx.2.mpr le_rfl⟩
  have hn : 0 < highAmp27 r n := by
    unfold highAmp27 geometric26
    exact div_pos (by positivity) (highGap27_pos n)
  refine ⟨fun hg => (lt_irrefl R) ((packet32_iff hn.ne' 0).mp hg),
    (forest32_width hp hr h n R).mpr le_rfl,fun he => ?_⟩
  have hh := (forest32_width hp hr h n (R+1)).mp (he.extendsOn (R+1))
  linarith

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMSeries.PacketRate -/
section

/-! With decay ratio one half the speed at the origin collapses to one
nonresonant divisor, although all infinitely many coefficients are active. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor Filter Topology

theorem packet32_log_half : (1:ℝ)/2 < Real.log 2 := by
  have h := Real.add_one_lt_exp (show -((1:ℝ)/2) ≠ 0 by norm_num)
  rw [Real.exp_neg] at h
  rw [Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ) < 2)]
  rw [lt_inv_comm₀ (by norm_num : (0:ℝ) < -(1/2 : ℝ) + 1) (Real.exp_pos _)] at h
  simpa only [show (-((1:ℝ)/2)+1)⁻¹ = 2 by norm_num] using h

theorem packet32_step (r : ℝ) (n : ℕ) :
    amp31 r (Real.log 2) (n+1) = amp31 r (Real.log 2) n / 2 := by
  dsimp only [amp31]
  push_cast
  rw [show -Real.log 2 * ((n:ℝ) + 1 + 2) = -Real.log 2 * ((n:ℝ) + 2) + -Real.log 2 by ring,
    Real.exp_add,Real.exp_neg (Real.log 2),Real.exp_log (by norm_num : (0:ℝ) < 2)]
  ring

theorem packet32_speed (r : ℝ) (ω : Frequency 2) (n : ℕ) :
    (packet32 r (Real.log 2) 0).speed n ω (base25 0) =
      amp31 r (Real.log 2) n * ((n + 1 : ℝ) * ω 0 - ω 1) := by
  rw [Signal32.speed_base]
  simp [packet32,tower31_mode]

theorem packet32_rate (r : ℝ) (ω : Frequency 2) :
    (packet32 r (Real.log 2) 0).rate ω (base25 0) =
      4 * amp31 r (Real.log 2) 1 * mode (tower31 1) ω := by
  let f (i : ℕ) := (packet32 r (Real.log 2) 0).speed i ω (base25 0)
  have hs : Summable f :=
    (packet32_good r packet32_log_half 0).speed_sum (by norm_num) ω _
  have he (i : ℕ) : f i = -4 * f (i+1+1) - -4 * f (i+1) := by
    unfold f
    rw [packet32_speed,packet32_speed,packet32_speed,packet32_step r (i+1),packet32_step r i]
    push_cast
    ring
  have hsum (n : ℕ) : ∑ i ∈ Finset.range n, f i = -4 * f (n+1) - -4 * f 1 := by
    refine (Finset.sum_congr rfl (fun i _ => he i)).trans ?_
    exact Finset.sum_range_sub (fun i => -4 * f (i+1)) n
  have ht : Tendsto (fun n : ℕ => f (n+1)) atTop (𝓝 0) :=
    hs.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
  have h := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
    (((ht.const_mul (-4)).sub_const (-4*f 1)).congr' (Eventually.of_forall fun n => (hsum n).symm))
  change (∑' i, f i) = _
  rw [h]
  simp only [f,packet32_speed,tower31_mode]
  ring

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMSeries.Entries -/
section
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} (S : Spokes27) (T : Train26 d)
  (hm : ∀ n, (T.link n).mask = Mask25.pair (start25 0) (S.leaf n) (S.sep n))
  (hz : ∀ n, (T.link n).phase.val (base25 0) = 1)
include hm hz

theorem read32_front_zero (x : Space25) (n : ℕ) :
    T.front (base25 0) n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply,ih]
    rw [hm,hz]
    exact turn25_one _ _ x

theorem read32_top_zero (x : Space25) : T.top (base25 0) x = x := by
  refine tendsto_nhds_unique (T.front_apply_lim (base25 0) x)
    (tendsto_const_nhds.congr' ?_)
  exact Eventually.of_forall fun n => (read32_front_zero S T hm hz x n).symm

theorem read32_bottom_zero (x : Space25) : T.bottom (base25 0) x = x := by
  have h := T.bottom_top (base25 0) x
  rw [read32_top_zero S T hm hz] at h
  exact h

variable (ω : Frequency d) (x : Space25) (v : ℕ → ℂ)

theorem read32_next (n k : ℕ) :
    T.jet ω (base25 0) x v (n+1) k =
    T.jet ω (base25 0) x v n k +
      symbol ((T.link n).phase.rate ω (base25 0)) * avg25 (start25 0) (S.leaf n) x * beam25 (start25 0) (S.leaf n) k := by
  rw [Train26.jet,read32_front_zero S T hm hz]
  rw [hm,hz]
  simp [Mask25.push,push25,Link25.coeff]

theorem read32_jet (n m : ℕ) :
    T.jet ω (base25 0) x v m (S.leaf n) =
    v (S.leaf n) + if n < m then symbol ((T.link n).phase.rate ω (base25 0)) * avg25 (start25 0) (S.leaf n) x else 0 := by
  induction m with
  | zero => simp [Train26.jet]
  | succ m ih =>
    rw [read32_next S T hm hz,ih]
    by_cases e : n = m
    · subst m
      simp [beam25_right (S.sep n)]
    have he : n < m+1 ↔ n < m := by omega
    simp only [beam25_off (S.sep n).symm (S.inj.ne e),mul_zero,add_zero,he]

theorem read32_velocity (n : ℕ) :
    T.velocity ω (base25 0) x v (S.leaf n) =
    v (S.leaf n) + symbol ((T.link n).phase.rate ω (base25 0)) * avg25 (start25 0) (S.leaf n) x := by
  apply Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop n] with m hlt
  simp only [read32_jet S T hm hz,if_pos hlt]

theorem read32_change (G : Lin25 d) (m : Fin 2) (n : ℕ) :
    T.change ω G 0 m x (S.leaf n) =
      G 0 m x (S.leaf n) + symbol ((T.link n).phase.rate ω (base25 0)) * avg25 (start25 0) (S.leaf n) x := by
  simp only [Train26.change,read32_bottom_zero S T hm hz,read32_velocity S T hm hz]

theorem read32_column (G : Lin25 d) (m : Fin 2) (n : ℕ) :
    T.change ω G 0 m (atom25 (start25 0)) (S.leaf n) =
      G 0 m (atom25 (start25 0)) (S.leaf n) + symbol ((T.link n).phase.rate ω (base25 0)) / 2 := by
  rw [read32_change S T hm hz,avg25,atom25,lp.single_apply_ne _ _ _ (S.sep n).symm,
    lp.single_apply_self]
  ring


omit hm hz
namespace TwoAngles
variable {ρ r δ : ℝ} {ν ξ : Frequency 2} (h l : ℝ) (m : Fin 2)
  (hp : 0 < ρ) (hr : ρ < Real.log 2)

theorem forest32_entry (r : ℝ) (n : ℕ) :
    (forest32 r hp hr 0).train.generator ξ levels25 drive23 h l 0 m
      (atom25 (start25 0)) (highSpokes27.leaf n) =
        symbol (4 * amp31 (highAmp27 r n) (Real.log 2) 1 * mode (tower31 1) ξ) / 2 := by
  let L := forest32 r hp hr 0
  have he (j : ℕ) : (L.train.link j).phase.val (base25 0) = 1 := by
    change Circle.exp ((packet32 (highAmp27 r j) (Real.log 2) 0).val (base25 0)) = 1
    rw [packet32_origin,Circle.exp_zero]
  have e := read32_column highSpokes27 L.train (fun _ => rfl) he ξ
    (source25 levels25 drive23 (blocks25 h l)) m n
  have ht : (L.train.link n).phase.rate ξ (base25 0) =
      4 * amp31 (highAmp27 r n) (Real.log 2) 1 * mode (tower31 1) ξ :=
    packet32_rate _ _
  rw [show highSpokes27.leaf n = slot23 1 (Nat.pair (n+1) n) from rfl,
    raw27_zero,zero_add,ht] at e
  exact e

theorem forest32_visible (h₀ : r ≠ 0) (hd : 0 < δ)
    (hf : Free18 (Fin.append ν ξ) δ 6) (n : ℕ) :
    (forest32 r hp hr 0).train.generator ξ levels25 drive23 h l 0 m
      (atom25 (start25 0)) (highSpokes27.leaf n) ≠ 0 := by
  have hn : highAmp27 r n ≠ 0 := by
    unfold highAmp27 geometric26
    exact div_ne_zero (mul_ne_zero h₀ (by positivity)) (highGap27_pos n).ne'
  rw [forest32_entry]
  exact div_ne_zero (symbol_ne_zero
    (abs_pos.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (amp31_ne hn _ 1))
      (tower31_nonzero hd hf 1))) le_rfl) (by norm_num)

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMSeries.Main -/
section

/-! One choice of data for all admissible signals and graph patterns.
The explicit instance has an unbounded Fourier spectrum in every layer. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

def Complete32 (Ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) : Prop :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ v : ℝ) (Z : Chart24 2),
    Dynamics24 Ω levels25 drive23 Ψ ∧ (Ω,v) ∈ K ∧ 0 < δ ∧ Free18 (Fin.append ν Ω) δ 6 ∧
    Family32 Ω ν Ψ Z v ∧
    ∀ r : ℝ, 0 < r → r * factor32 0 (Real.log 2) < Real.pi →
      let L := forest32 r (show (0:ℝ) < 1/2 by norm_num) packet32_log_half 0
      Result32 L highGap27 Ω ν Ψ Z v ∧
      (∀ n, Function.Injective (L.signal n).k ∧
        Tendsto (fun i => length₁ ((L.signal n).k i)) atTop atTop ∧
        ∀ i, (L.signal n).u i ≠ 0 ∧ 0 < (L.signal n).k i 0 ∧ (L.signal n).k i 1 < 0) ∧
      (∀ s, 0 < s → (Train26.Hol s L.train.top ↔ s ≤ Real.log 2) ∧
        (Train26.Hol s L.train.bottom ↔ s ≤ Real.log 2)) ∧
      (∀ i j, i ≠ j → ¬ Commute (L.train.stepOp crest31 i) (L.train.stepOp crest31 j)) ∧
      ∀ h l m n, L.train.generator Ω levels25 drive23 h l 0 m
        (atom25 (start25 0)) (highSpokes27.leaf n) ≠ 0

theorem Shared32.complete {Ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}
    (H : Shared32 Ω K) : Complete32 Ω K := by
  obtain ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,f⟩ := H
  refine ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,f,fun r h hs => ?_⟩
  have hp : (0:ℝ) < 1/2 := by norm_num
  exact ⟨f _ le_rfl _ _ (forest32_gaps hp packet32_log_half r 0),
    forest32_full hp packet32_log_half h.ne' 0,
    fun _ hσ => forest32_sharp hp packet32_log_half h hσ,
    fun _ _ he => forest32_noncommute hp packet32_log_half h hs he,
    fun b l m => forest32_visible b l m hp packet32_log_half h.ne' hd hf⟩

theorem series_example32 :
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss26 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ Ω ∈ S, Ordered28 Ω sizes20 (forcing amplitude20) repeats18 (G Ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Complete31 Ω K ∧ Complete32 Ω K := by
  obtain ⟨_,_,_,_,_,S,hS,_,G,J,K,hR,hL,h⟩ := cross_example24
  refine ⟨S,hS,G,J,K,hR,hL.wave.limit,fun Ω hw => ?_⟩
  obtain ⟨hb,ht⟩ := h Ω hw
  exact ⟨hb.ordered28 (by norm_num) drive_cont27,ht.shared31.complete,ht.shared32.complete⟩

end KAMDrift.MatrixNF.TwoAngles

/-! For the power-law model the test supplies a concrete set of layers
with the required graph and signals, and therefore the dynamical result.
The reverse direction uses the budget hypotheses, not failure of dynamics. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {Ω ν : Frequency 2} {Ψ : Flows24 2} {Z : Chart24 2} {v r R ρ p : ℝ}

theorem Family32.power_iff (H : Family32 Ω ν Ψ Z v) (hp : 0 < ρ) (hle : ρ ≤ 1/2)
    (hr : r ≠ 0) (δ : ℕ → ℕ → ℝ) :
    (∃ L : Layers32 2 ρ, L.signal = packetPower32 r R p δ ∧
      (∀ n, L.mask n = Mask25.pair (start25 0) (highSpokes27.leaf n) (highSpokes27.sep n)) ∧
      L.Gaps levels25 highGap27 ∧ Result32 L highGap27 Ω ν Ψ Z v) ↔ ρ < R ∧ 4 < p := by
  rw [← packetPower32_iff hr δ]
  constructor
  · rintro ⟨L,he,_,hg,_⟩
    rw [← he]
    exact ⟨L.good,L.summable,hg.finite⟩
  rintro ⟨hf,hs,hg⟩
  let L : Layers32 2 ρ :=
    ⟨fun n => Mask25.pair (start25 0) (highSpokes27.leaf n) (highSpokes27.sep n),
      packetPower32 r R p δ,hp,hf,hs⟩
  have hb : L.Gaps levels25 highGap27 :=
    ⟨fun n => (highGap27_pos n).le,fun n => (highGap27_exact n).le,hg⟩
  exact ⟨L,rfl,fun _ => rfl,hb,H ρ hle L highGap27 hb⟩

end KAMDrift.MatrixNF.TwoAngles
end

end
end
