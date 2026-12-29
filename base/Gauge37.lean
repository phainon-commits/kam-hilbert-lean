import Reverse36

/- KAMGauge.Basic -/
section

/-! A scalar quartic perturbation on the full Hilbert pair. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def total37 (x : Pair25) : ℝ := ∑ j, mass21 x j

def kick37 (r : ℝ) (x : Pair25) : Pair25 :=
  Complex.exp (symbol (r * total37 x)) • x

def cubic37 (r : ℝ) (x : Pair25) : Pair25 :=
  symbol (r * total37 x) • x

def quartic37 (r : ℝ) (x : Pair25) : ℝ := r / 4 * (total37 x)^2

end KAMDrift.MatrixNF

end
end

/- KAMGauge.Symplectic -/
section

/-! The nonlinear fibre action is Hamiltonian. Its differential is the
composition of a symplectic transvection and a unitary phase. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

theorem hasFDerivAt_total37 (x : Pair25) :
    HasFDerivAt total37 ((2:ℝ) • pairing21 x) x := by
  have ha (i : Fin 2) : HasFDerivAt (fun y => mass21 y i)
      ((2:ℝ) • (innerSL ℝ (x i)).comp (ContinuousLinearMap.proj i)) x := by
    convert! ((ContinuousLinearMap.proj i : Pair25 →L[ℝ] V).hasFDerivAt
      (x := x)).norm_sq using 1
    ext h
    change (2:ℝ) • ⟪x i,h i⟫_ℝ = (2:ℕ) • ⟪x i,h i⟫_ℝ
    rw [smul_eq_mul,two_smul,two_mul]
  rw [pairing21,Finset.smul_sum]
  exact HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => ha i

theorem hasFDerivAt_quartic37 (r : ℝ) (x : Pair25) :
    HasFDerivAt (quartic37 r) (pairing21 ((-Complex.I) • cubic37 r x)) x := by
  have hd := hasFDerivAt_total37 x
  have hf := (hd.fun_mul hd).const_mul (r/4)
  rw [show quartic37 r = fun y => r/4 * (total37 y * total37 y) by
    funext y; rw [quartic37,pow_two]]
  convert! hf using 1
  ext v
  simp only [pairing21_apply,cubic37,Pi.smul_apply,grad_symbol22,real_inner_smul_left,
    smul_apply,add_apply,smul_eq_mul,← Finset.mul_sum]
  ring

theorem hasFDerivAt_full37 (r : ℝ) (x : Pair25) :
    HasFDerivAt (fun y => rootEnergy21 y + quartic37 r y)
      (pairing21 ((-Complex.I) • (coupled21 root21 x + cubic37 r x))) x := by
  have hd : HasFDerivAt rootEnergy21 (pairing21 ((-Complex.I) • coupled21 root21 x)) x :=
    hasFDerivAt_coupledEnergy21 matrix21_symm x
  convert! hd.add (hasFDerivAt_quartic37 r x) using 1
  ext v
  simp only [add_apply,pairing21_apply,smul_add,Pi.add_apply,inner_add_left,Finset.sum_add_distrib]

/-- The linearized gauge is a rank-one shear followed by a constant rotation. -/
theorem fderiv_kick37 (r : ℝ) (x v : Pair25) :
    fderiv ℝ (kick37 r) x v = Complex.exp (symbol (r * total37 x)) •
      (v + (r * (2 * pairing21 x v)) • (Complex.I • x)) := by
  have hg := (Complex.ofRealCLM.hasFDerivAt.comp x
    ((hasFDerivAt_total37 x).const_mul r)).const_mul Complex.I
  have hd := hg.cexp.smul (hasFDerivAt_id (𝕜 := ℝ) x)
  unfold kick37 symbol
  refine Eq.trans (congrArg (fun D : Pair25 →L[ℝ] Pair25 => D v) hd.fderiv) ?_
  simp only [id_eq,add_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,Function.comp_apply,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,smul_eq_mul,smul_add,smul_smul]
  have H (a : ℝ) (y : Pair25) : a • y = (a:ℂ) • y := by
    funext j
    exact (Complex.coe_smul a (y j)).symm
  rw [H,smul_smul,smul_smul]
  congr 2
  push_cast
  ring

theorem pairing37_phase (z : ℂ) (hz : ‖z‖ = 1) (u v : Pair25) :
    pairing21 (z • u) (z • v) = pairing21 u v := by
  rw [pairing21_apply,pairing21_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply,Pi.smul_apply,realInner_eq_re20,realInner_eq_re20,
    inner_smul_left,inner_smul_right,← mul_assoc,Complex.conj_mul',hz]
  simp

theorem pairing37_shear (x u v : Pair25) (a b : ℝ) :
    pairing21 ((-Complex.I) • (u + a • (Complex.I • x))) (v + b • (Complex.I • x)) =
      pairing21 ((-Complex.I) • u) v + a * pairing21 x v - b * pairing21 x u := by
  have hI (y : V) : ⟪y,Complex.I • y⟫_ℝ = 0 := by
    rw [realInner_eq_re20,inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [pow_two]
  have hneg (y z : V) : ⟪(-Complex.I) • y,Complex.I • z⟫_ℝ = -⟪z,y⟫_ℝ := by
    rw [real_inner_comm y z,realInner_eq_re20,realInner_eq_re20,inner_smul_left,
      inner_smul_right,← mul_assoc,map_neg,Complex.conj_I,neg_neg,Complex.I_mul_I]
    simp
  have hcancel : (-Complex.I) • (a • (Complex.I • x)) = a • x := by
    rw [smul_comm (-Complex.I) a,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  rw [smul_add,hcancel]
  simp only [pairing21_apply,Pi.add_apply,Pi.smul_apply,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,hI,hneg,Finset.sum_add_distrib,
    Fin.sum_univ_two]
  ring

theorem symplectic37 (r : ℝ) (x u v : Pair25) :
    pairing21 ((-Complex.I) • fderiv ℝ (kick37 r) x u) (fderiv ℝ (kick37 r) x v) =
    pairing21 ((-Complex.I) • u) v := by
  have hn : ‖Complex.exp (symbol (r * total37 x))‖ = 1 := by
    simp [Complex.norm_exp,symbol]
  rw [fderiv_kick37,fderiv_kick37,smul_comm (-Complex.I) (Complex.exp _),
    pairing37_phase _ hn,pairing37_shear]
  ring

end KAMDrift.MatrixNF

end
end

/- KAMGauge.Liouville -/
section

/-! A primitive for the change of the fibre Liouville form and a
uniform first derivative bound on the full Banach pair. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ContDiff

theorem pairing37_self (x : Pair25) : pairing21 x x = total37 x := by
  simp only [pairing21_apply,real_inner_self_eq_norm_sq,total37,mass21]

/-- Pullback of the fibre Liouville form by the instantaneous gauge. -/
theorem liouville37 (r : ℝ) (x v : Pair25) :
    pairing21 ((-Complex.I) • kick37 r x) (fderiv ℝ (kick37 r) x v) / 2 =
      pairing21 ((-Complex.I) • x) v / 2 - fderiv ℝ (quartic37 r) x v := by
  have hn : ‖Complex.exp (symbol (r * total37 x))‖ = 1 := by
    simp [Complex.norm_exp,symbol]
  have hs := pairing37_shear x x v 0 (r * (2 * pairing21 x v))
  rw [zero_smul,add_zero,zero_mul,add_zero,pairing37_self] at hs
  rw [fderiv_kick37,kick37,smul_comm (-Complex.I) (Complex.exp _),pairing37_phase _ hn,
    hs,(hasFDerivAt_quartic37 r x).fderiv]
  simp only [pairing21_apply,cubic37,Pi.smul_apply,grad_symbol22,real_inner_smul_left,
    ← Finset.mul_sum]
  ring

theorem pairing37_bound (x v : Pair25) : |pairing21 x v| ≤ 2 * ‖x‖ * ‖v‖ := by
  have h (j : Fin 2) : |⟪x j,v j⟫_ℝ| ≤ ‖x‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_le_pi_norm x j)
      (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _))
  rw [pairing21_apply,Fin.sum_univ_two,mul_assoc,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h 0) (h 1))

theorem kick37_derivative_bound (r : ℝ) (x : Pair25) :
    ‖fderiv ℝ (kick37 r) x - ContinuousLinearMap.id ℝ Pair25‖ ≤ 6 * |r| * ‖x‖^2 := by
  let E := Complex.exp (symbol (r * total37 x))
  have hn : ‖E‖ = 1 := by simp [E,Complex.norm_exp,symbol]
  have he : ‖E - 1‖ ≤ |r| * (2 * ‖x‖ * ‖x‖) := by
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs,abs_mul,← pairing37_self]
    exact mul_le_mul_of_nonneg_left (pairing37_bound _ _) (abs_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  let c := r * (2 * pairing21 x v)
  have hc : ‖c‖ ≤ |r| * (2 * (2 * ‖x‖ * ‖v‖)) := by
    unfold c
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pairing37_bound _ _) (by norm_num)) (abs_nonneg _)
  rw [sub_apply,ContinuousLinearMap.id_apply,fderiv_kick37]
  change ‖E • (v + c • (Complex.I • x)) - v‖ ≤ _
  rw [smul_add,add_sub_right_comm]
  rw [show E • v - v = (E - 1) • v by rw [sub_smul,one_smul]]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,hn,one_mul,norm_smul,norm_smul,Complex.norm_I,one_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _))).trans_eq (by ring)

theorem total37_analytic : ContDiff ℝ ω total37 := by
  unfold total37 mass21
  exact ContDiff.sum fun j _ => (contDiff_apply ℝ V j).norm_sq ℂ

theorem kick37_analytic : ContDiff ℝ ω (fun p : ℝ × Pair25 => kick37 p.1 p.2) := by
  have h : ContDiff ℝ ω (fun p : ℝ × Pair25 => symbol (p.1 * total37 p.2)) :=
    (contDiff_const (c:=Complex.I)).mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_fst.mul (total37_analytic.comp contDiff_snd)))
  exact h.cexp.smul contDiff_snd

theorem cubic37_analytic : ContDiff ℝ ω (fun p : ℝ × Pair25 => cubic37 p.1 p.2) := by
  have h : ContDiff ℝ ω (fun p : ℝ × Pair25 => symbol (p.1 * total37 p.2)) :=
    (contDiff_const (c:=Complex.I)).mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_fst.mul (total37_analytic.comp contDiff_snd)))
  exact h.smul contDiff_snd

end KAMDrift.MatrixNF

end
end

/- KAMGauge.Spin -/
section

/-! Uniform phase rotations, the nonlinear fibre map and its inverse. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {G : Lin25 d}

def turn37 (r : ℝ) (x : Pair25) : Pair25 := Complex.exp (symbol r) • x

theorem turn37_mass (r : ℝ) (x : Pair25) : mass21 (turn37 r x) = mass21 x := by
  funext j
  simp only [turn37,mass21,Pi.smul_apply,spin19_norm]

theorem turn37_total (r : ℝ) (x : Pair25) : total37 (turn37 r x) = total37 x := by
  simp only [total37,turn37_mass]

theorem total37_continuous : Continuous total37 := by
  unfold total37
  simp only [Fin.sum_univ_two]
  exact ((continuous_apply 0).comp (mass21_continuous 2)).add
    ((continuous_apply 1).comp (mass21_continuous 2))

theorem total37_nn (x : Pair25) : 0 ≤ total37 x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem turn37_continuous : Continuous (fun p : ℝ × Pair25 => turn37 p.1 p.2) := by
  unfold turn37 symbol
  fun_prop

theorem turn37_zero (x : Pair25) : turn37 0 x = x := by simp [turn37,symbol]

theorem turn37_turn (a b : ℝ) (x : Pair25) :
    turn37 a (turn37 b x) = turn37 (a+b) x := by
  simp only [turn37,smul_smul,← Complex.exp_add,symbol,Complex.ofReal_add,mul_add]

theorem coupled37_turn (r : ℝ) (x : Pair25) :
    coupled21 root21 (turn37 r x) = turn37 r (coupled21 root21 x) := by
  have hm (y : Pair25) : merge21 (turn37 r y) = turn37 r (merge21 y) := by
    funext j
    fin_cases j
    · exact (smul_add (Complex.exp (symbol r)) (y 0) (y 1)).symm
    exact (smul_sub (Complex.exp (symbol r)) (y 0) (y 1)).symm
  apply Function.LeftInverse.injective (show Function.LeftInverse split21 merge21 from
    split21_merge21)
  rw [merge21_coupled21,hm,hm,merge21_coupled21]
  funext j
  rw [spin21,turn37_mass]
  exact smul_comm (symbol (root21 (mass21 (merge21 x)) j)) (Complex.exp (symbol r)) (merge21 x j)

theorem Linear25.scale37 (hg : Linear25 G) (b : Frequency d) (m : Fin 2)
    (x : Space25) (c : ℂ) (k : ℕ) : G b m (c • x) k = c * G b m x k := by
  have h0 := hg b m 0 0 1 k
  simp only [one_smul,zero_add,one_mul] at h0
  have hh : G b m 0 k = 0 := by
    exact add_left_cancel (show G b m 0 k + G b m 0 k = G b m 0 k + 0 by rw [← h0,add_zero])
  simpa only [add_zero,hh] using hg b m x 0 c k

theorem kick37_total (a : ℝ) (x : Pair25) : total37 (kick37 a x) = total37 x :=
  turn37_total _ _

theorem kick37_pair (a b : ℝ) (x : Pair25) :
    kick37 a (kick37 b x) = kick37 (a+b) x := by
  change turn37 (a * total37 (kick37 b x)) (turn37 (b * total37 x) x) =
    turn37 ((a+b) * total37 x) x
  rw [kick37_total,turn37_turn,add_mul]

theorem kick37_zero (x : Pair25) : kick37 0 x = x := by
  change turn37 (0 * total37 x) x = _
  rw [zero_mul,turn37_zero]

theorem kick37_continuous : Continuous (fun p : ℝ × Pair25 => kick37 p.1 p.2) :=
  turn37_continuous.comp ((continuous_fst.mul
    (total37_continuous.comp continuous_snd)).prodMk continuous_snd)

theorem kick37_dist (a b : ℝ) (x : Pair25) :
    ‖kick37 a x - kick37 b x‖ ≤ |a-b| * total37 x * ‖x‖ := by
  rw [kick37,kick37,← sub_smul,norm_smul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [← sub_mul,abs_mul,abs_of_nonneg (total37_nn x)] using
    phase_lip21 (a * total37 x) (b * total37 x)

theorem kick37_near (a : ℝ) (x : Pair25) :
    ‖kick37 a x - x‖ ≤ |a| * total37 x * ‖x‖ := by
  simpa only [kick37_zero,sub_zero] using kick37_dist a 0 x

end KAMDrift.MatrixNF

end
end

/- KAMGauge.Primitive -/
section

/-! Solve the scalar cohomological equation before constructing a nonlinear
fibre map. The external divisors come from the same joint frequency set.
The multiplier estimate pays for six moments of the input series. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d m : ℕ} {γ t ρ σ : ℝ} {ω : Frequency d} {ν : Frequency m}

theorem Free18.right37 (H : Free18 (Fin.append ν ω) γ t) : Free18 ω γ t := by
  intro k hk
  let l : Mode (m+d) := Fin.append (0 : Mode m) k
  have hl : l ≠ 0 := by
    intro he
    apply hk
    funext j
    simpa only [l,Fin.append_right,Pi.zero_apply] using congrFun he (Fin.natAdd m j)
  have ha : mode l (Fin.append ν ω) = mode k ω := by
    rw [mode,Fin.sum_univ_add]
    simp [l,mode]
  have hb : length₁ l = length₁ k := by
    rw [length₁,Fin.sum_univ_add]
    simp [l,length₁]
  simpa only [ha,hb] using H l hl

theorem Free18.mode_ne37 (hω : Free18 ω γ t) (hp : 0 < γ)
    {k : Mode d} (hk : k ≠ 0) : mode k ω ≠ 0 := by
  intro he
  have h := hω k hk
  rw [he,abs_zero,zero_mul] at h
  linarith

theorem Free18.divisor37 (hω : Free18 ω γ 6) (hp : 0 < γ)
    {k : Mode d} (hk : k ≠ 0) : 1 / |mode k ω| ≤ length₁ k ^ 6 / (3*γ) := by
  have hn := abs_pos.mpr (hω.mode_ne37 hp hk)
  rw [div_le_div_iff₀ hn (by positivity),one_mul,mul_comm (length₁ k ^ 6)]
  simpa using hω k hk

namespace Signal32
variable {S : Signal32 d}

def primitive37 (S : Signal32 d) (ω : Frequency d) : Signal32 d where
  k := S.k
  u n := S.u n / mode (S.k n) ω
  shift n := S.shift n - Real.pi/2

theorem primitive37_le (hn : ∀ i, S.k i ≠ 0) (hω : Free18 ω γ 6) (hp : 0 < γ)
    (σ : ℝ) (i : ℕ) :
    |(S.primitive37 ω).u i| * stripWeight σ ((S.primitive37 ω).k i) ≤
    (|S.u i| * stripWeight σ (S.k i) * length₁ (S.k i) ^ 6) / (3*γ) := by
  have h := mul_le_mul_of_nonneg_left (hω.divisor37 hp (hn i))
    (mul_nonneg (abs_nonneg (S.u i)) (Real.exp_pos (σ * length₁ (S.k i))).le)
  simp only [primitive37,abs_div,stripWeight]
  convert! h using 1 <;> ring

theorem Good.primitive37 (hS : S.Good ρ) (hn : ∀ i, S.k i ≠ 0)
    (hω : Free18 ω γ 6) (hp : 0 < γ) (hs : σ < ρ) :
    (S.primitive37 ω).Good σ := by
  exact ((hS.weighted.moment hs 6).1.div_const (3*γ)).of_nonneg_of_le
    (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (primitive37_le hn hω hp σ)

theorem Good.primitive37_cost (hS : S.Good ρ) (hn : ∀ i, S.k i ≠ 0)
    (hω : Free18 ω γ 6) (hp : 0 < γ) (hs : σ < ρ) :
    (S.primitive37 ω).cost σ ≤ (720 / (ρ-σ)^6 * S.cost ρ) / (3*γ) := by
  obtain ⟨hm,hc⟩ := hS.weighted.moment hs 6
  refine ((hS.primitive37 hn hω hp hs).weighted.summable.tsum_le_tsum
    (primitive37_le hn hω hp σ) (hm.div_const (3*γ))).trans ?_
  rw [tsum_div_const]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_num [Nat.factorial] at hc
  exact hc

theorem primitive37_speed (hn : ∀ i, S.k i ≠ 0) (hω : Free18 ω γ 6) (hp : 0 < γ)
    (p : Ang25 d) (i : ℕ) : (S.primitive37 ω).speed i ω p = S.wave i p := by
  obtain ⟨b,rfl⟩ := (show Function.Surjective (@base25 d) from baseCircle19_surj d) p
  rw [speed_base,wave_base]
  simp only [primitive37,div_mul_cancel₀ _ (hω.mode_ne37 hp (hn i)),← add_sub_assoc,
    Real.cos_sub_pi_div_two]

theorem primitive37_rate (hn : ∀ i, S.k i ≠ 0) (hω : Free18 ω γ 6) (hp : 0 < γ)
    (p : Ang25 d) : (S.primitive37 ω).rate ω p = S.val p :=
  tsum_congr (primitive37_speed hn hω hp p)

end Signal32
end KAMDrift.MatrixNF

end
end

/- KAMGauge.Cotangent -/
section

/-! In local angle coordinates the conjugate actions acquire an extra
term. Its coefficient is fixed by the Liouville pullback identity. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ} {b : E}

def gaugeMap37 (F : E → ℝ) (p : E × Pair25) := kick37 (F p.1) p.2

def gaugeEnergy37 (F : E → ℝ) (p : E × Pair25) := quartic37 (F p.1) p.2

def liftAction37 (F : E → ℝ) (b : E) (x : Pair25) (A : E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  A + ((total37 x)^2 / 4) • fderiv ℝ F b

theorem gaugeMap37_deriv (hf : DifferentiableAt ℝ F b) (x : Pair25) (w : E) (v : Pair25) :
    fderiv ℝ (gaugeMap37 F) (b,x) (w,v) = Complex.exp (symbol (F b * total37 x)) •
      (v + (F b * (2 * pairing21 x v) + total37 x * fderiv ℝ F b w) • (Complex.I • x)) := by
  have h1 := hf.hasFDerivAt.comp (b,x) (hasFDerivAt_fst (𝕜 := ℝ))
  have h2 := (hasFDerivAt_total37 x).comp (b,x) (hasFDerivAt_snd (𝕜 := ℝ))
  have hg := (Complex.ofRealCLM.hasFDerivAt.comp (b,x) (h1.fun_mul h2)).const_mul Complex.I
  have hd := hg.cexp.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := (b,x)))
  unfold gaugeMap37 kick37 symbol
  refine Eq.trans (congrArg (fun D : (E × Pair25) →L[ℝ] Pair25 => D (w,v)) hd.fderiv) ?_
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,Function.comp_apply,ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply,smul_eq_mul,smul_add,smul_smul]
  have H (a : ℝ) (y : Pair25) : a • y = (a:ℂ) • y := by
    funext j
    exact (Complex.coe_smul a (y j)).symm
  rw [H,smul_smul,smul_smul]
  congr 2
  push_cast
  ring!

theorem gaugeEnergy37_deriv (hf : DifferentiableAt ℝ F b) (x : Pair25) (w : E) (v : Pair25) :
    fderiv ℝ (gaugeEnergy37 F) (b,x) (w,v) =
      F b * total37 x * pairing21 x v + ((total37 x)^2 / 4) * fderiv ℝ F b w := by
  have h1 := hf.hasFDerivAt.comp (b,x) (hasFDerivAt_fst (𝕜 := ℝ))
  have h2 := (hasFDerivAt_total37 x).comp (b,x) (hasFDerivAt_snd (𝕜 := ℝ))
  have hd := (h1.mul_const ((4:ℝ)⁻¹)).fun_mul (h2.fun_mul h2)
  unfold gaugeEnergy37 quartic37
  simp only [div_eq_mul_inv,pow_two]
  refine Eq.trans (congrArg (fun D : (E × Pair25) →L[ℝ] ℝ => D (w,v)) hd.fderiv) ?_
  simp only [add_apply,smul_apply,
    Function.comp_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
  ring!

/-- Exact identity on each tangent vector. With λ = A db + ⟨−ix,dx⟩/2,
the pullback is λ − d(F M²/4). No derivative of A occurs in λ. -/
theorem lifted_liouville37 (hf : DifferentiableAt ℝ F b) (x : Pair25)
    (A : E →L[ℝ] ℝ) (w : E) (v : Pair25) :
    liftAction37 F b x A w +
      pairing21 ((-Complex.I) • gaugeMap37 F (b,x)) (fderiv ℝ (gaugeMap37 F) (b,x) (w,v)) / 2 =
    A w + pairing21 ((-Complex.I) • x) v / 2 - fderiv ℝ (gaugeEnergy37 F) (b,x) (w,v) := by
  have hn : ‖Complex.exp (symbol (F b * total37 x))‖ = 1 := by
    simp [Complex.norm_exp,symbol]
  have hs := pairing37_shear x x v 0 (F b * (2 * pairing21 x v) + total37 x * fderiv ℝ F b w)
  rw [zero_smul,add_zero,zero_mul,add_zero,pairing37_self] at hs
  rw [gaugeEnergy37_deriv hf,gaugeMap37_deriv hf]
  change liftAction37 F b x A w + pairing21 ((-Complex.I) • kick37 (F b) x) _ / 2 = _
  rw [kick37,smul_comm (-Complex.I) (Complex.exp _),pairing37_phase _ hn,hs,
    liftAction37,add_apply,smul_apply,smul_eq_mul]
  ring

theorem lifted_inverse37 (F : E → ℝ) (b : E) (x : Pair25) (A : E →L[ℝ] ℝ) :
    gaugeMap37 (-F) (b,gaugeMap37 F (b,x)) = x ∧
      liftAction37 (-F) b (gaugeMap37 F (b,x)) (liftAction37 F b x A) = A := by
  simp only [gaugeMap37,Pi.neg_apply,kick37_pair,neg_add_cancel,kick37_zero,liftAction37,
    kick37_total,fderiv_neg,smul_neg,add_neg_cancel_right,and_self]

theorem kick37_root (r : ℝ) (x : Pair25) :
    rootEnergy21 (kick37 r x) = rootEnergy21 x := by
  have hm : merge21 (kick37 r x) = turn37 (r * total37 x) (merge21 x) := by
    funext j
    fin_cases j
    · exact (smul_add (Complex.exp (symbol (r * total37 x))) (x 0) (x 1)).symm
    exact (smul_sub (Complex.exp (symbol (r * total37 x))) (x 0) (x 1)).symm
  change (2:ℝ)⁻¹ * energy21 matrix21 (merge21 (kick37 r x)) =
    (2:ℝ)⁻¹ * energy21 matrix21 (merge21 x)
  rw [hm]
  simp only [energy21,turn37_mass]

/-- The extended Hamiltonian has the sign convention −A(Ω) for base
velocity Ω. The transformed real action absorbs the whole quartic term. -/
theorem lifted_cancel37 (F : E → ℝ) (b Ω : E) (r : ℝ) (hf : fderiv ℝ F b Ω = r)
    (x : Pair25) (A : E →L[ℝ] ℝ) :
    -liftAction37 F b x A Ω + rootEnergy21 (gaugeMap37 F (b,x)) +
        quartic37 r (gaugeMap37 F (b,x)) =
      -A Ω + rootEnergy21 x := by
  simp only [liftAction37,add_apply,smul_apply,smul_eq_mul,hf,gaugeMap37,kick37_root,
    quartic37,kick37_total]
  ring

namespace Signal32.Good
variable {d : ℕ} {S : Signal32 d} {ρ γ : ℝ} {ω : Frequency d}

theorem trace37_diff (h : S.Good ρ) (hr : 0 < ρ) (ε : ℝ) :
    Differentiable ℝ (fun b : Frequency d => ε * S.val (base25 b)) := by
  have hl : Differentiable ℝ (@lift d) := by unfold lift; fun_prop
  have hE : Differentiable ℝ (fun b : Frequency d => S.ext (lift b)) := fun b =>
    ((h.ext_diff.differentiableAt ((strip_open d ρ).mem_nhds ((real_lift b).mem hr))).restrictScalars
      ℝ).comp b (hl b)
  have ht := (Complex.reCLM.differentiable.comp hE).const_mul ε
  simpa only [Function.comp_def,Complex.reCLM_apply,Signal32.ext_lift,Complex.ofReal_re] using ht

theorem trace37_rate (h : S.Good ρ) (hr : 0 < ρ) (ε : ℝ) (b ω : Frequency d) :
    fderiv ℝ (fun y => ε * S.val (base25 y)) b ω = ε * S.rate ω (base25 b) := by
  have hd : HasDerivAt (fun t : ℝ => b+t • ω) ω 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const ω).const_add b)
  have h1 := (h.trace37_diff hr ε b).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd
    (by simp)
  have h2 := (h.deriv hr ω b 0).const_mul ε
  rw [zero_smul,add_zero] at h2
  exact h1.unique h2

theorem lifted37 (h : S.Good ρ) (hn : ∀ i, S.k i ≠ 0) (hw : Free18 ω γ 6)
    (hp : 0 < γ) (hr : 0 < ρ) (ε : ℝ) (b : Frequency d) (x : Pair25)
    (A : Frequency d →L[ℝ] ℝ) :
    let F := fun y => ε * (S.primitive37 ω).val (base25 y);
    -liftAction37 F b x A ω + rootEnergy21 (gaugeMap37 F (b,x)) +
        quartic37 (ε * S.val (base25 b)) (gaugeMap37 F (b,x)) =
      -A ω + rootEnergy21 x := by
  have hd := (h.primitive37 hn hw hp (half_lt_self hr)).trace37_rate (half_pos hr) ε b ω
  rw [Signal32.primitive37_rate hn hw hp] at hd
  exact lifted_cancel37 _ b ω _ hd x A

end Signal32.Good
end KAMDrift.MatrixNF

end
end

/- KAMGauge.Motion -/
section

/-! Rotation of the coordinate equations. Conservation for an arbitrary
solution follows by undoing its accumulated phase without assuming the
solution has a strong Hilbert derivative. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ω b : Frequency d} {G : Lin25 d} {Φ : Time25 d}
  {x : ℝ → Pair25} {r s g : ℝ → ℝ}

def Eq37 (ω b : Frequency d) (G : Lin25 d) (r : ℝ → ℝ) (x : ℝ → Pair25) : Prop :=
  Continuous x ∧ ∀ t j k, HasDerivAt (fun u => x u j k)
    (G (b+t • ω) j (x t j) k + coupled21 root21 (x t) j k +
      cubic37 (r t) (x t) j k) t

theorem eq37_zero :
    Eq37 ω b G 0 x ↔ Motion25 ω b G (coupled21 root21) x := by
  simp [Eq37,Motion25,cubic37,symbol]

theorem Eq37.turn (H : Eq37 ω b G r x) (hg : Linear25 G)
    (hd : ∀ t, HasDerivAt g ((s t-r t) * total37 (x t)) t) :
    Eq37 ω b G s (fun t => turn37 (g t) (x t)) := by
  refine ⟨turn37_continuous.comp
    ((continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt).prodMk H.1),?_⟩
  intro t j k
  have he : HasDerivAt (fun u => Complex.exp (symbol (g u)))
      (Complex.exp (symbol (g t)) * symbol ((s t-r t) * total37 (x t))) t :=
    ((hd t).ofReal_comp.const_mul Complex.I).cexp
  have hh := he.mul (H.2 t j k)
  rw [coupled37_turn,cubic37,turn37_total]
  simp only [turn37,Pi.smul_apply,hg.scale37,lp.coeFn_smul,smul_eq_mul]
  convert! hh using 1
  simp only [cubic37,Pi.smul_apply,lp.coeFn_smul,smul_eq_mul,symbol,
    Complex.ofReal_mul,Complex.ofReal_sub]
  ring

theorem Eq37.undo (H : Eq37 ω b G r x) (hg : Linear25 G) (hr : Continuous r) :
    Motion25 ω b G (coupled21 root21)
      (fun t => turn37 (-(∫ u in (0:ℝ)..t, r u * total37 (x u))) (x t)) := by
  have hc : Continuous (fun u => r u * total37 (x u)) :=
    hr.mul (total37_continuous.comp H.1)
  apply eq37_zero.mp
  apply H.turn hg
  intro t
  rw [Pi.zero_apply,zero_sub,neg_mul]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).neg

def MassFlow37 (Φ : Time25 d) : Prop := ∀ t y, total37 (Φ t y).2 = total37 y.2

theorem Eq37.conserved (H : Eq37 ω b G r x) (hg : Linear25 G) (hr : Continuous r)
    (hf : Flow25 ω G (coupled21 root21) Φ) (hm : MassFlow37 Φ) (t : ℝ) :
    total37 (x t) = total37 (x 0) := by
  have he := hf.unique b (x 0) _ (H.undo hg hr) (by simp [turn37_zero])
  have ha := congrArg total37 (congrFun he t)
  rw [turn37_total,hm] at ha
  exact ha

theorem Eq37.kick (H : Eq37 ω b G r x) (hg : Linear25 G)
    (hm : ∀ t, total37 (x t) = total37 (x 0))
    (hd : ∀ t, HasDerivAt g (s t-r t) t) :
    Eq37 ω b G s (fun t => kick37 (g t) (x t)) := by
  have he : (fun t => kick37 (g t) (x t)) =
      (fun t => turn37 (g t * total37 (x 0)) (x t)) := by
    funext t
    rw [kick37,hm]
    rfl
  rw [he]
  apply H.turn hg
  intro t
  rw [hm t]
  exact (hd t).mul_const _

end KAMDrift.MatrixNF

end
end

/- KAMGauge.Flow -/
section

/-! The physical equation is specified by the forcing r. The phase g
provides a conjugacy and is absent from the definition of a solution. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ω b : Frequency d} {G : Lin25 d} {Φ : Time25 d}
  {r : Ang25 d → ℝ}

structure Flow37 (ω : Frequency d) (G : Lin25 d) (r : Ang25 d → ℝ)
    (Φ : Time25 d) : Prop where
  joint : Continuous (fun p : ℝ × State25 d => Φ p.1 p.2)
  zero : ∀ p, Φ 0 p = p
  add : ∀ s t p, Φ t (Φ s p) = Φ (s+t) p
  inverse : ∀ t, (Φ t).symm = Φ (-t)
  base : ∀ t p, (Φ t p).1 = rot25 ω p.1 t
  mass : MassFlow37 Φ
  solves : ∀ b x, Eq37 ω b G (fun t => r (base25 (b+t • ω)))
    (fun t => (Φ t (base25 b,x)).2)
  unique : ∀ b x y, Eq37 ω b G (fun t => r (base25 (b+t • ω))) y → y 0 = x →
    y = fun t => (Φ t (base25 b,x)).2

structure Gauge37 (ω : Frequency d) (r : Ang25 d → ℝ) where
  phase : Ang25 d → ℝ
  cont : Continuous phase
  rate : Continuous r
  deriv : ∀ b : Frequency d, ∀ t : ℝ,
    HasDerivAt (fun s : ℝ => phase (base25 (b+s • ω))) (r (base25 (b+t • ω))) t

namespace Gauge37
variable (A : Gauge37 ω r)

def homeo : State25 d ≃ₜ State25 d where
  toFun p := (p.1,kick37 (A.phase p.1) p.2)
  invFun p := (p.1,kick37 (-A.phase p.1) p.2)
  left_inv p := Prod.ext rfl (by
    change kick37 (-A.phase p.1) (kick37 (A.phase p.1) p.2) = p.2
    rw [kick37_pair,neg_add_cancel,kick37_zero])
  right_inv p := Prod.ext rfl (by
    change kick37 (A.phase p.1) (kick37 (-A.phase p.1) p.2) = p.2
    rw [kick37_pair,add_neg_cancel,kick37_zero])
  continuous_toFun := continuous_fst.prodMk
    (kick37_continuous.comp ((A.cont.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (kick37_continuous.comp ((A.cont.neg.comp continuous_fst).prodMk continuous_snd))

def transport (U : Time25 d) : Time25 d :=
  fun t => A.homeo.symm.trans ((U t).trans A.homeo)

theorem apply_time (U : Time25 d) (t : ℝ) (p : State25 d) :
    A.transport U t p = A.homeo (U t (A.homeo.symm p)) := rfl

theorem intertwine (U : Time25 d) (t : ℝ) (p : State25 d) :
    A.transport U t (A.homeo p) = A.homeo (U t p) := by
  rw [apply_time,A.homeo.symm_apply_apply]

theorem solution (hf : Flow25 ω G (coupled21 root21) Φ) (b : Frequency d) (x : Pair25) :
    (fun t => (A.transport Φ t (base25 b,x)).2) =
      fun t => kick37 (A.phase (base25 (b+t • ω)))
        (Φ t (base25 b,kick37 (-A.phase (base25 b)) x)).2 := by
  funext t
  let y := (base25 b,kick37 (-A.phase (base25 b)) x)
  change kick37 (A.phase (Φ t y).1) (Φ t y).2 = _
  rw [hf.base]
  exact congrArg (fun p => kick37 (A.phase p) (Φ t y).2) (rot25_base ω b t)

theorem preserves (hm : MassFlow37 Φ) : MassFlow37 (A.transport Φ) := by
  intro t y
  change total37 (kick37 _ (Φ t (A.homeo.symm y)).2) = _
  rw [kick37_total,hm]
  exact kick37_total _ _

theorem flow (hg : Linear25 G) (hf : Flow25 ω G (coupled21 root21) Φ)
    (hm : MassFlow37 Φ) : Flow37 ω G r (A.transport Φ) := by
  constructor
  · exact A.homeo.continuous.comp (hf.joint.comp
      (continuous_fst.prodMk (A.homeo.symm.continuous.comp continuous_snd)))
  · intro p
    rw [apply_time,hf.zero,A.homeo.apply_symm_apply]
  · intro s t p
    rw [apply_time,apply_time,apply_time,A.homeo.symm_apply_apply,hf.add]
  · intro t
    apply Homeomorph.ext
    intro p
    change A.homeo ((Φ t).symm (A.homeo.symm p)) = A.homeo (Φ (-t) (A.homeo.symm p))
    rw [hf.inverse]
  · intro t p
    exact hf.base t (A.homeo.symm p)
  · exact A.preserves hm
  · intro b x
    rw [A.solution hf]
    apply (eq37_zero.mpr (hf.solves b _)).kick hg
    · intro t
      rw [hm,hm]
    intro t
    rw [Pi.zero_apply,sub_zero]
    exact A.deriv b t
  intro b x y hy hy0
  have hC := hy.conserved hg (A.rate.comp (cont25_base ω b)) hf hm
  let z t := kick37 (-A.phase (base25 (b+t • ω))) (y t)
  have hz : Motion25 ω b G (coupled21 root21) z := by
    apply eq37_zero.mp
    apply hy.kick hg hC (g := fun t => -A.phase (base25 (b+t • ω)))
    intro t
    rw [Pi.zero_apply,zero_sub]
    exact (A.deriv b t).neg
  have hz0 : z 0 = kick37 (-A.phase (base25 b)) x := by
    simp only [z,zero_smul,add_zero,hy0]
  rw [A.solution hf]
  funext t
  rw [← congrFun (hf.unique b _ _ hz hz0) t]
  simp only [z,kick37_pair,add_neg_cancel,kick37_zero]

end Gauge37
end KAMDrift.MatrixNF

end
end

/- KAMGauge.Orbit -/
section

/-! Bounds for the two solutions with exactly the same initial data.
No time factor appears because the primitive on the angle torus is bounded. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ω : Frequency d} {G : Lin25 d} {Φ : Time25 d}
  {r : Ang25 d → ℝ} {B : ℝ}

theorem norm37_sq (x : Pair25) : ‖x‖ ^ 2 ≤ total37 x := by
  have he : ‖x‖ ≤ Real.sqrt (total37 x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
    apply (Real.le_sqrt (norm_nonneg _) (total37_nn x)).mpr
    exact Finset.single_le_sum (f := mass21 x) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact (Real.le_sqrt (norm_nonneg _) (total37_nn x)).mp he

namespace Gauge37
variable (A : Gauge37 ω r)

theorem same_initial (hg : Linear25 G) (hf : Flow25 ω G (coupled21 root21) Φ)
    (hm : MassFlow37 Φ) (t : ℝ) (y : State25 d) :
    (A.transport Φ t y).2 =
      kick37 (A.phase (rot25 ω y.1 t) - A.phase y.1) (Φ t y).2 := by
  obtain ⟨p,x⟩ := y
  obtain ⟨b,rfl⟩ := (show Function.Surjective (@base25 d) from baseCircle19_surj d) p
  let g (s : ℝ) := A.phase (base25 (b+s • ω)) - A.phase (base25 b)
  let u (s : ℝ) := kick37 (g s) (Φ s (base25 b,x)).2
  have hu : Eq37 ω b G (fun s => r (base25 (b+s • ω))) u := by
    apply (eq37_zero.mpr (hf.solves b x)).kick hg (g := g)
    · intro s
      rw [hm,hm]
    intro s
    rw [Pi.zero_apply,sub_zero]
    exact (A.deriv b s).sub_const _
  have hu0 : u 0 = x := by simp [u,g,hf.zero,kick37_zero]
  have he := congrFun ((A.flow hg hf hm).unique b x u hu hu0) t
  simpa only [rot25_base,u,g] using he.symm

theorem same_initial_bound (hg : Linear25 G) (hf : Flow25 ω G (coupled21 root21) Φ)
    (hm : MassFlow37 Φ) (hb : ∀ p, |A.phase p| ≤ B) (t : ℝ) (y : State25 d) :
    ‖(A.transport Φ t y).2 - (Φ t y).2‖ ≤ 2*B*total37 y.2*Real.sqrt (total37 y.2) := by
  rw [A.same_initial hg hf hm]
  have he := kick37_near (A.phase (rot25 ω y.1 t) - A.phase y.1) (Φ t y).2
  rw [hm] at he
  refine he.trans (mul_le_mul ?_ ?_ (norm_nonneg _) ?_)
  · exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
      ((add_le_add (hb _) (hb _)).trans_eq (two_mul B).symm)) (total37_nn _)
  · rw [← hm t y]
    exact (Real.le_sqrt (norm_nonneg _) (total37_nn _)).mpr (norm37_sq _)
  · have := (abs_nonneg _).trans (hb y.1)
    exact mul_nonneg (by positivity) (total37_nn _)

theorem same_initial_mass (hg : Linear25 G) (hf : Flow25 ω G (coupled21 root21) Φ)
    (hm : MassFlow37 Φ) (t : ℝ) (y : State25 d) :
    mass21 (A.transport Φ t y).2 = mass21 (Φ t y).2 := by
  rw [A.same_initial hg hf hm]
  exact turn37_mass _ _

end Gauge37
end KAMDrift.MatrixNF

end
end

/- KAMGauge.Graph -/
section

/-! An invariant torus with constant total mass extends analytically after
the nonlinear transformation, with no restriction on its inner angles. -/
noncomputable section
namespace KAMDrift.MatrixNF.Gauge37
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Topology
variable {d : ℕ} {ω : Frequency d} {ν : Frequency 2} {r : Ang25 d → ℝ}
  {ρ c : ℝ} {X : Graph25 d} {Φ : Time25 d} (A : Gauge37 ω r)

def Hol (ρ : ℝ) : Prop :=
  ∃ F : Point d → ℂ, DifferentiableOn ℂ F (strip d ρ) ∧
    ∀ b, F (lift b) = (A.phase (base25 b) : ℂ)

def chart (X : Graph25 d) : Graph25 d :=
  fun p q => kick37 (A.phase p) (X p q)

theorem graph (p : Ang25 d) (q : Ang25 2) (X : Graph25 d) :
    A.homeo (p,X p q) = (p,A.chart X p q) := rfl

theorem chart_analytic (ha : A.Hol ρ) (hm : ∀ p q, total37 (X p q) = c)
    (hx : analytic21 X ρ) : analytic21 (A.chart X) ρ := by
  obtain ⟨F,hF,he⟩ := ha
  obtain ⟨Z,hZ,hz⟩ := hx
  let J (z : Point d × Point 2) := Complex.exp (Complex.I * (F z.1 * (c : ℂ)))
  have hj : DifferentiableOn ℂ J (strip d ρ ×ˢ Set.univ) :=
    (((hF.comp differentiable_fst.differentiableOn (fun _ h => h.1)).mul_const
      (c : ℂ)).const_mul Complex.I).cexp
  refine ⟨fun z => J z • Z z,hj.smul hZ,?_⟩
  intro b q
  simp only [J,hz,he,chart,kick37,hm,symbol,Complex.ofReal_mul]
  rfl

theorem torus (ha : A.Hol ρ) (hm : ∀ p q, total37 (X p q) = c)
    (hx : Torus21 Φ ω ν ρ X) :
    Torus21 (A.transport Φ) ω ν ρ (A.chart X) := by
  refine ⟨A.homeo.isClosedEmbedding.comp hx.embedding,A.chart_analytic ha hm hx.analytic,?_⟩
  intro t p q
  rw [← A.graph,A.intertwine,hx.rotate]
  rfl

theorem chart_mass (X : Graph25 d) (p : Ang25 d) (q : Ang25 2) :
    mass21 (A.chart X p q) = mass21 (X p q) := turn37_mass _ _

theorem chart_bound {B : ℝ} (hb : ∀ p, |A.phase p| ≤ B)
    (hm : ∀ p q, total37 (X p q) = c) (p : Ang25 d) (q : Ang25 2) :
    ‖A.chart X p q - X p q‖ ≤ B * c * Real.sqrt c := by
  refine (kick37_near _ _).trans ?_
  rw [← hm p q]
  have hB := (abs_nonneg _).trans (hb p)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hb p) (total37_nn _))
    ((Real.le_sqrt (norm_nonneg _) (total37_nn _)).mpr (norm37_sq _)) (norm_nonneg _)
    (mul_nonneg hB (total37_nn _))

end KAMDrift.MatrixNF.Gauge37

end
end

/- KAMGauge.Solve -/
section

/-! The datum is the prescribed coefficient S of the quartic term.
The conjugating map is constructed from S and the external frequency. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ω : Frequency d} {S : Signal32 d} {γ ρ σ : ℝ}

def force37 (ε : ℝ) (S : Signal32 d) (p : Ang25 d) := ε * S.val p

def budget37 (ε γ ρ σ M : ℝ) := |ε| * ((720 / (ρ-σ)^6 * M) / (3*γ))

namespace Signal32.Good
variable (h : S.Good ρ) (hn : ∀ i, S.k i ≠ 0) (hw : Free18 ω γ 6)
  (hp : 0 < γ) (hr : 0 < ρ) (ε : ℝ)

def solve37 : Gauge37 ω (force37 ε S) where
  phase := fun p => ε * (S.primitive37 ω).val p
  cont := continuous_const.mul ((h.primitive37 hn hw hp (half_lt_self hr)).val_cont (half_pos hr))
  rate := continuous_const.mul (h.val_cont hr)
  deriv b t := by
    have hd := ((h.primitive37 hn hw hp (half_lt_self hr)).deriv (half_pos hr) ω b t).const_mul ε
    rw [Signal32.primitive37_rate hn hw hp] at hd
    exact hd

theorem solve37_hol : (h.solve37 hn hw hp hr ε).Hol ρ := by
  refine ⟨fun z => (ε : ℂ) * (S.primitive37 ω).ext z,fun z hz => ?_,fun b => ?_⟩
  · obtain ⟨s,_,hs,hz'⟩ := inner31 hr hz
    have hd := ((h.primitive37 hn hw hp hs).ext_smooth.differentiableOn
      (by simp)).differentiableAt ((strip_open d s).mem_nhds hz')
    exact (hd.const_mul _).differentiableWithinAt
  simp only [ext_lift,solve37,Complex.ofReal_mul]

theorem solve37_bound (hs : 0 < σ) (ht : σ < ρ) (p : Ang25 d) :
    |(h.solve37 hn hw hp hr ε).phase p| ≤ budget37 ε γ ρ σ (S.cost ρ) := by
  rw [solve37,budget37]
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (((h.primitive37 hn hw hp ht).val_le hs p).trans
      (h.primitive37_cost hn hw hp ht)) (abs_nonneg _)

end Signal32.Good
end KAMDrift.MatrixNF

end
end

/- KAMGauge.Normal -/
section

/-! The exact identity in lifted angles and conjugate actions.
We use the convention i_X dλ = dH and the base energy -A(ω). -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ω : Frequency d} {r : Ang25 d → ℝ} {ρ : ℝ}
namespace Gauge37
variable (A : Gauge37 ω r)

def realPhase (b : Frequency d) : ℝ := A.phase (base25 b)

theorem differentiable (hh : A.Hol ρ) (hp : 0 < ρ) :
    Differentiable ℝ A.realPhase := by
  obtain ⟨F,hf,he⟩ := hh
  have heq : A.realPhase = fun b => (F (lift b)).re := by
    funext b
    rw [he,Complex.ofReal_re]
    rfl
  have hl : Differentiable ℝ (@lift d) := by unfold lift; fun_prop
  rw [heq]
  intro b
  have hz := hf.differentiableAt ((strip_open d ρ).mem_nhds ((real_lift b).mem hp))
  exact Complex.reCLM.differentiableAt.comp b ((hz.restrictScalars ℝ).comp b (hl b))

theorem along (hh : A.Hol ρ) (hp : 0 < ρ) (b : Frequency d) :
    fderiv ℝ A.realPhase b ω = r (base25 b) := by
  have hl : HasDerivAt (fun t : ℝ => b + t • ω) ω 0 := by
    simpa only [id_eq,one_smul] using! (((hasDerivAt_id (0:ℝ)).smul_const ω).const_add b)
  have he := (A.differentiable hh hp b).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hd := A.deriv b 0
  rw [zero_smul,add_zero] at hd
  exact he.unique hd

theorem lift_form (hh : A.Hol ρ) (hp : 0 < ρ) (b : Frequency d) (x : Pair25)
    (p : Frequency d →L[ℝ] ℝ) (w : Frequency d) (v : Pair25) :
    liftAction37 A.realPhase b x p w +
      pairing21 ((-Complex.I) • gaugeMap37 A.realPhase (b,x))
        (fderiv ℝ (gaugeMap37 A.realPhase) (b,x) (w,v)) / 2 =
      p w + pairing21 ((-Complex.I) • x) v / 2 -
        fderiv ℝ (gaugeEnergy37 A.realPhase) (b,x) (w,v) :=
  lifted_liouville37 (A.differentiable hh hp b) x p w v

end Gauge37

/-- A Hilbert representative is required. No default value is assigned to
the quadratic expression outside the domain of the generator. -/
def Rep37 (G : Lin25 d) (b : Frequency d) (x u : Pair25) : Prop :=
  ∀ j k, u j k = G b j (x j) k

theorem Regular28.rep37 {T : Train26 d} {a : ℕ → ℝ}
    (h : Regular28 T a ω) (P : Point d → HS) (h₁ h₂ : ℝ) (b : Frequency d) (x : Pair25) :
    (∃ u, Rep37 (T.generator ω a P h₁ h₂) b x u) ↔ ∀ j, InDom27 a (x j) := by
  let D := h.1.some
  let V j := D.remainder (base25 b) (boundedPart25 P (blocks25 h₁ h₂) b j) (x j)
  have he (j k) : T.generator ω a P h₁ h₂ b j (x j) k = free27 a (x j) k + V j k :=
    D.split P (blocks25 h₁ h₂) b j _ _
  constructor
  · rintro ⟨u,hu⟩ j
    refine ⟨u j - V j,fun k => ?_⟩
    simp only [lp.coeFn_sub,Pi.sub_apply,hu j k,he,add_sub_cancel_right]
  intro hx
  choose y hy using hx
  refine ⟨fun j => y j + V j,fun j k => ?_⟩
  simp only [lp.coeFn_add,Pi.add_apply,hy,he]

def form37 (x u : Pair25) := pairing21 ((-Complex.I) • u) x / 2 + rootEnergy21 x

theorem Gauge37.normal {G : Lin25 d} (A : Gauge37 ω r)
    (hh : A.Hol ρ) (hp : 0 < ρ) (hg : Linear25 G) {b : Frequency d} {x u : Pair25}
    (hu : Rep37 G b x u) (p : Frequency d →L[ℝ] ℝ) :
    let y := gaugeMap37 A.realPhase (b,x)
    let q := liftAction37 A.realPhase b x p
    ∃ v, Rep37 G b y v ∧ -q ω + form37 y v + quartic37 (r (base25 b)) y =
      -p ω + form37 x u := by
  let z := Complex.exp (symbol (A.realPhase b * total37 x))
  have hz : ‖z‖ = 1 := by simp [z,Complex.norm_exp,symbol]
  refine ⟨z • u,fun j k => ?_,?_⟩
  · change z * u j k = G b j (z • x j) k
    rw [hu,hg.scale37]
  have he : pairing21 ((-Complex.I) • (z • u)) (gaugeMap37 A.realPhase (b,x)) =
      pairing21 ((-Complex.I) • u) x := by
    rw [smul_comm (-Complex.I) z]
    exact pairing37_phase z hz _ _
  dsimp only [form37]
  rw [he]
  linarith only [lifted_cancel37 _ b ω _ (A.along hh hp b) x p]

end KAMDrift.MatrixNF

end
end

/- KAMGauge.Binomial -/
section

/-! Taylor expansions of inverse powers at two nonresonant endpoints.
The segment between them need not avoid zero. -/
noncomputable section
namespace KAMDrift.MatrixNF

def poly37 (n m : ℕ) (A D : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, ((n+j).choose j : ℝ) * D^j * A^(n+j+1)

theorem poly37_base (m : ℕ) (A D : ℝ) :
    poly37 0 (m+1) A D = A + D * A * poly37 0 m A D := by
  unfold poly37
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [Nat.zero_add,Nat.choose_self,Nat.cast_one,pow_zero,one_mul,pow_one]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem poly37_recur (n m : ℕ) (A D : ℝ) :
    poly37 (n+1) (m+1) A D =
      A * poly37 n (m+1) A D + D * A * poly37 (n+1) m A D := by
  unfold poly37
  rw [Finset.sum_range_succ',Finset.sum_range_succ' (n:=m),mul_add,
    Finset.mul_sum,Finset.mul_sum]
  conv_rhs => rw [add_right_comm,← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n+1+(i+1) = (n+1+i)+1 by omega,Nat.choose_succ_succ,
      show n+(i+1) = n+1+i by omega,Nat.cast_add]
    ring
  simp only [ Nat.choose_zero_right,Nat.cast_one,Nat.add_zero,pow_zero]
  ring

theorem binomial37 (n m : ℕ) {A B D H : ℝ} (he : B = A + D*A*B)
    (ha : |A| ≤ H) (hb : |B| ≤ H) :
    |B^(n+1) - poly37 n m A D| ≤ ((n+m).choose m : ℝ) * |D|^m * H^(n+m+1) := by
  have hh : 0 ≤ H := (abs_nonneg _).trans ha
  induction m generalizing n with
  | zero =>
    simpa [poly37,abs_pow] using pow_le_pow_left₀ (abs_nonneg B) hb (n+1)
  | succ m ih =>
    induction n with
    | zero =>
      rw [poly37_base,show B^(0+1) - (A + D*A*poly37 0 m A D) =
        D*A*(B^(0+1) - poly37 0 m A D) by simp only [Nat.zero_add,pow_one]; linarith only [he],abs_mul,abs_mul]
      refine (mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg D)) (ih 0)
        (abs_nonneg _) (by positivity)).trans_eq ?_
      simp only [Nat.zero_add,Nat.choose_self,Nat.cast_one]
      ring
    | succ n jh =>
      rw [poly37_recur,show B^(n+1+1) -
          (A*poly37 n (m+1) A D + D*A*poly37 (n+1) m A D) =
          A*(B^(n+1) - poly37 n (m+1) A D) +
          D*A*(B^(n+1+1) - poly37 (n+1) m A D) by
            rw [pow_succ B (n+1)]
            linarith only [congrArg (fun x => B^(n+1) * x) he]]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul (D*A),abs_mul]
      refine (add_le_add (mul_le_mul ha jh (abs_nonneg _) hh)
        (mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg D)) (ih (n+1))
          (abs_nonneg _) (by positivity))).trans_eq ?_
      rw [show n+1+(m+1) = (n+1+m)+1 by omega,Nat.choose_succ_succ,
        show n+(m+1) = n+1+m by omega,Nat.cast_add]
      ring

end KAMDrift.MatrixNF

end
end

/- KAMGauge.Parameter -/
section

/-! Frequency dependence of the actual Fourier primitive. We work with
symmetric directional coefficients, divided by the order factorial.
All estimates are uniform in the complex angular variable. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d n : ℕ} {γ ρ σ : ℝ} {ω η : Frequency d}

def dirs37 (k : Mode d) (v : Fin n → Frequency d) : ℝ :=
  ∏ i, -mode k (v i)

def order37 (n m : ℕ) := 7*(n+m)+6

def scale37 (v : Fin n → Frequency d) (m : ℕ) (γ r : ℝ) : ℝ :=
  ((n+m).choose m : ℝ) * (∏ i, ‖v i‖) * r^m / (3*γ)^(n+m+1)

def estimate37 (v : Fin n → Frequency d) (m : ℕ) (γ r s A : ℝ) : ℝ :=
  scale37 v m γ r * (((order37 n m).factorial : ℝ) / s ^ (order37 n m) * A)

theorem dirs37_le (k : Mode d) (v : Fin n → Frequency d) :
    |dirs37 k v| ≤ length₁ k ^ n * (∏ i, ‖v i‖) := by
  rw [dirs37,Finset.abs_prod]
  have h (i : Fin n) : |-mode k (v i)| ≤ length₁ k * ‖v i‖ := by
    simpa [mode] using mode_sub_le k (v i) 0
  simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    using Finset.prod_le_prod (s := Finset.univ) (fun i _ => abs_nonneg _) (fun i _ => h i)

theorem inverse37 (hω : Free18 ω γ 6) (hη : Free18 η γ 6) (hp : 0 < γ)
    {k : Mode d} (hk : k ≠ 0) (m : ℕ) (v : Fin n → Frequency d) :
    |dirs37 k v * ((mode k η)⁻¹^(n+1) -
      poly37 n m (mode k ω)⁻¹ (mode k ω - mode k η))| ≤
    scale37 v m γ ‖ω-η‖ * length₁ k ^ (order37 n m) := by
  have he : (mode k η)⁻¹ = (mode k ω)⁻¹ +
      (mode k ω-mode k η)*(mode k ω)⁻¹*(mode k η)⁻¹ := by
    have h₁ := hω.mode_ne37 hp hk
    have h₂ := hη.mode_ne37 hp hk
    field_simp
    ring
  have ha : |(mode k ω)⁻¹| ≤ length₁ k ^ 6 / (3*γ) := by
    simpa [abs_inv] using hω.divisor37 hp hk
  have hb : |(mode k η)⁻¹| ≤ length₁ k ^ 6 / (3*γ) := by
    simpa [abs_inv] using hη.divisor37 hp hk
  have hh := length31_nonneg k
  have hd := pow_le_pow_left₀ (abs_nonneg _) (mode_sub_le k ω η) m
  have hr := (binomial37 n m he ha hb).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity))
  rw [abs_mul]
  refine (mul_le_mul (dirs37_le k v) hr (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold scale37 order37
  rw [div_pow,mul_pow]
  ring

namespace Signal32
variable {S : Signal32 d}

def jet37 (S : Signal32 d) (ω : Frequency d) (v : Fin n → Frequency d) : Signal32 d where
  k := S.k
  u i := S.u i * dirs37 (S.k i) v * (mode (S.k i) ω)⁻¹^(n+1)
  shift i := S.shift i - Real.pi/2

def remainder37 (S : Signal32 d) (ω η : Frequency d) (m : ℕ)
    (v : Fin n → Frequency d) : Signal32 d where
  k := S.k
  u i := S.u i * (dirs37 (S.k i) v * ((mode (S.k i) η)⁻¹^(n+1) -
    poly37 n m (mode (S.k i) ω)⁻¹ (mode (S.k i) ω - mode (S.k i) η)))
  shift i := S.shift i - Real.pi/2

theorem jet37_zero (S : Signal32 d) (ω : Frequency d) (v : Fin 0 → Frequency d) :
    S.jet37 ω v = S.primitive37 ω := by
  simp [jet37,primitive37,dirs37,div_eq_mul_inv]

theorem remainder37_zero (S : Signal32 d) (ω η : Frequency d) (v : Fin n → Frequency d) :
    S.remainder37 ω η 0 v = S.jet37 η v := by
  simp [jet37,remainder37,poly37,mul_assoc]

theorem Good.remainder37 (hS : S.Good ρ) (hn : ∀ i, S.k i ≠ 0)
    (hω : Free18 ω γ 6) (hη : Free18 η γ 6) (hp : 0 < γ) (hs : σ < ρ)
    (m : ℕ) (v : Fin n → Frequency d) :
    (S.remainder37 ω η m v).Good σ ∧ (S.remainder37 ω η m v).cost σ ≤
      estimate37 v m γ ‖ω-η‖ (ρ-σ) (S.cost ρ) := by
  have hc : 0 ≤ scale37 v m γ ‖ω-η‖ := by unfold scale37; positivity
  have ht (i : ℕ) : |(S.remainder37 ω η m v).u i| *
      stripWeight σ ((S.remainder37 ω η m v).k i) ≤
      scale37 v m γ ‖ω-η‖ * (|S.u i| * stripWeight σ (S.k i) * length₁ (S.k i) ^ order37 n m) := by
    simp only [Signal32.remainder37]
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (inverse37 hω hη hp (hn i) m v) (abs_nonneg _))
        (Real.exp_pos _).le).trans_eq ?_
    unfold stripWeight
    ring
  obtain ⟨h₁,h₂⟩ := hS.weighted.moment hs (order37 n m)
  have hb := h₁.mul_left (scale37 v m γ ‖ω-η‖)
  have ha := hb.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) ht
  refine ⟨ha,(ha.tsum_le_tsum ht hb).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h₂ hc

theorem Good.jet37 (hS : S.Good ρ) (hn : ∀ i, S.k i ≠ 0)
    (hω : Free18 ω γ 6) (hp : 0 < γ) (hs : σ < ρ)
    (v : Fin n → Frequency d) : (S.jet37 ω v).Good σ := by
  simpa only [remainder37_zero] using (hS.remainder37 hn hω hω hp hs 0 v).1

end Signal32
end KAMDrift.MatrixNF

end
end

/- KAMGauge.Whitney -/
section

/-! Quantitative Whitney estimates for normalized primitive coefficients.
The sums in the remainder are the values of actual convergent signals. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d n : ℕ} {γ ρ σ : ℝ} {ω η : Frequency d}

def extend37 (v : Fin n → Frequency d) (j : ℕ) (h : Frequency d) :
    Fin (n+j) → Frequency d := Fin.append v (fun _ => h)

theorem dirs37_extend (k : Mode d) (v : Fin n → Frequency d)
    (j : ℕ) (ω η : Frequency d) :
    dirs37 k (extend37 v j (η-ω)) = dirs37 k v * (mode k ω-mode k η)^j := by
  have he : -mode k (η-ω) = mode k ω - mode k η := by
    simp only [mode,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,neg_sub]
  rw [dirs37,Fin.prod_univ_add]
  simp only [extend37,Fin.append_left,Fin.append_right,he,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,dirs37]

namespace Signal32
variable {S : Signal32 d} {z : Point d}

theorem Good.sum_ext37 (h : S.Good σ) (hz : z ∈ strip d σ) :
    HasSum (fun i => S.cwave i z) (S.ext z) :=
  (Summable.of_norm_bounded h.weighted.summable (fun i => S.cwave_le i hz)).hasSum

theorem remainder37_u (S : Signal32 d) (ω η : Frequency d) (m : ℕ)
    (v : Fin n → Frequency d) (i : ℕ) :
    (S.remainder37 ω η m v).u i = (S.jet37 η v).u i -
      ∑ j ∈ Finset.range m, ((n+j).choose j : ℝ) *
        (S.jet37 ω (extend37 v j (η-ω))).u i := by
  simp only [remainder37,jet37,dirs37_extend,poly37,mul_sub,Finset.mul_sum]
  rw [← mul_assoc (S.u i) (dirs37 (S.k i) v)]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem remainder37_cwave (S : Signal32 d) (ω η : Frequency d) (m : ℕ)
    (v : Fin n → Frequency d) (i : ℕ) (z : Point d) :
    (S.remainder37 ω η m v).cwave i z = (S.jet37 η v).cwave i z -
      ∑ j ∈ Finset.range m, ((n+j).choose j : ℂ) *
        (S.jet37 ω (extend37 v j (η-ω))).cwave i z := by
  simp only [cwave,remainder37_u,Complex.ofReal_sub,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_natCast,sub_mul,Finset.sum_mul,mul_assoc]
  rfl

theorem Good.remainder37_ext (hS : S.Good ρ) (hn : ∀ i, S.k i ≠ 0)
    (hω : Free18 ω γ 6) (hη : Free18 η γ 6) (hp : 0 < γ) (hs : σ < ρ)
    (m : ℕ) (v : Fin n → Frequency d) (hz : z ∈ strip d σ) :
    (S.remainder37 ω η m v).ext z = (S.jet37 η v).ext z -
      ∑ j ∈ Finset.range m, ((n+j).choose j : ℂ) *
        (S.jet37 ω (extend37 v j (η-ω))).ext z := by
  have hb (j : ℕ) :=
    ((hS.jet37 hn hω hp hs (extend37 v j (η-ω))).sum_ext37 hz).mul_left ((n+j).choose j : ℂ)
  have ha := ((hS.jet37 hn hη hp hs v).sum_ext37 hz).sub
    (hasSum_sum (s := Finset.range m) (fun j _ => hb j))
  have hc := (hS.remainder37 hn hω hη hp hs m v).1.sum_ext37 hz
  simp only [remainder37_cwave] at hc
  exact hc.unique ha

theorem Good.whitney37 (hS : S.Good ρ) (hn : ∀ i, S.k i ≠ 0)
    (hω : Free18 ω γ 6) (hη : Free18 η γ 6) (hp : 0 < γ) (hs : σ < ρ)
    (m : ℕ) (v : Fin n → Frequency d) (hz : z ∈ strip d σ) :
    ‖(S.jet37 η v).ext z - ∑ j ∈ Finset.range m, ((n+j).choose j : ℂ) *
      (S.jet37 ω (extend37 v j (η-ω))).ext z‖ ≤
    estimate37 v m γ ‖ω-η‖ (ρ-σ) (S.cost ρ) := by
  rw [← hS.remainder37_ext hn hω hη hp hs m v hz]
  obtain ⟨hr,hb⟩ := hS.remainder37 hn hω hη hp hs m v
  exact (hr.ext_le hz).trans hb

theorem Good.primitive37_lip (hS : S.Good ρ) (hn : ∀ i, S.k i ≠ 0)
    (hω : Free18 ω γ 6) (hη : Free18 η γ 6) (hp : 0 < γ) (hs : σ < ρ)
    (hz : z ∈ strip d σ) :
    ‖(S.primitive37 η).ext z - (S.primitive37 ω).ext z‖ ≤
    ‖ω-η‖ / (3*γ)^2 * (((13:ℕ).factorial:ℝ) / (ρ-σ)^13 * S.cost ρ) := by
  have h := hS.whitney37 hn hω hη hp hs 1 (0 : Fin 0 → Frequency d) hz
  simpa [jet37_zero,estimate37,order37,scale37] using h

end Signal32
end KAMDrift.MatrixNF

end
end

/- KAMGauge.Symmetric -/
section

/-! Each normalized jet is a genuine symmetric continuous multilinear map
of the real directions. This is checked for the sum, not only for a mode. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d n : ℕ} {γ ρ σ : ℝ} {ω : Frequency d}

theorem dirs37_update [DecidableEq (Fin n)] (k : Mode d) (v : Fin n → Frequency d)
    (i : Fin n) (x : Frequency d) :
    dirs37 k (Function.update v i x) =
      -mode k x * ∏ j ∈ Finset.univ.erase i, -mode k (v j) := by
  unfold dirs37
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem dirs37_add [DecidableEq (Fin n)] (k : Mode d) (v : Fin n → Frequency d)
    (i : Fin n) (x y : Frequency d) :
    dirs37 k (Function.update v i (x+y)) =
    dirs37 k (Function.update v i x) + dirs37 k (Function.update v i y) := by
  have ha : mode k (x+y) = mode k x + mode k y := by
    simp only [mode,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  rw [dirs37_update,dirs37_update,dirs37_update,ha]
  ring

theorem dirs37_smul [DecidableEq (Fin n)] (k : Mode d) (v : Fin n → Frequency d)
    (i : Fin n) (a : ℝ) (x : Frequency d) :
    dirs37 k (Function.update v i (a • x)) = a * dirs37 k (Function.update v i x) := by
  have ha : mode k (a • x) = a * mode k x := by
    rw [mode,mode,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
  rw [dirs37_update,dirs37_update,ha]
  ring

namespace Signal32
variable {S : Signal32 d} {z : Point d}

theorem jet37_symm (S : Signal32 d) (ω : Frequency d) (v : Fin n → Frequency d)
    (e : Equiv.Perm (Fin n)) : S.jet37 ω (v ∘ e) = S.jet37 ω v := by
  have h (k : Mode d) : dirs37 k (v ∘ e) = dirs37 k v :=
    Equiv.prod_comp e (fun i => -mode k (v i))
  simp only [jet37,h]

theorem Good.symmetric37 (hS : S.Good ρ) (hn : ∀ i, S.k i ≠ 0)
    (hω : Free18 ω γ 6) (hp : 0 < γ) (hs : σ < ρ)
    (n : ℕ) (hz : z ∈ strip d σ) :
    ∃ J : ContinuousMultilinearMap ℝ (fun _ : Fin n => Frequency d) ℂ,
      (∀ v, J v = (S.jet37 ω v).ext z) ∧
      (∀ v (e : Equiv.Perm (Fin n)), J (v ∘ e) = J v) := by
  have ha (v : Fin n → Frequency d) := (hS.jet37 hn hω hp hs v).sum_ext37 hz
  let f : MultilinearMap ℝ (fun _ : Fin n => Frequency d) ℂ := {
    toFun := fun v => (S.jet37 ω v).ext z
    map_update_add' := by
      intro inst v i x y
      have h := (ha (Function.update v i x)).add (ha (Function.update v i y))
      apply (ha _).unique
      convert! h using 1
      funext j
      simp only [cwave,Signal32.jet37,dirs37_add,arg,Complex.ofReal_mul,Complex.ofReal_add]
      ring
    map_update_smul' := by
      intro inst v i a x
      have h := (ha (Function.update v i x)).const_smul a
      apply (ha _).unique
      convert! h using 1
      funext j
      simp only [cwave,Signal32.jet37,dirs37_smul,arg,Complex.ofReal_mul,Complex.real_smul]
      ring }
  let C := (((order37 n 0).factorial:ℝ)/(ρ-σ)^order37 n 0 * S.cost ρ) / (3*γ)^(n+1)
  have hb (v : Fin n → Frequency d) : ‖f v‖ ≤ C * ∏ i, ‖v i‖ := by
    have h := hS.whitney37 hn hω hω hp hs 0 v hz
    simp only [Finset.range_zero,Finset.sum_empty,sub_zero,estimate37,
      scale37,Nat.choose_zero_right,Nat.cast_one,one_mul,pow_zero,mul_one,Nat.add_zero] at h
    refine h.trans_eq ?_
    unfold C
    ring
  exact ⟨f.mkContinuous C hb,fun _ => rfl,fun v e =>
    congrArg (fun T : Signal32 d => T.ext z) (S.jet37_symm ω v e)⟩

end Signal32
end KAMDrift.MatrixNF

end
end

/- KAMGauge.Within -/
section

/-! Actual relative Fréchet derivatives in frequency. The proof uses
only the two Diophantine endpoints of the displacement. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d n : ℕ} {γ ρ σ : ℝ} {ω : Frequency d} {z : Point d}

theorem extend37_zero (v : Fin n → Frequency d) (h : Frequency d) : extend37 v 0 h = v := by
  funext i
  exact Fin.append_left v (fun _ : Fin 0 => h) i

theorem relative37 {f : Frequency d → ℂ} {D : Frequency d →L[ℝ] ℂ}
    {U : Set (Frequency d)} {C : ℝ}
    (h : ∀ η ∈ U, ‖f η - f ω - D (η-ω)‖ ≤ C * ‖ω-η‖^2) :
    HasFDerivWithinAt f D U ω := by
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds ω
      (show 0 < ε / (|C|+1) by positivity))] with η hη ht
  rw [Metric.mem_ball,dist_eq_norm,lt_div_iff₀ (by positivity),mul_comm] at ht
  refine (h η hη).trans ?_
  rw [norm_sub_rev,pow_two,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ ht.le) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (by linarith)) (norm_nonneg _)

namespace Signal32
variable {S : Signal32 d}

theorem Good.jet37_deriv (hS : S.Good ρ) (hn : ∀ i, S.k i ≠ 0)
    (hω : Free18 ω γ 6) (hp : 0 < γ) (hs : σ < ρ)
    (v : Fin n → Frequency d) (hz : z ∈ strip d σ) :
    ∃ D : Frequency d →L[ℝ] ℂ,
      (∀ h, D h = ((n+1 : ℕ) : ℂ) * (S.jet37 ω (extend37 v 1 h)).ext z) ∧
      HasFDerivWithinAt (fun η => (S.jet37 η v).ext z) D {η | Free18 η γ 6} ω := by
  obtain ⟨J,hJ,_⟩ := hS.symmetric37 hn hω hp hs (n+1) hz
  let D : Frequency d →L[ℝ] ℂ := ((n+1 : ℕ) : ℝ) • J.curryRight v
  have he (h : Frequency d) : D h =
      ((n+1 : ℕ) : ℂ) * (S.jet37 ω (extend37 v 1 h)).ext z := by
    rw [← hJ,extend37,Fin.append_right_eq_snoc]
    simp only [D,smul_apply,Complex.real_smul,Complex.ofReal_natCast,
      ContinuousMultilinearMap.curryRight_apply]
  refine ⟨D,he,relative37 (C := estimate37 v 2 γ 1 (ρ-σ) (S.cost ρ)) ?_⟩
  intro η hη
  have ht := hS.whitney37 hn hω hη hp hs 2 v hz
  rw [Finset.sum_range_succ,Finset.sum_range_one,extend37_zero,Nat.choose_zero_right,
    Nat.cast_one,one_mul,Nat.choose_one_right,← sub_sub] at ht
  rw [he]
  refine ht.trans_eq ?_
  unfold estimate37 scale37
  ring

theorem Good.primitive37_deriv (hS : S.Good ρ) (hn : ∀ i, S.k i ≠ 0)
    (hω : Free18 ω γ 6) (hp : 0 < γ) (hs : σ < ρ) (hz : z ∈ strip d σ) :
    ∃ D : Frequency d →L[ℝ] ℂ,
      (∀ h, D h = (S.jet37 ω (fun _ : Fin 1 => h)).ext z) ∧
      HasFDerivWithinAt (fun η => (S.primitive37 η).ext z) D {η | Free18 η γ 6} ω := by
  obtain ⟨D,hD,hd⟩ := hS.jet37_deriv hn hω hp hs (0 : Fin 0 → Frequency d) hz
  refine ⟨D,fun h => ?_,by simpa only [jet37_zero] using hd⟩
  have he : extend37 (0 : Fin 0 → Frequency d) 1 h = fun _ : Fin 1 => h := by
    funext i
    rw [show i = Fin.natAdd 0 (i : Fin 1) from Fin.ext (Nat.zero_add _).symm]
    exact Fin.append_right (0 : Fin 0 → Frequency d) (fun _ : Fin 1 => h) i
  rw [hD,he]
  simp

end Signal32
end KAMDrift.MatrixNF

end
end

/- KAMGauge.Bounds -/
section

/-! Quantitative estimates for the nonlinear map, its fibre derivative and
the correction of the external actions. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ω η : Frequency d} {S : Signal32 d} {γ ρ σ : ℝ}

theorem total37_le (x : Pair25) : total37 x ≤ 2 * ‖x‖^2 := by
  rw [← pairing37_self]
  exact (le_abs_self _).trans ((pairing37_bound _ _).trans_eq (by ring))

theorem cubic37_norm (r : ℝ) (x : Pair25) :
    ‖cubic37 r x‖ = |r| * total37 x * ‖x‖ := by
  rw [cubic37,norm_smul,norm_symbol,abs_mul,abs_of_nonneg (total37_nn x)]

namespace Signal32.Good
variable (h : S.Good ρ) (hn : ∀ i, S.k i ≠ 0) (hw : Free18 ω γ 6)
  (hp : 0 < γ) (hr : 0 < ρ) (ε : ℝ) (hs : 0 < σ) (ht : σ < ρ)
include hs ht

theorem near37 (p : Ang25 d) (x : Pair25) :
    let a := (h.solve37 hn hw hp hr ε).phase p
    let B := budget37 ε γ ρ σ (S.cost ρ)
    ‖kick37 a x - x‖ ≤ 2 * B * ‖x‖^3 ∧
    ‖fderiv ℝ (kick37 a) x - ContinuousLinearMap.id ℝ Pair25‖ ≤ 6 * B * ‖x‖^2 := by
  have hb := h.solve37_bound hn hw hp hr ε hs ht p
  have hB := (abs_nonneg _).trans hb
  constructor
  · refine (kick37_near _ _).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hb (total37_le x)
      (total37_nn _) hB) (norm_nonneg x)).trans_eq (by ring)
  exact (kick37_derivative_bound _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by norm_num)) (sq_nonneg _))

theorem angle37 (b v : Frequency d) :
    |fderiv ℝ (h.solve37 hn hw hp hr ε).realPhase b v| ≤
      budget37 ε γ ρ σ (S.cost ρ) / σ * ‖v‖ := by
  have H := h.primitive37 hn hw hp ht
  rw [show (h.solve37 hn hw hp hr ε).realPhase =
    fun y => ε * (S.primitive37 ω).val (base25 y) from rfl,H.trace37_rate hs ε,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (H.rate_le hs v _) (abs_nonneg ε))
  unfold budget37
  rw [show |ε| * ((S.primitive37 ω).cost σ * ‖v‖ / σ) =
      (|ε| * (S.primitive37 ω).cost σ) / σ * ‖v‖ by ring]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.primitive37_cost hn hw hp ht) (abs_nonneg _))
      hs.le) (norm_nonneg _)

theorem action37 (b : Frequency d) (x : Pair25) (p : Frequency d →L[ℝ] ℝ) :
    ‖liftAction37 (h.solve37 hn hw hp hr ε).realPhase b x p - p‖ ≤
      (total37 x)^2 / 4 * (budget37 ε γ ρ σ (S.cost ρ) / σ) := by
  rw [liftAction37,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ (total37 x)^2 / 4 by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb := (abs_nonneg _).trans (h.solve37_bound hn hw hp hr ε hs ht (base25 b))
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    rw [Real.norm_eq_abs]
    exact h.angle37 hn hw hp hr ε hs ht b v

theorem kick37_lip (he : Free18 η γ 6) (b : Frequency d) (x : Pair25) :
    ‖kick37 ((h.solve37 hn he hp hr ε).realPhase b) x -
     kick37 ((h.solve37 hn hw hp hr ε).realPhase b) x‖ ≤
    |ε| * (‖ω-η‖ / (3*γ)^2 * (((13:ℕ).factorial:ℝ) / (ρ-σ)^13 * S.cost ρ)) *
      total37 x * ‖x‖ := by
  have hh := h.primitive37_lip hn hw he hp ht ((real_lift b).mem hs)
  rw [ext_lift,ext_lift,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hh
  refine (kick37_dist _ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (total37_nn _)) (norm_nonneg _))
  simp only [Gauge37.realPhase,solve37,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)

end Signal32.Good
end KAMDrift.MatrixNF

end
end

/- KAMGauge.Resonance -/
section

/-! A single prescribed Fourier mode already detects resonance.
No torus-dependent choice of integration constant removes the loss. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {k : Mode d} {ω : Frequency d} {A : Ang25 d → ℝ}

def tone37 (k : Mode d) (β : ℝ) : Signal32 d where
  k _ := k
  u i := if i = 0 then 1 else 0
  shift _ := β

theorem tone37_good (k : Mode d) (β ρ : ℝ) : (tone37 k β).Good ρ := by
  unfold Signal32.Good Weighted31
  apply summable_of_ne_finset_zero (s := {0})
  intro i hi
  simp only [Finset.mem_singleton] at hi
  simp [tone37,hi]

theorem tone37_cost (k : Mode d) (β ρ : ℝ) :
    (tone37 k β).cost ρ = stripWeight ρ k := by
  unfold Signal32.cost
  rw [tsum_eq_single 0]
  · simp [tone37]
  · intro i hi
    simp [tone37,hi]

theorem tone37_base (k : Mode d) (β : ℝ) (b : Frequency d) :
    (tone37 k β).val (base25 b) = Real.sin (mode k b + β) := by
  unfold Signal32.val
  rw [tsum_eq_single 0]
  · simp [Signal32.wave_base,tone37]
  · intro i hi
    simp [Signal32.wave,tone37,hi]

theorem tone37_cos (k : Mode d) (b : Frequency d) :
    (tone37 k (Real.pi / 2)).val (base25 b) = Real.cos (mode k b) := by
  rw [tone37_base,Real.sin_add_pi_div_two]

theorem tone37_peak (k : Mode d) : (tone37 k (Real.pi / 2)).val (base25 0) = 1 := by
  simp [tone37_cos,mode]

def Along37 (ω : Frequency d) (S : Signal32 d) (A : Ang25 d → ℝ) :=
  ∀ b : Frequency d, ∀ t : ℝ, HasDerivAt (fun s : ℝ => A (base25 (b+s • ω)))
    (S.val (base25 (b+t • ω))) t

theorem resonance37 (hr : mode k ω = 0) :
    ¬∃ A : Ang25 d → ℝ, Continuous A ∧ Along37 ω (tone37 k (Real.pi / 2)) A := by
  rintro ⟨A,hc,ha⟩
  obtain ⟨B,hB⟩ := (isCompact_range hc).bddAbove
  let f (s : ℝ) := A (base25 (0+s • ω)) - s
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have hd := ha 0 t
    rw [tone37_cos,mode31_path,hr] at hd
    simpa [mode,f] using! hd.sub (hasDerivAt_id' t)
  let t := B - A (base25 0) + 1
  have he := is_const_of_deriv_eq_zero (f := f) (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0
  have hu : A (base25 (0+t • ω)) ≤ B := hB (Set.mem_range_self _)
  simp only [f,zero_smul,add_zero,sub_zero] at he
  unfold t at hu he
  linarith

theorem tone37_primitive (hn : mode k ω ≠ 0) :
    Along37 ω (tone37 k (Real.pi / 2)) (fun p => (tone37 k 0).val p / mode k ω) := by
  intro b t
  simp only [tone37_base,add_zero,Real.sin_add_pi_div_two]
  simpa only [mul_div_cancel_right₀ _ hn] using
    ((mode31_deriv k ω b t).sin.div_const (mode k ω))

theorem tone37_iff (k : Mode d) (ω : Frequency d) :
    (∃ A : Ang25 d → ℝ, Continuous A ∧ Along37 ω (tone37 k (Real.pi / 2)) A) ↔
      mode k ω ≠ 0 := by
  exact ⟨fun h he => resonance37 he h,fun hn =>
    ⟨_,((tone37_good k 0 1).val_cont zero_lt_one).div_const _,tone37_primitive hn⟩⟩

/-- The best uniform bound for a primitive is exactly the reciprocal
divisor. This also rules out resonance without dividing by zero. -/
theorem tone37_sharp (k : Mode d) (ω : Frequency d) (B : ℝ) :
    (∃ A : Ang25 d → ℝ, Continuous A ∧ Along37 ω (tone37 k (Real.pi / 2)) A ∧
      ∀ p, |A p| ≤ B) ↔ 1 ≤ B * |mode k ω| := by
  constructor
  · rintro ⟨A,hc,ha,hb⟩
    have hn := (tone37_iff k ω).mp ⟨A,hc,ha⟩
    let y (t : ℝ) := A (base25 (0+t • ω))
    let f (t : ℝ) := y t * mode k ω - Real.sin (mode k (0+t • ω))
    have hf (t : ℝ) : HasDerivAt f 0 t := by
      have hd := ha 0 t
      rw [tone37_cos] at hd
      simpa only [sub_self] using!
        (hd.mul_const (mode k ω)).sub (mode31_deriv k ω 0 t).sin
    let t := (Real.pi / 2) / mode k ω
    have he := is_const_of_deriv_eq_zero (f := f) (fun s => (hf s).differentiableAt)
      (fun s => (hf s).deriv) t (-t)
    have hz : mode k (0:Frequency d) = 0 := by simp [mode]
    have ht : t * mode k ω = Real.pi / 2 := div_mul_cancel₀ _ hn
    simp only [f,mode31_path,hz] at he
    simp only [zero_add,neg_mul,ht,Real.sin_neg,Real.sin_pi_div_two] at he
    have hu (s : ℝ) : |y s * mode k ω| ≤ B * |mode k ω| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)
    linarith [(abs_le.mp (hu t)).2, (abs_le.mp (hu (-t))).1]
  intro h
  have hn : mode k ω ≠ 0 := by
    intro he
    rw [he,abs_zero,mul_zero] at h
    norm_num at h
  refine ⟨_,((tone37_good k 0 1).val_cont zero_lt_one).div_const _,tone37_primitive hn,?_⟩
  intro p
  obtain ⟨b,rfl⟩ := (show Function.Surjective (@base25 d) from baseCircle19_surj d) p
  rw [tone37_base,abs_div]
  exact (div_le_iff₀ (abs_pos.mpr hn)).mpr ((Real.abs_sin_le_one _).trans h)

end KAMDrift.MatrixNF

end
end

/- KAMGauge.Persistence -/
section

/-! A prescribed perturbation acts on the torus itself. Its coefficient may
be arbitrarily large. Smallness is used only to make displacement small. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ω : Frequency d} {ν : Frequency 2} {ρ γ c : ℝ}
  {Φ : Time25 d} {G : Lin25 d} {X : Graph25 d} {S : Signal32 d}

def Persistent37 (ω : Frequency d) (ν : Frequency 2) (G : Lin25 d)
    (Φ : Time25 d) (X : Graph25 d) (ρ γ c ε : ℝ) (S : Signal32 d) : Prop :=
  ∃ A : Gauge37 ω (force37 ε S), A.Hol ρ ∧
    (∀ p, A.phase p = ε * (S.primitive37 ω).val p) ∧
    Flow37 ω G (force37 ε S) (A.transport Φ) ∧
    (∀ t y, A.transport Φ t (A.homeo y) = A.homeo (Φ t y)) ∧
    (∀ t y, mass21 (A.transport Φ t y).2 = mass21 (Φ t y).2) ∧
    Torus21 (A.transport Φ) ω ν ρ (A.chart X) ∧
    (∀ p q, total37 (A.chart X p q) = c) ∧
    (∀ p q, ‖cubic37 (force37 ε S p) (A.chart X p q)‖ =
      |ε| * |S.val p| * c * ‖A.chart X p q‖) ∧
    ∀ σ, 0 < σ → σ < ρ →
      let B := budget37 ε γ ρ σ (S.cost ρ)
      (∀ p q, ‖A.chart X p q - X p q‖ ≤ B * c * Real.sqrt c) ∧
      (∀ t y, ‖(A.transport Φ t y).2 - (Φ t y).2‖ ≤ 2*B*total37 y.2*Real.sqrt (total37 y.2)) ∧
      (∀ p x, ‖kick37 (A.phase p) x - x‖ ≤ 2*B*‖x‖^3 ∧
        ‖fderiv ℝ (kick37 (A.phase p)) x - ContinuousLinearMap.id ℝ Pair25‖ ≤
          6*B*‖x‖^2) ∧
      (∀ b x a, ‖liftAction37 A.realPhase b x a - a‖ ≤ (total37 x)^2/4 * (B/σ))

theorem persist37 (h : S.Good ρ) (hn : ∀ i, S.k i ≠ 0) (hw : Free18 ω γ 6)
    (hp : 0 < γ) (hr : 0 < ρ) (ε : ℝ) (hg : Linear25 G)
    (hf : Flow25 ω G (coupled21 root21) Φ) (hm : MassFlow37 Φ)
    (hx : Torus21 Φ ω ν ρ X) (hc : ∀ p q, total37 (X p q) = c) :
    Persistent37 ω ν G Φ X ρ γ c ε S := by
  let A := h.solve37 hn hw hp hr ε
  have ha := h.solve37_hol hn hw hp hr ε
  have he (p q) : total37 (A.chart X p q) = c := (kick37_total _ _).trans (hc p q)
  refine ⟨A,ha,fun _ => rfl,A.flow hg hf hm,A.intertwine Φ,A.same_initial_mass hg hf hm,
    A.torus ha hc hx,he,fun p q => ?_,fun σ hs ht => ?_⟩
  · rw [cubic37_norm,he,force37,abs_mul]
  have hb := h.solve37_bound hn hw hp hr ε hs ht
  exact ⟨A.chart_bound hb hc,A.same_initial_bound hg hf hm hb,
    h.near37 hn hw hp hr ε hs ht,h.action37 hn hw hp hr ε hs ht⟩

theorem Persistent37.active {ε : ℝ} (h : Persistent37 ω ν G Φ X ρ γ c ε S)
    (hc : 0 < c) (he : ε ≠ 0) {p : Ang25 d} (hs : S.val p ≠ 0) :
    ∃ (U : Time25 d) (Y : Graph25 d),
      Flow37 ω G (force37 ε S) U ∧ Torus21 U ω ν ρ Y ∧
      ∀ q, cubic37 (force37 ε S p) (Y p q) ≠ 0 := by
  obtain ⟨A,_,_,hf,_,_,ht,hm,hn,_⟩ := h
  refine ⟨_,_,hf,ht,fun q => norm_pos_iff.mp ?_⟩
  have hx : A.chart X p q ≠ 0 := by
    intro h0
    have hz := hm p q
    rw [h0,show total37 0 = 0 by simp [total37,mass21]] at hz
    exact hc.ne hz
  rw [hn]
  exact mul_pos (mul_pos (mul_pos (abs_pos.mpr he) (abs_pos.mpr hs)) hc)
    (norm_pos_iff.mpr hx)

theorem Persistent37.cos_active {ε : ℝ} {k : Mode d}
    (h : Persistent37 ω ν G Φ X ρ γ c ε (tone37 k (Real.pi/2)))
    (hc : 0 < c) (he : ε ≠ 0) :
    ∃ (U : Time25 d) (Y : Graph25 d),
      Flow37 ω G (force37 ε (tone37 k (Real.pi/2))) U ∧ Torus21 U ω ν ρ Y ∧
      ∀ q, cubic37 ε (Y (base25 0) q) ≠ 0 := by
  simpa only [force37,tone37_peak,mul_one] using
    h.active hc he (p := base25 0) (by rw [tone37_peak]; exact one_ne_zero)

end KAMDrift.MatrixNF

end
end

/- KAMGauge.Mass -/
section

/-! The total mass on each selected torus is independent of all angles.
It is half the sum of the two merged actions. This remains true even when
the masses in the original channels are exchanged by the dynamics. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
open scoped InnerProductSpace

def shellMass37 (z : Frequency 2 × ℝ × ℝ) : ℝ :=
  (∑ j, target24 z.1 z.2.1 z.2.2 (angle24 z) j) / 2

theorem shellMass37_bounds {z : Frequency 2 × ℝ × ℝ} (hz : z ∈ plate24) :
    3/4 ≤ shellMass37 z ∧ shellMass37 z ≤ 9/4 := by
  rw [shellMass37,Fin.sum_univ_two]
  obtain ⟨ha,hb⟩ := target24_bounds hz 0
  obtain ⟨hc,hd⟩ := target24_bounds hz 1
  constructor
  · linarith only [ha,hc]
  · linarith only [hb,hd]

theorem Continuation24.total37_eq {d : ℕ} {Ψ : Flows24 d} {ω : Frequency d}
    {ξ : Frequency 2} {ρ : ℝ} {Z : Chart24 d} {z : Frequency 2 × ℝ × ℝ}
    (H : Continuation24 Ψ ω ξ ρ Z) (hz : z ∈ plate24) (p : Angles19 d) (q : Angles19 2) :
    total37 (Z z p q) = shellMass37 z := by
  have he := merge21_mass (Z z p q)
  rw [H.mass z hz p q,mixed_actions24 hz] at he
  rw [total37,shellMass37,he]
  ring

namespace TwoAngles
def WitnessMass37 (ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (δ u : ℝ) (Z : Chart24 2),
    Dynamics24 ω (sizes20 ∘ key23) drive23 Ψ ∧ (ω,u) ∈ K ∧ 0 < δ ∧
    Free18 (Fin.append ν ω) δ 6 ∧
    ∀ h : ℝ × ℝ, Window24 h →
      Torus21 (Ψ h) ω ν (1/2) (Z (same21 u,h)) ∧
      (∀ t p q, Active24 h.1 h.2 (Ψ h t (p,Z (same21 u,h) p q)).2) ∧
      (∀ t p q,
        let e := ‖(Ψ h t (p,Z (same21 u,h) p q)).2 - (Ψ 0 t (p,Z (same21 u,0) p q)).2‖
        ‖h‖/40 ≤ e ∧ e ≤ 14*|h.1| + |h.2|) ∧
      ∃ c : ℝ, 3/4 ≤ c ∧ c ≤ 9/4 ∧ ∀ p q, total37 (Z (same21 u,h) p q) = c

theorem WitnessMass37.previous {ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}
    (H : WitnessMass37 ω K) : Witness24 ω K := by
  obtain ⟨Ψ,ν,δ,u,Z,hΨ,hu,hd,hf,ht⟩ := H
  refine ⟨Ψ,ν,δ,u,Z,hΨ,hu,hd,hf,fun h hh => ?_⟩
  obtain ⟨ha,hb,hc,_⟩ := ht h hh
  exact ⟨ha,hb,hc⟩

theorem witness_mass37 {S : Set (Frequency 2)} {ω : Frequency 2}
    {J : Set (Frequency 2 × Frequency 2)} {K : Set (Frequency 2 × ℝ)}
    {T : Point 2 → V →L[ℂ] V}
    (hR : Region21 S (1/100) J K) (hw : ω ∈ S)
    (H : Cross24 ω sizes20 (forcing amplitude20) repeats18 T (1/2) (mass 1 amplitude20)
      (maxGamma 4) 5 J) : WitnessMass37 ω K := by
  obtain ⟨u,hu⟩ := hR.line_nonempty (by norm_num) hw
  obtain ⟨Ψ,ξ,hΨ,_,hi⟩ := H
  obtain ⟨v,δ,_,hc,_,_,ha,ht,hd,_,hf⟩ := hi (sites19 2) (sites19_inj 2)
  have hj := hR.includes _ hu
  have hI : same21 u ∈ cube20 2 := (hR.square hj).2
  refine ⟨Ψ,ξ (sites19 2) + root21 (same21 u),δ,u,shell24 T v,hΨ,hu,hd,?_,?_⟩
  · have hn := hf (same21 u) hj
    rw [show (5:ℝ) + 1 = 6 by norm_num] at hn
    exact hn
  intro h hh
  have hp : (same21 u,h) ∈ plate24 := ⟨hI,hh⟩
  exact ⟨hc.tori (same21 u,h) hp,ha (same21 u,h) hp,ht (same21 u,h) hp,
    shellMass37 (same21 u,h),(shellMass37_bounds hp).1,(shellMass37_bounds hp).2,hc.total37_eq hp⟩

theorem cross_mass37 :
    0 < amplitude20 ∧
    (∀ i, Set.Infinite {j | sizes20 j = levels20 i}) ∧
    (∀ θ, ¬ Module.Finite ℂ (LinearMap.range (mv (drive23 (lift θ))).toLinearMap)) ∧
    (∀ h l x, ‖block24 h l (block24 (-h) l x) - block24 (-h) l (block24 h l x)‖ =
      4 * |h*l| * ‖x‖) ∧
    (∀ h l x v, fderiv ℝ (energy24 h l) x v =
      ∑ j, ⟪(-Complex.I) • field24 h l x j,v j⟫_ℝ) ∧
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    (∀ ω ∈ S, ∀ b : Frequency 2, ∀ T : ℝ, T ≠ 0 →
      ¬ Function.Periodic (fun t : ℝ => drive23 (lift (b+t • ω))) T) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss24 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ ω ∈ S, Cross24 ω sizes20 (forcing amplitude20) repeats18 (G ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ WitnessMass37 ω K := by
  obtain ⟨he,hi,hr,hb,hh,S,hS,ha,G,J,K,hJ,hL,h⟩ := cross_example24
  exact ⟨he,hi,hr,hb,hh,S,hS,ha,G,J,K,hJ,hL,fun ω hw =>
    ⟨(h ω hw).1,witness_mass37 hJ hw (h ω hw).1⟩⟩

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMGauge.Readback -/
section

/-! 第 36 版的直接应用。固定一个物理通道，零步读回源项。
从而在单带等价和稠密集等价中都无需额外传入 Source36。 -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff
variable {d : ℕ} {σ τ ρ : ℝ} {L : Layers32 d ρ} {S : Mesh29}
  {Ω : Frequency d} {P : Point d → HS} {u l : ℝ} {a : ℕ → ℝ} {j : Fin 2}
  {D : Set (Frequency d)}

namespace Mesh34

/-- 第零步的有限生成元修正减去已知块，就给出源项实角迹的有界解析延拓。 -/
theorem readback36 (h : Mesh34 L S) (H : Bounded36 L.train a Ω P u l σ j) :
    Source36 P σ := by
  obtain ⟨W,K,hd,he,hb⟩ := H
  let A := Complex.I • blocks25 u l j
  have hc : ContDiffOn ℂ ∞ (W 0) (strip d σ) :=
    AngularAux19.complex_hol_smooth (strip_open d σ) (hd 0)
  refine ⟨fun z => W 0 z - A,K + ‖A‖,hc.sub contDiffOn_const,fun z hz => ?_,fun b => ?_⟩
  · exact (norm_sub_le _ _).trans (add_le_add (hb 0 z hz) le_rfl)
  have hv : W 0 (lift b) = boundedPart25 P (blocks25 u l) b j := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext k
    exact add_left_cancel ((he 0 b x k).symm.trans (h.zero36 Ω a P u l j b x k))
  dsimp only
  rw [hv,boundedPart25]
  exact add_sub_cancel_right _ _

/-- 单个通道的零阶检验等价于完整双通道结论。 -/
theorem one_iff_full36 (h : Mesh34 L S) (hp : 0 < σ) (hs : σ < ρ)
    (a : ℕ → ℝ) (Ω : Frequency d) (P : Point d → HS) (u l : ℝ) (j : Fin 2) :
    Physical36 L.train a Ω P u l σ j ↔ Full36 L.train a Ω P u l σ L.b :=
  ⟨fun H => h.upgrade36 hp hs H (h.readback36 H.bounded) Ω u l,fun H => H.physical j⟩

/-- 输入的实角迹固定时，原测试的频率和常数块可以替换。 -/
theorem retune36 (h : Mesh34 L S) (hp : 0 < σ) (hs : σ < ρ)
    (H : Physical36 L.train a Ω P u l σ j) (Ω' : Frequency d) (u' l' : ℝ) :
    Full36 L.train a Ω' P u' l' σ L.b :=
  h.upgrade36 hp hs H (h.readback36 H.bounded) Ω' u' l'

/-- 单个较宽复带的界，加上稠密实角逐点收敛，就推出较窄带的完整结论。 -/
theorem dense_full36 (h : Mesh34 L S) (hp : 0 < τ) (ht : τ < σ) (hs : σ < ρ)
    (hb : Bounded36 L.train a Ω P u l σ j) (hd : Dense D)
    (hc : ∀ x ∈ D, Prefix35 L.train a Ω P u l x j) (Ω' : Frequency d) (u' l' : ℝ) :
    Full36 L.train a Ω' P u' l' τ L.b :=
  (h.exact36 hp (ht.trans hs) a Ω' P u' l').mpr
    ⟨(h.readback36 hb).mono ht.le,h.fromDense36 hp ht hs hb hd hc⟩

/-- 任意给定源项，任意单通道，任意稠密集。等价式两侧均不预设源项正则性。 -/
theorem sample_exact36 (h : Mesh34 L S) (hd : Dense D)
    (a : ℕ → ℝ) (Ω : Frequency d) (P : Point d → HS) (u l : ℝ) (j : Fin 2) :
    Sample36 L.train a Ω P u l ρ j D ↔
      ∀ σ, 0 < σ → σ < ρ → Full36 L.train a Ω P u l σ L.b := by
  rw [h.sample_full36 a Ω u l j hd]
  exact ⟨fun H => ⟨fun σ hp hs => h.readback36 (H.1 σ hp hs),H⟩,fun H => H.2⟩

end Mesh34
end KAMDrift.MatrixNF

end
end

/- KAMGauge.Family -/
section

/-! Choose the original frequencies and flow before quantifying over the
ordered layers, the scalar perturbation, and its amplitude. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {Ω ν : Frequency 2} {γ v ρ : ℝ} {Ψ : Flows24 2} {Z : Chart24 2}
  {K : Set (Frequency 2 × ℝ)} {L : Layers32 2 ρ} {M : Mesh29} {h : ℝ × ℝ}

structure Family37 (Ω ν : Frequency 2) (γ : ℝ) (Ψ : Flows24 2)
    (Z : Chart24 2) (v : ℝ) : Prop where
  previous : Family36 Ω ν Ψ Z v
  pos : 0 < γ
  free : Free18 (Fin.append ν Ω) γ 6
  shell : ∀ h, Window24 h → ∃ c : ℝ, 3/4 ≤ c ∧ c ≤ 9/4 ∧
    ∀ p q, total37 (Z (same21 v,h) p q) = c

def Shared37 (Ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) : Prop :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (γ v : ℝ) (Z : Chart24 2),
    Dynamics24 Ω levels25 drive23 Ψ ∧ (Ω,v) ∈ K ∧ Family37 Ω ν γ Ψ Z v

theorem WitnessMass37.shared (H : WitnessMass37 Ω K) : Shared37 Ω K := by
  obtain ⟨Ψ,ν,δ,v,Z,hΨ,hu,hd,hf,ht⟩ := H
  refine ⟨Ψ,ν,δ,v,Z,hΨ,hu,fun ρ hle L ha => ?_,hd,hf,fun h hh => (ht h hh).2.2.2⟩
  let T := L.train
  have hh := L.frame.hol
  have hb : Train26.SameBase Ψ Ω := fun p => (hΨ.flow p).base
  refine ⟨hh.1,hh.2,ha.domain,domain28_inv ha.1.some ha.2.some,
    hΨ.ordered28 drive_cont27 ha.1.some,T.time_uniform hΨ,fun h hx => ?_⟩
  obtain ⟨hc,hA,hy,_⟩ := ht h hx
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

def All37 (L : Layers32 2 ρ) (Ω ν : Frequency 2) (γ : ℝ) (Ψ : Flows24 2)
    (Z : Chart24 2) (v : ℝ) (h : ℝ × ℝ) : Prop :=
  ∃ c : ℝ, 3/4 ≤ c ∧ c ≤ 9/4 ∧ ∀ S : Signal32 2, S.Good ρ → (∀ i, S.k i ≠ 0) →
    ∀ ε : ℝ, Persistent37 Ω ν (L.train.generator Ω levels25 drive23 h.1 h.2)
      (L.train.family Ψ h) (L.train.atlas Z (same21 v,h)) ρ γ c ε S

theorem Family37.all (f : Family37 Ω ν γ Ψ Z v) (hle : ρ ≤ 1/2)
    (hr : Regular28 L.train levels25 Ω) (hh : Window24 h) :
    All37 L Ω ν γ Ψ Z v h := by
  obtain ⟨c,hl,hu,hc⟩ := f.shell h hh
  obtain ⟨_,_,_,_,H,_,ht⟩ := f.previous ρ hle L hr
  refine ⟨c,hl,hu,fun S hS hn ε => persist37 hS hn f.free.right37 f.pos L.pos ε
    (H.linear h) (H.flow h) (fun t x => (H.conserved h t x).1) (ht h hh).1 ?_⟩
  intro p q
  change total37 (L.train.act p (Z (same21 v,h) p q)) = c
  rw [total37,L.train.mass]
  exact hc p q

theorem Family37.interior (f : Family37 Ω ν γ Ψ Z v) (hle : ρ ≤ 1/2)
    (hm : Mesh34 L M) :
    (Result35 L Ω ν Ψ Z v ∧ ∀ h, Window24 h → All37 L Ω ν γ Ψ Z v h) ↔
      Interior36 L M levels25 := by
  refine ⟨fun H => (f.previous.result hle hm).mp H.1,fun H =>
    ⟨(f.previous.result hle hm).mpr H,fun _ hh => f.all hle ?_ hh⟩⟩
  exact hm.regular36 (H _ (half_pos L.pos) (half_lt_self L.pos)) Ω
    (half_pos L.pos) (half_lt_self L.pos)

theorem Family37.separation (f : Family37 Ω ν γ Ψ Z v) (hp : 0 < ρ)
    (hle : ρ ≤ 1/2) :
    let X := realOnly36 hp
    (∀ h, Window24 h → All37 X Ω ν γ Ψ Z v h) ∧
    (∀ σ : ℝ, 0 < σ → ∀ Ω' P u l j, ¬Bounded36 X.train levels25 Ω' P u l σ j) :=
  ⟨fun _ hh => f.all hle (realOnly36_regular hp Ω) hh,
    fun _ hs => realOnly36_unbounded hp hs⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMGauge.Main -/
section

/-! The same frequency and parameter sets work for every eligible choice of
nonlinear forcing. A mixed mode acts nontrivially on every selected torus. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {Ω ν : Frequency 2} {K : Set (Frequency 2 × ℝ)}
  {γ v ρ : ℝ} {Ψ : Flows24 2} {Z : Chart24 2} {L : Layers32 2 ρ} {h : ℝ × ℝ}

theorem Family37.mixed (f : Family37 Ω ν γ Ψ Z v) (hle : ρ ≤ 1/2)
    (hr : Regular28 L.train levels25 Ω) (hh : Window24 h) (n : ℕ) {ε : ℝ} (he : ε ≠ 0) :
    ∃ (U : Time25 2) (Y : Graph25 2),
      Flow37 Ω (L.train.generator Ω levels25 drive23 h.1 h.2)
        (force37 ε (tone37 (tower31 n) (Real.pi/2))) U ∧
      Torus21 U Ω ν ρ Y ∧ ∀ q, cubic37 ε (Y (base25 0) q) ≠ 0 := by
  obtain ⟨c,hl,_,ha⟩ := f.all hle hr hh
  have hn (i : ℕ) : (tone37 (tower31 n) (Real.pi/2)).k i ≠ 0 := by
    intro hz
    exact (tower31_mixed n).1.ne' (congrFun hz 0)
  exact (ha _ (tone37_good _ _ ρ) hn ε).cos_active (by linarith) he

def Complete37 (Ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) : Prop :=
  ∃ (Ψ : Flows24 2) (ν : Frequency 2) (γ v : ℝ) (Z : Chart24 2),
    Dynamics24 Ω levels25 drive23 Ψ ∧ (Ω,v) ∈ K ∧ Family37 Ω ν γ Ψ Z v ∧
    ∀ ρ, ρ ≤ 1/2 → ∀ L : Layers32 2 ρ,
      (Regular28 L.train levels25 Ω → ∀ h, Window24 h → All37 L Ω ν γ Ψ Z v h) ∧
      (∀ M, Mesh34 L M →
        ((Result35 L Ω ν Ψ Z v ∧ ∀ h, Window24 h → All37 L Ω ν γ Ψ Z v h) ↔
          Interior36 L M levels25))

theorem Shared37.complete (H : Shared37 Ω K) : Complete37 Ω K := by
  obtain ⟨Ψ,ν,γ,v,Z,hΨ,hu,f⟩ := H
  exact ⟨Ψ,ν,γ,v,Z,hΨ,hu,f,fun _ hle _ =>
    ⟨fun hr _ hh => f.all hle hr hh,fun _ hm => f.interior hle hm⟩⟩

theorem gauge_example37 :
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      Loss26 box S (80*pairCost 1 1 4 * maxGamma 4) (1/100) J K ∧
      ∀ Ω ∈ S, Ordered28 Ω sizes20 (forcing amplitude20) repeats18 (G Ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Complete31 Ω K ∧ Complete32 Ω K ∧ Complete33 Ω K ∧ Complete34 Ω K ∧ Complete35 Ω K ∧ Complete36 Ω K ∧ Complete37 Ω K := by
  obtain ⟨_,_,_,_,_,S,hS,_,G,J,K,hR,hL,h⟩ := cross_mass37
  refine ⟨S,hS,G,J,K,hR,hL.wave.limit,fun Ω hw => ?_⟩
  obtain ⟨hb,hm⟩ := h Ω hw
  have ht := hm.previous
  exact ⟨hb.ordered28 (by norm_num) drive_cont27,ht.shared31.complete,ht.shared32.complete,ht.shared33.complete,
    ht.shared34.complete,ht.shared35.complete,ht.shared36.complete,hm.shared.complete⟩

end KAMDrift.MatrixNF.TwoAngles

end
end
