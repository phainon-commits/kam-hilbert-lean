import Base32.Part17

/- KAMFixed.Hamilton -/
section

/-! Real Hamiltonians on products of complete Hilbert spaces.
The Banach product uses the supremum norm. Gradients below represent
derivatives by the sum of the real inner products in the components. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {m : ℕ}

def pairing21 (u : Bank21 m) : Bank21 m →L[ℝ] ℝ :=
  ∑ j, (innerSL ℝ (u j)).comp (ContinuousLinearMap.proj j)

theorem pairing21_apply (u h : Bank21 m) :
    pairing21 u h = ∑ j, ⟪u j,h j⟫_ℝ := by
  rw [pairing21,sum_apply]
  rfl

def energy21 (W : Fin m → Fin m → ℝ) (u : Bank21 m) : ℝ :=
  (1/4:ℝ) * ∑ i, ∑ j, W i j * (mass21 u i * mass21 u j)

private theorem symm_sum21 {W : Fin m → Fin m → ℝ} (hW : ∀ i j, W i j = W j i)
    (I D : Frequency m) :
    ∑ i, mix20 W I i * D i =
      (1 / 4 : ℝ) * ∑ i, ∑ j, W i j * (I i * (2 * D j) + I j * (2 * D i)) := by
  have hx : (∑ i, ∑ j, W i j * (I i * (2 * D j))) =
      ∑ i, ∑ j, W i j * (I j * (2 * D i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hW i j]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hx, ← two_mul, ← mul_assoc]
  simp only [mix20, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem grad_spin21 (f : Frequency m → Frequency m) (u : Bank21 m) (i : Fin m) :
    (-Complex.I) • spin21 f u i = f (mass21 u) i • u i := by
  rw [spin21,symbol,smul_smul,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,
    Complex.coe_smul]
  rfl

theorem hasFDerivAt_energy21 {W : Fin m → Fin m → ℝ} (hW : ∀ i j, W i j = W j i)
    (u : Bank21 m) :
    HasFDerivAt (energy21 W) (pairing21 ((-Complex.I) • spin21 (mix20 W) u)) u := by
  have ha (i : Fin m) : HasFDerivAt (fun x => mass21 x i)
      ((2:ℝ) • (innerSL ℝ (u i)).comp (ContinuousLinearMap.proj i)) u := by
    convert! ((ContinuousLinearMap.proj i : Bank21 m →L[ℝ] V).hasFDerivAt
      (x := u)).norm_sq using 1
    ext h
    change (2:ℝ) • ⟪u i,h i⟫_ℝ = (2:ℕ) • ⟪u i,h i⟫_ℝ
    rw [smul_eq_mul,two_smul,two_mul]
  have hd := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((ha i).fun_mul (ha j)).const_mul (W i j)).const_mul (1/4:ℝ)
  convert! hd using 1
  ext h
  rw [pairing21_apply]
  simp only [Pi.smul_apply, grad_spin21, real_inner_smul_left, sum_apply, add_apply,
    smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    innerSL_apply_apply]
  exact symm_sum21 hW (mass21 u) (fun i => ⟪u i,h i⟫_ℝ)

theorem fderiv_energy21 {W : Fin m → Fin m → ℝ} (hW : ∀ i j, W i j = W j i)
    (u h : Bank21 m) :
    fderiv ℝ (energy21 W) u h = ∑ j, ⟪(-Complex.I) • spin21 (mix20 W) u j,h j⟫_ℝ := by
  rw [(hasFDerivAt_energy21 hW u).fderiv,pairing21_apply]
  rfl

private def pairMap21 : Bank21 2 →L[ℝ] Bank21 2 :=
  let p (j : Fin 2) : Bank21 2 →L[ℝ] V := ContinuousLinearMap.proj j
  ContinuousLinearMap.pi ![p 0 + p 1,p 0 - p 1]

private theorem pairMap21_apply (x : Bank21 2) :
    pairMap21 x = ![x 0 + x 1,x 0 - x 1] := by
  funext i
  fin_cases i <;> rfl

/-- The extra factor of one half compensates for the unnormalized sum
and difference map. The full quartic coefficient is one eighth. -/
def coupledEnergy21 (W : Fin 2 → Fin 2 → ℝ) (x : Bank21 2) : ℝ :=
  (2:ℝ)⁻¹ * energy21 W ![x 0 + x 1,x 0 - x 1]

private theorem inner_half21 (x y : V) :
    ⟪(-Complex.I) • ((2:ℂ)⁻¹ • x),y⟫_ℝ =
      (2:ℝ)⁻¹ * ⟪(-Complex.I) • x,y⟫_ℝ := by
  have he : (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) := by simp
  rw [smul_comm (-Complex.I) ((2:ℂ)⁻¹),he,Complex.coe_smul]
  exact real_inner_smul_left _ _ _

private theorem pair_clm21 (u : Bank21 2) :
    pairing21 ((-Complex.I) •
      (![ (2:ℂ)⁻¹ • (u 0+u 1), (2:ℂ)⁻¹ • (u 0-u 1)] : Bank21 2)) =
      (2:ℝ)⁻¹ • (pairing21 ((-Complex.I) • u)).comp pairMap21 := by
  ext v
  rw [pairing21_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    pairing21_apply,pairMap21_apply]
  simp only [Fin.sum_univ_two,Pi.smul_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    inner_half21,smul_add,smul_sub,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right]
  ring

theorem hasFDerivAt_coupledEnergy21 {W : Fin 2 → Fin 2 → ℝ}
    (hW : ∀ i j, W i j = W j i) (x : Bank21 2) :
    HasFDerivAt (coupledEnergy21 W)
      (pairing21 ((-Complex.I) • coupled21 (mix20 W) x)) x := by
  have hd := ((hasFDerivAt_energy21 hW (pairMap21 x)).comp x pairMap21.hasFDerivAt).const_mul
    ((2:ℝ)⁻¹)
  have hE : coupledEnergy21 W = fun y => (2:ℝ)⁻¹ * (energy21 W ∘ pairMap21) y := by
    funext y
    rw [coupledEnergy21,Function.comp_apply,pairMap21_apply]
  rw [hE,coupled21]
  rw [pair_clm21,← pairMap21_apply]
  exact hd

theorem fderiv_coupledEnergy21 {W : Fin 2 → Fin 2 → ℝ}
    (hW : ∀ i j, W i j = W j i) (x v : Bank21 2) :
    fderiv ℝ (coupledEnergy21 W) x v = ∑ j, ⟪(-Complex.I) • coupled21 (mix20 W) x j,v j⟫_ℝ := by
  rw [(hasFDerivAt_coupledEnergy21 hW x).fderiv,pairing21_apply]
  rfl

def weights21 (i j : Fin 2) : ℝ := if i = j then (if i = 0 then 2 else 3) else 1

theorem weights21_symm (i j : Fin 2) : weights21 i j = weights21 j i := by
  fin_cases i <;> fin_cases j <;> norm_num [weights21]

theorem law21_twist : Twist20 law21 1 := by
  change Twist20 (mix20 weights21) 1
  apply columnGap20.twist
  change ∀ i : Fin 2, 1 + ∑ j ∈ Finset.univ.erase i, |weights21 j i| ≤ |weights21 i i|
  intro i
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),Fin.sum_univ_two]
  fin_cases i <;> norm_num [Fin.sum_univ_two,weights21]

def potential21 := coupledEnergy21 weights21

theorem potential21_diff : Differentiable ℝ potential21 :=
  fun x => (hasFDerivAt_coupledEnergy21 weights21_symm x).differentiableAt

theorem hamilton21 (x v : Bank21 2) :
    fderiv ℝ potential21 x v = ∑ j, ⟪(-Complex.I) • coupled21 law21 x j,v j⟫_ℝ :=
  fderiv_coupledEnergy21 weights21_symm x v

theorem matrix21_symm (i j : Fin 2) : matrix21 i j = matrix21 j i := by
  fin_cases i <;> fin_cases j <;> norm_num [matrix21]

theorem root21_twist : Twist20 root21 1 := by
  apply columnGap20.twist
  change ∀ i : Fin 2, 1 + ∑ j ∈ Finset.univ.erase i, |matrix21 j i| ≤ |matrix21 i i|
  intro i
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),Fin.sum_univ_two]
  fin_cases i <;> norm_num [Fin.sum_univ_two,matrix21]
  linarith [abs_nonneg (2+Real.sqrt 2),le_abs_self (2+Real.sqrt 2),Real.sqrt_nonneg 2]

def rootEnergy21 := coupledEnergy21 matrix21

theorem rootEnergy21_diff : Differentiable ℝ rootEnergy21 :=
  fun x => (hasFDerivAt_coupledEnergy21 matrix21_symm x).differentiableAt

theorem root21_hamilton (x v : Bank21 2) :
    fderiv ℝ rootEnergy21 x v = ∑ j, ⟪(-Complex.I) • coupled21 root21 x j,v j⟫_ℝ :=
  fderiv_coupledEnergy21 matrix21_symm x v

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Beat -/
section

/-! Exact transfer between the two physical components. The common
linear evolution only affects the carrier and drops out of the masses. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {Φ Ψ : ℝ → (Angles19 d × Bank21 2) ≃ₜ (Angles19 d × Bank21 2)}

def beatTime21 (s : ℝ) := Real.pi / (Real.sqrt 2 * s)

theorem beatTime21_pos {s : ℝ} (hs : 0 < s) : 0 < beatTime21 s := by
  unfold beatTime21
  positivity

theorem split_same21 (x : V) : split21 ![x,x] = ![x,0] := by
  have hm : merge21 ![x,0] = ![x,x] := by simp [merge21]
  rw [← hm,split21_merge21]

theorem split_opposite21 (x : V) : split21 ![x,-x] = ![0,x] := by
  have hm : merge21 ![0,x] = ![x,-x] := by simp [merge21]
  rw [← hm,split21_merge21]

theorem Flow21.beat_formula (H : Flow21 ω a P (spin21 root21) Φ)
    (h : BlockFlow ω a P B T r c)
    (he : ∀ t p x, Ψ t (p,split21 x) = ((Φ t (p,x)).1,split21 (Φ t (p,x)).2))
    (p : Angles19 d) (x : V) :
    ∃ z : ℝ → V, (∀ t, ‖z t‖ = ‖x‖) ∧
      ∀ t : ℝ, (Ψ t (p,![x,0])).2 =
        split21 ![z t,Complex.exp (symbol (Real.sqrt 2 * ‖x‖^2 * t)) • z t] := by
  obtain ⟨b,rfl⟩ := baseCircle19_surj d p
  obtain ⟨w,_,hw,hsol,_,_⟩ := h.dynamics _ ((real_lift b).mem h.positive) x
  let W := fun t => T (path ω (lift b) t) (basisFlow a B w t)
  have h0 : W 0 = x := hw
  have hm : mass21 ![x,x] = same21 (‖x‖^2) := by
    funext j
    fin_cases j <;> rfl
  let z := fun t => Complex.exp (symbol (3 * ‖x‖^2 * t)) • W t
  refine ⟨z,fun t => ?_,fun t => ?_⟩
  · have hn : ‖W t‖ = ‖W 0‖ := h.linear_norm21 hsol t
    rw [h0] at hn
    exact (spin19_norm _ _).trans hn
  have hinit : (fun _ : Fin 2 => W 0) = ![x,x] := by
    funext j
    rw [h0]
    fin_cases j <;> rfl
  have hrep := H.from_linear (w:=fun t _ => W t) h (fun _ => hsol) hinit t
  have hh : (Φ t (baseCircle19 b,![x,x])).2 =
      ![z t,Complex.exp (symbol (Real.sqrt 2 * ‖x‖^2 * t)) • z t] := by
    funext j
    rw [hrep,hm]
    fin_cases j
    · change Complex.exp (symbol (root21 (same21 (‖x‖^2)) 0 * t)) • W t = z t
      rw [root21_zero]
    · change Complex.exp (symbol (root21 (same21 (‖x‖^2)) 1 * t)) • W t =
        Complex.exp (symbol (Real.sqrt 2 * ‖x‖^2 * t)) • z t
      rw [root21_one]
      unfold z
      rw [smul_smul,← Complex.exp_add]
      simp only [symbol,Complex.ofReal_mul,Complex.ofReal_add]
      ring_nf
  rw [← split_same21 x,he,hh]

theorem Flow21.beat (H : Flow21 ω a P (spin21 root21) Φ)
    (h : BlockFlow ω a P B T r c)
    (he : ∀ t p x, Ψ t (p,split21 x) = ((Φ t (p,x)).1,split21 (Φ t (p,x)).2))
    (p : Angles19 d) (x : V) (hx : x ≠ 0) :
    (Ψ (beatTime21 (‖x‖^2)) (p,![x,0])).2 0 = 0 ∧
    ‖(Ψ (beatTime21 (‖x‖^2)) (p,![x,0])).2 1‖ = ‖x‖ ∧
    (Ψ (2*beatTime21 (‖x‖^2)) (p,![x,0])).2 1 = 0 ∧
    ‖(Ψ (2*beatTime21 (‖x‖^2)) (p,![x,0])).2 0‖ = ‖x‖ := by
  obtain ⟨z,hn,hu⟩ := H.beat_formula h he p x
  have hp : Real.sqrt 2 * ‖x‖^2 * beatTime21 (‖x‖^2) = Real.pi := by
    have hn' := norm_pos_iff.mpr hx
    exact mul_div_cancel₀ _ (by positivity)
  have hp' : Real.sqrt 2 * ‖x‖^2 * (2*beatTime21 (‖x‖^2)) = Real.pi + Real.pi := by
    rw [mul_left_comm _ (2:ℝ),hp,two_mul]
  have heπ : Complex.exp (symbol Real.pi) = -1 := by
    rw [symbol,mul_comm,Complex.exp_pi_mul_I]
  have he2π : Complex.exp (symbol (Real.pi + Real.pi)) = 1 := by
    rw [show symbol (Real.pi + Real.pi) = symbol Real.pi + symbol Real.pi by
      simp [symbol,mul_add],Complex.exp_add,heπ,neg_one_mul,neg_neg]
  simp only [hu,hp,hp',heπ,he2π,neg_one_smul,one_smul,split_same21,
    split_opposite21,Matrix.cons_val_zero,Matrix.cons_val_one,hn,and_self]


/-- The physical masses oscillate at every amplitude, with a frequency
proportional to the initial mass. This also covers the zero state. -/
theorem Flow21.beat_profile (H : Flow21 ω a P (spin21 root21) Φ)
    (h : BlockFlow ω a P B T r c)
    (he : ∀ t p x, Ψ t (p,split21 x) = ((Φ t (p,x)).1,split21 (Φ t (p,x)).2))
    (p : Angles19 d) (x : V) (t : ℝ) :
    let s := ‖x‖^2
    let θ := Real.sqrt 2 * s * t
    mass21 (Ψ t (p,![x,0])).2 = ![s*(1 + Real.cos θ)/2,s*(1 - Real.cos θ)/2] := by
  obtain ⟨z,hn,hu⟩ := H.beat_formula h he p x
  intro s θ
  have hinner : ⟪z t,Complex.exp (symbol θ) • z t⟫_ℝ = Real.cos θ * s := by
    rw [realInner_eq_re20,inner_smul_right,inner_self_eq_norm_sq_to_K,hn]
    change (Complex.exp (symbol θ) * (‖x‖ : ℂ)^2).re = _
    rw [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,Complex.exp_re]
    simp [symbol,s]
  have hu' : (Ψ t (p,![x,0])).2 = split21 ![z t,Complex.exp (symbol θ) • z t] := hu t
  rw [hu']
  funext j
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp only [mass21,split21,Matrix.cons_val_zero,Matrix.cons_val_one,norm_smul,
      norm_inv,Complex.norm_ofNat,mul_pow]
  · rw [norm_add_sq_real,hinner,spin19_norm,hn]
    unfold s
    ring
  · rw [norm_sub_sq_real,hinner,spin19_norm,hn]
    unfold s
    ring

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Exchange -/
section

/-! A fixed nonlinear equation with exact physical mass transfer. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}

abbrev Time21 (d m : ℕ) := ℝ → (Angles19 d × Bank21 m) ≃ₜ (Angles19 d × Bank21 m)

structure Exchange21 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (Ψ : Time21 d 2) : Prop where
  flow : Flow21 ω a P (coupled21 root21) Ψ
  conserved : ∀ t p, mass21 (merge21 (Ψ t p).2) = mass21 (merge21 p.2) ∧
    ∑ j, mass21 (Ψ t p).2 j = ∑ j, mass21 p.2 j
  oscillation : ∀ p (x : V) (t : ℝ), let s := ‖x‖^2
    let θ := Real.sqrt 2 * s * t
    mass21 (Ψ t (p,![x,0])).2 = ![s*(1 + Real.cos θ)/2,s*(1 - Real.cos θ)/2]
  transfer : ∀ p (x : V), x ≠ 0 →
    (Ψ (beatTime21 (‖x‖^2)) (p,![x,0])).2 0 = 0 ∧
    ‖(Ψ (beatTime21 (‖x‖^2)) (p,![x,0])).2 1‖ = ‖x‖ ∧
    (Ψ (2*beatTime21 (‖x‖^2)) (p,![x,0])).2 1 = 0 ∧
    ‖(Ψ (2*beatTime21 (‖x‖^2)) (p,![x,0])).2 0‖ = ‖x‖

variable {Φ Ψ : Time21 d 2} {F : MatrixData d}

def Related21 (Φ Ψ : Time21 d 2) : Prop :=
  ∀ t p x, Ψ t (p,split21 x) = ((Φ t (p,x)).1,split21 (Φ t (p,x)).2)

theorem BlockFlow.exchange21 (h : BlockFlow ω a (synth F) B T r c) :
    ∃ Ψ, Exchange21 ω a (synth F) Ψ ∧
      ∃ Φ, Flow21 ω a (synth F) (spin21 root21) Φ ∧ Related21 Φ Ψ := by
  obtain ⟨Φ,H,hm⟩ := h.spin_flow21 root21_twist.continuous
  obtain ⟨Ψ,hΨ,he⟩ := H.coupled
  exact ⟨Ψ,⟨hΨ,H.coupled_conserved hm hΨ,H.beat_profile h he,H.beat h he⟩,Φ,H,he⟩

/-- The initial equal phase is a physical single-component state whenever
the two copies carry the same underlying mode at equal action. -/
def Family21 (Ψ : Time21 d 2) (ω : Frequency d) (ξ : ℕ → ℝ) (r : ℝ) :=
  ∀ i : Fin 2 → ℕ, ∀ I ∈ cube20 2, ∃ Z,
    Torus21 Ψ ω (ξ ∘ i + root21 I) r Z ∧
    (∀ p q, mass21 (merge21 (Z p q)) = I) ∧
    (i 0 = i 1 → I 0 = I 1 → ∀ p, ∃ x : V, ‖x‖^2 = I 0 ∧ Z p 1 = ![x,0])

def center21 (a : ℕ → ℝ) (B : HS) (l : ℕ → ℕ) (j : ℕ) :=
  -edgeList18 (-B) (l j) - a j

theorem Flow21.all_pairs (H : Flow21 ω a P (spin21 root21) Φ)
    (h : BlockFlow ω a P B T r c) (hb : Kept a B) (hrel : Related21 Φ Ψ) :
    ∃ l : ℕ → ℕ, Family21 Ψ ω (center21 a B l) r := by
  classical
  choose v l hn _ hs he using hb.modeAt19
  refine ⟨l,fun i I hI => ?_⟩
  have he' : ∀ j, mv B ((v ∘ i) j) =
      symbol ((fun k => -edgeList18 (-B) (l (i k))) j) • (v ∘ i) j := fun j => he (i j)
  have hr : ∀ j, 0 < radii20 I j :=
    fun j => Real.sqrt_pos.mpr (zero_lt_one.trans_le (hI.1 j))
  obtain ⟨Z,hZ,hz,hm⟩ := H.tori h (α:=a ∘ i) (fun j => hs (i j))
    (fun j => hn (i j)) (β:=fun k => -edgeList18 (-B) (l (i k))) he' hr
  rw [actions_radii20 hI] at hZ
  refine ⟨_,hZ.split hrel,?_,?_⟩
  · intro p q
    rw [merge21_split21,hm,actions_radii20 hI]
  intro hi hEq p
  have hsame : Z p 1 0 = Z p 1 1 := by
    obtain ⟨b,rfl⟩ := baseCircle19_surj d p
    simp only [hz,state21,amplitudes19,radii20,Pi.one_apply,hi,hEq]
  have hx : Z p 1 = ![Z p 1 0,Z p 1 0] := by
    funext j
    fin_cases j
    · rfl
    · exact hsame.symm
  refine ⟨Z p 1 0,congrFun ((hm p 1).trans (actions_radii20 hI)) 0,?_⟩
  exact (congrArg split21 hx).trans (split_same21 _)

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Line -/
section

/-! The equal-mass line carries its own one-dimensional measure. Control every
spectral label on a single compact subset of the product with that line. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
open scoped ENNReal
variable {d : ℕ}

theorem continuous_line21 {ξ : Frequency d → Frequency 2} {Ω : Set (Frequency d)}
    (hξ : ContinuousOn ξ Ω) :
    ContinuousOn (fun p : Frequency d × ℝ =>
      Fin.append (ξ p.1 + root21 (same21 p.2)) p.1) (Ω ×ˢ Set.Icc (1:ℝ) 2) := by
  have ha : Continuous (fun s => root21 (same21 s)) := by
    unfold root21 same21 mix20
    fun_prop
  have hx : ContinuousOn (fun p : Frequency d × ℝ => ξ p.1 + root21 (same21 p.2))
      (Ω ×ˢ Set.Icc (1:ℝ) 2) :=
    (hξ.comp continuousOn_fst (fun _ h => h.1)).add (ha.comp_continuousOn continuousOn_snd)
  refine continuousOn_pi.mpr fun i => Fin.addCases (m := 2) (n := d) ?_ ?_ i
  · intro j
    simp only [Fin.append_left]
    exact (continuousOn_pi.mp hx) j
  · intro j
    simp only [Fin.append_right]
    exact (continuous_apply j).comp_continuousOn continuousOn_fst

theorem common_line21 {ι : Type*} [Countable ι] {ξ : ι → Frequency d → Frequency 2}
    {Ω : Set (Frequency d)} {γ t : ℝ} (hc : IsCompact Ω) (hg : 0 < γ)
    (hξ : ∀ j, ContinuousOn (ξ j) Ω)
    (hl : ∀ x ∈ Ω, ∀ v : Frequency 2, ∀ δ : ℝ, 0 < δ → δ ≤ γ →
      volume {s : ℝ | ¬ Free18 (Fin.append (v + root21 (same21 s)) x) δ (t+1)} ≤
        ENNReal.ofReal (shiftCost20 2 d t (5*δ)))
    (ε : ℝ) (he : 0 < ε) :
    ∃ (δ : ι → ℝ) (J : Set (Frequency d × ℝ)), (∀ j, 0 < δ j ∧ δ j ≤ γ) ∧
      J ⊆ Ω ×ˢ Set.Icc (1:ℝ) 2 ∧ IsCompact J ∧
      volume ((Ω ×ˢ Set.Icc (1:ℝ) 2) \ J) ≤ volume Ω * ENNReal.ofReal ε ∧
      (∀ x ∈ Ω, volume (Set.Icc (1:ℝ) 2 \ Prod.mk x ⁻¹' J) ≤ ENNReal.ofReal ε) ∧
      ∀ p ∈ J, ∀ j, Free18 (Fin.append (ξ j p.1 + root21 (same21 p.2)) p.1) (δ j) (t+1) := by
  obtain ⟨b,hb,hsum⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.ofReal_pos.mpr he).ne' ι
  choose c hpos hle hcost using fun j => delta_shift20 2 d t
    (show 0 < 5*γ by positivity) (show 0 < (b j : ℝ) by exact_mod_cast hb j)
  let δ (j : ι) := c j / 5
  have hd (j : ι) : 0 < δ j ∧ δ j ≤ γ := by
    unfold δ
    constructor <;> linarith only [hpos j,hle j]
  let D := Ω ×ˢ Set.Icc (1:ℝ) 2
  let S (j : ι) := {p ∈ D | Free18 (Fin.append (ξ j p.1 + root21 (same21 p.2)) p.1)
    (δ j) (t+1)}
  let J := D ∩ ⋂ j, S j
  have hD : IsCompact D := hc.prod isCompact_Icc
  have hS (j : ι) : IsClosed (S j) :=
    (continuous_line21 (hξ j)).preimage_isClosed_of_isClosed hD.isClosed
      (free_closed20 _ (δ j) (t+1))
  have hJ : IsCompact J := hD.inter_right (isClosed_iInter hS)
  have hfibre (x) (hx : x ∈ Ω) :
      volume (Set.Icc (1:ℝ) 2 \ Prod.mk x ⁻¹' J) ≤ ENNReal.ofReal ε := by
    let E (j : ι) := {s : ℝ | ¬ Free18 (Fin.append (ξ j x + root21 (same21 s)) x)
      (δ j) (t+1)}
    have hsub : Set.Icc (1:ℝ) 2 \ Prod.mk x ⁻¹' J ⊆ ⋃ j, E j := by
      intro s hs
      by_contra hn
      exact hs.2 ⟨⟨hx,hs.1⟩,Set.mem_iInter.mpr fun j => ⟨⟨hx,hs.1⟩, by
        by_contra h
        exact hn (Set.mem_iUnion.mpr ⟨j,h⟩)⟩⟩
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    refine le_trans (ENNReal.tsum_le_tsum fun j =>
      (hl x hx (ξ j x) (δ j) (hd j).1 (hd j).2).trans ?_) hsum.le
    rw [show 5*δ j = c j by unfold δ; ring,← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hcost j).le
  refine ⟨δ,J,hd,Set.inter_subset_left,hJ,?_,hfibre,
    fun p hp j => (Set.mem_iInter.mp hp.2 j).2⟩
  have hm : MeasurableSet (D \ J) := hD.measurableSet.diff hJ.measurableSet
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  calc
    _ ≤ ∫⁻ x, Ω.indicator (fun _ => ENNReal.ofReal ε) x ∂volume := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ Ω
      · rw [Set.indicator_of_mem hx]
        refine (measure_mono ?_).trans (hfibre x hx)
        exact fun _ h => ⟨h.1.2,h.2⟩
      · rw [Set.indicator_of_notMem hx]
        have hempty : Prod.mk x ⁻¹' (D \ J) = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h => hx h.1.1
        rw [hempty,measure_empty]
    _ = _ := by rw [lintegral_indicator_const hc.measurableSet,mul_comm]

theorem product_pos_line21 {Ω : Set (Frequency d)} {J : Set (Frequency d × ℝ)} {ε : ℝ}
    (hΩ : IsCompact Ω) (hp : 0 < volume Ω) (he : ε < 1)
    (hloss : volume ((Ω ×ˢ Set.Icc (1:ℝ) 2) \ J) ≤ volume Ω * ENNReal.ofReal ε) :
    0 < volume J := by
  let D := Ω ×ˢ Set.Icc (1:ℝ) 2
  have hvol : volume D = volume Ω := by
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
    norm_num
  have hlt : volume (D \ J) < volume D := by
    rw [hvol]
    refine hloss.trans_lt ?_
    have he' := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr he
    rw [ENNReal.ofReal_one] at he'
    simpa only [mul_one] using ENNReal.mul_lt_mul_right hp.ne'
      (hΩ.measure_lt_top (μ := volume)).ne he'
  have hsum : volume D ≤ volume J + volume (D \ J) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    intro p hp'
    by_cases hj : p ∈ J
    · exact Or.inl hj
    exact Or.inr ⟨hp',hj⟩
  by_contra! hn
  rw [nonpos_iff_eq_zero.mp hn,zero_add] at hsum
  exact hlt.not_ge hsum

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Slope -/
section

/-! Simultaneous motion on the equal-action line. The algebraic conjugate
gives a lower bound for the slope with a loss of one power. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}

private theorem no_square21 (p q : ℤ) (h : p^2 = 2*q^2) : p = 0 ∧ q = 0 := by
  by_cases hp : p = 0
  · subst p
    constructor
    · rfl
    nlinarith
  rcases Int.even_or_odd p with ⟨k,hk⟩|⟨k,hk⟩
  · have hk' : p = 2*k := by omega
    have hq : q^2 = 2*k^2 := by rw [hk'] at h; linarith
    have hzero := no_square21 q k hq
    omega
  · rw [hk] at h
    have he : 2*(2*k^2+2*k-q^2) = -1 := by linarith
    omega
termination_by p.natAbs + q.natAbs
decreasing_by omega

def slope21 (l : Mode 2) : ℝ :=
  3*((l 0:ℝ) + l 1) + Real.sqrt 2 * (l 1:ℝ)

theorem slope21_lower (l : Mode 2) (hl : l ≠ 0) :
    1 ≤ |slope21 l| * (5 * length₁ l) := by
  let p : ℤ := 3 * (l 0 + l 1)
  let q := l 1
  have hn : p^2 - 2*q^2 ≠ 0 := by
    intro h
    have hh := no_square21 p q (sub_eq_zero.mp h)
    unfold p q at hh
    apply hl
    funext i
    fin_cases i <;> simp <;> omega
  let y := (p:ℝ) - Real.sqrt 2 * (q:ℝ)
  have he : slope21 l * y = ((p^2-2*q^2:ℤ):ℝ) := by
    have hs : slope21 l = (p:ℝ) + Real.sqrt 2 * (q:ℝ) := by
      simp [slope21,p,q]
    rw [hs]
    unfold y
    rw [← sq_sub_sq,mul_pow,Real.sq_sqrt (by norm_num)]
    push_cast
    rfl
  have hy : |y| ≤ 5 * length₁ l := by
    have hs : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    refine (abs_sub _ _).trans ?_
    simp only [p,q,Int.cast_mul,Int.cast_ofNat,Int.cast_add,abs_mul,abs_of_pos
      (by norm_num : (0:ℝ) < 3),abs_of_nonneg (Real.sqrt_nonneg _),length₁, Fin.sum_univ_two]
    linarith only [abs_add_le (l 0:ℝ) (l 1:ℝ),abs_nonneg (l 0:ℝ),
      mul_le_mul_of_nonneg_right hs (abs_nonneg (l 1:ℝ))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
  rw [← abs_mul,he]
  exact_mod_cast Int.one_le_abs hn

theorem mode_root21 (l : Mode 2) (s : ℝ) :
    mode l (root21 (same21 s)) = slope21 l * s := by
  rw [mode,Fin.sum_univ_two,root21_zero,root21_one,slope21]
  ring

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Loss -/
section

/-! The unit square estimate need not say anything about its diagonal.
Here the diagonal is measured directly, using the quadratic-irrational slope. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}

open MeasureTheory
variable {γ δ t : ℝ}

theorem line_slab21 (h : Free18 ω γ (t+1)) (hle : δ ≤ γ)
    (ξ : Frequency 2) (k : Mode (2+d)) (hn : k ≠ 0) :
    volume {s : ℝ | |mode k (Fin.append (ξ + root21 (same21 s)) ω)| *
      length₁ k ^ (t+1) < 3*δ} ≤ ENNReal.ofReal (6*(5*δ) * length₁ k ^ (-t)) := by
  let l : Mode 2 := fun i => k (Fin.castAdd d i)
  let v : Mode d := fun j => k (Fin.natAdd 2 j)
  have hlen : length₁ k = length₁ l + length₁ v := Fin.sum_univ_add _
  by_cases hz : l = 0
  · have hv : v ≠ 0 := by
      intro hv
      apply hn
      funext j
      exact Fin.addCases (fun i => congrFun hz i) (fun i => congrFun hv i) j
    rw [hz] at hlen
    simp [length₁] at hlen
    have hall (s : ℝ) : 3*δ ≤ |mode k (Fin.append (ξ + root21 (same21 s)) ω)| *
        length₁ k ^ (t+1) := by
      rw [mode_append20]
      change 3*δ ≤ |mode l (ξ + root21 (same21 s)) + mode v ω| * length₁ k ^ (t+1)
      rw [hz,show mode (0 : Mode 2) (ξ + root21 (same21 s)) = 0 by simp [mode],zero_add]
      have he : length₁ k = length₁ v := hlen
      rw [he]
      exact (by linarith only [hle] : 3*δ ≤ 3*γ).trans (h v hv)
    refine (measure_mono (t:=∅) (fun s hs => (not_lt_of_ge (hall s) hs).elim)).trans ?_
    rw [measure_empty]
    exact zero_le
  have hL := zero_lt_one.trans_le (length_one hn)
  have h1 : 1 ≤ |slope21 l| * (5 * length₁ k) := by
    refine (slope21_lower l hz).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [hlen]
    have hh : 0 ≤ length₁ v := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hp := Real.rpow_pos_of_pos hL t
  let f := fun s => mode k (Fin.append (ξ + root21 (same21 s)) ω)
  have he (s) : f s = mode l ξ + slope21 l * s + mode v ω := by
    rw [← mode_root21]
    unfold f
    rw [mode_append20]
    simp only [mode,l,v,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  refine (Real.volume_le_diam _).trans (Metric.ediam_le ?_)
  intro s hs u hu
  have bs : |f s| * length₁ k ^ (t+1) < 3*δ := hs
  have bu : |f u| * length₁ k ^ (t+1) < 3*δ := hu
  rw [edist_dist,Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg hL.le,← div_eq_mul_inv,le_div_iff₀ hp]
  calc
    _ ≤ (|slope21 l| * (5 * length₁ k)) * (|s-u| * length₁ k ^ t) :=
      le_mul_of_one_le_left (by positivity) h1
    _ = 5 * (|f s - f u| * length₁ k ^ (t+1)) := by
      rw [he,he,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
        Real.rpow_add hL,Real.rpow_one]
      ring
    _ ≤ 5 * ((|f s| + |f u|) * length₁ k ^ (t+1)) := by
      gcongr
      exact abs_sub _ _
    _ ≤ _ := by rw [add_mul]; linarith only [bs,bu]

theorem line_loss21 (ht : 2+(d:ℝ) < t) (h : Free18 ω γ (t+1))
    (ξ : Frequency 2) (δ : ℝ) (hδ : 0 < δ) (hle : δ ≤ γ) :
    volume {s : ℝ | ¬ Free18 (Fin.append (ξ + root21 (same21 s)) ω) δ (t+1)} ≤
      ENNReal.ofReal (shiftCost20 2 d t (5*δ)) := by
  have hsum : Summable (fun k : Mode (2+d) => length₁ k ^ (-t)) := by
    have hh := KAMGeneral.Resonance.lattice_summable (show 0 < 2+d by omega) (τ:=t-1)
      (by push_cast; linarith)
    simpa only [sub_add_cancel] using hh
  let E (k : Mode (2+d)) := {s : ℝ | k ≠ 0 ∧ |mode k (Fin.append (ξ + root21 (same21 s)) ω)| *
    length₁ k ^ (t+1) < 3*δ}
  have hsub : {s : ℝ | ¬ Free18 (Fin.append (ξ + root21 (same21 s)) ω) δ (t+1)} ⊆ ⋃ k, E k := by
    intro s hn
    change ¬ Free18 _ _ _ at hn
    unfold Free18 at hn
    push Not at hn
    obtain ⟨k,hh,hb⟩ := hn
    exact Set.mem_iUnion.mpr ⟨k,hh,hb⟩
  have hc : 0 ≤ 6*(5*δ) := by positivity
  rw [shiftCost20,ENNReal.ofReal_mul hc,ENNReal.ofReal_tsum_of_nonneg
    (fun k => Real.rpow_nonneg (show 0 ≤ length₁ k from Finset.sum_nonneg
      fun _ _ => abs_nonneg _) _) hsum,← ENNReal.tsum_mul_left]
  refine (measure_mono hsub).trans ((measure_iUnion_le E).trans (ENNReal.tsum_le_tsum ?_))
  intro k
  by_cases hn : k = 0
  · simp [E,hn]
  rw [← ENNReal.ofReal_mul hc]
  exact (measure_mono (fun _ hi => hi.2)).trans (line_slab21 h hle ξ k hn)

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Region -/
section

/-! Simultaneous square and diagonal estimates for the same compact set,
with one Diophantine constant for each fixed spectral label. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}

open MeasureTheory
variable {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
variable {F : Frequency d → MatrixData d} {D : Frequency d → HS}
variable {G Q : Frequency d → Point d → V →L[ℂ] V}
variable {ρ γ τ M b L s t ε δ : ℝ}
variable {J : Set (Frequency d × Frequency 2)} {K : Set (Frequency d × ℝ)}


structure Region21 (S : Set (Frequency d)) (ε : ℝ)
    (J : Set (Frequency d × Frequency 2)) (K : Set (Frequency d × ℝ)) : Prop where
  square : J ⊆ S ×ˢ cube20 2
  compact : IsCompact J
  positive : 0 < volume J
  loss : volume ((S ×ˢ cube20 2) \ J) ≤ volume S * ENNReal.ofReal ε
  sections : ∀ x ∈ S, volume (cube20 2 \ Prod.mk x ⁻¹' J) ≤ ENNReal.ofReal ε
  line : K ⊆ S ×ˢ Set.Icc (1:ℝ) 2
  lineCompact : IsCompact K
  linePositive : 0 < volume K
  lineLoss : volume ((S ×ˢ Set.Icc (1:ℝ) 2) \ K) ≤ volume S * ENNReal.ofReal ε
  lineSections : ∀ x ∈ S, volume (Set.Icc (1:ℝ) 2 \ Prod.mk x ⁻¹' K) ≤ ENNReal.ofReal ε
  includes : ∀ p ∈ K, (p.1,same21 p.2) ∈ J

theorem free_lower21 (h : Free18 ω γ t) (hle : δ ≤ γ) : Free18 ω δ t := by
  intro k hk
  exact (by linarith only [hle] : 3*δ ≤ 3*γ).trans (h k hk)

theorem combined21 {ι : Type*} [Countable ι] {ξ : ι → Frequency d → Frequency 2}
    (hc : IsCompact S) (hp : 0 < volume S) (hg : 0 < γ) (ht : 2+(d:ℝ) < t)
    (hw : ∀ ω ∈ S, Free18 ω γ t)
    (hξ : ∀ j, ContinuousOn (ξ j) S) (he : 0 < ε) (he' : ε < 1) :
    ∃ (J : Set (Frequency d × Frequency 2)) (K : Set (Frequency d × ℝ)),
      Region21 S ε J K ∧ ∃ δ : ι → ℝ, (∀ j, 0 < δ j ∧ δ j ≤ γ) ∧
        ∀ p ∈ J, ∀ j, Free18 (Fin.append (ξ j p.1 + root21 p.2) p.1) (δ j) (t+1) := by
  have hq : (d:ℝ)+((1+1:ℕ):ℝ) < t := by push_cast; linarith
  obtain ⟨δ,U,hd,hU,hcU,hl,hf,hF⟩ :=
    countable_product20 hc hq hw hg hξ zero_lt_one root21_twist ε he
  have hz : t ≤ t + 1 := by linarith
  obtain ⟨β,K,hb,hK,hcK,hlK,hfK,hG⟩ :=
    common_line21 (t:=t) hc hg hξ (fun x hx => line_loss21 ht
      (free_raise20 hg (hw x hx) hz)) ε he
  let g := fun p : Frequency d × ℝ => (p.1,same21 p.2)
  have hg' : Continuous g := continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)
  let J := U ∪ g '' K
  have hu : U ⊆ J := Set.subset_union_left
  have hpos : 0 < volume U := product_pos20 hc hp he' hl
  refine ⟨J,K,⟨?_,hcU.union (hcK.image hg'),hpos.trans_le (measure_mono hu),
    (measure_mono (Set.sdiff_subset_sdiff_right hu)).trans hl,?_,hK,hcK,
    product_pos_line21 hc hp he' hlK,hlK,hfK,fun p h => Or.inr ⟨p,h,rfl⟩⟩,
    fun j => min (δ j) (β j),fun j => ⟨lt_min (hd j).1 (hb j).1,
      (min_le_left _ _).trans (hd j).2⟩,?_⟩
  · rintro p (h | ⟨y,hy,rfl⟩)
    · exact hU h
    exact ⟨(hK hy).1,fun _ => (hK hy).2.1,fun _ => (hK hy).2.2⟩
  · intro x hx
    exact (measure_mono (Set.sdiff_subset_sdiff_right (Set.preimage_mono hu))).trans (hf x hx)
  rintro p (h | ⟨y,hy,rfl⟩) j
  · exact free_lower21 (free_raise20 (hd j).1 (hF p h j) hz) (min_le_left _ _)
  exact free_lower21 (hG y hy j) (min_le_right _ _)

theorem Region21.line_nonempty (h : Region21 S ε J K) (he : ε < 1) (hx : ω ∈ S) :
    ∃ u : ℝ, (ω,u) ∈ K := by
  by_contra hn
  have hempty : Prod.mk ω ⁻¹' K = ∅ := Set.eq_empty_of_forall_notMem fun u hu => hn ⟨u,hu⟩
  have hi := h.lineSections ω hx
  rw [hempty,Set.sdiff_empty,Real.volume_Icc] at hi
  exact ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 2-1)).mpr
    (by linarith : ε < 2-1)).not_ge hi

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Fixed -/
section

/-! The physical vector field and flow are fixed before selecting any
spectral labels. The same linear eigenvector is used for repeated indices. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}

open MeasureTheory
variable {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
variable {F : Frequency d → MatrixData d} {D : Frequency d → HS}
variable {G Q : Frequency d → Point d → V →L[ℂ] V}
variable {ρ γ τ M b L s t ε δ : ℝ}
variable {J : Set (Frequency d × Frequency 2)} {K : Set (Frequency d × ℝ)}

variable {Ψ : Time21 d 2} {ξ : ℕ → ℝ}

structure Fixed21 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (Ψ : Time21 d 2) (ξ : ℕ → ℝ) (r M γ t : ℝ)
    (J : Set (Frequency d × Frequency 2)) : Prop where
  linear : ∃ B T c, BlockFlow ω a P B T r c
  dynamics : Exchange21 ω a P Ψ
  bound : ∀ i, |ξ i + a i| ≤ 4*M
  allPairs : Family21 Ψ ω ξ r
  free : ∀ i : Fin 2 → ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧
    ∀ I, (ω,I) ∈ J → Free18 (Fin.append (ξ ∘ i + root21 I) ω) δ t

/-- An actual single-channel state on a Diophantine torus, and its
complete transfer and return in the very same physical flow. -/
def Transfer21 (ω : Frequency d) (Ψ : Time21 d 2) (ν : Frequency 2)
    (r δ t s : ℝ) : Prop :=
  Free18 (Fin.append ν ω) δ t ∧ 0 < beatTime21 s ∧
  ∃ Z, Torus21 Ψ ω ν r Z ∧ ∀ p, ∃ x : V,
    ‖x‖^2 = s ∧ Z p 1 = ![x,0] ∧
    (Ψ (beatTime21 s) (p,Z p 1)).2 0 = 0 ∧
    ‖(Ψ (beatTime21 s) (p,Z p 1)).2 1‖^2 = s ∧
    (Ψ (2*beatTime21 s) (p,Z p 1)).2 1 = 0 ∧
    ‖(Ψ (2*beatTime21 s) (p,Z p 1)).2 0‖^2 = s

theorem Fixed21.diagonal (h : Fixed21 ω a P Ψ ξ r M γ t J) (hJ : Region21 S ε J K)
    (j : ℕ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧ ∀ s, (ω,s) ∈ K →
      Transfer21 ω Ψ (same21 (ξ j) + root21 (same21 s)) r δ t s := by
  let i := fun _ : Fin 2 => j
  obtain ⟨δ,hd,hg,hf⟩ := h.free i
  refine ⟨δ,hd,hg,fun s hs => ?_⟩
  have hh : (ω,same21 s) ∈ J := hJ.includes (ω,s) hs
  have hp := zero_lt_one.trans_le (hJ.line hs).2.1
  obtain ⟨Z,hZ,_,hz⟩ := h.allPairs i _ (hJ.square hh).2
  refine ⟨hf _ hh,beatTime21_pos hp,Z,hZ,fun p => ?_⟩
  obtain ⟨x,hx,h0⟩ := hz rfl rfl p
  change ‖x‖^2 = s at hx
  have hn : x ≠ 0 := by
    intro hzero
    rw [hzero,norm_zero,zero_pow (by decide)] at hx
    exact hp.ne hx
  have hb := h.dynamics.transfer p x hn
  rw [hx] at hb
  refine ⟨x,hx,h0,?_⟩
  rw [h0,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,hx]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Both good sets and a single physical flow at each retained external
frequency. All ordered pairs, including equal indices, are admitted. -/
def FixedFamily21 (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ)
    (φ : ℕ → ℕ) (F : Frequency d → MatrixData d) (ρ M γ t ε : ℝ) :=
  ∃ J K, Region21 S ε J K ∧
    ∀ ω ∈ S, ∃ Ψ ξ,
      Fixed21 ω (A ω ∘ φ) (synth (F ω)) Ψ ξ (ρ/2) M γ t J ∧
      ∀ j, ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧ ∀ s, (ω,s) ∈ K →
        Transfer21 ω Ψ (same21 (ξ j) + root21 (same21 s)) (ρ/2) δ t s

theorem Atlas20.fixed (H : Atlas20 S A φ F D G Q ρ γ τ M b c L s)
    (ht : 2+(d:ℝ) < t) (hst : s ≤ t) (he : 0 < ε) (he' : ε < 1) :
    FixedFamily21 S A φ F ρ M γ (t+1) ε := by
  have hw (x) (hx : x ∈ S) := free_raise20 H.gamma (H.base.free x hx) hst
  have hc (j : Labels20 2) := H.base.family.continuous_bare20 H.slow j.1 j.2
  obtain ⟨J,K,hJ,δ,hd,hF⟩ := combined21 H.compact H.positive H.gamma ht hw hc he he'
  refine ⟨J,K,hJ,fun x hx => ?_⟩
  have h := H.base.family.flow x hx
  obtain ⟨hb,hn⟩ := H.base.family.block x hx
  obtain ⟨Ψ,hΨ,Φ,hΦ,hrel⟩ := h.exchange21
  obtain ⟨l,ha⟩ := hΦ.all_pairs h hb hrel
  let ξ := center21 (A x ∘ φ) (D x) l
  have Hx : Fixed21 x (A x ∘ φ) (synth (F x)) Ψ ξ (ρ/2) M γ (t+1) J := by
    refine ⟨⟨_,_,_,h⟩,hΨ,?_,ha,fun i => ?_⟩
    · intro i
      unfold ξ center21
      rw [sub_add_cancel,abs_neg]
      exact (edgeList18_bound _ _).trans ((norm_neg _).trans_le hn)
    let j : Labels20 2 := (i,l ∘ i)
    exact ⟨δ j,(hd j).1,(hd j).2,fun I hI => hF (x,I) hI j⟩
  exact ⟨Ψ,ξ,Hx,Hx.diagonal hJ⟩

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Many -/
section

/-! Without interchanging the two coordinate systems, a preassigned
whole-component law yields tori in every finite internal dimension.
The law can mix the masses, and repeated spectral labels are allowed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}

open MeasureTheory
variable {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
variable {F : Frequency d → MatrixData d} {D : Frequency d → HS}
variable {G Q : Frequency d → Point d → V →L[ℂ] V}
variable {ρ γ τ M b L s t ε δ : ℝ}
variable {J : Set (Frequency d × Frequency 2)} {K : Set (Frequency d × ℝ)}

variable {n : ℕ} {σ : ℝ} {f : Frequency (n+1) → Frequency (n+1)}

def Many21 (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ)
    (φ : ℕ → ℕ) (F : Frequency d → MatrixData d) (ρ M γ t ε : ℝ)
    (f : Frequency (n+1) → Frequency (n+1)) :=
  ∃ J : Set (Frequency d × Frequency (n+1)), J ⊆ S ×ˢ cube20 (n+1) ∧ IsCompact J ∧
    0 < volume J ∧ volume ((S ×ˢ cube20 (n+1)) \ J) ≤ volume S * ENNReal.ofReal ε ∧
    (∀ x ∈ S, volume (cube20 (n+1) \ Prod.mk x ⁻¹' J) ≤ ENNReal.ofReal ε) ∧
    ∀ x ∈ S, ∃ (Φ : Time21 d (n+1)) (ξ : ℕ → ℝ),
      Flow21 x (A x ∘ φ) (synth (F x)) (spin21 f) Φ ∧
      (∀ u p, mass21 (Φ u p).2 = mass21 p.2) ∧
      (∀ i, |ξ i + A x (φ i)| ≤ 4*M) ∧
      ∀ i : Fin (n+1) → ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧
        ∀ I, (x,I) ∈ J → Free18 (Fin.append (ξ ∘ i + f I) x) δ t ∧
          ∃ Z, Torus21 Φ x (ξ ∘ i + f I) (ρ/2) Z ∧ ∀ p q, mass21 (Z p q) = I

theorem Atlas20.many (H : Atlas20 S A φ F D G Q ρ γ τ M b c L s)
    (ht : (d:ℝ)+(n+1:ℕ) < t) (hst : s ≤ t) (hs : 0 < σ) (hf : Twist20 f σ)
    (he : 0 < ε) (he' : ε < 1) : Many21 S A φ F ρ M γ t ε f := by
  classical
  have hw (x) (hx : x ∈ S) := free_raise20 H.gamma (H.base.free x hx) hst
  have hc (j : Labels20 (n+1)) := H.base.family.continuous_bare20 H.slow j.1 j.2
  obtain ⟨δ,J,hd,hJ,hcJ,hl,hfibre,hF⟩ :=
    countable_product20 H.compact ht hw H.gamma hc hs hf ε he
  refine ⟨J,hJ,hcJ,product_pos20 H.compact H.positive he' hl,hl,hfibre,?_⟩
  intro x hx
  have h := H.base.family.flow x hx
  obtain ⟨hb,hb'⟩ := H.base.family.block x hx
  choose v l hn _ hs' heig using hb.modeAt19
  obtain ⟨Φ,hΦ,hm⟩ := h.spin_flow21 hf.continuous
  let ξ := center21 (A x ∘ φ) (D x) l
  refine ⟨Φ,ξ,hΦ,hm,?_,fun i => ?_⟩
  · intro i
    simp only [ξ,center21,Function.comp_apply,sub_add_cancel,abs_neg]
    exact (edgeList18_bound _ _).trans ((norm_neg _).trans_le hb')
  let j : Labels20 (n+1) := (i,l ∘ i)
  refine ⟨δ j,(hd j).1,(hd j).2,fun I hI => ⟨hF (x,I) hI j,?_⟩⟩
  have hi := (hJ hI).2
  have hr : ∀ k, 0 < radii20 I k :=
    fun k => Real.sqrt_pos.mpr (zero_lt_one.trans_le (hi.1 k))
  obtain ⟨Z,hZ,_,hz⟩ := hΦ.tori h (v:=v ∘ i) (α:=(A x ∘ φ) ∘ i)
    (fun k => hs' (i k)) (fun k => hn (i k))
    (β:=fun k => -edgeList18 (-(D x)) (l (i k))) (fun k => heig (i k)) hr
  rw [actions_radii20 hi] at hZ
  exact ⟨Z,hZ,fun p q => (hz p q).trans (actions_radii20 hi)⟩

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Main -/
section

/-! The physical law is independent of the spectral labels. The outer
frequency set does not depend on the prescribed admissible tolerances. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}

open MeasureTheory
variable {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
variable {F : Frequency d → MatrixData d} {D : Frequency d → HS}
variable {G Q : Frequency d → Point d → V →L[ℂ] V}
variable {ρ γ τ M b L s t ε δ : ℝ}
variable {J : Set (Frequency d × Frequency 2)} {K : Set (Frequency d × ℝ)}


variable {R₀ : ℝ} {Ω : Set (Frequency (d+1))} {A₀ : Frequency (d+1) → ℕ → ℝ}
  {F₀ : Frequency (d+1) → MatrixData (d+1)}

theorem fixed_kam21 (hD : 0 ≤ R₀) (ht : (d:ℝ)+2 < s) (hτ : 13*s ≤ τ)
    (hg : 0 < γ) (hγ : γ ≤ 1/5)
    (hc : IsCompact Ω) (hb : ∀ x ∈ Ω, ∀ j, |x j| ≤ R₀)
    (hv : ENNReal.ofReal (80*pairCost d R₀ s * γ) < volume Ω)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ τ * γ^2)
    (h : Seed19 Ω A₀ F₀ ρ M (γ^2/1024)) (φ : ℕ → ℕ) :
    ∃ S, Large Ω S (80*pairCost d R₀ s * γ) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        FixedFamily21 S A₀ φ F₀ ρ M γ (s+2) ε ∧
        ∀ n : ℕ, ∀ σ : ℝ, 0 < σ → ∀ f : Frequency (n+1) → Frequency (n+1),
          Twist20 f σ → Many21 S A₀ φ F₀ ρ M γ (s+n) ε f := by
  obtain ⟨S,hS,B,T,Q,H,_⟩ := twisted_kam20 hD ht hτ hg hγ hc hb hv hr hm hs h φ
  refine ⟨S,hS,fun _ he he' => ⟨?_,fun n _ hσ _ hf => ?_⟩⟩
  · rw [show s+2 = s+1+1 by ring]
    exact H.fixed (by push_cast; linarith) (by linarith) he he'
  · exact H.many (by push_cast; linarith) (by simp) hσ hf he he'

/-- For the rational alternative the driving slopes
(3,4) annihilate one internal integer relation on the equal-action line. -/
theorem rational_diagonal21 (s : ℝ) :
    4 * law21 (same21 s) 0 - 3 * law21 (same21 s) 1 = 0 := by
  norm_num [law21,mix20,same21,Fin.sum_univ_two]
  ring

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Almost -/
section

/-! Almost-everywhere nonresonance with an action-dependent constant.
The equal-mass line is measured independently of the square. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ} {P : Point d → HS}
variable {Ψ : Time21 d 2} {ξ : ℕ → ℝ} {r M γ t s δ : ℝ}
variable {J : Set (Frequency d × Frequency 2)}

theorem ae_line21 (ht : 2+(d:ℝ) < t) (hw : Free18 ω γ t) (hg : 0 < γ)
    (v : Frequency 2) :
    ∀ᵐ s : ℝ ∂volume, ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧
      Free18 (Fin.append (v + root21 (same21 s)) ω) δ (t+1) := by
  rw [ae_iff]
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add ?_)
  intro ε hε _
  obtain ⟨c,hc,hle,hcost⟩ := delta_shift20 2 d t
    (show 0 < 5*γ by positivity) (show 0 < (ε:ℝ) by exact_mod_cast hε)
  have hd : 0 < c/5 := by positivity
  have hd' : c/5 ≤ γ := by linarith only [hle]
  have h := line_loss21 ht (free_raise20 hg hw (by linarith)) v (c/5) hd hd'
  rw [show 5*(c/5) = c by ring] at h
  rw [zero_add,← ENNReal.ofReal_coe_nnreal]
  refine (measure_mono ?_).trans (h.trans (ENNReal.ofReal_le_ofReal hcost.le))
  intro u hu hf
  exact hu ⟨c/5,hd,hd',hf⟩

/-- For a fixed flow, a Diophantine test at one mass suffices. No
membership in the compact joint parameter sets is needed. -/
theorem Fixed21.transfer_of_free (h : Fixed21 ω a P Ψ ξ r M γ t J) (j : ℕ)
    (hs : s ∈ Set.Icc (1:ℝ) 2)
    (hf : Free18 (Fin.append (same21 (ξ j) + root21 (same21 s)) ω) δ t) :
    Transfer21 ω Ψ (same21 (ξ j) + root21 (same21 s)) r δ t s := by
  have hp := zero_lt_one.trans_le hs.1
  have hm : same21 s ∈ cube20 2 := ⟨fun _ => hs.1,fun _ => hs.2⟩
  obtain ⟨Z,hZ,_,hz⟩ := h.allPairs (fun _ => j) _ hm
  refine ⟨hf,beatTime21_pos hp,Z,hZ,fun p => ?_⟩
  obtain ⟨x,hx,h0⟩ := hz rfl rfl p
  change ‖x‖^2 = s at hx
  have hn : x ≠ 0 := by
    intro hzero
    rw [hzero,norm_zero,zero_pow (by decide)] at hx
    exact hp.ne hx
  have hb := h.dynamics.transfer p x hn
  rw [hx] at hb
  refine ⟨x,hx,h0,?_⟩
  rw [h0,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2,hx]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- One full-length set of masses works simultaneously at every site.
The Diophantine constant may depend on both the mass and the site. -/
theorem Fixed21.ae_diagonal (h : Fixed21 ω a P Ψ ξ r M γ (t+1) J)
    (ht : 2+(d:ℝ) < t) (hw : Free18 ω γ t) (hg : 0 < γ) :
    ∀ᵐ s ∂volume.restrict (Set.Icc (1:ℝ) 2), ∀ j : ℕ,
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧
        Transfer21 ω Ψ (same21 (ξ j) + root21 (same21 s)) r δ (t+1) s := by
  refine ae_all_iff.mpr fun j => ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [ae_line21 ht hw hg (same21 (ξ j))] with u hu
  intro hs
  obtain ⟨β,hβ,hle,hF⟩ := hu
  exact ⟨β,hβ,hle,h.transfer_of_free j hs hF⟩

/-- Two-dimensional almost-everywhere statement, at the original exponent.
The independent action variation avoids the extra power needed on the line. -/
theorem Fixed21.ae_square {T : ℝ} (h : Fixed21 ω a P Ψ ξ r M γ T J)
    (ht : 2+(d:ℝ) < t) (hw : Free18 ω γ t) (hg : 0 < γ) :
    ∀ᵐ I ∂volume.restrict (cube20 2), ∀ i : Fin 2 → ℕ,
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧ Free18 (Fin.append (ξ ∘ i + root21 I) ω) δ t ∧
        ∃ Z, Torus21 Ψ ω (ξ ∘ i + root21 I) r Z ∧ ∀ p q, mass21 (merge21 (Z p q)) = I := by
  have ht' : (d:ℝ)+((1+1:ℕ):ℝ) < t := by push_cast; linarith
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [ae_restrict_mem (show MeasurableSet (cube20 2) from measurableSet_Icc),
    ae_twist20 ht' hw hg (ξ ∘ i) zero_lt_one root21_twist] with I hi hf
  obtain ⟨β,hβ,hle,hF⟩ := hf
  obtain ⟨Z,hZ,hm,_⟩ := h.allPairs i _ hi
  exact ⟨β,hβ,hle,hF,Z,hZ,hm⟩

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Example -/
section

/-! A fully specified infinite-rank example with a fixed quartic Hamiltonian. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
open scoped InnerProductSpace

theorem transfer_kam21 :
    0 < amplitude20 ∧
    (∀ i, Set.Infinite {j | sizes20 j = levels20 i}) ∧
    (∀ θ, ¬ Module.Finite ℂ (LinearMap.range (mv (drive20 (lift θ))).toLinearMap)) ∧
    Differentiable ℝ rootEnergy21 ∧
    (∀ x v, fderiv ℝ rootEnergy21 x v =
      ∑ j, ⟪(-Complex.I) • coupled21 root21 x j,v j⟫_ℝ) ∧
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    (∀ ω ∈ S, ∀ b : Frequency 2, ∀ T : ℝ, T ≠ 0 →
      ¬ Function.Periodic (fun t : ℝ => drive20 (lift (b+t • ω))) T) ∧
    ∃ J K, Region21 S (1/100) J K ∧
      ∀ ω ∈ S, ∃ Ψ ξ, Fixed21 ω sizes20 drive20 Ψ ξ (1/2)
        (mass 1 amplitude20) (maxGamma 4) 6 J ∧
        (∀ j, ∃ δ : ℝ, 0 < δ ∧ δ ≤ maxGamma 4 ∧ ∀ s, (ω,s) ∈ K →
          Transfer21 ω Ψ (same21 (ξ j) + root21 (same21 s)) (1/2) δ 6 s) ∧
        (∀ᵐ s ∂volume.restrict (Set.Icc (1:ℝ) 2), ∀ j : ℕ, ∃ δ : ℝ,
          0 < δ ∧ δ ≤ maxGamma 4 ∧
            Transfer21 ω Ψ (same21 (ξ j) + root21 (same21 s)) (1/2) δ 6 s) := by
  have hg := maxGamma_pos 4
  have he : 0 < amplitude20 := maxAmplitude18_pos zero_lt_one hg (13*4)
  obtain ⟨hi,hr,S,hS,haper,B,T,Q,h,_⟩ :=
    model19 (a:=levels20) Growth19.cubes (by norm_num : (3:ℝ) < 4) hg le_rfl
      zero_lt_one he le_rfl
  have ha : Function.Injective levels20 := by
    intro i j hij
    by_contra hne
    have hh : ((max i j : ℕ) : ℝ) + 1 ≤ |levels20 i - levels20 j| := Growth19.cubes i j hne
    rw [hij,sub_self,abs_zero] at hh
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) (max i j)]
  obtain ⟨hw,ha',_⟩ := small 1 he
  have H := h.atlas hS.compact hS.positive hg
    (fun _ _ _ _ _ => by rw [sub_self,abs_zero]; positivity)
    (fun _ _ => ha) (fun _ _ => ⟨hw,ha'⟩)
  obtain ⟨J,K,hJ,hF⟩ := H.fixed (t:=5) (by norm_num) (by norm_num)
    (by norm_num : (0:ℝ) < 1/100) (by norm_num)
  refine ⟨he,hi,hr,rootEnergy21_diff,root21_hamilton,S,hS,fun x hx => (haper x hx).2,J,K,hJ,?_⟩
  intro ω hω
  obtain ⟨Ψ,ξ,hx,hk⟩ := hF ω hω
  have ha' := hx.ae_diagonal (t:=5) (by norm_num)
    (free_raise20 hg (h.free ω hω) (by norm_num)) hg
  rw [show (5:ℝ)+1 = 6 by norm_num] at hx hk ha'
  exact ⟨Ψ,ξ,hx,hk,ha'⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMFixed.Stability -/
section

/-! Perturbing the initial state at the same external phase. The linear
evolution is isometric and the relative phase error grows at most linearly. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}
variable {f : Frequency m → Frequency m} {u v w : ℝ → Bank21 m}
variable {x : Bank21 m} {N : Bank21 m → Bank21 m}

variable {R L : ℝ} {Φ : Time21 d m}

theorem phase_lip21 (s t : ℝ) : ‖Complex.exp (symbol s) - Complex.exp (symbol t)‖ ≤ |s-t| := by
  have eq : Complex.exp (symbol s) - Complex.exp (symbol t) =
      Complex.exp (symbol t) * (Complex.exp (symbol (s-t)) - 1) := by
    rw [mul_sub,← Complex.exp_add,mul_one]
    simp only [symbol,Complex.ofReal_sub,mul_sub,add_sub_cancel]
  rw [eq,norm_mul,show ‖Complex.exp (symbol t)‖ = 1 by simp [symbol,Complex.norm_exp],one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem mass_lip21 {x y : Bank21 m} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖mass21 x - mass21 y‖ ≤ 2*R*‖x-y‖ := by
  have hr := (norm_nonneg _).trans hx
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply,mass21,mass21,Real.norm_eq_abs,sq_sub_sq,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ ‖x j‖ + ‖y j‖)]
  have hn : ‖x j‖ + ‖y j‖ ≤ 2*R := by
    rw [two_mul]
    exact add_le_add ((norm_le_pi_norm x j).trans hx) ((norm_le_pi_norm y j).trans hy)
  exact mul_le_mul hn ((abs_norm_sub_norm_le _ _).trans (norm_le_pi_norm (x-y) j))
    (abs_nonneg _) (by positivity)

theorem linear_dist21 (h : BlockFlow ω a P B T r c) {g k : ℝ → V}
    (hg : IsTrajectory ω a P (lift b) g) (hk : IsTrajectory ω a P (lift b) k) (t : ℝ) :
    ‖g t - k t‖ = ‖g 0 - k 0‖ := by
  have hd : IsTrajectory ω a P (lift b) (fun s => g s - k s) := by
    refine ⟨hg.1.sub hk.1,fun s i => ?_⟩
    simp only [map_sub,lp.coeFn_sub,Pi.sub_apply]
    convert! (hg.2 s i).sub (hk.2 s i) using 1
    ring
  exact h.linear_norm21 hd t

theorem Flow21.stability (H : Flow21 ω a P (spin21 f) Φ)
    (h : BlockFlow ω a P B T r c) (hL : 0 ≤ L)
    (hf : ∀ I J, ‖f I - f J‖ ≤ L * ‖I-J‖)
    (p : Angles19 d) (t : ℝ) {x y : Bank21 m} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(Φ t (p,x)).2 - (Φ t (p,y)).2‖ ≤ (1 + 2*L*R^2*|t|)*‖x-y‖ := by
  have hr := (norm_nonneg _).trans hx
  obtain ⟨b,rfl⟩ := baseCircle19_surj d p
  obtain ⟨W,hW,_⟩ := h.joint_linear20
  have rep (v : Bank21 m) (j : Fin m) : (Φ t (baseCircle19 b,v)).2 j =
      Complex.exp (symbol (f (mass21 v) j*t)) • W b (v j) t :=
    H.from_linear (w:=fun s k => W b (v k) s) h (fun k => (hW b (v k)).1)
      (funext fun k => (hW b (v k)).2) t j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply,rep,rep]
  let A := f (mass21 x) j
  let D := f (mass21 y) j
  have hw : ‖W b (y j) t‖ ≤ R := by
    rw [h.linear_norm21 (hW b (y j)).1,(hW b (y j)).2]
    exact (norm_le_pi_norm y j).trans hy
  have hp : |A-D| ≤ L*(2*R*‖x-y‖) := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (f (mass21 x)-f (mass21 y)) j).trans
      ((hf _ _).trans (mul_le_mul_of_nonneg_left (mass_lip21 hx hy) hL))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (symbol (A*t)) • W b (y j) t) _).trans ?_
  rw [← smul_sub,spin19_norm,linear_dist21 h (hW b (x j)).1 (hW b (y j)).1,
    (hW b (x j)).2,(hW b (y j)).2,← sub_smul,norm_smul]
  have hb := phase_lip21 (A*t) (D*t)
  rw [← sub_mul,abs_mul] at hb
  refine (add_le_add (norm_le_pi_norm (x-y) j)
    (mul_le_mul (hb.trans (mul_le_mul_of_nonneg_right hp (abs_nonneg _))) hw
      (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem root_lip21 (I J : Frequency 2) :
    ‖root21 I - root21 J‖ ≤ (3+Real.sqrt 2)*‖I-J‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have ha (i : Fin 2) : |I i - J i| ≤ ‖I-J‖ := norm_le_pi_norm (I-J) i
  simp only [Pi.sub_apply,root21,mix20,Real.norm_eq_abs,Fin.sum_univ_two]
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (ha 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (ha 1) (abs_nonneg _))).trans ?_
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  fin_cases j <;> norm_num [matrix21,abs_of_nonneg (by positivity : 0 ≤ 2+Real.sqrt 2)]
  linarith [Real.sqrt_nonneg (2:ℝ)]

theorem merge_lip21 (x : Bank21 2) : ‖merge21 x‖ ≤ 2 * ‖x‖ := by
  rw [two_mul]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  fin_cases j
  · exact (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm x 0) (norm_le_pi_norm x 1))
  · exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm x 0) (norm_le_pi_norm x 1))

theorem split_lip21 (x y : Bank21 2) : ‖split21 x - split21 y‖ ≤ ‖x-y‖ := by
  have h (j : Fin 2) : ‖x j - y j‖ ≤ ‖x-y‖ := norm_le_pi_norm (x-y) j
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  fin_cases j
  · change ‖(2:ℂ)⁻¹ • (x 0 + x 1) - (2:ℂ)⁻¹ • (y 0 + y 1)‖ ≤ _
    rw [← smul_sub,add_sub_add_comm,norm_smul,norm_inv,Complex.norm_two]
    linarith [norm_add_le (x 0-y 0) (x 1-y 1),h 0,h 1]
  · change ‖(2:ℂ)⁻¹ • (x 0 - x 1) - (2:ℂ)⁻¹ • (y 0 - y 1)‖ ≤ _
    rw [← smul_sub,sub_sub_sub_comm,norm_smul,norm_inv,Complex.norm_two]
    linarith [norm_sub_le (x 0-y 0) (x 1-y 1),h 0,h 1]

/-- Perturbation bound for the coupled physical channels in the product sup norm. -/
theorem Flow21.coupled_stability {Ψ : Time21 d 2} {F : MatrixData d}
    (H : Flow21 ω a (synth F) (coupled21 root21) Ψ)
    (h : BlockFlow ω a (synth F) B T r c)
    (p : Angles19 d) (t : ℝ) {x y : Bank21 2} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖(Ψ t (p,x)).2 - (Ψ t (p,y)).2‖ ≤
      (2 + 16*(3+Real.sqrt 2)*R^2*|t|)*‖x-y‖ := by
  obtain ⟨Λ,hΛ,_⟩ := h.spin_flow21 root21_twist.continuous
  obtain ⟨b,rfl⟩ := baseCircle19_surj d p
  have eq (z : Bank21 2) : (Ψ t (baseCircle19 b,z)).2 =
      split21 (Λ t (baseCircle19 b,merge21 z)).2 := by
    exact (congrFun (H.unique b z _ ((hΛ.solves b (merge21 z)).split)
      (by rw [hΛ.zero]; exact split21_merge21 z)) t).symm
  rw [eq,eq]
  have hd : ‖merge21 x - merge21 y‖ ≤ 2*‖x-y‖ := by
    have e : merge21 x - merge21 y = merge21 (x-y) := by
      funext j
      fin_cases j
      · exact add_sub_add_comm _ _ _ _
      · exact sub_sub_sub_comm _ _ _ _
    rw [e]
    exact merge_lip21 _
  have hx' := (merge_lip21 x).trans (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2))
  have hy' := (merge_lip21 y).trans (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2))
  refine (split_lip21 _ _).trans ((hΛ.stability h (by positivity) root_lip21 _ t hx' hy').trans ?_)
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
  ring

end KAMDrift.MatrixNF


end
end

/- KAMFixed.Robust -/
section

/-! The transfer time diverges at small amplitude, but the stability
constant at the first transfer is independent of the initial mass. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {m d : ℕ} {a : ℕ → ℝ} {B : HS} {ω : Frequency d}
variable {P : Point d → HS} {T : Point d → V →L[ℂ] V} {r c : ℝ}

variable {Ψ : Time21 d 2} {F : MatrixData d}

def leakageFactor21 : ℝ := 2 + 16*(3+Real.sqrt 2)*Real.pi/Real.sqrt 2

theorem Exchange21.leakage (H : Exchange21 ω a (synth F) Ψ)
    (h : BlockFlow ω a (synth F) B T r c)
    (p : Angles19 d) {x y : V} (hx : x ≠ 0) (hy : ‖y‖ ≤ ‖x‖) :
    let z := (Ψ (beatTime21 (‖x‖^2)) (p,![x,y])).2
    ‖z 0‖^2 ≤ leakageFactor21^2 * ‖y‖^2 ∧
      ‖x‖^2 - (leakageFactor21^2 - 1) * ‖y‖^2 ≤ ‖z 1‖^2 := by
  intro z
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : ‖(![x,y] : Bank21 2)‖ ≤ ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg hp.le).mpr
    intro j
    fin_cases j
    · exact le_rfl
    · exact hy
  have h2 : ‖(![x,0] : Bank21 2)‖ ≤ ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg hp.le).mpr
    intro j
    fin_cases j
    · exact le_rfl
    · change ‖(0:V)‖ ≤ ‖x‖
      rw [norm_zero]
      exact hp.le
  have hd : ‖(![x,y] : Bank21 2) - ![x,0]‖ ≤ ‖y‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    fin_cases j <;> simp
  have hb := H.flow.coupled_stability h p (beatTime21 (‖x‖^2)) h1 h2
  have hb' := (norm_le_pi_norm _ (0 : Fin 2)).trans hb
  rw [Pi.sub_apply,(H.transfer p x hx).1,sub_zero,abs_of_pos (beatTime21_pos (by positivity))] at hb'
  have he : 2 + 16*(3+Real.sqrt 2)*‖x‖^2*beatTime21 (‖x‖^2) = leakageFactor21 := by
    unfold leakageFactor21 beatTime21
    field_simp
  rw [he] at hb'
  have hc : 0 ≤ leakageFactor21 := by unfold leakageFactor21; positivity
  have hz : ‖z 0‖ ≤ leakageFactor21 * ‖y‖ :=
    hb'.trans (mul_le_mul_of_nonneg_left hd hc)
  have hz' := pow_le_pow_left₀ (norm_nonneg _) hz 2
  rw [mul_pow] at hz'
  have hm : ∑ i, mass21 z i = ∑ i, mass21 (![x,y] : Bank21 2) i :=
    (H.conserved _ (p,![x,y])).2
  simp only [Fin.sum_univ_two,mass21,Matrix.cons_val_zero,Matrix.cons_val_one] at hm
  exact ⟨hz',by linarith only [hm,hz']⟩

end KAMDrift.MatrixNF

end
end

/- KAMFixed.Swap -/
section

/-! A second clock for data with both channels present. A relative
half-turn exchanges both masses exactly, at every time origin. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {a : ℕ → ℝ} {ω : Frequency d} {F : MatrixData d}
variable {Ψ : Time21 d 2} {ξ : ℕ → ℝ} {r M γ t : ℝ}
variable {J : Set (Frequency d × Frequency 2)}

def gap21 (I : Frequency 2) := root21 I 1 - root21 I 0
def swapTime21 (I : Frequency 2) := Real.pi / gap21 I

theorem gap21_eq (I : Frequency 2) :
    gap21 I = (1+Real.sqrt 2)*I 1 - I 0 := by
  norm_num [gap21,root21,mix20,Fin.sum_univ_two,matrix21]
  ring

theorem gap21_bound {I : Frequency 2} (hI : I ∈ cube20 2) :
    Real.sqrt 2 - 1 ≤ gap21 I ∧ gap21 I ≤ 1 + 2*Real.sqrt 2 := by
  rw [gap21_eq]
  have hlo := mul_le_mul_of_nonneg_left (show 1 ≤ I 1 from hI.1 1)
    (show 0 ≤ 1 + Real.sqrt 2 by positivity)
  have hhi := mul_le_mul_of_nonneg_left (show I 1 ≤ 2 from hI.2 1)
    (show 0 ≤ 1 + Real.sqrt 2 by positivity)
  constructor
  · linarith only [hlo,show I 0 ≤ 2 from hI.2 0]
  · linarith only [hhi,show 1 ≤ I 0 from hI.1 0]

theorem gap21_pos {I : Frequency 2} (hI : I ∈ cube20 2) : 0 < gap21 I := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  exact (sub_pos.mpr hp).trans_le (gap21_bound hI).1

theorem swapTime21_same (s : ℝ) : swapTime21 (same21 s) = beatTime21 s := by
  unfold swapTime21 beatTime21
  rw [gap21_eq]
  simp only [same21]
  ring_nf

theorem gap21_phase (I : Frequency 2) (hp : 0 < gap21 I) :
    Complex.exp (symbol (root21 I 1 * swapTime21 I)) =
      -Complex.exp (symbol (root21 I 0 * swapTime21 I)) := by
  have e : root21 I 1 * swapTime21 I = Real.pi + root21 I 0 * swapTime21 I := by
    have hh : gap21 I * swapTime21 I = Real.pi := mul_div_cancel₀ _ hp.ne'
    unfold gap21 at hh
    linarith
  rw [e,show ∀ u, symbol (Real.pi + u) = symbol Real.pi + symbol u by
    intro u; simp [symbol,mul_add],Complex.exp_add,
    show Complex.exp (symbol Real.pi) = -1 by rw [symbol,mul_comm,Complex.exp_pi_mul_I],neg_one_mul]

theorem Fixed21.swap (H : Fixed21 ω a (synth F) Ψ ξ r M γ t J)
    (p : Angles19 d) (x : Bank21 2) {I : Frequency 2}
    (hI : mass21 (merge21 x) = I) (hp : 0 < gap21 I) :
    mass21 (Ψ (swapTime21 I) (p,x)).2 = ![‖x 1‖^2,‖x 0‖^2] := by
  obtain ⟨B,T,c,h⟩ := H.linear
  obtain ⟨Φ,hΦ,_⟩ := h.spin_flow21 root21_twist.continuous
  obtain ⟨b,rfl⟩ := baseCircle19_surj d p
  obtain ⟨W,hW,_⟩ := h.joint_linear20
  let y := merge21 x
  let u := swapTime21 I
  let z := (Ψ u (baseCircle19 b,x)).2
  have hem : merge21 z = (Φ u (baseCircle19 b,y)).2 :=
    congrFun (hΦ.unique b y _ (H.dynamics.flow.solves b x).merge
      (by rw [H.dynamics.flow.zero])) u
  have rep (j : Fin 2) : merge21 z j =
      Complex.exp (symbol (root21 I j * u)) • W b (y j) u := by
    rw [hem,hΦ.from_linear (w:=fun s k => W b (y k) s) h (fun k => (hW b (y k)).1)
      (funext fun k => (hW b (y k)).2) u j,show mass21 y = I from hI]
  have hd : ‖W b (y 0) u - W b (y 1) u‖ = ‖y 0 - y 1‖ := by
    rw [linear_dist21 h (hW b (y 0)).1 (hW b (y 1)).1,(hW b (y 0)).2,(hW b (y 1)).2]
  have hn : ‖z 0‖ = ‖x 1‖ := by
    have he : ‖split21 (merge21 z) 0‖ = ‖split21 y 1‖ := by
      change ‖(2:ℂ)⁻¹ • (merge21 z 0 + merge21 z 1)‖ = ‖(2:ℂ)⁻¹ • (y 0 - y 1)‖
      rw [rep,rep,show Complex.exp (symbol (root21 I 1 * u)) = _ from gap21_phase I hp,
        neg_smul,← sub_eq_add_neg,← smul_sub,norm_smul,norm_smul (2:ℂ)⁻¹,
        spin19_norm,hd]
    unfold y at he
    rwa [split21_merge21,split21_merge21] at he
  have hc : ∑ j, mass21 z j = ∑ j, mass21 x j :=
    (H.dynamics.conserved u (baseCircle19 b,x)).2
  simp only [Fin.sum_univ_two,mass21,hn] at hc
  change mass21 z = _
  funext j
  fin_cases j
  · exact congrArg (fun q : ℝ => q^2) hn
  · change ‖z 1‖^2 = ‖x 0‖^2
    linarith only [hc]

theorem Fixed21.swap_orbit (H : Fixed21 ω a (synth F) Ψ ξ r M γ t J)
    (p : Angles19 d) (x : Bank21 2) {I : Frequency 2}
    (hI : mass21 (merge21 x) = I) (hp : 0 < gap21 I) :
    0 < swapTime21 I ∧ ∀ s : ℝ, let z := fun u => (Ψ u (p,x)).2
      mass21 (z (s + swapTime21 I)) = ![‖z s 1‖^2,‖z s 0‖^2] ∧
      mass21 (z (s + 2*swapTime21 I)) = mass21 (z s) := by
  refine ⟨div_pos Real.pi_pos hp,fun s => ?_⟩
  let z := fun u => (Ψ u (p,x)).2
  have he (v : ℝ) : mass21 (z (v + swapTime21 I)) = ![‖z v 1‖^2,‖z v 0‖^2] := by
    unfold z
    rw [← H.dynamics.flow.add]
    exact H.swap _ _ ((H.dynamics.conserved v (p,x)).1.trans hI) hp
  refine ⟨he s,?_⟩
  change mass21 (z _) = mass21 (z s)
  rw [two_mul,← add_assoc,he]
  funext j
  fin_cases j
  · exact congrFun (he s) 1
  · exact congrFun (he s) 0

theorem Fixed21.swap_torus (H : Fixed21 ω a (synth F) Ψ ξ r M γ t J)
    (i : Fin 2 → ℕ) {I : Frequency 2} (hI : I ∈ cube20 2) :
    0 < swapTime21 I ∧ ∃ Z, Torus21 Ψ ω (ξ ∘ i + root21 I) r Z ∧
      ∀ p q, let z := fun s => (Ψ s (p,Z p q)).2
        mass21 (merge21 (Z p q)) = I ∧ ∀ s : ℝ,
          mass21 (z (s + swapTime21 I)) = ![‖z s 1‖^2,‖z s 0‖^2] ∧
          mass21 (z (s + 2*swapTime21 I)) = mass21 (z s) := by
  obtain ⟨Z,hZ,hm,_⟩ := H.allPairs i I hI
  have hp := gap21_pos hI
  exact ⟨div_pos Real.pi_pos hp,Z,hZ,fun p q =>
    ⟨hm p q,(H.swap_orbit p (Z p q) (hm p q) hp).2⟩⟩

theorem Fixed21.leakage (H : Fixed21 ω a (synth F) Ψ ξ r M γ t J)
    (p : Angles19 d) {x y : V} (hx : x ≠ 0) (hy : ‖y‖ ≤ ‖x‖) :
    let z := (Ψ (beatTime21 (‖x‖^2)) (p,![x,y])).2
    ‖z 0‖^2 ≤ leakageFactor21^2 * ‖y‖^2 ∧
      ‖x‖^2 - (leakageFactor21^2 - 1) * ‖y‖^2 ≤ ‖z 1‖^2 := by
  obtain ⟨B,T,c,h⟩ := H.linear
  exact H.dynamics.leakage h p hx hy

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Spec -/
section

/-! Opposite shifts of the two physical linear operators. The nonlinear
term is exactly the fixed quartic field from the previous construction. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def detune22 (h : ℝ) (x : Bank21 2) : Bank21 2 :=
  coupled21 root21 x + ![symbol h • x 0, -(symbol h • x 1)]

def shear22 (r : ℝ) (x : Bank21 2) : Bank21 2 :=
  ![x 0 + (r:ℂ) • x 1,x 1 - (r:ℂ) • x 0]

def mixed22 (r : ℝ) (A : Frequency 2) : Frequency 2 :=
  ![A 0 + r^2 * A 1,A 1 + r^2 * A 0]

structure Fit22 (I : Frequency 2) (h r : ℝ) (A : Frequency 2) : Prop where
  turn : gap21 I * r = h * (1 + r^2)
  plus : root21 (mixed22 r A) 0 = root21 I 0 + h*r
  minus : root21 (mixed22 r A) 1 = root21 I 1 - h*r
  small : |r| ≤ 6 * |h|
  close : ∀ j, |A j - I j| ≤ 256 * h^2
  pos : ∀ j, 0 < A j

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Geometry -/
section

/-! Geometry of the two-channel change on orthogonal carrier waves. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c h r : ℝ}
  {v : Fin 2 → V} {A I R ν ξ : Frequency 2}

theorem shear22_hol (r : ℝ) : Differentiable ℂ (shear22 r) := by
  refine differentiable_pi.mpr fun j => ?_
  fin_cases j <;> simp [shear22] <;> fun_prop

theorem shear22_injective (r : ℝ) : Function.Injective (shear22 r) := by
  intro x y e
  have hn : 1 + (r:ℂ)^2 ≠ 0 := by
    exact_mod_cast (by positivity : 1 + r^2 ≠ 0)
  funext j
  apply lp.ext
  funext i
  have h0 := congrArg (fun z : Bank21 2 => z 0 i) e
  have h1 := congrArg (fun z : Bank21 2 => z 1 i) e
  simp only [shear22,Matrix.cons_val_zero,Matrix.cons_val_one,lp.coeFn_add,
    lp.coeFn_sub,lp.coeFn_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h0 h1
  apply mul_left_cancel₀ hn
  fin_cases j
  · change _ * x 0 i = _ * y 0 i
    linear_combination h0 - (r:ℂ) * h1
  · change _ * x 1 i = _ * y 1 i
    linear_combination (r:ℂ) * h0 + h1

theorem shear22_mass {x : Bank21 2} (ho : ⟪x 0,x 1⟫_ℂ = 0) (r : ℝ) :
    mass21 (shear22 r x) = mixed22 r (mass21 x) := by
  have h1 : ⟪x 0, (r:ℂ) • x 1⟫_ℂ = 0 := by rw [inner_smul_right,ho,mul_zero]
  have h2 : ⟪x 1, -((r:ℂ) • x 0)⟫_ℂ = 0 := by
    rw [inner_neg_right,inner_smul_right,← inner_conj_symm,ho,map_zero,mul_zero,neg_zero]
  funext j
  fin_cases j
  · change ‖x 0 + (r:ℂ) • x 1‖^2 = ‖x 0‖^2 + r^2 * ‖x 1‖^2
    rw [sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1,
      ← sq,← sq,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · change ‖x 1 - (r:ℂ) • x 0‖^2 = ‖x 1‖^2 + r^2 * ‖x 0‖^2
    rw [sub_eq_add_neg,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h2,
      ← sq,← sq,norm_neg,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem state22_orth (ho : ∀ b, Orthonormal ℂ (wave20 T v b))
    (R : Frequency 2) (b : Frequency d) (q : Angles19 2) :
    let x := state21 T v R b q
    ⟪x 0,x 1⟫_ℂ = 0 := by
  have e : ⟪T (lift b) (v 0), T (lift b) (v 1)⟫_ℂ = 0 :=
    (ho b).2 (show (0 : Fin 2) ≠ 1 by decide)
  simp only [state21,inner_smul_left,inner_smul_right,e,mul_zero]

def place22 (r : ℝ) (x : Bank21 2) := split21 (shear22 r x)

theorem place22_chart {Z : Angles19 d → Angles19 2 → Bank21 2}
    (he : IsClosedEmbedding (fun p : Angles19 d × Angles19 2 => (p.1,Z p.1 p.2)))
    (ha : analytic21 Z ρ) (r : ℝ) :
    IsClosedEmbedding (fun p : Angles19 d × Angles19 2 => (p.1,place22 r (Z p.1 p.2))) ∧
    analytic21 (fun p q => place22 r (Z p q)) ρ := by
  have hd : Differentiable ℂ (place22 r) := hol_split21.comp (shear22_hol r)
  constructor
  · refine (continuous_fst.prodMk (hd.continuous.comp he.continuous.snd)).isClosedEmbedding ?_
    intro x y hxy
    have hinj : Function.Injective (place22 r) :=
      mixHomeo21.symm.injective.comp (shear22_injective r)
    change (x.1,place22 r (Z x.1 x.2)) = (y.1,place22 r (Z y.1 y.2)) at hxy
    obtain ⟨hfst,hsnd⟩ := Prod.mk.inj hxy
    exact he.injective (Prod.ext hfst (hinj hsnd))
  obtain ⟨U,hU,hu⟩ := ha
  exact ⟨place22 r ∘ U,hd.comp_differentiableOn hU,fun b q => congrArg (place22 r) (hu b q)⟩

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Motion -/
section

/-! Exact equations with detuning. The unchanged physical quartic acts on
two different diagonal spectra. In the sum and difference variables this
adds an off-diagonal term. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {u : ℝ → Bank21 2} {h r : ℝ} {I A : Frequency 2}

/-- Same physical nonlinearity, with diagonal spectra a-h and a+h. -/
def Shifted22 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (b : Frequency d) (h : ℝ) (u : ℝ → Bank21 2) : Prop :=
  Continuous u ∧ ∀ t (j : Fin 2) i, HasDerivAt (fun s => u s j i)
    (mv (P (path ω (lift b) t)) (u t j) i -
      symbol (if j = 0 then a i - h else a i + h) * u t j i +
        coupled21 root21 (u t) j i) t

theorem detune22_iff_shifted :
    Physical21 ω a P b (detune22 h) u ↔ Shifted22 ω a P b h u := by
  unfold Physical21 Shifted22
  refine and_congr_right fun _ => forall_congr' fun t => forall_congr' fun j =>
    forall_congr' fun i => ?_
  apply iff_of_eq
  congr 1
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp only [detune22,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      lp.coeFn_add,lp.coeFn_neg,lp.coeFn_smul,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
      symbol,ite_true,one_ne_zero,ite_false,Complex.ofReal_add,Complex.ofReal_sub] <;> ring

/-- Extra coupling in the sum and difference variables. -/
def cross22 (h : ℝ) (x : Bank21 2) : Bank21 2 :=
  ![spin21 root21 x 0 + symbol h • x 1, spin21 root21 x 1 + symbol h • x 0]

theorem merge_detune22 (h : ℝ) (x : Bank21 2) :
    merge21 (detune22 h x) = cross22 h (merge21 x) := by
  unfold cross22
  rw [← merge21_coupled21]
  funext j
  apply lp.ext
  funext i
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp only [merge21,detune22,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      lp.coeFn_add,lp.coeFn_neg,lp.coeFn_smul,lp.coeFn_sub,Pi.neg_apply,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul] <;> ring

theorem detune_split22 (h : ℝ) (x : Bank21 2) :
    detune22 h (split21 x) = split21 (cross22 h x) := by
  have e := merge_detune22 h (split21 x)
  rw [merge21_split21] at e
  rw [← e,split21_merge21]

theorem Physical21.merge_detuned (hu : Physical21 ω a P b (detune22 h) u) :
    Physical21 ω a P b (cross22 h) (fun t => merge21 (u t)) := by
  refine ⟨continuous_merge21.comp hu.1,fun t j i => ?_⟩
  rw [← merge_detune22]
  fin_cases j
  · simp [merge21]
    convert! (hu.2 t 0 i).add (hu.2 t 1 i) using 1
    ring
  · simp [merge21]
    convert! (hu.2 t 0 i).sub (hu.2 t 1 i) using 1
    ring

theorem Physical21.split_detuned (hu : Physical21 ω a P b (cross22 h) u) :
    Physical21 ω a P b (detune22 h) (fun t => split21 (u t)) := by
  refine ⟨continuous_split21.comp hu.1,fun t j i => ?_⟩
  rw [detune_split22]
  fin_cases j
  · change HasDerivAt (fun s => ((2:ℂ)⁻¹ • (u s 0+u s 1)) i)
      (mv (P (path ω (lift b) t)) ((2:ℂ)⁻¹ • (u t 0+u t 1)) i -
        symbol (a i) * ((2:ℂ)⁻¹ • (u t 0+u t 1)) i +
        ((2:ℂ)⁻¹ • (cross22 h (u t) 0+cross22 h (u t) 1)) i) t
    simp only [map_smul,map_add,lp.coeFn_smul,lp.coeFn_add,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul]
    convert! ((hu.2 t 0 i).add (hu.2 t 1 i)).const_mul ((2:ℂ)⁻¹) using 1
    ring
  · change HasDerivAt (fun s => ((2:ℂ)⁻¹ • (u s 0-u s 1)) i)
      (mv (P (path ω (lift b) t)) ((2:ℂ)⁻¹ • (u t 0-u t 1)) i -
        symbol (a i) * ((2:ℂ)⁻¹ • (u t 0-u t 1)) i +
        ((2:ℂ)⁻¹ • (cross22 h (u t) 0-cross22 h (u t) 1)) i) t
    simp only [map_smul,map_sub,lp.coeFn_smul,lp.coeFn_sub,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul]
    convert! ((hu.2 t 0 i).sub (hu.2 t 1 i)).const_mul ((2:ℂ)⁻¹) using 1
    ring

theorem detune22_iff_cross :
    Physical21 ω a P b (detune22 h) u ↔
      Physical21 ω a P b (cross22 h) (fun t => merge21 (u t)) :=
  ⟨Physical21.merge_detuned,fun h => by simpa only [split21_merge21] using h.split_detuned⟩


theorem Fit22.cross_shear (hf : Fit22 I h r A) (x : Bank21 2)
    (hm : mass21 (shear22 r x) = mixed22 r A) :
    cross22 h (shear22 r x) = shear22 r (spin21 (fun _ => root21 I) x) := by
  have ht := congrArg (fun z : ℝ => (z : ℂ)) hf.turn
  simp only [gap21,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_pow] at ht
  funext j
  apply lp.ext
  funext i
  unfold cross22 spin21
  rw [hm,hf.plus,hf.minus]
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp only [shear22,symbol,Matrix.cons_val_zero,Matrix.cons_val_one,lp.coeFn_add,
      lp.coeFn_smul,lp.coeFn_sub,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
      Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add]
  · linear_combination -(Complex.I * x 1 i) * ht
  · linear_combination -(Complex.I * x 0 i) * ht

theorem Physical21.shear_of_fit (hu : Physical21 ω a P b (spin21 (fun _ => root21 I)) u)
    (hm : ∀ t, mass21 (shear22 r (u t)) = mixed22 r A) (hf : Fit22 I h r A) :
    Physical21 ω a P b (cross22 h) (fun t => shear22 r (u t)) := by
  refine ⟨?_,fun t j i => ?_⟩
  · have hc (j : Fin 2) : Continuous (fun t => u t j) := (continuous_apply j).comp hu.1
    apply continuous_pi
    intro j
    fin_cases j
    · exact (hc 0).add ((hc 1).const_smul (r:ℂ))
    · exact (hc 1).sub ((hc 0).const_smul (r:ℂ))
  rw [hf.cross_shear _ (hm t)]
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp only [shear22,Matrix.cons_val_zero,Matrix.cons_val_one,map_add,map_sub,map_smul,
      lp.coeFn_smul,lp.coeFn_add,lp.coeFn_sub,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
      smul_eq_mul]
  · convert! (hu.2 t 0 i).add ((hu.2 t 1 i).const_mul (r:ℂ)) using 1
    ring
  · convert! (hu.2 t 1 i).sub ((hu.2 t 0 i).const_mul (r:ℂ)) using 1
    ring

theorem Physical21.detune22_of_fit (hu : Physical21 ω a P b (spin21 (fun _ => root21 I)) u)
    (hm : ∀ t, mass21 (shear22 r (u t)) = mixed22 r A) (hf : Fit22 I h r A) :
    Physical21 ω a P b (detune22 h) (fun t => split21 (shear22 r (u t))) :=
  (hu.shear_of_fit hm hf).split_detuned

end KAMDrift.MatrixNF

end
end
