import Base32.Part18

/- KAMDetune.Uniqueness -/
section

/-! Coordinatewise solutions become strong solutions on the full product
in the frame removing the unbounded diagonal drift. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d m : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {N : Bank21 m → Bank21 m} {u v : ℝ → Bank21 m} {h : ℝ}

theorem detune22_contDiff (h : ℝ) : ContDiff ℝ 1 (detune22 h) := by
  have hc (j : Fin 2) : ContDiff ℝ 1 (fun x : Bank21 2 => spin21 root21 x j) := by
    have hr : ContDiff ℝ 1 (fun x : Bank21 2 => root21 (mass21 x) j) := by
      simp only [root21,mix20,mass21]
      exact ContDiff.sum fun k _ =>
        contDiff_const.mul ((contDiff_apply ℝ V k).norm_sq ℂ)
    have hs : ContDiff ℝ 1 (fun x : Bank21 2 => symbol (root21 (mass21 x) j)) :=
      (contDiff_const (c:=Complex.I)).mul (Complex.ofRealCLM.contDiff.comp hr)
    exact hs.smul (contDiff_apply ℝ V j)
  have hm : ContDiff ℝ 1 merge21 := by
    refine contDiff_pi.mpr fun j => ?_
    fin_cases j
    · exact (contDiff_apply ℝ V 0).add (contDiff_apply ℝ V 1)
    · exact (contDiff_apply ℝ V 0).sub (contDiff_apply ℝ V 1)
  have hp (j : Fin 2) : ContDiff ℝ 1 (fun x => spin21 root21 (merge21 x) j) := (hc j).comp hm
  refine contDiff_pi.mpr fun j => ?_
  fin_cases j
  · exact (((hp 0).add (hp 1)).const_smul ((2:ℂ)⁻¹)).add
      ((contDiff_apply ℝ V 0).const_smul (symbol h))
  · exact (((hp 0).sub (hp 1)).const_smul ((2:ℂ)⁻¹)).add
      ((contDiff_apply ℝ V 1).const_smul (symbol h)).neg

def turnBank22 (a : ℕ → ℝ) (s : ℝ) (x : Bank21 m) : Bank21 m := fun j => rotateR a s (x j)

theorem turnBank22_inv (a : ℕ → ℝ) (s : ℝ) (x : Bank21 m) :
    turnBank22 a s (turnBank22 a (-s) x) = x := by
  funext j
  simp only [turnBank22,← rotateR_add,add_neg_cancel,rotateR_zero]

theorem turnBank22_dist (a : ℕ → ℝ) (s : ℝ) (x y : Bank21 m) :
    dist (turnBank22 a s x) (turnBank22 a s y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  have eq (j : Fin m) :
      ‖(turnBank22 a s x - turnBank22 a s y) j‖ = ‖(x-y) j‖ := by
    simp only [Pi.sub_apply,turnBank22,← rotateR_sub,norm_rotateR]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
    (eq j).trans_le (norm_le_pi_norm _ j))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j =>
      (eq j).symm.trans_le (norm_le_pi_norm _ j))

def frameField22 (a : ℕ → ℝ) (C : ℝ → HS) (N : Bank21 m → Bank21 m)
    (t : ℝ) (x : Bank21 m) : Bank21 m :=
  let y := turnBank22 a t x
  turnBank22 a (-t) (fun j => mv (C t) (y j) + N y j)

theorem Physical21.axis22 (hu : Physical21 ω a P b N u)
    (hp : Continuous (fun t => P (path ω (lift b) t))) (hn : Continuous N)
    (t : ℝ) (j : Fin m) :
    HasDerivAt (fun s => rotateR a (-s) (u s j))
      (rotateR a (-t) (mv (P (path ω (lift b) t)) (u t j) + N (u t) j)) t := by
  have hc : Continuous (fun s => mv (P (path ω (lift b) s)) (u s j) + N (u s) j) :=
    ((mv.continuous.comp hp).clm_apply ((continuous_apply j).comp hu.1)).add
      ((continuous_apply j).comp (hn.comp hu.1))
  refine movingFrame a hc (fun s i => ?_) t
  simp only [lp.coeFn_add,Pi.add_apply]
  convert! hu.2 s j i using 1
  abel

theorem Physical21.frame22 (hu : Physical21 ω a P b N u)
    (hp : Continuous (fun t => P (path ω (lift b) t))) (hn : Continuous N)
    (t : ℝ) :
    HasDerivAt (fun s => turnBank22 a (-s) (u s))
      (frameField22 a (fun s => P (path ω (lift b) s)) N t (turnBank22 a (-t) (u t))) t := by
  simp only [frameField22,turnBank22_inv]
  exact hasDerivAt_pi.mpr (hu.axis22 hp hn t)

theorem frameField22_lip {C : ℝ → HS} {t : ℝ} {D : Set (Bank21 m)} {M L : NNReal}
    (a : ℕ → ℝ) (hM : ‖C t‖ ≤ M) (hL : LipschitzOnWith L N D) :
    LipschitzOnWith (M+L) (frameField22 a C N t) (turnBank22 a t ⁻¹' D) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  simp only [frameField22,turnBank22_dist]
  let X := turnBank22 a t x
  let Y := turnBank22 a t y
  have hn : ‖N X - N Y‖ ≤ (L:ℝ) * ‖X-Y‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul X hx Y hy
  rw [← turnBank22_dist a t x y,dist_eq_norm,dist_eq_norm,NNReal.coe_add,add_mul]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply,add_sub_add_comm,← map_sub]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_le_pi_norm (N X-N Y) j).trans hn))
  exact (mv_bound _ _).trans (mul_le_mul hM (norm_le_pi_norm (X-Y) j)
    (norm_nonneg _) (by positivity))

/-- Local Lipschitz regularity suffices. The set used for the Lipschitz
constant is the compact union of two bounded-time paths, so no compactness
assumption on an infinite-dimensional ball is required. -/
theorem Physical21.localLip_unique22
    (hu : Physical21 ω a P b N u) (hv : Physical21 ω a P b N v)
    (hp : Continuous (fun t => P (path ω (lift b) t))) (hn : LocallyLipschitz N)
    (he : u 0 = v 0) : u = v := by
  funext τ
  let T := |τ| + 1
  have h0 : (0:ℝ) ∈ Set.Ioo (-T) T := by
    have ht : 0 < T := by unfold T; positivity
    exact ⟨neg_lt_zero.mpr ht,ht⟩
  have ht : τ ∈ Set.Icc (-T) T := by
    unfold T
    constructor <;> linarith only [le_abs_self τ,neg_le_abs τ]
  let C := fun t => P (path ω (lift b) t)
  let D := u '' Set.Icc (-T) T ∪ v '' Set.Icc (-T) T
  have hc : IsCompact D :=
    (isCompact_Icc.image hu.1).union (isCompact_Icc.image hv.1)
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hn.locallyLipschitzOn
  obtain ⟨M,hM⟩ := (isCompact_Icc (a:=-T) (b:=T)).exists_bound_of_continuousOn hp.continuousOn
  let B : NNReal := ⟨M,(norm_nonneg _).trans (hM τ ht)⟩
  have hl (t : ℝ) (h : t ∈ Set.Ioo (-T) T) :
      LipschitzOnWith (B+L) (frameField22 a C N t) (turnBank22 a t ⁻¹' D) :=
    frameField22_lip a (hM t (Set.Ioo_subset_Icc_self h)) hL
  have du := hu.frame22 hp hn.continuous
  have dv := hv.frame22 hp hn.continuous
  have h₁ := (continuous_iff_continuousAt.mpr fun s => (du s).continuousAt).continuousOn
    (s := Set.Icc (-T) T)
  have h₂ := (continuous_iff_continuousAt.mpr fun s => (dv s).continuousAt).continuousOn
    (s := Set.Icc (-T) T)
  have hh := ODE_solution_unique_of_mem_Icc hl h0 h₁ (fun s _ => du s)
    (fun s hs => show turnBank22 a s (turnBank22 a (-s) (u s)) ∈ D by
      rw [turnBank22_inv]; exact Or.inl ⟨s,Set.Ioo_subset_Icc_self hs,rfl⟩)
    h₂ (fun s _ => dv s)
    (fun s hs => show turnBank22 a s (turnBank22 a (-s) (v s)) ∈ D by
      rw [turnBank22_inv]; exact Or.inr ⟨s,Set.Ioo_subset_Icc_self hs,rfl⟩)
    (congrArg (turnBank22 a (-0)) he) ht
  simpa only [turnBank22_inv] using congrArg (turnBank22 a τ) hh

theorem Physical21.detune_unique {u v : ℝ → Bank21 2}
    (hu : Physical21 ω a P b (detune22 h) u) (hv : Physical21 ω a P b (detune22 h) v)
    (hp : Continuous (fun t => P (path ω (lift b) t))) (he : u 0 = v 0) : u = v :=
  hu.localLip_unique22 hv hp (detune22_contDiff h).locallyLipschitz he

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Wave -/
section

/-! The shifted equation holds all along each embedded trajectory. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c h r : ℝ}
  {v : Fin 2 → V} {A I R ν ξ : Frequency 2}

theorem Modes20.bank22 (H : Modes20 ω a P (wave20 T v) ξ ρ)
    (R I : Frequency 2) (b : Frequency d) (q : Angles19 2) :
    Physical21 ω a P b (spin21 (fun _ => root21 I))
      (fun s => state21 T v R (b+s • ω) (rotate19 (ξ + root21 I) q s)) := by
  let w := fun t j => amplitudes19 R q j • rays20 ω b (wave20 T v) ξ t j
  have hw : ∀ j, IsTrajectory ω a P (lift b) (fun s => w s j) :=
    fun j => linear_smul21 ((H.moving b).motion j) _
  have hm (t : ℝ) : mass21 (w t) = mass21 (w 0) := by
    funext j
    simp only [w,mass21,norm_smul,(H.moving b).on t |>.1 j,(H.moving b).on 0 |>.1 j]
  have hd := Physical21.of_linear hw hm (fun _ => root21 I)
  have he (t : ℝ) : state21 T v R (b+t • ω) (rotate19 (ξ + root21 I) q t) =
      fun j => Complex.exp (symbol (root21 I j * t)) • w t j := by
    funext j
    simp only [w,rays20,wave20,state21,amplitudes19,rotate19,Circle.coe_mul,Circle.coe_exp,
      smul_smul,Pi.add_apply]
    rw [mul_left_comm (Complex.exp _) _ (Complex.exp _),← Complex.exp_add]
    simp only [symbol,Complex.ofReal_mul,Complex.ofReal_add]
    ring_nf
  rw [funext he]
  exact hd

theorem Modes20.fitted22 (H : Modes20 ω a P (wave20 T v) ξ ρ)
    (hf : Fit22 I h r A) (b : Frequency d) (q : Angles19 2) :
    Physical21 ω a P b (detune22 h) (fun s => place22 r
      (state21 T v (radii20 A) (b+s • ω) (rotate19 (ξ + root21 I) q s))) := by
  refine (H.bank22 (radii20 A) I b q).detune22_of_fit ?_ hf
  intro t
  rw [shear22_mass (state22_orth H.on _ _ _)]
  apply congrArg (mixed22 r)
  funext j
  have h1 : ‖T (lift (b + t • ω)) (v j)‖ = 1 := (H.on _).1 j
  simp only [state21,mass21,amplitudes19,norm_smul,h1,norm_mul,Circle.norm_coe,
    mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,radii20,Real.sq_sqrt (hf.pos j).le]

def chartPath22 (ω : Frequency d) (ν : Frequency 2)
    (Z : Angles19 d → Angles19 2 → Bank21 2) (b : Frequency d) (q : Angles19 2) (t : ℝ) :=
  Z (baseCircle19 (b+t • ω)) (rotate19 ν q t)

theorem chartPath22_zero (ω : Frequency d) (ν : Frequency 2)
    (Z : Angles19 d → Angles19 2 → Bank21 2) (b : Frequency d) (q : Angles19 2) :
    chartPath22 ω ν Z b q 0 = Z (baseCircle19 b) q := by
  have hz : rotate19 ν q 0 = q := by funext j; simp [rotate19]
  rw [chartPath22,hz,zero_smul,add_zero]

structure Torus22 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (h : ℝ) (ν : Frequency 2) (ρ : ℝ) (Z : Angles19 d → Angles19 2 → Bank21 2) : Prop where
  embedding : IsClosedEmbedding (fun p : Angles19 d × Angles19 2 => (p.1,Z p.1 p.2))
  analytic : analytic21 Z ρ
  shifted : ∀ b q, Shifted22 ω a P b h (chartPath22 ω ν Z b q)
  unique : ∀ b q u, Shifted22 ω a P b h u → u 0 = Z (baseCircle19 b) q →
    u = chartPath22 ω ν Z b q

variable {Z : Angles19 d → Angles19 2 → Bank21 2}

theorem Torus22.of_flow (H : Torus22 ω a P h ν ρ Z) {Φ : Time21 d 2}
    (hf : Flow21 ω a P (detune22 h) Φ) : Torus21 Φ ω ν ρ Z := by
  refine ⟨H.embedding,H.analytic,?_⟩
  intro t p q
  obtain ⟨b,rfl⟩ := baseCircle19_surj d p
  refine Prod.ext (hf.base t _) ?_
  rw [rotate_base20]
  exact congrFun (H.unique b q _ (detune22_iff_shifted.mp (hf.solves _ _))
    (by rw [hf.zero])) t

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Tilt -/
section

/-! Small real rotation solving the frequency matching condition.
The chosen branch is regular also at zero detuning. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def tilt22 (D h : ℝ) := 2*h / (D + Real.sqrt (D^2 - 4*h^2))

theorem small_sq22 {h : ℝ} (hh : |h| ≤ 1/64) : h^2 ≤ 1/4096 := by
  have h2 := pow_le_pow_left₀ (abs_nonneg h) hh 2
  rw [sq_abs] at h2
  norm_num at h2
  exact h2

theorem lower_gap22 {I : Frequency 2} (hI : I ∈ cube20 2) :
    1/3 ≤ gap21 I := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp : 4/3 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  linarith only [hp,(gap21_bound hI).1]

theorem tilt22_match {D h : ℝ} (hD : 1/3 ≤ D) (hh : |h| ≤ 1/64) :
    D * tilt22 D h = h * (1 + tilt22 D h ^ 2) ∧ |tilt22 D h| ≤ 6*|h| := by
  have hpos : 0 < D + Real.sqrt (D^2 - 4*h^2) := by
    linarith only [hD,Real.sqrt_nonneg (D^2 - 4*h^2)]
  have hdis : 0 ≤ D^2 - 4*h^2 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) hD 2,small_sq22 hh]
  have hs := Real.sq_sqrt hdis
  unfold tilt22
  constructor
  · generalize Real.sqrt (D^2 - 4*h^2) = a at hs hpos ⊢
    field_simp
    linear_combination -h * hs
  · rw [abs_div,abs_mul,abs_of_pos hpos,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ hpos]
    have hd : 2 ≤ 6*(D + Real.sqrt (D^2 - 4*h^2)) := by
      linarith only [hD,Real.sqrt_nonneg (D^2 - 4*h^2)]
    linarith only [mul_le_mul_of_nonneg_right hd (abs_nonneg h)]

theorem tilt22_small {h r : ℝ} (hh : |h| ≤ 1/64) (hr : |r| ≤ 6*|h|) :
    r^2 ≤ 36*h^2 ∧ r^2 ≤ 1/64 := by
  have h2 := pow_le_pow_left₀ (abs_nonneg r) hr 2
  rw [sq_abs,mul_pow,sq_abs] at h2
  constructor
  · linarith only [h2]
  · linarith only [h2,small_sq22 hh]

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Target -/
section

/-! The frequency correction from the tilt is quadratic in detuning. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def target22 (I : Frequency 2) (h r : ℝ) : Frequency 2 :=
  let c := h*r / (3 + 2*Real.sqrt 2)
  ![I 0 + (3+Real.sqrt 2)*c,I 1 - 3*c]

theorem target22_root (I : Frequency 2) (h r : ℝ) :
    root21 (target22 I h r) = ![root21 I 0 + h*r,root21 I 1 - h*r] := by
  have hd : 0 < 3 + 2*Real.sqrt 2 := by positivity
  funext j
  fin_cases j <;> norm_num [target22,root21,mix20,Fin.sum_univ_two,matrix21] <;>
    field_simp <;> ring

theorem target22_close (I : Frequency 2) {h r : ℝ} (hr : |r| ≤ 6*|h|) (j : Fin 2) :
    |target22 I h r j - I j| ≤ 10*h^2 := by
  let c := h*r / (3 + 2*Real.sqrt 2)
  have hd : 0 < 3 + 2*Real.sqrt 2 := by positivity
  have hc : |c| ≤ 2*h^2 := by
    unfold c
    rw [abs_div,abs_mul,abs_of_pos hd,div_le_iff₀ hd]
    have hk := mul_le_mul_of_nonneg_left hr (abs_nonneg h)
    rw [mul_left_comm |h| (6:ℝ), ← sq, sq_abs] at hk
    linarith only [hk,show 0 ≤ h^2 * Real.sqrt 2 by positivity]
  have hu : 3 + Real.sqrt 2 ≤ 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  fin_cases j
  · change |I 0 + (3+Real.sqrt 2)*c - I 0| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (by positivity : 0 < 3 + Real.sqrt 2)]
    linarith only [mul_le_mul hu hc (abs_nonneg c) (by norm_num)]
  · change |I 1 - 3*c - I 1| ≤ _
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith only [hc,sq_nonneg h]

theorem target22_bounds {I : Frequency 2} (hI : I ∈ cube20 2) {h r : ℝ}
    (hh : |h| ≤ 1/64) (hr : |r| ≤ 6*|h|) (j : Fin 2) :
    3/4 ≤ target22 I h r j ∧ target22 I h r j ≤ 9/4 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (target22_close I hr j)
  constructor
  · linarith only [hl,show 1 ≤ I j from hI.1 j,small_sq22 hh]
  · linarith only [hu,show I j ≤ 2 from hI.2 j,small_sq22 hh]

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Unmix -/
section

/-! Inversion of the intensity mixing matrix, uniform on the small branch. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def unmix22 (z x y : ℝ) := (x - z*y)/(1 - z^2)

theorem unmix22_denom {z : ℝ} (hz : 0 ≤ z) (hzu : z ≤ 1/64) :
    3/4 < 1 - z^2 := by
  linarith only [pow_le_pow_left₀ hz hzu 2]

theorem unmix22_spec {z : ℝ} (hz : 0 ≤ z) (hzu : z ≤ 1/64) (x y : ℝ) :
    unmix22 z x y + z * unmix22 z y x = x := by
  have hd : 0 < 1-z^2 := by linarith only [unmix22_denom hz hzu]
  unfold unmix22
  field_simp
  ring

theorem unmix22_bounds {z x y : ℝ} (hz : 0 ≤ z) (hzu : z ≤ 1/64)
    (hx : 3/4 ≤ x ∧ x ≤ 9/4) (hy : 3/4 ≤ y ∧ y ≤ 9/4) :
    0 < unmix22 z x y ∧ unmix22 z x y ≤ 3 := by
  have hd := unmix22_denom hz hzu
  have hd' : 0 < 1-z^2 := by linarith
  have hy' : 0 ≤ y := by linarith
  unfold unmix22
  refine ⟨div_pos ?_ hd', (div_le_iff₀ hd').mpr ?_⟩
  · linarith only [hx.1,mul_le_mul hzu hy.2 hy' (by norm_num)]
  · linarith only [hx.2,hd,mul_nonneg hz hy']

def amplitudes22 (r : ℝ) (J : Frequency 2) : Frequency 2 :=
  ![unmix22 (r^2) (J 0) (J 1),unmix22 (r^2) (J 1) (J 0)]

theorem mixed_amplitudes22 {r : ℝ} (hr : r^2 ≤ 1/64) (J : Frequency 2) :
    mixed22 r (amplitudes22 r J) = J := by
  funext j
  fin_cases j
  · exact unmix22_spec (sq_nonneg r) hr _ _
  · exact unmix22_spec (sq_nonneg r) hr _ _

theorem amplitudes22_bounds {r : ℝ} (hr : r^2 ≤ 1/64) {J : Frequency 2}
    (hJ : ∀ j, 3/4 ≤ J j ∧ J j ≤ 9/4) (j : Fin 2) :
    0 < amplitudes22 r J j ∧ amplitudes22 r J j ≤ 3 := by
  fin_cases j
  · exact unmix22_bounds (sq_nonneg r) hr (hJ 0) (hJ 1)
  · exact unmix22_bounds (sq_nonneg r) hr (hJ 1) (hJ 0)

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Scalar -/
section

/-! Exact frequency fitting without varying the nonlinear law or
the bare frequencies. The amplitudes are positive including at h = 0. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

theorem amplitudes22_close {I : Frequency 2} (hI : I ∈ cube20 2) {h r : ℝ}
    (hh : |h| ≤ 1/64) (hr : |r| ≤ 6*|h|) (j : Fin 2) :
    |amplitudes22 r (target22 I h r) j - I j| ≤ 118*h^2 := by
  let J := target22 I h r
  let A := amplitudes22 r J
  obtain ⟨hr2,hru⟩ := tilt22_small hh hr
  have he : mixed22 r A = J := mixed_amplitudes22 hru J
  have ha (k : Fin 2) : 0 < A k ∧ A k ≤ 3 :=
    amplitudes22_bounds hru (target22_bounds hI hh hr) k
  have hc (k : Fin 2) : 0 ≤ r^2*A k ∧ r^2*A k ≤ 108*h^2 := by
    refine ⟨mul_nonneg (sq_nonneg _) (ha k).1.le,?_⟩
    linarith only [mul_le_mul hr2 (ha k).2 (ha k).1.le (by positivity)]
  have hs : ∃ k, A j + r^2*A k = J j := by
    fin_cases j
    · exact ⟨1,congrFun he 0⟩
    · exact ⟨0,congrFun he 1⟩
  obtain ⟨k,hk⟩ := hs
  have ht : |J j - I j| ≤ 10*h^2 := target22_close I hr j
  change |A j - I j| ≤ _
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  apply abs_le.mpr
  constructor
  · linarith only [hk,hl,(hc k).2]
  · linarith only [hk,hu,(hc k).1,sq_nonneg h]

theorem explicit_fit22 {I : Frequency 2} (hI : I ∈ cube20 2) {h : ℝ} (hh : |h| ≤ 1/64) :
    let r := tilt22 (gap21 I) h
    Fit22 I h r (amplitudes22 r (target22 I h r)) := by
  intro r
  obtain ⟨he,hr⟩ := tilt22_match (lower_gap22 hI) hh
  have hru : r^2 ≤ 1/64 := (tilt22_small hh hr).2
  refine ⟨he,?_,?_,hr,fun j => ?_,fun j => ?_⟩
  · rw [mixed_amplitudes22 hru,target22_root]
    rfl
  · rw [mixed_amplitudes22 hru,target22_root]
    rfl
  · exact (amplitudes22_close hI hh hr j).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  · exact (amplitudes22_bounds hru (target22_bounds hI hh hr) j).1

theorem exists_fit22 {I : Frequency 2} (hI : I ∈ cube20 2) {h : ℝ} (hh : |h| ≤ 1/64) :
    ∃ (r : ℝ) (A : Frequency 2), Fit22 I h r A :=
  ⟨_,_,explicit_fit22 hI hh⟩

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Smooth -/
section

/-! Regularity on a neighborhood of every point, including the boundary
and zero detuning. No differentiation of spectral selectors is needed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff ENat

def plate22 : Set (Frequency 2 × ℝ) := cube20 2 ×ˢ Set.Icc (-1/64) (1/64)
def angle22 (p : Frequency 2 × ℝ) := tilt22 (gap21 p.1) p.2
def actions22 (p : Frequency 2 × ℝ) :=
  amplitudes22 (angle22 p) (target22 p.1 p.2 (angle22 p))

variable {p : Frequency 2 × ℝ} {n : WithTop ℕ∞}

theorem plate22_small (hp : p ∈ plate22) : |p.2| ≤ 1/64 := by
  have h : -(1/64:ℝ) = -1/64 := by ring
  exact abs_le.mpr ⟨h.trans_le hp.2.1,hp.2.2⟩

theorem fit_plate22 (hp : p ∈ plate22) : Fit22 p.1 p.2 (angle22 p) (actions22 p) :=
  explicit_fit22 hp.1 (plate22_small hp)

theorem plate22_discr (hp : p ∈ plate22) : 0 < (gap21 p.1)^2 - 4*p.2^2 := by
  nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) (lower_gap22 hp.1) 2,
    small_sq22 (plate22_small hp)]

theorem smoothAt_angle22 (hp : p ∈ plate22) : ContDiffAt ℝ n angle22 p := by
  have hs : ContDiffAt ℝ n (fun x : Frequency 2 × ℝ => gap21 x.1) p := by
    simp only [gap21_eq]
    fun_prop
  have ht : ContDiffAt ℝ n (fun x : Frequency 2 × ℝ => (gap21 x.1)^2 - 4*x.2^2) p :=
    (hs.pow 2).sub (by fun_prop)
  have hq := ht.sqrt (plate22_discr hp).ne'
  have hpos : 0 < gap21 p.1 + Real.sqrt ((gap21 p.1)^2 - 4*p.2^2) :=
    add_pos_of_pos_of_nonneg (gap21_pos hp.1) (Real.sqrt_nonneg _)
  have hc : ContDiffAt ℝ n (fun x : Frequency 2 × ℝ => 2*x.2) p := by fun_prop
  exact hc.div (hs.add hq) hpos.ne'

theorem smooth_angle22 : ContDiffOn ℝ ∞ angle22 plate22 :=
  fun _ hp => (smoothAt_angle22 hp).contDiffWithinAt

theorem smoothAt_target22 (hp : p ∈ plate22) :
    ContDiffAt ℝ n (fun x : Frequency 2 × ℝ => target22 x.1 x.2 (angle22 x)) p := by
  have hr : ContDiffAt ℝ n angle22 p := smoothAt_angle22 hp
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j <;> simp only [target22,Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,
    Matrix.cons_val_one] <;> fun_prop

theorem smoothAt_actions22 (hp : p ∈ plate22) :
    ContDiffAt ℝ n actions22 p := by
  let J := fun x : Frequency 2 × ℝ => target22 x.1 x.2 (angle22 x)
  have hJ : ContDiffAt ℝ n J p := smoothAt_target22 hp
  have hs (j : Fin 2) : ContDiffAt ℝ n (fun x => J x j) p := contDiffAt_pi.mp hJ j
  have hr : ContDiffAt ℝ n angle22 p := smoothAt_angle22 hp
  have hr2 := hr.pow 2
  have hu : (angle22 p)^2 ≤ 1/64 := (tilt22_small (plate22_small hp) (fit_plate22 hp).small).2
  have hd : 0 < 1 - ((angle22 p)^2)^2 :=
    lt_trans (by norm_num) (unmix22_denom (sq_nonneg _) hu)
  have hk (i j : Fin 2) :
      ContDiffAt ℝ n (fun x => unmix22 ((angle22 x)^2) (J x i) (J x j)) p :=
    ((hs i).sub (hr2.mul (hs j))).div (contDiffAt_const.sub (hr2.pow 2)) hd.ne'
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j
  · exact hk 0 1
  · exact hk 1 0

theorem smoothAt_radii22 (hp : p ∈ plate22) :
    ContDiffAt ℝ n (fun x => radii20 (actions22 x)) p := by
  apply contDiffAt_pi.mpr
  intro j
  exact (contDiffAt_pi.mp (smoothAt_actions22 hp) j).sqrt ((fit_plate22 hp).pos j).ne'

theorem smooth_actions22 : ContDiffOn ℝ ∞ actions22 plate22 :=
  fun _ hp => (smoothAt_actions22 hp).contDiffWithinAt

theorem smooth_radii22 : ContDiffOn ℝ ∞ (fun x => radii20 (actions22 x)) plate22 :=
  fun _ hp => (smoothAt_radii22 hp).contDiffWithinAt

theorem analytic_fit22 : AnalyticOnNhd ℝ angle22 plate22 ∧
    AnalyticOnNhd ℝ actions22 plate22 ∧
    AnalyticOnNhd ℝ (fun x => radii20 (actions22 x)) plate22 :=
  ⟨fun _ hp => (smoothAt_angle22 (n:=⊤) hp).analyticAt,
    fun _ hp => (smoothAt_actions22 (n:=⊤) hp).analyticAt,
    fun _ hp => (smoothAt_radii22 (n:=⊤) hp).analyticAt⟩

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Distance -/
section

/-! Uniform estimates for the change in mode radii and channel mixing. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {z : Frequency 2 × ℝ}
variable {d : ℕ} {T : Point d → V →L[ℂ] V} {v : Fin 2 → V}

theorem sqrt_lip22 {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x-y| := by
  have hy' : 1 ≤ Real.sqrt y := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hy
  have hsum : 1 ≤ |Real.sqrt x + Real.sqrt y| :=
    le_trans (by linarith only [hy',Real.sqrt_nonneg x]) (le_abs_self _)
  refine (le_mul_of_one_le_right (abs_nonneg _) hsum).trans_eq ?_
  rw [← abs_mul,mul_comm,← sq_sub_sq,Real.sq_sqrt hx,Real.sq_sqrt (zero_le_one.trans hy)]

theorem radii22_close (hz : z ∈ plate22) (j : Fin 2) :
    |radii20 (actions22 z) j - radii20 z.1 j| ≤ 118*z.2^2 :=
  (sqrt_lip22 ((fit_plate22 hz).pos j).le (hz.1.1 j)).trans
    (amplitudes22_close hz.1 (plate22_small hz) (fit_plate22 hz).small j)

theorem radii22_bound (hz : z ∈ plate22) (j : Fin 2) :
    |radii20 (actions22 z) j| ≤ 2 := by
  have hx := (fit_plate22 hz).pos j
  have hu := (abs_le.mp ((fit_plate22 hz).close j)).2
  have hv : actions22 z j ≤ 4 := by
    linarith only [show z.1 j ≤ 2 from hz.1.2 j,hu,small_sq22 (plate22_small hz)]
  unfold radii20
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith only [Real.sq_sqrt hx.le,hv,sq_nonneg (Real.sqrt (actions22 z j) - 2)]

theorem state22_norm (ho : ∀ b, Orthonormal ℂ (wave20 T v b)) (R : Frequency 2)
    (b : Frequency d) (q : Angles19 2) (j : Fin 2) :
    ‖state21 T v R b q j‖ = |R j| := by
  have hn : ‖T (lift b) (v j)‖ = 1 := (ho b).1 j
  simp only [state21,norm_smul,hn,amplitudes19,norm_mul,Circle.norm_coe,
    Complex.norm_real,Real.norm_eq_abs,mul_one]

theorem state22_dist (ho : ∀ b, Orthonormal ℂ (wave20 T v b)) (R S : Frequency 2)
    (b : Frequency d) (q : Angles19 2) (j : Fin 2) :
    ‖state21 T v R b q j - state21 T v S b q j‖ = |R j - S j| := by
  have hn : ‖T (lift b) (v j)‖ = 1 := (ho b).1 j
  simp only [state21,← sub_smul,norm_smul,hn,amplitudes19,← sub_mul,← Complex.ofReal_sub,
    norm_mul,Circle.norm_coe,Complex.norm_real,Real.norm_eq_abs,mul_one]

theorem shear22_cost (r : ℝ) (x : Bank21 2) (hx : ∀ j, ‖x j‖ ≤ 2) :
    ‖shear22 r x - x‖ ≤ |r| * 2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have hc (k : Fin 2) : ‖(r:ℂ) • x k‖ ≤ |r| * 2 := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hx k) (abs_nonneg _)
  fin_cases j
  · change ‖x 0 + (r:ℂ) • x 1 - x 0‖ ≤ _
    rw [add_sub_cancel_left]
    exact hc 1
  · change ‖x 1 - (r:ℂ) • x 0 - x 1‖ ≤ _
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact hc 0

theorem state22_close (ho : ∀ b, Orthonormal ℂ (wave20 T v b))
    (hz : z ∈ plate22) (b : Frequency d) (q : Angles19 2) :
    ‖state21 T v (radii20 (actions22 z)) b q - state21 T v (radii20 z.1) b q‖ ≤
      118*z.2^2 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply,state22_dist ho]
  exact radii22_close hz j

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Regular -/
section

/-! Real analytic dependence on the nominal actions and on detuning,
with the external angle, internal angle and carrier waves held fixed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff ENat

variable {p : Frequency 2 × ℝ} {n : WithTop ℕ∞}
variable {d : ℕ} {T : Point d → V →L[ℂ] V} {v : Fin 2 → V}

def view22 (T : Point d → V →L[ℂ] V) (v : Fin 2 → V) (z : Frequency 2 × ℝ)
    (b : Frequency d) (q : Angles19 2) :=
  place22 (angle22 z) (state21 T v (radii20 (actions22 z)) b q)

theorem smoothAt_state22 (hp : p ∈ plate22) (b : Frequency d) (q : Angles19 2) :
    ContDiffAt ℝ n (fun z => state21 T v (radii20 (actions22 z)) b q) p := by
  apply contDiffAt_pi.mpr
  intro j
  have hr := contDiffAt_pi.mp (smoothAt_radii22 (n:=n) hp) j
  have hc : ContDiffAt ℝ n (fun z => (radii20 (actions22 z) j : ℂ)) p :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp p hr
  exact (hc.mul contDiffAt_const).smul contDiffAt_const

theorem smoothAt_shear22 (hp : p ∈ plate22) {f : Frequency 2 × ℝ → Bank21 2}
    (hf : ContDiffAt ℝ n f p) :
    ContDiffAt ℝ n (fun z => shear22 (angle22 z) (f z)) p := by
  have hr := smoothAt_angle22 (n:=n) hp
  have h0 := contDiffAt_pi.mp hf 0
  have h1 := contDiffAt_pi.mp hf 1
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j <;> simp [shear22] <;> fun_prop

theorem smoothAt_place22 (hp : p ∈ plate22) {f : Frequency 2 × ℝ → Bank21 2}
    (hf : ContDiffAt ℝ n f p) :
    ContDiffAt ℝ n (fun z => place22 (angle22 z) (f z)) p := by
  have hs : ContDiff ℝ n split21 := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j <;> simp [split21] <;> fun_prop
  exact hs.contDiffAt.comp p (smoothAt_shear22 hp hf)

theorem view22_analytic (T : Point d → V →L[ℂ] V) (v : Fin 2 → V)
    (b : Frequency d) (q : Angles19 2) :
    AnalyticOnNhd ℝ (fun z => view22 T v z b q) plate22 :=
  fun _ hp => (smoothAt_place22 (n:=⊤) hp
    (smoothAt_state22 (T:=T) (v:=v) hp b q)).analyticAt

theorem mixed22_close {z : Frequency 2 × ℝ} (hz : z ∈ plate22) (j : Fin 2) :
    |mixed22 (angle22 z) (actions22 z) j - z.1 j| ≤ 10*z.2^2 := by
  have hr := (fit_plate22 hz).small
  unfold actions22
  rw [mixed_amplitudes22 (tilt22_small (plate22_small hz) hr).2]
  exact target22_close _ hr _

theorem view22_close (ho : ∀ b, Orthonormal ℂ (wave20 T v b)) {z : Frequency 2 × ℝ}
    (hz : z ∈ plate22) (b : Frequency d) (q : Angles19 2) :
    ‖view22 T v z b q - split21 (state21 T v (radii20 z.1) b q)‖ ≤ 16*|z.2| := by
  let x := state21 T v (radii20 (actions22 z)) b q
  let y := state21 T v (radii20 z.1) b q
  have hx (j : Fin 2) : ‖x j‖ ≤ 2 := by
    unfold x
    rw [state22_norm ho]
    exact radii22_bound hz j
  have hh := mul_le_mul_of_nonneg_left (plate22_small hz) (abs_nonneg z.2)
  rw [← sq,sq_abs] at hh
  refine (split_lip21 (shear22 (angle22 z) x) y).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ x _).trans ((add_le_add (shear22_cost _ _ hx)
      (state22_close ho hz b q)).trans ?_))
  linarith only [hh,(fit_plate22 hz).small,abs_nonneg z.2]

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Tori -/
section

/-! A single formula over the entire action and detuning box. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c h r : ℝ}
  {v : Fin 2 → V} {A I R ν ξ : Frequency 2}

variable {z : Frequency 2 × ℝ}
def shell22 (T : Point d → V →L[ℂ] V) (v : Fin 2 → V) (z : Frequency 2 × ℝ)
    (p : Angles19 d) (q : Angles19 2) : Bank21 2 :=
  view22 T v z (Function.surjInv (baseCircle19_surj d) p) q

theorem shell22_analytic (T : Point d → V →L[ℂ] V) (v : Fin 2 → V)
    (p : Angles19 d) (q : Angles19 2) :
    AnalyticOnNhd ℝ (fun z => shell22 T v z p q) plate22 :=
  view22_analytic T v _ q

theorem BlockFlow.shell22_chart (G : BlockFlow ω a P B T ρ c)
    (hv : ∀ j, ‖v j‖ = 1) (hz : z ∈ plate22) :
    (∀ b q, shell22 T v z (baseCircle19 b) q = view22 T v z b q) ∧
    IsClosedEmbedding (fun p : Angles19 d × Angles19 2 => (p.1,shell22 T v z p.1 p.2)) ∧
    analytic21 (shell22 T v z) ρ := by
  have hr (j : Fin 2) : 0 < radii20 (actions22 z) j := Real.sqrt_pos.mpr ((fit_plate22 hz).pos j)
  obtain ⟨Z,hZ,he,ha⟩ := G.state_chart21 hv hr
  have hid : shell22 T v z = fun p q => place22 (angle22 z) (Z p q) := by
    funext p q
    unfold shell22 view22
    rw [← hZ,Function.surjInv_eq (baseCircle19_surj d) p]
  rw [hid]
  exact ⟨fun b q => congrArg (place22 (angle22 z)) (hZ b q), place22_chart he ha _⟩

theorem BlockFlow.shell22_torus (G : BlockFlow ω a P B T ρ c)
    (hv : ∀ j, ‖v j‖ = 1) (H : Modes20 ω a P (wave20 T v) ξ ρ) (hz : z ∈ plate22) :
    Torus22 ω a P z.2 (ξ + root21 z.1) ρ (shell22 T v z) := by
  obtain ⟨hs,he,ha⟩ := G.shell22_chart hv hz
  have ht (b q) : Physical21 ω a P b (detune22 z.2)
      (chartPath22 ω (ξ + root21 z.1) (shell22 T v z) b q) := by
    have e : chartPath22 ω (ξ + root21 z.1) (shell22 T v z) b q =
        fun t => view22 T v z (b+t • ω) (rotate19 (ξ+root21 z.1) q t) :=
      funext fun t => hs _ _
    rw [e]
    exact H.fitted22 (fit_plate22 hz) b q
  refine ⟨he,ha,fun b q => detune22_iff_shifted.mp (ht b q),?_⟩
  intro b q u hu hu0
  exact (detune22_iff_shifted.mpr hu).detune_unique (ht b q) (H.moving b).cont
    (hu0.trans (chartPath22_zero _ _ _ b q).symm)

theorem Modes20.shell22_mass (H : Modes20 ω a P (wave20 T v) ξ ρ) (hz : z ∈ plate22)
    (p : Angles19 d) (q : Angles19 2) :
    mass21 (merge21 (shell22 T v z p q)) = mixed22 (angle22 z) (actions22 z) := by
  let b := Function.surjInv (baseCircle19_surj d) p
  have h1 (j : Fin 2) : ‖T (lift b) (v j)‖ = 1 := (H.on b).1 j
  change mass21 (merge21 (split21 (shear22 (angle22 z)
    (state21 T v (radii20 (actions22 z)) b q)))) = _
  rw [merge21_split21,shear22_mass (state22_orth H.on _ _ _)]
  apply congrArg (mixed22 (angle22 z))
  funext j
  simp only [state21,mass21,amplitudes19,norm_smul,h1,norm_mul,Circle.norm_coe,
    mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,radii20,Real.sq_sqrt ((fit_plate22 hz).pos j).le]

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Continue -/
section

/-! Isofrequency continuation on the whole closed plate. The reference
torus at zero shift has exactly the original radii, not merely a limit. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c h r : ℝ}
  {v : Fin 2 → V} {A I R ν ξ : Frequency 2}

abbrev Shell22 (d : ℕ) := Angles19 d → Angles19 2 → Bank21 2
abbrev Chart22 (d : ℕ) := Frequency 2 × ℝ → Shell22 d

theorem plate22_pair (hi : I ∈ cube20 2) (hh : |h| ≤ 1/64) : (I,h) ∈ plate22 := by
  have e : -(1/64:ℝ) = -1/64 := by ring
  exact ⟨hi,e.symm.trans_le (abs_le.mp hh).1,(abs_le.mp hh).2⟩

structure Continuation22 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (ξ : Frequency 2) (ρ : ℝ) (Z : Chart22 d) : Prop where
  tori : ∀ z ∈ plate22, Torus22 ω a P z.2 (ξ + root21 z.1) ρ (Z z)
  realAnalytic : ∀ p q, AnalyticOnNhd ℝ (fun z => Z z p q) plate22
  mass : ∀ z ∈ plate22, ∀ p q,
    mass21 (merge21 (Z z p q)) = mixed22 (angle22 z) (actions22 z)
  bias : ∀ z ∈ plate22, ∀ p q j, |mass21 (merge21 (Z z p q)) j - z.1 j| ≤ 10*z.2^2
  close : ∀ z ∈ plate22, ∀ p q, ‖Z z p q - Z (z.1,0) p q‖ ≤ 16*|z.2|

variable {Z : Chart22 d} {z : Frequency 2 × ℝ}

theorem Modes20.view22_zero (H : Modes20 ω a P (wave20 T v) ξ ρ)
    (hI : I ∈ cube20 2) (b : Frequency d) (q : Angles19 2) :
    view22 T v (I,0) b q = split21 (state21 T v (radii20 I) b q) := by
  have he := view22_close H.on (plate22_pair hI (show |(0:ℝ)| ≤ 1/64 by norm_num)) b q
  rw [abs_zero,mul_zero] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

theorem BlockFlow.continue22 (G : BlockFlow ω a P B T ρ c)
    (hv : ∀ j, ‖v j‖ = 1) (H : Modes20 ω a P (wave20 T v) ξ ρ) :
    Continuation22 ω a P ξ ρ (shell22 T v) := by
  refine ⟨fun _ hz => G.shell22_torus hv H hz, shell22_analytic T v,
    fun _ hz => H.shell22_mass hz,?_,?_⟩
  · intro z hz p q j
    rw [H.shell22_mass hz]
    exact mixed22_close hz j
  intro z hz p q
  unfold shell22
  rw [H.view22_zero hz.1]
  exact view22_close H.on hz _ _

theorem Continuation22.track (H : Continuation22 ω a P ξ ρ Z)
    (hI : I ∈ cube20 2) (hh : |h| ≤ 1/64)
    (b : Frequency d) (q : Angles19 2) (s : ℝ) :
    ‖chartPath22 ω (ξ + root21 I) (Z (I,h)) b q s -
      chartPath22 ω (ξ + root21 I) (Z (I,0)) b q s‖ ≤ 16*|h| :=
  H.close _ (plate22_pair hI hh) _ _

theorem Continuation22.track_solution (H : Continuation22 ω a P ξ ρ Z)
    (hI : I ∈ cube20 2) (hh : |h| ≤ 1/64)
    {b : Frequency d} {q : Angles19 2} {u w : ℝ → Bank21 2}
    (hu : Shifted22 ω a P b h u) (hw : Shifted22 ω a P b 0 w)
    (hu0 : u 0 = Z (I,h) (baseCircle19 b) q) (hw0 : w 0 = Z (I,0) (baseCircle19 b) q)
    (s : ℝ) : ‖u s - w s‖ ≤ 16*|h| := by
  rw [(H.tori _ (plate22_pair hI hh)).unique _ q _ hu hu0,
    (H.tori _ (plate22_pair hI (show |(0:ℝ)| ≤ 1/64 by norm_num))).unique _ q _ hw hw0]
  exact H.track hI hh b q s

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Separate -/
section

/-! Recovering both nominal actions from the physical state proves
pairwise disjointness at a fixed detuning, including the boundary. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c h r : ℝ}
  {v : Fin 2 → V} {A I R ν ξ : Frequency 2}

theorem root22_inj : Function.Injective root21 := by
  intro x y e
  have he := congrFun e 0
  have hf := congrFun e 1
  norm_num [root21,mix20,Fin.sum_univ_two,matrix21] at he hf
  have h : x 1 = y 1 := by
    apply mul_left_cancel₀ (show (3+2*Real.sqrt 2) ≠ 0 by positivity)
    linear_combination 2*hf - he
  funext j
  fin_cases j
  · change x 0 = y 0
    linarith only [he,h]
  exact h

theorem Fit22.gap_sq (hf : Fit22 I h r A) :
    (gap21 (mixed22 r A))^2 + 4*h^2 = (gap21 I)^2 := by
  have eq : gap21 (mixed22 r A) = gap21 I - 2*h*r := by
    unfold gap21
    rw [hf.plus,hf.minus]
    ring
  rw [eq]
  linear_combination -4*h*hf.turn

theorem Fit22.recover {I' A' : Frequency 2} {r' : ℝ}
    (hf : Fit22 I h r A) (hg : Fit22 I' h r' A')
    (hi : I ∈ cube20 2) (hi' : I' ∈ cube20 2)
    (he : mixed22 r A = mixed22 r' A') : I = I' := by
  have heq : gap21 I ^ 2 = gap21 I' ^ 2 := by rw [← hf.gap_sq,he,hg.gap_sq]
  have hgap : gap21 I = gap21 I' := by
    nlinarith only [gap21_pos hi,gap21_pos hi',heq]
  have hsum : root21 I 0 + root21 I 1 = root21 I' 0 + root21 I' 1 := by
    have h0 := hf.plus
    have h1 := hf.minus
    rw [he,hg.plus] at h0
    rw [he,hg.minus] at h1
    linarith only [h0,h1]
  unfold gap21 at hgap
  apply root22_inj
  funext j
  fin_cases j
  · change root21 I 0 = root21 I' 0
    linarith only [hsum,hgap]
  change root21 I 1 = root21 I' 1
  linarith only [hsum,hgap]

def image22 (Z : Shell22 d) :=
  Set.range (fun p : Angles19 d × Angles19 2 => (p.1,Z p.1 p.2))

theorem Continuation22.disjoint {Z : Chart22 d} (H : Continuation22 ω a P ξ ρ Z)
    {I' : Frequency 2} (hi : I ∈ cube20 2) (hi' : I' ∈ cube20 2) (hn : I ≠ I')
    (hh : |h| ≤ 1/64) : Disjoint (image22 (Z (I,h))) (image22 (Z (I',h))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,he⟩
  have ha := plate22_pair hi hh
  have hb := plate22_pair hi' hh
  have he' : Z (I',h) q.1 q.2 = Z (I,h) p.1 p.2 := congrArg Prod.snd he
  exact hn ((fit_plate22 ha).recover (fit_plate22 hb) hi hi'
    ((H.mass _ ha p.1 p.2).symm.trans ((congrArg (mass21 ∘ merge21) he'.symm).trans
      (H.mass _ hb q.1 q.2))))

theorem Continuation22.fiber_injective {Z : Chart22 d} (H : Continuation22 ω a P ξ ρ Z)
    (hh : |h| ≤ 1/64) (p : Angles19 d) :
    Function.Injective (fun z : ↥(cube20 2) × Angles19 2 => Z (z.1,h) p z.2) := by
  rintro ⟨⟨I,hi⟩,q⟩ ⟨⟨I',hi'⟩,q'⟩ he
  change Z (I,h) p q = Z (I',h) p q' at he
  have hiq : I = I' := by
    by_contra hn
    exact (Set.disjoint_left.mp (H.disjoint hi hi' hn hh)) ⟨(p,q),rfl⟩
      ⟨(p,q'),Prod.ext rfl he.symm⟩
  subst I'
  have heq : (p,q) = (p,q') := (H.tori _ (plate22_pair hi hh)).embedding.injective
    (Prod.ext rfl he)
  obtain rfl := (Prod.mk.inj heq).2
  rfl

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Atlas -/
section

/-! The same nonresonance constants work for a continuum of detunings. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
variable {F : Frequency d → MatrixData d} {D : Frequency d → HS}
variable {G Q : Frequency d → Point d → V →L[ℂ] V}
variable {ρ γ τ M b c L s t ε δ : ℝ}
variable {J : Set (Frequency d × Frequency 2)} {K : Set (Frequency d × ℝ)}

abbrev Site22 := Fin 2 → ℕ

def Simul22 (ω : Frequency d) (ξ : Site22 → Frequency 2) (γ t : ℝ) :=
  (∀ᵐ I ∂volume.restrict (cube20 2), ∀ i, ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧
    Free18 (Fin.append (ξ i + root21 I) ω) δ t) ∧
  ∀ᵐ u ∂volume.restrict (Set.Icc (1:ℝ) 2), ∀ i, ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧
    Free18 (Fin.append (ξ i + root21 (same21 u)) ω) δ (t+1)

theorem simul22 {ω : Frequency d} (ht : 2 + (d:ℝ) < t)
    (hw : Free18 ω γ t) (hg : 0 < γ) (ξ : Site22 → Frequency 2) : Simul22 ω ξ γ t := by
  constructor
  · refine ae_all_iff.mpr fun i => ?_
    exact ae_twist20 (n:=1) (by push_cast; linarith) hw hg (ξ i) zero_lt_one root21_twist
  · exact ae_all_iff.mpr fun i => ae_restrict_of_ae (ae_line21 ht hw hg (ξ i))

def Pairs22 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (φ : ℕ → ℕ) (T : Point d → V →L[ℂ] V) (ρ M γ t : ℝ)
    (J : Set (Frequency d × Frequency 2)) :=
  ∃ ξ : Site22 → Frequency 2, Simul22 ω ξ γ t ∧
    ∀ i : Site22, Function.Injective (φ ∘ i) →
      ∃ (v : Fin 2 → V) (δ : ℝ), Selected20 ω a P T i ρ M v (ξ i) ∧
        Continuation22 ω a P (ξ i) ρ (shell22 T v) ∧
        0 < δ ∧ δ ≤ γ ∧ ∀ I, (ω,I) ∈ J →
          Free18 (Fin.append (ξ i + root21 I) ω) δ (t+1)

def Atlas22 (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ) (φ : ℕ → ℕ)
    (F : Frequency d → MatrixData d) (G : Frequency d → Point d → V →L[ℂ] V)
    (ρ M γ t ε : ℝ) :=
  ∃ J K, Region21 S ε J K ∧
    ∀ ω ∈ S, Pairs22 ω (A ω ∘ φ) (synth (F ω)) φ (G ω) (ρ/2) M γ t J

theorem Atlas20.detune (H : Atlas20 S A φ F D G Q ρ γ τ M b c L s)
    (ht : 2+(d:ℝ) < t) (hst : s ≤ t) (he : 0 < ε) (he' : ε < 1) :
    Atlas22 S A φ F G ρ M γ t ε := by
  classical
  have hw (x) (hx : x ∈ S) := free_raise20 H.gamma (H.base.free x hx) hst
  have hc (j : Labels20 2) := H.base.family.continuous_bare20 H.slow j.1 j.2
  obtain ⟨J,K,hJ,δ,hd,hF⟩ := combined21 H.compact H.positive H.gamma ht hw hc he he'
  refine ⟨J,K,hJ,fun x hx => ?_⟩
  have hsel (i : Site22) : ∃ (l : Site22) (v : Fin 2 → V), Function.Injective (φ ∘ i) →
      Selected20 x (A x ∘ φ) (synth (F x)) (G x) i (ρ/2) M v (bare20 A φ D i l x) := by
    by_cases hi : Function.Injective (φ ∘ i)
    · obtain ⟨v,l,hh⟩ := H.select x hx 2 i hi
      exact ⟨l,v,fun _ => hh⟩
    exact ⟨0,0,fun h => (hi h).elim⟩
  choose l v hv using hsel
  let ξ := fun i => bare20 A φ D i (l i) x
  refine ⟨ξ,simul22 ht (hw x hx) H.gamma ξ,fun i hi => ?_⟩
  let j : Labels20 2 := (i,l i)
  have hs := hv i hi
  exact ⟨v i,δ j,hs,(H.base.family.flow x hx).continue22 (fun k => (hs.1 k).1) hs.2,
    (hd j).1,(hd j).2,fun I hI => hF (x,I) hI j⟩

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Family -/
section

/-! A compact family of disjoint tori at each fixed detuning. Including
the detuning coordinate gives a joint closed embedding of the full plate. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c h r : ℝ}
  {v : Fin 2 → V} {A I R ν ξ : Frequency 2}

abbrev Domain22 (d : ℕ) := ↥plate22 × Angles19 d × Angles19 2

def graph22 (Z : Chart22 d) (p : Domain22 d) :=
  (p.1.val.2,p.2.1,Z p.1.val p.2.1 p.2.2)

theorem plate22_compact : IsCompact plate22 := by
  exact (isCompact_Icc : IsCompact (cube20 2)).prod isCompact_Icc

theorem Continuation22.graph_injective {Z : Chart22 d} (H : Continuation22 ω a P ξ ρ Z) :
    Function.Injective (graph22 Z) := by
  rintro ⟨⟨⟨I,h⟩,hi⟩,p,q⟩ ⟨⟨⟨I',h'⟩,hi'⟩,p',q'⟩ he
  change (h,p,Z (I,h) p q) = (h',p',Z (I',h') p' q') at he
  obtain ⟨rfl,he'⟩ := Prod.mk.inj he
  obtain ⟨rfl,he''⟩ := Prod.mk.inj he'
  have e : ((⟨I,hi.1⟩ : ↥(cube20 2)),q) = (⟨I',hi'.1⟩,q') :=
    H.fiber_injective (plate22_small hi) p he''
  obtain ⟨es,rfl⟩ := Prod.mk.inj e
  have : I = I' := congrArg Subtype.val es
  subst I'
  rfl

theorem BlockFlow.graph_continuous (G : BlockFlow ω a P B T ρ c) (v : Fin 2 → V) :
    Continuous (graph22 (shell22 T v)) := by
  obtain ⟨U,hU,hθ⟩ := G.descend19
  have hangle : Continuous (fun p : Domain22 d => angle22 p.1.val) :=
    (smooth_angle22.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
      fun p => p.1.property)
  have hrad : Continuous (fun p : Domain22 d => radii20 (actions22 p.1.val)) :=
    smooth_radii22.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
      fun p => p.1.property
  let X := fun (p : Domain22 d) (j : Fin 2) =>
    amplitudes19 (radii20 (actions22 p.1.val)) p.2.2 j • U p.2.1 (v j)
  have hx : Continuous X := by
    refine continuous_pi fun j => ?_
    have hq : Continuous (fun p : Domain22 d => (p.2.2 j : ℂ)) := by fun_prop
    exact (((Complex.continuous_ofReal.comp ((continuous_apply j).comp hrad)).mul hq).smul
      ((hU.comp continuous_snd.fst).clm_apply (continuous_const (y:=v j))))
  have he : graph22 (shell22 T v) = fun p : Domain22 d =>
      (p.1.val.2,p.2.1,place22 (angle22 p.1.val) (X p)) := by
    funext p
    have hid : U p.2.1 = T (lift (Function.surjInv (baseCircle19_surj d) p.2.1)) := by
      rw [← hθ,Function.surjInv_eq (baseCircle19_surj d)]
    simp only [graph22,shell22,view22,X,hid]
    rfl
  rw [he]
  refine ((continuous_subtype_val.comp continuous_fst).snd).prodMk
    (continuous_snd.fst.prodMk (continuous_split21.comp (continuous_pi fun j => ?_)))
  have h0 := (continuous_apply 0).comp hx
  have h1 := (continuous_apply 1).comp hx
  have hc := Complex.continuous_ofReal.comp hangle
  fin_cases j
  · exact h0.add (hc.smul h1)
  · exact h1.sub (hc.smul h0)

theorem BlockFlow.graph_embedding (G : BlockFlow ω a P B T ρ c)
    (H : Continuation22 ω a P ξ ρ (shell22 T v)) :
    IsClosedEmbedding (graph22 (shell22 T v)) := by
  let inst : CompactSpace ↥plate22 := isCompact_iff_compactSpace.mp plate22_compact
  exact (G.graph_continuous v).isClosedEmbedding H.graph_injective

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Unique -/
section

/-! Mass conservation for arbitrary coordinatewise trajectories, with no
assumption of a spectral ansatz or any smallness restriction on detuning. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d m : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {N : Bank21 m → Bank21 m} {u : ℝ → Bank21 m} {h : ℝ}

theorem field22_data {ρ : ℝ} {F : MatrixData d} (hr : 0 < ρ) (hf : Wiener ρ F)
    (ha : Anti F) (ω b : Frequency d) :
    Continuous (fun t => synth F (path ω (lift b) t)) ∧
    ∀ t i j, star (synth F (path ω (lift b) t) (j,i)) = -synth F (path ω (lift b) t) (i,j) := by
  have hp : ContinuousOn (synth F) (strip d (ρ-ρ/2)) :=
    fun z hz => (hf.derivative (half_pos hr) hz).continuousAt.continuousWithinAt
  have hz : lift b ∈ strip d (ρ-ρ/2) := (real_lift b).mem (by linarith)
  refine ⟨hp.comp_continuous (path_cont ω (lift b)) (path_mem hz ω),fun t => ?_⟩
  have he : path ω (lift b) t = lift (b+t • ω) := by
    funext i; simp [path,lift,Complex.real_smul]
  rw [he]
  exact synth_anti_real hf ha _ ((real_lift _).mem hr)

theorem detune22_skew (h : ℝ) (x : Bank21 2) :
    ∑ j, (⟪x j,detune22 h x j⟫_ℂ + ⟪detune22 h x j,x j⟫_ℂ) = 0 := by
  let y := merge21 x
  let c := root21 (mass21 y)
  change (∑ j, (⟪x j,(split21 (fun k => symbol (c k) • y k) +
      ![symbol h • x 0, -(symbol h • x 1)]) j⟫_ℂ +
      ⟪(split21 (fun k => symbol (c k) • y k) +
        ![symbol h • x 0, -(symbol h • x 1)]) j,x j⟫_ℂ)) = 0
  simp only [Fin.sum_univ_two,Pi.add_apply,split21,y,merge21,Matrix.cons_val_zero,
    Matrix.cons_val_one,inner_add_right,inner_add_left,inner_sub_right,inner_sub_left,
    inner_neg_right,inner_neg_left,inner_smul_left,inner_smul_right,symbol,
    map_inv₀,map_ofNat,map_mul,Complex.conj_I,Complex.conj_ofReal]
  ring

theorem Physical21.pair22 (hu : Physical21 ω a P b N u)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (hn : Continuous N) (s : ℝ) (j : Fin m) :
    HasDerivAt (fun r => ⟪u r j,u r j⟫_ℂ)
      (⟪u s j,N (u s) j⟫_ℂ + ⟪N (u s) j,u s j⟫_ℂ) s := by
  have hi (t : ℝ) (x y : V) : ⟪rotateR a (-t) x,rotateR a (-t) y⟫_ℂ = ⟪x,y⟫_ℂ :=
    (freeUnitary a (-t)).inner_map_map x y
  have hd := hu.axis22 hp hn s j
  have he := HasDerivAt.inner ℂ hd hd
  simp only [hi,inner_add_right,inner_add_left,mv_skew_inner (ha s)] at he
  rw [add_add_add_comm,add_neg_cancel,zero_add] at he
  exact he

theorem Physical21.detune_mass {u : ℝ → Bank21 2}
    (hu : Physical21 ω a P b (detune22 h) u)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (t : ℝ) : ∑ j, mass21 (u t) j = ∑ j, mass21 (u 0) j := by
  have hd (s : ℝ) : HasDerivAt (fun r => ∑ j, ⟪u r j,u r j⟫_ℂ) 0 s := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => hu.pair22 hp ha (detune22_contDiff h).continuous s j)
    rw [detune22_skew] at hsum
    exact hsum
  have he := is_const_of_deriv_eq_zero (f := fun r => ∑ j, ⟪u r j,u r j⟫_ℂ)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have hr := congrArg Complex.re he
  simp only [Fin.sum_univ_two,Complex.add_re] at hr
  simp only [Fin.sum_univ_two,mass21,@norm_sq_eq_re_inner ℂ]
  exact hr

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Ball -/
section

/-! Bounds on the cubic field which hold on full balls in the infinite
dimensional product, uniformly in the free rotation. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {m : ℕ} {R : ℝ}

theorem spin22_bound {x y : Bank21 2} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖spin21 root21 x - spin21 root21 y‖ ≤ 4*(3+Real.sqrt 2)*R^2*‖x-y‖ := by
  have hr := (norm_nonneg _).trans hx
  let L := 3 + Real.sqrt 2
  have hL : 0 ≤ L := by unfold L; positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  let g := fun z : Bank21 2 => root21 (mass21 z) j
  have h (z : Bank21 2) (hz : ‖z‖ ≤ R) : |g x - g z| ≤ L * (2*R*‖x-z‖) :=
    (norm_le_pi_norm (root21 (mass21 x)-root21 (mass21 z)) j).trans
      ((root_lip21 _ _).trans (mul_le_mul_of_nonneg_left (mass_lip21 hx hz) hL))
  have h0 : g 0 = 0 := by simp [g,root21,mix20,mass21]
  have hc := h 0 (by simpa using hr)
  rw [h0,sub_zero,sub_zero] at hc
  have hs : symbol (g x) - symbol (g y) = symbol (g x-g y) := by
    simp [symbol,mul_sub]
  change ‖symbol (g x) • x j - symbol (g y) • y j‖ ≤ _
  refine (norm_sub_le_norm_sub_add_norm_sub _ (symbol (g x) • y j) _).trans ?_
  rw [← smul_sub,← sub_smul,hs,norm_smul,norm_smul,norm_symbol,norm_symbol]
  have hh := hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx
    (show 0 ≤ 2*R by positivity)) hL)
  refine (add_le_add (mul_le_mul hh (norm_le_pi_norm (x-y) j) (norm_nonneg _) (by positivity))
    (mul_le_mul (h y hy) ((norm_le_pi_norm y j).trans hy) (norm_nonneg _) (by positivity))).trans_eq ?_
  unfold L
  ring

theorem detune22_bound {x y : Bank21 2} (h : ℝ) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖detune22 h x - detune22 h y‖ ≤ (32*(3+Real.sqrt 2)*R^2+|h|)*‖x-y‖ := by
  have hd : ‖merge21 x - merge21 y‖ ≤ 2*‖x-y‖ := by
    have e : merge21 x - merge21 y = merge21 (x-y) := by
      funext j
      fin_cases j
      · exact add_sub_add_comm _ _ _ _
      · exact sub_sub_sub_comm _ _ _ _
    rw [e]
    exact merge_lip21 _
  have hr := (norm_nonneg _).trans hx
  have hx' := (merge_lip21 x).trans (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2))
  have hy' := (merge_lip21 y).trans (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2))
  rw [detune22,detune22,add_sub_add_comm,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · change ‖split21 (spin21 root21 (merge21 x)) - split21 (spin21 root21 (merge21 y))‖ ≤ _
    refine ((split_lip21 _ _).trans (spin22_bound hx' hy')).trans ?_
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
    ring
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · change ‖symbol h • x 0 - symbol h • y 0‖ ≤ _
      rw [← smul_sub,norm_smul,norm_symbol]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) 0) (abs_nonneg _)
    · change ‖-(symbol h • x 1) - -(symbol h • y 1)‖ ≤ _
      rw [neg_sub_neg,norm_sub_rev,← smul_sub,norm_smul,norm_symbol]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) 1) (abs_nonneg _)

theorem turnBank22_zero (a : ℕ → ℝ) (t : ℝ) : turnBank22 a t (0 : Bank21 m) = 0 := by
  funext j
  exact norm_eq_zero.mp (by simp [turnBank22,norm_rotateR])

theorem turnBank22_norm (a : ℕ → ℝ) (t : ℝ) (x : Bank21 m) : ‖turnBank22 a t x‖ = ‖x‖ := by
  simpa only [turnBank22_zero,dist_zero_right] using turnBank22_dist a t x 0

theorem turnBank22_cont (a : ℕ → ℝ) {w : ℝ → Bank21 m} (hw : Continuous w)
    {s : ℝ → ℝ} (hs : Continuous s) :
    Continuous (fun t => turnBank22 a (s t) (w t)) :=
  continuous_pi fun j => (rotateR_continuous a).comp
    (hs.prodMk ((continuous_apply j).comp hw))

theorem frame22_cont (a : ℕ → ℝ) {C : ℝ → HS} (hc : Continuous C)
    (h : ℝ) (x : Bank21 2) : Continuous (fun t => frameField22 a C (detune22 h) t x) := by
  have hx : Continuous (fun t => turnBank22 a t x) := turnBank22_cont a continuous_const continuous_id
  refine turnBank22_cont a ?_ continuous_id.neg
  refine continuous_pi fun j => ?_
  exact ((mv.continuous.comp hc).clm_apply ((continuous_apply j).comp hx)).add
    ((continuous_apply j).comp ((detune22_contDiff h).continuous.comp hx))

theorem frame22_lip_ball (a : ℕ → ℝ) {C : ℝ → HS} {M : ℝ} (hM : ∀ t, ‖C t‖ ≤ M)
    (h : ℝ) (R : ℝ) (hr : 0 ≤ R) :
    ∃ K L : NNReal, (∀ t, LipschitzOnWith K (frameField22 a C (detune22 h) t) {x | ‖x‖ ≤ R}) ∧
      ∀ t x, ‖x‖ ≤ R → ‖frameField22 a C (detune22 h) t x‖ ≤ L := by
  let B : NNReal := ⟨M,(norm_nonneg _).trans (hM 0)⟩
  let D : NNReal := ⟨32*(3+Real.sqrt 2)*R^2+|h|,by positivity⟩
  have hD : LipschitzOnWith D (detune22 h) {x | ‖x‖ ≤ R} := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm,dist_eq_norm]
    exact detune22_bound h hx hy
  have hK (t : ℝ) :
      LipschitzOnWith (B+D) (frameField22 a C (detune22 h) t) {x | ‖x‖ ≤ R} := by
    refine (frameField22_lip (M:=B) (C:=C) (t:=t) a (hM t) hD).mono ?_
    intro x hx
    change ‖turnBank22 a t x‖ ≤ R
    rw [turnBank22_norm]
    exact hx
  refine ⟨B+D,⟨(↑(B+D : NNReal):ℝ) * R,by positivity⟩,hK,fun t x hx => ?_⟩
  have hz : frameField22 a C (detune22 h) t 0 = 0 := by
    have h0 : detune22 h 0 = 0 := by
      funext j
      fin_cases j <;> simp [detune22,coupled21,spin21]
    simp only [frameField22,turnBank22_zero,h0,Pi.zero_apply,map_zero,add_zero]
    exact turnBank22_zero _ _
  have h0 : (0 : Bank21 2) ∈ {x | ‖x‖ ≤ R} := by simp [hr]
  have hd := (hK t).dist_le_mul x hx 0 h0
  rw [hz,dist_zero_right,dist_zero_right] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left hx (B+D).2)

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Cut -/
section

/-! A radial cutoff keeps a bounded-time Picard construction in one
ball. The global solution is recovered by agreement on overlaps. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] {R : ℝ} {f : E → E}

def clip22 (R : ℝ) (x : E) := max (1 - max (‖x‖-R) 0) 0

theorem clip22_one {x : E} (hx : ‖x‖ ≤ R) : clip22 R x = 1 := by
  simp [clip22,max_eq_right (sub_nonpos.mpr hx)]

theorem clip22_zero {x : E} (hx : R+1 ≤ ‖x‖) : clip22 R x = 0 := by
  apply max_eq_right
  exact sub_nonpos.mpr ((show 1 ≤ ‖x‖-R by linarith).trans (le_max_left ..))

theorem clip22_lip (R : ℝ) (x y : E) : ‖clip22 R x - clip22 R y‖ ≤ ‖x-y‖ := by
  rw [Real.norm_eq_abs]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_right,norm_sub_rev x y]
  exact abs_norm_sub_norm_le _ _

theorem clip22_le (R : ℝ) (x : E) : ‖clip22 R x‖ ≤ 1 := by
  unfold clip22
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (le_max_right ..)) zero_le_one

variable [NormedSpace ℝ E] {K L : NNReal}

theorem clip22_bound (hB : ∀ x, ‖x‖ ≤ R+1 → ‖f x‖ ≤ L) (x : E) :
    ‖clip22 R x • f x‖ ≤ L := by
  by_cases hx : ‖x‖ ≤ R+1
  · rw [norm_smul]
    exact (mul_le_mul (clip22_le R x) (hB x hx) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · rw [clip22_zero (le_of_not_ge hx),zero_smul,norm_zero]
    exact L.2

theorem clip22_global (hB : ∀ x, ‖x‖ ≤ R+1 → ‖f x‖ ≤ L)
    (hK : LipschitzOnWith K f {x | ‖x‖ ≤ R+1}) :
    LipschitzWith (K+L) (fun x => clip22 R x • f x) := by
  have outside (x y : E) (hy : R+1 ≤ ‖y‖) :
      ‖clip22 R x • f x - clip22 R y • f y‖ ≤ (↑(K+L : NNReal):ℝ) * ‖x-y‖ := by
    rw [clip22_zero hy,zero_smul,sub_zero]
    by_cases hx : ‖x‖ ≤ R+1
    · have he := clip22_lip R x y
      rw [clip22_zero hy,sub_zero] at he
      rw [norm_smul,mul_comm,NNReal.coe_add]
      exact mul_le_mul ((hB x hx).trans (le_add_of_nonneg_left K.2)) he (norm_nonneg _)
        (by positivity)
    · rw [clip22_zero (le_of_not_ge hx),zero_smul,norm_zero]
      positivity
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm,dist_eq_norm]
  by_cases hy : ‖y‖ ≤ R+1
  · by_cases hx : ‖x‖ ≤ R+1
    · have he := hK.dist_le_mul x hx y hy
      rw [dist_eq_norm,dist_eq_norm] at he
      refine (norm_sub_le_norm_sub_add_norm_sub _ (clip22 R x • f y) _).trans ?_
      rw [← smul_sub,← sub_smul,norm_smul,norm_smul,NNReal.coe_add,add_mul]
      exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (clip22_le R x)).trans he)
        (by rw [mul_comm]; exact mul_le_mul (hB y hy) (clip22_lip R x y) (norm_nonneg _) L.2)
    · rw [norm_sub_rev,norm_sub_rev x y]
      exact outside y x (le_of_not_ge hx)
  · exact outside x y (le_of_not_ge hy)

/-- Bounded, globally Lipschitz fields have solutions on the entire time
line. On each finite interval one uses Picard on a sufficiently large
ball, then glues the solutions on intersections of open intervals. -/
theorem bounded_global22 [CompleteSpace E] {F : ℝ → E → E}
    (hc : ∀ x, Continuous (fun t => F t x)) (hB : ∀ t x, ‖F t x‖ ≤ L)
    (hK : ∀ t, LipschitzWith K (F t)) (x : E) :
    ∃ u : ℝ → E, u 0 = x ∧ ∀ t, HasDerivAt u (F t (u t)) t := by
  have loc (T : ℝ) (hT : 0 < T) : ∃ u : ℝ → E, u 0 = x ∧
      ∀ t ∈ Ioo (-T) T, HasDerivAt u (F t (u t)) t := by
    let o : Icc (-T) T := ⟨0,neg_nonpos.mpr hT.le,hT.le⟩
    let A : NNReal := ⟨L*T,by positivity⟩
    have hp : IsPicardLindelof F o x A 0 L K :=
      ⟨fun t _ => (hK t).lipschitzOnWith,fun y _ => (hc y).continuousOn,
        fun t _ y _ => hB t y,by simp [o,A]; exact le_rfl⟩
    obtain ⟨u,hu,h⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨u,hu,fun t ht => (h t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)⟩
  choose u hu hd using loc
  have hpos (t : ℝ) : 0 < |t|+1 := by positivity
  let y (t : ℝ) := u (|t|+1) (hpos t) t
  refine ⟨y,hu _ _,fun t => ?_⟩
  have haux (s : ℝ) : s ∈ Ioo (-(|s|+1)) (|s|+1) := by
    constructor <;> linarith only [le_abs_self s,neg_le_abs s]
  have he : y =ᶠ[𝓝 t] u (|t|+1) (hpos t) := by
    filter_upwards [isOpen_Ioo.mem_nhds (haux t)] with s hs
    let T := min (|s|+1) (|t|+1)
    have ht : 0 < T := lt_min (hpos s) (hpos t)
    have left : Ioo (-T) T ⊆ Ioo (-(|s|+1)) (|s|+1) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    have right : Ioo (-T) T ⊆ Ioo (-(|t|+1)) (|t|+1) :=
      Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    have hm : s ∈ Ioo (-T) T := by
      refine ⟨neg_lt.mp ?_,lt_min (haux s).2 hs.2⟩
      exact lt_min (neg_lt.mp (haux s).1) (neg_lt.mp hs.1)
    exact ODE_solution_unique_of_mem_Ioo (s:=fun _ => univ)
      (fun i _ => (hK i).lipschitzOnWith)
      (show (0:ℝ) ∈ Ioo (-T) T from ⟨neg_lt_zero.mpr ht,ht⟩)
      (fun i hi => ⟨hd _ (hpos s) i (left hi),mem_univ _⟩)
      (fun i hi => ⟨hd _ (hpos t) i (right hi),mem_univ _⟩)
      ((hu _ _).trans (hu _ _).symm) hm
  exact (hd _ (hpos t) t (haux t)).congr_of_eventuallyEq he

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Global -/
section

/-! Global existence for arbitrary detuning and arbitrary Hilbert data.
Mass conservation applies to the cutoff equation itself. Thus no orbit
in the construction ever encounters the transition region of the cutoff. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {C : ℝ → HS} {h M : ℝ}

theorem frame22_skew
    (ha : ∀ t i j, star (C t (j,i)) = -C t (i,j))
    (a : ℕ → ℝ) (h t : ℝ) (x : Bank21 2) :
    let z := frameField22 a C (detune22 h) t x
    ∑ j, (⟪x j,z j⟫_ℂ + ⟪z j,x j⟫_ℂ) = 0 := by
  intro z
  let y := turnBank22 a t x
  have he (j : Fin 2) : x j = rotateR a (-t) (y j) := by
    simp only [y,turnBank22,← rotateR_add,neg_add_cancel,rotateR_zero]
  have hi (v w : V) : ⟪rotateR a (-t) v,rotateR a (-t) w⟫_ℂ = ⟪v,w⟫_ℂ :=
    (freeUnitary a (-t)).inner_map_map v w
  refine Eq.trans (b:=∑ j, (⟪y j,detune22 h y j⟫_ℂ + ⟪detune22 h y j,y j⟫_ℂ))
    (Finset.sum_congr rfl fun j _ => ?_) (detune22_skew h y)
  have hz : z j = rotateR a (-t) (mv (C t) (y j) + detune22 h y j) := rfl
  rw [hz,he,hi,hi,inner_add_right,inner_add_left,mv_skew_inner (ha t),
    add_add_add_comm,add_neg_cancel,zero_add]

theorem frame22_mass {w : ℝ → Bank21 2} {q : ℝ → ℝ}
    (ha : ∀ t i j, star (C t (j,i)) = -C t (i,j))
    (hw : ∀ t, HasDerivAt w (q t • frameField22 a C (detune22 h) t (w t)) t)
    (t : ℝ) : ∑ j, mass21 (w t) j = ∑ j, mass21 (w 0) j := by
  have hd (s : ℝ) : HasDerivAt (fun r => ∑ j, ⟪w r j,w r j⟫_ℂ) 0 s := by
    have hh := hasDerivAt_pi.mp (hw s)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => HasDerivAt.inner ℂ (hh j) (hh j))
    simp only [Pi.smul_apply,inner_smul_left_eq_smul,inner_smul_right_eq_smul,← smul_add,
      ← Finset.smul_sum,frame22_skew ha,smul_zero] at hsum
    exact hsum
  have he := is_const_of_deriv_eq_zero (f := fun r => ∑ j, ⟪w r j,w r j⟫_ℂ)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have hr := congrArg Complex.re he
  simp only [Fin.sum_univ_two,Complex.add_re] at hr
  simp only [Fin.sum_univ_two,mass21,@norm_sq_eq_re_inner ℂ]
  exact hr

theorem frame22_all (hc : Continuous C)
    (ha : ∀ t i j, star (C t (j,i)) = -C t (i,j))
    (hM : ∀ t, ‖C t‖ ≤ M) (a : ℕ → ℝ) (h : ℝ) (x : Bank21 2) :
    ∃ w : ℝ → Bank21 2, w 0 = x ∧
      ∀ t, HasDerivAt w (frameField22 a C (detune22 h) t (w t)) t := by
  let R := Real.sqrt (∑ j, mass21 x j)
  let G := frameField22 a C (detune22 h)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨K,L,hK,hB⟩ := frame22_lip_ball a hM h (R+1) (by positivity)
  obtain ⟨w,h0,hw⟩ := bounded_global22 (F:=fun s y => clip22 R y • G s y)
    (L:=L) (K:=K+L) (fun y => (continuous_const (y:=clip22 R y)).smul (frame22_cont a hc h y))
    (fun s => clip22_bound (hB s)) (fun s => clip22_global (hB s) (hK s)) x
  refine ⟨w,h0,fun t => ?_⟩
  have hm := frame22_mass (a:=a) (h:=h) (q:=fun s => clip22 R (w s)) ha hw t
  rw [h0] at hm
  have hn : ‖w t‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg hR).mpr fun j => ?_
    unfold R
    rw [← hm,← Real.sqrt_sq (norm_nonneg (w t j))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f:=mass21 (w t)) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have hd := hw t
  rw [clip22_one hn,one_smul] at hd
  exact hd

theorem detune_global22
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (hM : ∀ t, ‖P (path ω (lift b) t)‖ ≤ M) (a : ℕ → ℝ) (h : ℝ) (x : Bank21 2) :
    ∃! u : ℝ → Bank21 2, Physical21 ω a P b (detune22 h) u ∧ u 0 = x := by
  obtain ⟨w,h0,hw⟩ := frame22_all hp ha hM a h x
  let u := fun t => turnBank22 a t (w t)
  have hu : u 0 = x := by
    funext j
    simp only [u,h0,turnBank22,rotateR_zero]
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  have hs : Physical21 ω a P b (detune22 h) u := by
    refine ⟨turnBank22_cont a hc continuous_id,fun t j i => ?_⟩
    have hd : HasDerivAt (fun s => rotateR a (-s) (u s j))
        (rotateR a (-t) (mv (P (path ω (lift b) t)) (u t j) + detune22 h (u t) j)) t := by
      have he : (fun s => rotateR a (-s) (u s j)) = fun s => w s j := by
        funext s
        simp only [u,turnBank22,← rotateR_add,neg_add_cancel,rotateR_zero]
      rw [he]
      exact hasDerivAt_pi.mp (hw t) j
    have hm := unframe a (u:=fun s => u s j)
      (v:=fun s => mv (P (path ω (lift b) s)) (u s j) + detune22 h (u s) j) hd i
    simp only [lp.coeFn_add,Pi.add_apply] at hm
    convert! hm using 1
    abel
  exact ⟨u,⟨hs,hu⟩,fun _ hv => hv.1.detune_unique hs hp (hv.2.trans hu.symm)⟩

/-- All states and all scalar detunings, without KAM smallness. -/
theorem detune_global_wiener22 {ρ : ℝ} {F : MatrixData d} (hr : 0 < ρ)
    (hf : Wiener ρ F) (ha : Anti F) (ω b : Frequency d) (a : ℕ → ℝ)
    (h : ℝ) (x : Bank21 2) :
    ∃! u : ℝ → Bank21 2, Physical21 ω a (synth F) b (detune22 h) u ∧ u 0 = x := by
  obtain ⟨hp,hs⟩ := field22_data hr hf ha ω b
  exact detune_global22 hp hs
    (fun t => hf.norm_synth (path_mem ((real_lift b).mem hr) ω t)) a h x

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Energy -/
section

/-! Hamiltonian for the fixed quartic plus the bounded spectral shift. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

def detuneEnergy22 (h : ℝ) (x : Bank21 2) :=
  rootEnergy21 x + h/2 * (‖x 0‖^2 - ‖x 1‖^2)

theorem grad_symbol22 (h : ℝ) (x : V) : (-Complex.I) • (symbol h • x) = h • x := by
  rw [symbol,smul_smul,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul,
    Complex.coe_smul]
  rfl

theorem hasFDerivAt_detuneEnergy22 (h : ℝ) (x : Bank21 2) :
    HasFDerivAt (detuneEnergy22 h) (pairing21 ((-Complex.I) • detune22 h x)) x := by
  have hs (j : Fin 2) : HasFDerivAt (fun y : Bank21 2 => ‖y j‖^2)
      ((2:ℝ) • (innerSL ℝ (x j)).comp (ContinuousLinearMap.proj j)) x := by
    convert! ((ContinuousLinearMap.proj j : Bank21 2 →L[ℝ] V).hasFDerivAt
      (x := x)).norm_sq using 1
    ext v
    change (2:ℝ) • ⟪x j,v j⟫_ℝ = (2:ℕ) • ⟪x j,v j⟫_ℝ
    rw [smul_eq_mul,two_smul,two_mul]
  have hd := (hasFDerivAt_coupledEnergy21 matrix21_symm x).add
    (((hs 0).sub (hs 1)).const_mul (h/2))
  convert! hd using 1
  ext v
  simp only [pairing21_apply,root21,Fin.sum_univ_two,Pi.smul_apply,detune22,Pi.add_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,smul_add,smul_neg,grad_symbol22,
    real_inner_smul_left,inner_add_left,inner_neg_left,add_apply,smul_apply,smul_eq_mul,
    sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,innerSL_apply_apply]
  ring

theorem hamilton22 (h : ℝ) (x v : Bank21 2) :
    fderiv ℝ (detuneEnergy22 h) x v = ∑ j, ⟪(-Complex.I) • detune22 h x j,v j⟫_ℝ := by
  rw [(hasFDerivAt_detuneEnergy22 h x).fderiv,pairing21_apply]
  rfl

theorem detuneEnergy22_diff (h : ℝ) : Differentiable ℝ (detuneEnergy22 h) :=
  fun x => (hasFDerivAt_detuneEnergy22 h x).differentiableAt

theorem real_complex22 (x y : V) : ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  exact (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜:=ℂ) x y).symm

private theorem skew_pair22 {B : HS} (hb : ∀ i j, star (B (j,i)) = -B (i,j)) (x : V) :
    ⟪x,mv B x⟫_ℝ = 0 := by
  have he : ⟪mv B x,x⟫_ℝ = -⟪x,mv B x⟫_ℝ := by
    rw [real_complex22,real_complex22,mv_skew_inner hb,Complex.neg_re]
  rw [real_inner_comm] at he
  linarith

private theorem grad_half22 (x : V) :
    (-Complex.I) • ((2:ℂ)⁻¹ • x) = (2:ℝ)⁻¹ • ((-Complex.I) • x) := by
  have he : (2:ℂ)⁻¹ = ((2:ℝ)⁻¹ : ℝ) := by simp
  rw [smul_comm (-Complex.I) ((2:ℂ)⁻¹),he,Complex.coe_smul]
  rfl

theorem skew_energy22 {B : HS} (hb : ∀ i j, star (B (j,i)) = -B (i,j))
    (h : ℝ) (x : Bank21 2) :
    pairing21 ((-Complex.I) • detune22 h x) (fun j => mv B (x j)) = 0 := by
  have ha := skew_pair22 hb (x 0+x 1)
  simp only [map_add,inner_add_right,inner_add_left,skew_pair22 hb,add_zero,zero_add] at ha
  simp only [pairing21_apply,Fin.sum_univ_two,Pi.smul_apply,detune22,Pi.add_apply,
    coupled21,Matrix.cons_val_zero,Matrix.cons_val_one,smul_add,smul_neg,grad_symbol22,
    grad_half22,smul_sub,grad_spin21,real_inner_smul_left,inner_add_left,inner_neg_left,
    inner_sub_left,skew_pair22 hb]
  rw [show ⟪x 1,mv B (x 0)⟫_ℝ = -⟪x 0,mv B (x 1)⟫_ℝ by linarith only [ha]]
  ring

theorem skew_self22 (x : V) : ⟪(-Complex.I) • x,x⟫_ℝ = 0 := by
  rw [real_complex22,inner_smul_left,inner_self_eq_norm_sq_to_K]
  simp [pow_two]

theorem detune_field22 {B : HS} (hb : ∀ i j, star (B (j,i)) = -B (i,j))
    (h : ℝ) (x : Bank21 2) :
    pairing21 ((-Complex.I) • detune22 h x) (fun j => mv B (x j) + detune22 h x j) = 0 := by
  change pairing21 _ ((fun j => mv B (x j)) + detune22 h x) = 0
  rw [map_add,skew_energy22 hb,zero_add,pairing21_apply]
  simp only [Pi.smul_apply,skew_self22,Finset.sum_const_zero]


end KAMDrift.MatrixNF

end
end

/- KAMDetune.Conserve -/
section

/-! Conservation of the detuning energy under the common skew drive.
The diagonal generator is removed before differentiating the energy in norm. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {u : ℝ → Bank21 2} {h : ℝ}

theorem mass_map22 (L : V ≃ₗᵢ[ℂ] V) (x : Bank21 2) :
    mass21 (merge21 (fun j => L (x j))) = mass21 (merge21 x) := by
  funext j
  fin_cases j
  · change ‖L (x 0) + L (x 1)‖^2 = ‖x 0 + x 1‖^2
    rw [← map_add,L.norm_map]
  · change ‖L (x 0) - L (x 1)‖^2 = ‖x 0 - x 1‖^2
    rw [← map_sub,L.norm_map]

theorem detune_map22 (L : V ≃ₗᵢ[ℂ] V) (h : ℝ) (x : Bank21 2) (j : Fin 2) :
    detune22 h (fun k => L (x k)) j = L (detune22 h x j) := by
  have he : ∀ i, spin21 root21 (merge21 (fun k => L (x k))) i =
      L (spin21 root21 (merge21 x) i) := by
    intro i
    rw [spin21,mass_map22,spin21,map_smul]
    fin_cases i
    · change _ • (L (x 0) + L (x 1)) = _ • L (x 0 + x 1)
      rw [map_add]
    · change _ • (L (x 0) - L (x 1)) = _ • L (x 0 - x 1)
      rw [map_sub]
  unfold merge21 at he
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> simp only [detune22,coupled21,Pi.add_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,he,map_smul,map_sub,map_neg,map_add]

theorem detuneEnergy22_map (L : V ≃ₗᵢ[ℂ] V) (h : ℝ) (x : Bank21 2) :
    detuneEnergy22 h (fun k => L (x k)) = detuneEnergy22 h x := by
  have he := mass_map22 L x
  unfold merge21 at he
  simp only [detuneEnergy22,rootEnergy21,coupledEnergy21,energy21,he,L.norm_map]

theorem detune_pairing22_map (L : V ≃ₗᵢ[ℂ] V) (h : ℝ) (x y : Bank21 2) :
    pairing21 ((-Complex.I) • detune22 h (fun k => L (x k))) (fun k => L (y k)) =
      pairing21 ((-Complex.I) • detune22 h x) y := by
  rw [pairing21_apply,pairing21_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply,Pi.smul_apply,detune_map22,← map_smul,
    real_complex22,real_complex22,L.inner_map_map]

theorem Physical21.detune_energy (hu : Physical21 ω a P b (detune22 h) u)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (t : ℝ) : detuneEnergy22 h (u t) = detuneEnergy22 h (u 0) := by
  have hd (s : ℝ) : HasDerivAt (fun r => detuneEnergy22 h (u r)) 0 s := by
    have he := hu.frame22 hp (detune22_contDiff h).continuous s
    simp only [frameField22,turnBank22_inv] at he
    have hf := (hasFDerivAt_detuneEnergy22 h _).comp_hasDerivAt s he
    have hm (r : ℝ) (x : Bank21 2) : detuneEnergy22 h (turnBank22 a r x) =
        detuneEnergy22 h x := detuneEnergy22_map (freeUnitary a r) h x
    have hg (x y : Bank21 2) :
        pairing21 ((-Complex.I) • detune22 h (turnBank22 a (-s) x)) (turnBank22 a (-s) y) =
          pairing21 ((-Complex.I) • detune22 h x) y :=
      detune_pairing22_map (freeUnitary a (-s)) h x y
    simpa only [Function.comp_def,hm,hg,detune_field22 (ha s)] using hf
  exact is_const_of_deriv_eq_zero (f := fun r => detuneEnergy22 h (u r))
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0


end KAMDrift.MatrixNF

end
end
