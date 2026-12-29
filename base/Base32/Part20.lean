import Base32.Part19

/- KAMDetune.Barrier -/
section

/-! A strictly positive all-time lower bound for the initially occupied
channel. No smallness is used for the opposing linear shifts. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {u : ℝ → Bank21 2} {h : ℝ}

theorem detuneEnergy22_formula (h : ℝ) (x : Bank21 2) :
    let s := ‖x 0‖^2 + ‖x 1‖^2
    let c := ⟪x 0,x 1⟫_ℝ
    detuneEnergy22 h x = (6 + Real.sqrt 2) / 8 * s^2 + h/2 * s +
      ((2 + Real.sqrt 2) / 2 * c - Real.sqrt 2 / 2 * s) * c - h * ‖x 1‖^2 := by
  intro s c
  unfold s c
  norm_num [detuneEnergy22,rootEnergy21,coupledEnergy21,energy21,Fin.sum_univ_two,
    mass21,matrix21,norm_add_sq_real,norm_sub_sq_real]
  ring

theorem Physical21.detune_balance (hu : Physical21 ω a P b (detune22 h) u)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    {x : V} (h0 : u 0 = ![x,0]) (t : ℝ) :
    let c := ⟪u t 0,u t 1⟫_ℝ
    h * ‖u t 1‖^2 = ((2 + Real.sqrt 2)/2 * c - Real.sqrt 2/2 * ‖x‖^2) * c := by
  have hm := hu.detune_mass hp ha t
  have he := hu.detune_energy hp ha t
  simp only [h0,Fin.sum_univ_two,mass21,Matrix.cons_val_zero,Matrix.cons_val_one,
    norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hm
  simp only [h0,detuneEnergy22_formula,hm,Matrix.cons_val_zero,Matrix.cons_val_one,
    norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,inner_zero_right,mul_zero,sub_zero] at he
  intro c
  unfold c
  linarith only [he]

private theorem scalar_barrier22 {m n s c : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hs : s = m+n) (hc : c^2 ≤ m*n)
    (he : h*n = ((2 + Real.sqrt 2)/2 * c - Real.sqrt 2/2 * s) * c) :
    h^2 * s ≤ (h^2 + 4*s^2) * m := by
  have hsp := hs.symm ▸ add_nonneg hm hn
  have hca : |c| ≤ s/2 := by
    nlinarith only [show (0:ℝ) ≤ s by linarith only [hs,hm,hn],hc,sq_abs c,
      show 4*m*n ≤ s^2 by rw [hs]; nlinarith only [sq_nonneg (m-n)]]
  have sqrtup : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hb : |(2 + Real.sqrt 2)/2 * c - Real.sqrt 2/2 * s| ≤ 2*s := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2+Real.sqrt 2)/2),
      abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 2/2),abs_of_nonneg hsp]
    exact (add_le_add (mul_le_mul (by linarith only [sqrtup] :
        (2 + Real.sqrt 2)/2 ≤ 2) hca (abs_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_right (by linarith only [sqrtup] : Real.sqrt 2/2 ≤ 1) hsp)).trans_eq
        (by ring)
  have he' := congrArg (fun x : ℝ => x^2) he
  simp only [mul_pow] at he'
  have hb' := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow,show (2:ℝ)^2 = 4 by norm_num] at hb'
  have e : h^2*n ≤ 4*s^2*m := by
    rcases hn.eq_or_lt with h0|hn'
    · rw [← h0,mul_zero]
      positivity
    apply le_of_mul_le_mul_right _ hn'
    rw [mul_assoc,← sq,he',mul_assoc]
    exact mul_le_mul hb' hc (sq_nonneg _) (by positivity)
  rw [hs] at *
  linarith only [e]


theorem Physical21.detune_residual (hu : Physical21 ω a P b (detune22 h) u)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    {x : V} (h0 : u 0 = ![x,0]) (t : ℝ) :
    h^2 * ‖x‖^2 ≤ (h^2 + 4*(‖x‖^2)^2) * ‖u t 0‖^2 := by
  have hm := hu.detune_mass hp ha t
  simp only [h0,Fin.sum_univ_two,mass21,Matrix.cons_val_zero,Matrix.cons_val_one,
    norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at hm
  have hc := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (u t 0) (u t 1)) 2
  rw [sq_abs,mul_pow] at hc
  exact scalar_barrier22 (sq_nonneg _) (sq_nonneg _) hm.symm hc (hu.detune_balance hp ha h0 t)

theorem Physical21.no_transfer (hu : Physical21 ω a P b (detune22 h) u)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    {x : V} (h0 : u 0 = ![x,0]) (hx : x ≠ 0) (hh : h ≠ 0) (t : ℝ) :
    0 < h^2 * ‖x‖^2 / (h^2 + 4*(‖x‖^2)^2) ∧
      h^2 * ‖x‖^2 / (h^2 + 4*(‖x‖^2)^2) ≤ ‖u t 0‖^2 ∧ u t 0 ≠ 0 := by
  have hs : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have e := hu.detune_residual hp ha h0 t
  refine ⟨by positivity,(div_le_iff₀' (by positivity)).mpr e,fun hz => ?_⟩
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at e
  exact (not_le.mpr (by positivity : 0 < h^2 * ‖x‖^2)) e

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Passage -/
section

/-! Uniform near-transfer at the unmodified exchange time. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {u : ℝ → Bank21 2} {h C : ℝ}
theorem norm_seg22 (w : ℝ → V) (b : ℝ → ℝ)
    (h : ∀ t, HasDerivAt (fun s => ‖w s‖ ^ 2) (2 * b t) t)
    (hc : 0 ≤ C) (s t : ℝ) (hst : s ≤ t) (hb : ∀ x ∈ Set.Icc s t, |b x| ≤ ‖w x‖ * C) :
    ‖w t‖ ≤ ‖w s‖ + C * |t-s| := by
  have H (ε : ℝ) (hε : 0 < ε) : ‖w t‖ ≤ ‖w s‖ + C * |t-s| + ε := by
    let f : ℝ → ℝ := fun x => Real.sqrt (‖w x‖^2 + ε^2)
    have hf (x : ℝ) : 0 < f x := by unfold f; positivity
    have hn (x : ℝ) : ‖w x‖ ≤ f x := by
      unfold f
      exact (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr (by nlinarith [sq_nonneg ε])
    have hd (x : ℝ) : HasDerivAt f (2 * b x / (2 * f x)) x := by
      exact ((h x).add_const (ε^2)).sqrt (by positivity)
    have bound (x : ℝ) (hx : x ∈ Set.Icc s t) : ‖deriv f x‖ ≤ C := by
      rw [(hd x).deriv,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos
        (show (0:ℝ)<2 by norm_num),abs_of_pos (mul_pos zero_lt_two (hf x))]
      apply (div_le_iff₀ (mul_pos zero_lt_two (hf x))).mpr
      linarith only [hb x hx,mul_le_mul_of_nonneg_right (hn x) hc]
    have hm := (convex_Icc s t).norm_image_sub_le_of_norm_deriv_le
        (fun x _ => (hd x).differentiableAt) bound (Set.left_mem_Icc.mpr hst) (Set.right_mem_Icc.mpr hst)
    rw [Real.norm_eq_abs,Real.norm_eq_abs] at hm
    have hu : f s ≤ ‖w s‖ + ε := by
      apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
      nlinarith [mul_nonneg (norm_nonneg (w s)) hε.le]
    linarith only [hn t,hu,(le_abs_self _).trans hm]
  by_contra! h'
  linarith only [h',H ((‖w t‖-(‖w s‖+C*|t-s|))/2) (by linarith only [h'])]


theorem cross22_cont (h : ℝ) : Continuous (cross22 h) := by
  have he : cross22 h = merge21 ∘ detune22 h ∘ split21 := by
    funext x
    simp [merge_detune22,merge21_split21]
  rw [he]
  exact continuous_merge21.comp ((detune22_contDiff h).continuous.comp continuous_split21)

theorem phase_sq22 {s : ℝ} {v : ℝ → V} {Q : HS} {f : ℝ} {E : V}
    (hQ : ∀ i j, star (Q (j,i)) = -Q (i,j))
    (hd : HasDerivAt (fun t => rotateR a (-t) (v t))
      (rotateR a (-s) (mv Q (v s) + (symbol f • v s + E))) s) :
    HasDerivAt (fun t => ‖v t‖^2) (2*(⟪v s,E⟫_ℂ).re) s := by
  have hi (x y : V) : ⟪rotateR a (-s) x,rotateR a (-s) y⟫_ℂ = ⟪x,y⟫_ℂ :=
    (freeUnitary a (-s)).inner_map_map x y
  have hh := hd.norm_sq
  simp only [norm_rotateR,realInner_eq_re20,hi,inner_add_right,Complex.add_re] at hh
  have h1 : (⟪v s,mv Q (v s)⟫_ℂ).re = 0 := by
    have he : (⟪v s,mv Q (v s)⟫_ℂ).re = (⟪mv Q (v s),v s⟫_ℂ).re :=
      inner_re_symm (𝕜:=ℂ) (v s) (mv Q (v s))
    rw [mv_skew_inner hQ,Complex.neg_re] at he
    linarith only [he]
  have h2 : (⟪v s,symbol f • v s⟫_ℂ).re = 0 := by
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [symbol,Complex.mul_re,pow_two]
  rw [h1,h2,zero_add,zero_add] at hh
  exact hh

theorem Physical21.mass_gap22 (hu : Physical21 ω a P b (detune22 h) u)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    {x : V} (h0 : u 0 = ![x,0]) (t : ℝ) :
    |mass21 (merge21 (u t)) 0 - ‖x‖^2| ≤ 2 * |h| * ‖x‖^2 * |t| := by
  let y := fun s => merge21 (u s)
  let f := fun s => ‖y s 0‖^2
  have hd (s : ℝ) : HasDerivAt f (2*(⟪y s 0,symbol h • y s 1⟫_ℂ).re) s :=
    phase_sq22 (v:=fun t => y t 0) (a:=a) (f:=root21 (mass21 (y s)) 0) (ha s)
      (hu.merge_detuned.axis22 hp (cross22_cont h) s 0)
  have hb (s : ℝ) : ‖deriv f s‖ ≤ 2 * |h| * ‖x‖^2 := by
    have hm : ‖y s 0‖^2 + ‖y s 1‖^2 = 2 * ‖x‖^2 := by
      have he := merge21_mass (u s)
      rw [hu.detune_mass hp ha s,h0] at he
      simpa [y,Fin.sum_univ_two,mass21] using he
    rw [(hd s).deriv,Real.norm_eq_abs,abs_mul,abs_of_pos zero_lt_two]
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
      (norm_inner_le_norm _ _)) zero_le_two).trans ?_
    rw [norm_smul,norm_symbol]
    have he : ‖y s 0‖ * ‖y s 1‖ ≤ ‖x‖^2 := by
      nlinarith only [hm,sq_nonneg (‖y s 0‖ - ‖y s 1‖)]
    linarith only [mul_le_mul_of_nonneg_left he (abs_nonneg h)]
  have hm := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s).differentiableAt) (fun s _ => hb s) (Set.mem_univ 0) (Set.mem_univ t)
  have he : f 0 = ‖x‖^2 := by simp [f,y,h0,merge21]
  rw [he,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at hm
  exact hm

def phase22 (D t : ℝ) := Complex.exp (symbol (D*t))

def defect22 (h D t : ℝ) (v : Bank21 2) : V :=
  symbol h • (v 0 - phase22 D t • v 1) +
    symbol (gap21 (mass21 v)-D) • (phase22 D t • v 0)

theorem Physical21.phase_error22 (hu : Physical21 ω a P b (detune22 h) u)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (D t : ℝ) :
    let y := fun s => merge21 (u s)
    let w := fun s => y s 1 - phase22 D s • y s 0
    HasDerivAt (fun s => ‖w s‖^2) (2*(⟪w t,defect22 h D t (y t)⟫_ℂ).re) t := by
  intro y w
  refine phase_sq22 (a:=a) (f:=root21 (mass21 (y t)) 1) (ha t) ?_
  have ed := hu.merge_detuned.axis22 hp (cross22_cont h) t
  have hc := (ed 1).sub ((phase_deriv20 D t).smul (ed 0))
  have hm (s : ℝ) : rotateR a (-s) (w s) =
      rotateR a (-s) (merge21 (u s) 1) - Complex.exp (symbol (D*s)) •
      rotateR a (-s) (merge21 (u s) 0) := by
    unfold w
    rw [rotateR_sub]
    congr 1
    exact (map_smul (freeUnitary a (-s)) (phase22 D s) (y s 0))
  simp only [hm]
  convert! hc using 1
  apply lp.ext
  funext i
  simp only [w,y,defect22,phase22,gap21,cross22,spin21,Matrix.cons_val_zero,Matrix.cons_val_one,
    rotateR_apply,map_sub,map_smul,lp.coeFn_add,lp.coeFn_sub,lp.coeFn_smul,
    Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,symbol,Complex.ofReal_sub]
  ring

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Near -/
section

/-! A matching quadratic upper bound on the smallest attainable mass:
it already holds at the exchange time of the unshifted equation. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {u : ℝ → Bank21 2} {h : ℝ}

def phaseLimit22 : ℝ := Real.pi / Real.sqrt 2
def residualFactor22 : ℝ := (1 + (2+Real.sqrt 2)*2*phaseLimit22) * phaseLimit22

theorem detune22_error_bound {R t : ℝ} (hr : 0 ≤ R) (v : Bank21 2)
    (hm : ‖v 0‖^2 + ‖v 1‖^2 = 2 * R^2)
    (he : |‖v 0‖^2 - R^2| ≤ 2 * |h| * phaseLimit22) :
    ‖defect22 h (Real.sqrt 2 * R^2) t v‖ ≤
      2 * (1 + (2+Real.sqrt 2)*2*phaseLimit22) * |h| * R := by
  have hs : ‖v 0‖ + ‖v 1‖ ≤ 2 * R := by
    nlinarith only [hr,hm,sq_nonneg (‖v 0‖ - ‖v 1‖),norm_nonneg (v 0),norm_nonneg (v 1)]
  have hv : ‖v 0‖ ≤ 2 * R := (le_add_of_nonneg_right (norm_nonneg (v 1))).trans hs
  have hD : gap21 (mass21 v) - Real.sqrt 2 * R^2 =
      -(2+Real.sqrt 2)*(‖v 0‖^2 - R^2) := by
    rw [gap21_eq]
    simp only [mass21]
    rw [show ‖v 1‖^2 = 2 * R^2 - ‖v 0‖^2 by linarith only [hm]]
    ring
  unfold defect22 phase22
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,norm_symbol,norm_symbol,hD,abs_mul,abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ 2+Real.sqrt 2),spin19_norm]
  have h1 := norm_sub_le (v 0) (Complex.exp (symbol (Real.sqrt 2 * R^2*t)) • v 1)
  rw [spin19_norm] at h1
  have hφ : 0 ≤ phaseLimit22 := by unfold phaseLimit22; positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left (h1.trans hs) (abs_nonneg h))
    (mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hv (norm_nonneg _)
      (by positivity))).trans_eq ?_
  ring

theorem Physical21.detune_upper (hu : Physical21 ω a P b (detune22 h) u)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    {x : V} (h0 : u 0 = ![x,0]) (hx : x ≠ 0) :
    ‖u (beatTime21 (‖x‖^2)) 0‖^2 ≤ residualFactor22^2 * h^2 / ‖x‖^2 := by
  let y := fun s => merge21 (u s)
  let T := beatTime21 (‖x‖^2)
  let D := Real.sqrt 2 * ‖x‖^2
  let w := fun s => y s 1 - phase22 D s • y s 0
  let L := 1 + (2+Real.sqrt 2)*2*phaseLimit22
  have hx' := norm_pos_iff.mpr hx
  have hp' : 0 < phaseLimit22 := by unfold phaseLimit22; positivity
  have ht : 0 < T := beatTime21_pos (by positivity)
  have hT : ‖x‖^2*T = phaseLimit22 := by
    unfold T beatTime21 phaseLimit22
    field_simp
  have hb (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      |(⟪w s,defect22 h D s (y s)⟫_ℂ).re| ≤ ‖w s‖ * (2 * L * |h| * ‖x‖) := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    refine detune22_error_bound (norm_nonneg x) (y s) ?_ ?_
    · have he := merge21_mass (u s)
      rw [hu.detune_mass hp ha s,h0] at he
      simpa [y,Fin.sum_univ_two,mass21] using he
    · refine (hu.mass_gap22 hp ha h0 s).trans ?_
      rw [abs_of_nonneg hs.1,mul_assoc,← hT]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs.2 (sq_nonneg _))
        (by positivity)
  have hL : 0 ≤ L := by unfold L; positivity
  have hg := norm_seg22 w (fun s => (⟪w s,defect22 h D s (y s)⟫_ℂ).re)
    (hu.phase_error22 hp ha D) (by positivity : 0 ≤ 2 * L * |h| * ‖x‖) 0 T ht.le hb
  have e0 : w 0 = 0 := by simp [w,y,h0,merge21,phase22,symbol]
  have eπ : phase22 D T = -1 := by
    have hpπ : D*T = Real.pi := mul_div_cancel₀ _ (by unfold D; positivity)
    rw [phase22,hpπ,symbol,mul_comm,Complex.exp_pi_mul_I]
  have eT : w T = (2:ℂ) • u T 0 := by
    change (u T 0-u T 1) - phase22 D T • (u T 0+u T 1) = _
    rw [eπ,neg_one_smul,sub_neg_eq_add,two_smul]
    abel
  rw [e0,norm_zero,zero_add,eT,norm_smul,Complex.norm_two,sub_zero,abs_of_pos ht] at hg
  have he : ‖u T 0‖ * ‖x‖ ≤ residualFactor22 * |h| := by
    have he' := mul_le_mul_of_nonneg_right hg hx'.le
    change _ ≤ L * phaseLimit22 * |h|
    rw [← hT]
    linarith only [he']
  have hpow := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,mul_pow,sq_abs] at hpow
  exact (le_div_iff₀ (by positivity)).mpr hpow

/-- The least possible residual over the whole real time axis is of
quadratic order in detuning. No assertion of an attained infimum is used. -/
theorem Physical21.detune_floor (hu : Physical21 ω a P b (detune22 h) u)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    {x : V} (h0 : u 0 = ![x,0]) (hx : x ≠ 0) (hh : |h| ≤ ‖x‖^2) :
    h^2 / (5 * ‖x‖^2) ≤ (⨅ t : ℝ, ‖u t 0‖^2) ∧
      (⨅ t : ℝ, ‖u t 0‖^2) ≤ residualFactor22^2 * h^2 / ‖x‖^2 := by
  have hpos := norm_pos_iff.mpr hx
  have hl (t : ℝ) : h^2 / (5 * ‖x‖^2) ≤ ‖u t 0‖^2 := by
    have hw := pow_le_pow_left₀ (abs_nonneg h) hh 2
    rw [sq_abs] at hw
    apply (div_le_iff₀ (by positivity)).mpr
    apply le_of_mul_le_mul_right _ (show 0 < ‖x‖^2 by positivity)
    refine (hu.detune_residual hp ha h0 t).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg (‖u t 0‖))]
  have hb : BddBelow (Set.range (fun t : ℝ => ‖u t 0‖^2)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,rfl⟩
    exact sq_nonneg _
  exact ⟨le_ciInf hl,(ciInf_le hb _).trans (hu.detune_upper hp ha h0 hx)⟩

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Drive -/
section

/-! Uniform Lipschitz control of the forcing in the initial external angles.
The translation by time times frequency cancels in the difference. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ}

theorem drive22_lip {ρ : ℝ} {F : MatrixData d} (hr : 0 < ρ) (hw : Wiener ρ F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ω b b' : Frequency d) (t : ℝ),
      ‖synth F (path ω (lift b) t) - synth F (path ω (lift b') t)‖ ≤ K * ‖b-b'‖ := by
  have hs := half_pos hr
  have ht : 0 < ρ - ρ/2 := by linarith only [hr]
  have hk := mul_nonneg (loss_pos zero_lt_one hs).le (nonneg_size ρ F)
  refine ⟨_,hk,fun ω b b' t => ?_⟩
  have hm (x : Frequency d) := path_mem ((real_lift x).mem ht) ω t
  refine (hw.spatial hs _ (hm b) _ (hm b')).trans (mul_le_mul_of_nonneg_left ?_ hk)
  rw [path,path,add_sub_add_right_eq_sub]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
  simpa only [lift, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real,
    dist_eq_norm] using dist_le_pi_dist b b' j

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Control -/
section

/-! The total mass bounds each component for all time. Local uniform
bounds in time and radius therefore suffice for joint continuity. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {ρ : ℝ} {F : MatrixData d} {h : ℝ}
variable {U : Frequency d → Bank21 2 → ℝ → Bank21 2}

def radius22 (x : Bank21 2) := Real.sqrt (∑ j, mass21 x j)

theorem radius22_cont : Continuous radius22 := by
  unfold radius22
  simp only [Fin.sum_univ_two,mass21]
  fun_prop

theorem Physical21.radius22_bound {u : ℝ → Bank21 2}
    (hu : Physical21 ω a (synth F) b (detune22 h) u)
    (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F) (t : ℝ) :
    ‖u t‖ ≤ radius22 (u 0) := by
  obtain ⟨hp,hs⟩ := field22_data hr hw ha ω b
  have hm := hu.detune_mass hp hs t
  unfold radius22
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
  rw [← hm,← Real.sqrt_sq (norm_nonneg (u t j))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f:=mass21 (u t)) (fun i _ => sq_nonneg _) (Finset.mem_univ j))

theorem gronwall22_cont (p : Frequency d × ℝ × Bank21 2) (D R L K : ℝ) :
    Continuous (fun q : Frequency d × ℝ × Bank21 2 =>
      gronwallBound ‖q.2.2-p.2.2‖ L (D * ((K * ‖q.1-p.1‖) * R)) 1) := by
  by_cases hL : L = 0
  · simp only [hL,gronwallBound_K0]
    fun_prop
  · simp only [gronwallBound_of_K_ne_0 hL]
    fun_prop

theorem joint22_of_gronwall (hc : ∀ b x, Continuous (U b x))
    (hb : ∀ D R : ℝ, 0 < D → 0 < R → ∃ L K : ℝ, ∀ (b b' : Frequency d)
      (x y : Bank21 2) (t : ℝ), radius22 x ≤ R → radius22 y ≤ R → |t| ≤ D →
      ‖U b x t - U b' y t‖ ≤ gronwallBound ‖x-y‖ L (D * ((K * ‖b-b'‖) * R)) 1) :
    Continuous (fun p : Frequency d × ℝ × Bank21 2 => U p.1 p.2.2 p.2.1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let D := |p.2.1| + 1
  let R := radius22 p.2.2 + 1
  have hD : |p.2.1| < D := lt_add_one _
  have hR : radius22 p.2.2 < R := lt_add_one _
  obtain ⟨L,K,hg⟩ := hb D R ((abs_nonneg _).trans_lt hD)
    ((Real.sqrt_nonneg _).trans_lt hR)
  let W := fun q : Frequency d × ℝ × Bank21 2 =>
    gronwallBound ‖q.2.2-p.2.2‖ L (D * ((K * ‖q.1-p.1‖) * R)) 1
  let A := fun q : Frequency d × ℝ × Bank21 2 =>
    dist (U p.1 p.2.2 q.2.1) (U p.1 p.2.2 p.2.1)
  have he : ∀ᶠ q in 𝓝 p, |q.2.1| < D :=
    ((continuous_snd.fst.abs).continuousAt).eventually (gt_mem_nhds hD)
  have hf : ∀ᶠ q in 𝓝 p, radius22 q.2.2 < R :=
    (radius22_cont.comp continuous_snd.snd).continuousAt.eventually (gt_mem_nhds hR)
  have ha : Continuous A := ((hc _ _).comp continuous_snd.fst).dist continuous_const
  have hw : Continuous W := gronwall22_cont p D R L K
  have hzero : W p + A p = 0 := by simp [W,A,gronwallBound_ε0_δ0]
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g:=fun q => W q + A q) ?_ ?_
  · filter_upwards [he,hf] with q hq hx
    refine (dist_triangle _ (U p.1 p.2.2 q.2.1) _).trans (add_le_add_left ?_ _)
    rw [dist_eq_norm]
    exact hg _ _ _ _ _ hx.le hR.le hq.le
  · have hs : Continuous (fun q => W q + A q) := hw.add ha
    simpa only [ContinuousAt,hzero] using hs.continuousAt (x := p)

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Compare -/
section

/-! Explicit continuous dependence on initial data and the driving path.
A signed time rescaling gives the same bound in both directions. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS} {h : ℝ}

theorem signed_gronwall22 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {w g : ℝ → X} {D L ε τ : ℝ} (hd : ∀ s, HasDerivAt w (g s) s)
    (hb : ∀ s, ‖g s‖ ≤ L*‖w s‖+ε) (ht : |τ| ≤ D) :
    ‖w τ‖ ≤ gronwallBound ‖w 0‖ (D*L) (D*ε) 1 := by
  let f := fun s : ℝ => w (s*τ)
  let f' := fun s : ℝ => τ • g (s*τ)
  have hf (s : ℝ) : HasDerivAt f (f' s) s := by
    have he : HasDerivAt (fun z => z*τ) τ s := by simpa using (hasDerivAt_id' s).mul_const τ
    exact (hd (s*τ)).scomp s he
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have hD : 0 ≤ D := (abs_nonneg _).trans ht
  have ha : ‖f 0‖ ≤ ‖w 0‖ := by simp [f]
  have hbound (s : ℝ) : ‖f' s‖ ≤ D*L*‖f s‖+D*ε := by
    rw [show f' s = τ • g (s*τ) from rfl,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul ht (hb (s*τ)) (norm_nonneg _) hD).trans_eq (by unfold f; ring)
  have hi := norm_le_gronwallBound_of_norm_deriv_right_le
    (hc.continuousOn (s:=Set.Icc 0 1)) (fun s _ => (hf s).hasDerivWithinAt)
      ha (fun s _ => hbound s) 1 (by simp)
  simpa only [f,one_mul,sub_zero] using hi

theorem compare_field22 {X Y : Bank21 2} {B C : HS} {M E R : ℝ}
    (hM : ‖B‖ ≤ M) (hE : ‖B-C‖ ≤ E)
    (hx : ‖X‖ ≤ R) (hy : ‖Y‖ ≤ R) (h : ℝ) :
    ‖(fun j => mv B (X j) + detune22 h X j) -
      (fun j => mv C (Y j) + detune22 h Y j)‖ ≤
      (M+(32*(3+Real.sqrt 2)*R^2+|h|))*‖X-Y‖+E*R := by
  have hm := (norm_nonneg _).trans hM
  have he := (norm_nonneg _).trans hE
  have hr := (norm_nonneg _).trans hy
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply,add_sub_add_comm]
  have h1 : ‖mv B (X j) - mv C (Y j)‖ ≤ M*‖X-Y‖ + E*R := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mv B (Y j)) _).trans ?_
    rw [← map_sub,← sub_apply,← map_sub]
    exact add_le_add ((mv_bound _ _).trans (mul_le_mul hM (norm_le_pi_norm (X-Y) j)
      (norm_nonneg _) hm)) ((mv_bound _ _).trans (mul_le_mul hE
        ((norm_le_pi_norm Y j).trans hy) (norm_nonneg _) he))
  have h2 := (norm_le_pi_norm (detune22 h X - detune22 h Y) j).trans (detune22_bound h hx hy)
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)


theorem Physical21.compare22 {b' : Frequency d} {u v : ℝ → Bank21 2} {D M R E : ℝ} {τ : ℝ}
    (hu : Physical21 ω a P b (detune22 h) u) (hv : Physical21 ω a P b' (detune22 h) v)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (hp' : Continuous (fun t => P (path ω (lift b') t)))
    (hM : ∀ t, ‖P (path ω (lift b) t)‖ ≤ M)
    (hE : ∀ t, ‖P (path ω (lift b) t)-P (path ω (lift b') t)‖ ≤ E)
    (hr : ∀ t, ‖u t‖ ≤ R) (hr' : ∀ t, ‖v t‖ ≤ R) (ht : |τ| ≤ D) :
    ‖u τ - v τ‖ ≤ gronwallBound ‖u 0-v 0‖ (D*(M+(32*(3+Real.sqrt 2)*R^2+|h|))) (D*(E*R)) 1 := by
  let w := fun t => turnBank22 a (-t) (u t) - turnBank22 a (-t) (v t)
  let g := fun (c : Frequency d) (x : ℝ → Bank21 2) (t : ℝ) =>
    turnBank22 a (-t) (fun j => mv (P (path ω (lift c) t)) (x t j) + detune22 h (x t) j)
  have hd (t : ℝ) : HasDerivAt w (g b u t - g b' v t) t := by
    have hn := (detune22_contDiff h).continuous
    have hh := (hu.frame22 hp hn t).sub (hv.frame22 hp' hn t)
    simp only [frameField22,turnBank22_inv] at hh
    exact hh
  have he (s : ℝ) (x y : Bank21 2) :
      ‖turnBank22 a (-s) x - turnBank22 a (-s) y‖ = ‖x-y‖ := by
    rw [← dist_eq_norm,turnBank22_dist,dist_eq_norm]
  have hb (s : ℝ) :
      ‖g b u s - g b' v s‖ ≤ (M+(32*(3+Real.sqrt 2)*R^2+|h|))*‖w s‖ + E*R := by
    unfold g w
    rw [he,he]
    exact compare_field22 (hM s) (hE s) (hr s) (hr' s) h
  simpa only [w,he] using signed_gronwall22 hd hb ht

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Joint -/
section

/-! Joint continuity and a global homeomorphism flow on the actual
external torus, for arbitrary real detuning. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {a : ℕ → ℝ} {ω : Frequency d} {ρ : ℝ} {F : MatrixData d}

theorem joint22 (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F) (h : ℝ)
    {U : Frequency d → Bank21 2 → ℝ → Bank21 2}
    (hsol : ∀ b x, Physical21 ω a (synth F) b (detune22 h) (U b x))
    (h0 : ∀ b x, U b x 0 = x) :
    Continuous (fun p : Frequency d × ℝ × Bank21 2 => U p.1 p.2.2 p.2.1) := by
  obtain ⟨K,_,hK⟩ := drive22_lip hr hw
  refine joint22_of_gronwall (fun b x => (hsol b x).1) ?_
  intro D R _ _
  refine ⟨D*(size ρ F + (32*(3+Real.sqrt 2)*R^2+|h|)),K,?_⟩
  intro b b' x y t hx hy ht
  have hb (c : Frequency d) (z : Bank21 2) (hz : radius22 z ≤ R) (s : ℝ) :
      ‖U c z s‖ ≤ R := by
    have hh := (hsol c z).radius22_bound hr hw ha s
    rw [h0] at hh
    exact hh.trans hz
  have hm (s : ℝ) : ‖synth F (path ω (lift b) s)‖ ≤ size ρ F :=
    hw.norm_synth (path_mem ((real_lift b).mem hr) ω s)
  have hc (c : Frequency d) := (field22_data hr hw ha ω c).1
  have he := (hsol b x).compare22 (hsol b' y) (hc b) (hc b') hm
    (hK ω b b') (hb b x hx) (hb b' y hy) ht
  rwa [h0,h0] at he

theorem flow22_of_exists (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F)
    (ω : Frequency d) (a : ℕ → ℝ) (h : ℝ)
    (hex : ∀ b x, ∃ u : ℝ → Bank21 2, Physical21 ω a (synth F) b (detune22 h) u ∧
      u 0 = x) :
    ∃ Φ, Flow21 ω a (synth F) (detune22 h) Φ := by
  choose U hsol h0 using hex
  have huniq (b x u) (hu : Physical21 ω a (synth F) b (detune22 h) u)
      (hinit : u 0 = x) : u = U b x :=
    hu.detune_unique (hsol b x) (field22_data hr hw ha ω b).1
      (hinit.trans (h0 b x).symm)
  obtain ⟨Φ,hΦ,_⟩ := quotient_flow21 (joint22 hr hw ha h hsol h0) hsol h0 huniq
  exact ⟨Φ,hΦ⟩

theorem flow22 (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F)
    (ω : Frequency d) (a : ℕ → ℝ) (h : ℝ) :
    ∃ Φ, Flow21 ω a (synth F) (detune22 h) Φ :=
  flow22_of_exists hr hw ha ω a h fun b x => (detune_global_wiener22 hr hw ha ω b a h x).exists

end KAMDrift.MatrixNF

end
end

/- KAMDetune.System -/
section

/-! Global dynamics for all shifts. The single-channel experiment
is not restricted to a spectral mode or to KAM parameters. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c h r : ℝ}
  {v : Fin 2 → V} {A I R ν ξ : Frequency 2}

def Residual22 (h : ℝ) (x : V) (u : ℝ → Bank21 2) : Prop :=
  let s := ‖x‖^2
  (h ≠ 0 → ∀ t : ℝ, 0 < h^2*s/(h^2+4*s^2) ∧
    h^2*s/(h^2+4*s^2) ≤ ‖u t 0‖^2 ∧ u t 0 ≠ 0) ∧
  ‖u (beatTime21 s) 0‖^2 ≤ residualFactor22^2 * h^2 / s ∧
  (|h| ≤ s → h^2/(5*s) ≤ (⨅ t : ℝ, ‖u t 0‖^2) ∧
    (⨅ t : ℝ, ‖u t 0‖^2) ≤ residualFactor22^2 * h^2 / s) ∧
  (u (beatTime21 s) 0 = 0 ↔ h = 0)

structure Dynamics22 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (Ψ : ℝ → Time21 d 2) : Prop where
  flow : ∀ h, Flow21 ω a P (detune22 h) (Ψ h)
  shifted : ∀ h b x, Shifted22 ω a P b h (fun t => (Ψ h t (baseCircle19 b,x)).2)
  conserved : ∀ h t p, (∑ j, mass21 (Ψ h t p).2 j = ∑ j, mass21 p.2 j) ∧
    detuneEnergy22 h (Ψ h t p).2 = detuneEnergy22 h p.2
  residual : ∀ h p (x : V), x ≠ 0 →
    Residual22 h x (fun t => (Ψ h t (p,![x,0])).2)

theorem dynamics22 {F : MatrixData d} (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F)
    (ω : Frequency d) (a : ℕ → ℝ) : ∃ Ψ, Dynamics22 ω a (synth F) Ψ := by
  choose Ψ hΨ using flow22 hr hw ha ω a
  refine ⟨Ψ,hΨ,fun h b x => detune22_iff_shifted.mp ((hΨ h).solves b x),?_,?_⟩
  · rintro h t ⟨p,x⟩
    obtain ⟨b,rfl⟩ := baseCircle19_surj d p
    obtain ⟨hp,hs⟩ := field22_data hr hw ha ω b
    have hu := (hΨ h).solves b x
    simpa only [(hΨ h).zero] using And.intro (hu.detune_mass hp hs t) (hu.detune_energy hp hs t)
  intro h p x hx
  obtain ⟨b,rfl⟩ := baseCircle19_surj d p
  obtain ⟨hp,hs⟩ := field22_data hr hw ha ω b
  have hu := (hΨ h).solves b (![x,0])
  have h0 : (Ψ h 0 (baseCircle19 b,![x,0])).2 = ![x,0] := by rw [(hΨ h).zero]
  have he := hu.detune_upper hp hs h0 hx
  refine ⟨fun hh => hu.no_transfer hp hs h0 hx hh,he,
    fun hh => hu.detune_floor hp hs h0 hx hh,?_⟩
  constructor
  · intro hz
    by_contra hn
    exact (hu.no_transfer hp hs h0 hx hn _).2.2 hz
  intro hz
  subst h
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Bundle -/
section

/-! A single physical flow at each shift carries all selected tori.
The spectral labels and the Diophantine constants do not change with h. -/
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

def Detuned22 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS) (φ : ℕ → ℕ)
    (T : Point d → V →L[ℂ] V) (ρ M γ t : ℝ) (J : Set (Frequency d × Frequency 2)) :=
  ∃ (Ψ : ℝ → Time21 d 2) (ξ : Site22 → Frequency 2),
    Dynamics22 ω a P Ψ ∧ Simul22 ω ξ γ t ∧
    ∀ i : Site22, Function.Injective (φ ∘ i) →
      ∃ (v : Fin 2 → V) (δ : ℝ), Selected20 ω a P T i ρ M v (ξ i) ∧
        Continuation22 ω a P (ξ i) ρ (shell22 T v) ∧
        IsClosedEmbedding (graph22 (shell22 T v)) ∧
        (∀ z ∈ plate22, Torus21 (Ψ z.2) ω (ξ i + root21 z.1) ρ (shell22 T v z)) ∧
        0 < δ ∧ δ ≤ γ ∧ ∀ I, (ω,I) ∈ J →
          Free18 (Fin.append (ξ i + root21 I) ω) δ (t+1)

def Bundle22 (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ) (φ : ℕ → ℕ)
    (F : Frequency d → MatrixData d) (G : Frequency d → Point d → V →L[ℂ] V)
    (ρ M γ t ε : ℝ) :=
  ∃ J K, Region21 S ε J K ∧
    ∀ ω ∈ S, Detuned22 ω (A ω ∘ φ) (synth (F ω)) φ (G ω) (ρ/2) M γ t J

theorem Atlas20.bundle22 (H : Atlas20 S A φ F D G Q ρ γ τ M b c L s)
    (hr : 0 < ρ) (hf : ∀ x ∈ S, Wiener ρ (F x) ∧ Anti (F x))
    (ht : 2+(d:ℝ) < t) (hst : s ≤ t) (he : 0 < ε) (he' : ε < 1) :
    Bundle22 S A φ F G ρ M γ t ε := by
  obtain ⟨J,K,hJ,hf'⟩ := H.detune ht hst he he'
  refine ⟨J,K,hJ,fun x hx => ?_⟩
  obtain ⟨ξ,hs,hm⟩ := hf' x hx
  obtain ⟨hw,ha⟩ := hf x hx
  obtain ⟨Ψ,hΨ⟩ := dynamics22 hr hw ha x (A x ∘ φ)
  refine ⟨Ψ,ξ,hΨ,hs,fun i hi => ?_⟩
  obtain ⟨v,δ,hv,hZ,hd,hg,hF⟩ := hm i hi
  exact ⟨v,δ,hv,hZ,(H.base.family.flow x hx).graph_embedding hZ,
    fun z hz => (hZ.tori z hz).of_flow (hΨ.flow z.2),hd,hg,hF⟩

variable {R₀ : ℝ} {Ω : Set (Frequency (d+1))} {A₀ : Frequency (d+1) → ℕ → ℝ}
  {F₀ : Frequency (d+1) → MatrixData (d+1)}

theorem detuned_kam22 (hD : 0 ≤ R₀) (ht : (d:ℝ)+2 < s) (hτ : 13*s ≤ τ)
    (hg : 0 < γ) (hγ : γ ≤ 1/5)
    (hc : IsCompact Ω) (hb : ∀ x ∈ Ω, ∀ j, |x j| ≤ R₀)
    (hv : ENNReal.ofReal (80*pairCost d R₀ s * γ) < volume Ω)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ τ * γ^2)
    (h : Seed19 Ω A₀ F₀ ρ M (γ^2/1024)) (φ : ℕ → ℕ) :
    ∃ S, Large Ω S (80*pairCost d R₀ s * γ) ∧
      ∃ G, ∀ ε : ℝ, 0 < ε → ε < 1 → Bundle22 S A₀ φ F₀ G ρ M γ (s+1) ε := by
  obtain ⟨S,hS,B,T,Q,H,_⟩ := twisted_kam20 hD ht hτ hg hγ hc hb hv hr hm hs h φ
  refine ⟨S,hS,T,fun _ he he' => H.bundle22 hr ?_ (by push_cast; linarith)
    (by linarith) he he'⟩
  intro x hx
  have hw := h.input x (hS.sub hx)
  exact ⟨hw.1,hw.2.1⟩

end KAMDrift.MatrixNF

end
end

/- KAMDetune.Example -/
section

/-! A fixed infinite-rank example. We explicitly instantiate the
distinct-level requirement to rule out a vacuous family. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
open scoped InnerProductSpace

def Witness22 (ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) :=
  ∃ (Ψ : ℝ → Time21 2 2) (ν : Frequency 2) (δ u : ℝ) (Z : Chart22 2),
    Dynamics22 ω sizes20 drive20 Ψ ∧ (ω,u) ∈ K ∧ 0 < δ ∧
    Free18 (Fin.append ν ω) δ 6 ∧
    ∀ h : ℝ, |h| ≤ 1/64 →
      Torus21 (Ψ h) ω ν (1/2) (Z (same21 u,h)) ∧
      ∀ t p q,
        ‖(Ψ h t (p,Z (same21 u,h) p q)).2 - (Ψ 0 t (p,Z (same21 u,0) p q)).2‖ ≤ 16*|h|

theorem witness22 {S : Set (Frequency 2)} {ω : Frequency 2}
    {J : Set (Frequency 2 × Frequency 2)} {K : Set (Frequency 2 × ℝ)}
    {T : Point 2 → V →L[ℂ] V}
    (hR : Region21 S (1/100) J K) (hw : ω ∈ S)
    (H : Detuned22 ω sizes20 drive20 repeats18 T (1/2) (mass 1 amplitude20)
      (maxGamma 4) 5 J) : Witness22 ω K := by
  obtain ⟨u,hu⟩ := hR.line_nonempty (by norm_num) hw
  obtain ⟨Ψ,ξ,hΨ,_,hi⟩ := H
  obtain ⟨v,δ,_,hc,_,ht,hd,_,hf⟩ := hi (sites19 2) (sites19_inj 2)
  have hj := hR.includes _ hu
  let I := same21 u
  have hI : I ∈ cube20 2 := (hR.square hj).2
  refine ⟨Ψ,ξ (sites19 2) + root21 I,δ,u,shell22 T v,hΨ,hu,hd,?_,?_⟩
  · have hn := hf I hj
    norm_num at hn
    exact hn
  intro h hh
  have ha := ht (I,h) (plate22_pair hI hh)
  have hb := ht (I,0) (plate22_pair hI (by norm_num))
  refine ⟨ha,fun t p q => ?_⟩
  change ‖(Ψ h t (p,shell22 T v (I,h) p q)).2 -
    (Ψ 0 t (p,shell22 T v (I,0) p q)).2‖ ≤ _
  rw [ha.rotate,hb.rotate]
  exact hc.close (I,h) (plate22_pair hI hh) _ _

theorem detuned_example22 :
    0 < amplitude20 ∧
    (∀ i, Set.Infinite {j | sizes20 j = levels20 i}) ∧
    (∀ θ, ¬ Module.Finite ℂ (LinearMap.range (mv (drive20 (lift θ))).toLinearMap)) ∧
    (∀ h, Differentiable ℝ (detuneEnergy22 h)) ∧
    (∀ h x v, fderiv ℝ (detuneEnergy22 h) x v =
      ∑ j, ⟪(-Complex.I) • detune22 h x j,v j⟫_ℝ) ∧
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    (∀ ω ∈ S, ∀ b : Frequency 2, ∀ T : ℝ, T ≠ 0 →
      ¬ Function.Periodic (fun t : ℝ => drive20 (lift (b+t • ω))) T) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      ∀ ω ∈ S, Detuned22 ω sizes20 drive20 repeats18 (G ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Witness22 ω K := by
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
  obtain ⟨J,K,hJ,hF⟩ := H.bundle22 (t:=5) zero_lt_one (fun _ _ => ⟨hw,ha'⟩)
    (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 1/100) (by norm_num)
  exact ⟨he,hi,hr,detuneEnergy22_diff,hamilton22,S,hS,fun x hx => (haper x hx).2,
    T,J,K,hJ,fun x hx => ⟨hF x hx,witness22 hJ hx (hF x hx)⟩⟩

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMModal.Scalars -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def plate23 : Set (Frequency 2 × Frequency 2) := cube20 2 ×ˢ {h | ‖h‖ ≤ 1/64}

def mixed23 (r A : Frequency 2) : Frequency 2 :=
  ![A 0 + (r 1)^2 * A 1,A 1 + (r 0)^2 * A 0]

structure Fit23 (I h r A : Frequency 2) : Prop where
  turn0 : (gap21 I - h 1*r 1)*r 0 = h 0
  turn1 : (gap21 I - h 0*r 0)*r 1 = h 1
  plus : root21 (mixed23 r A) 0 = root21 I 0 + h 0*r 0
  minus : root21 (mixed23 r A) 1 = root21 I 1 - h 1*r 1
  small : ∀ j, |r j| ≤ 6*‖h‖
  close : ∀ j, |A j - I j| ≤ 128*‖h‖^2
  pos : ∀ j, 0 < A j

end KAMDrift.MatrixNF

end
end

/- KAMModal.Spec -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

def Sym23 (D : V →L[ℂ] V) := ∀ x y, ⟪D x,y⟫_ℂ = ⟪x,D y⟫_ℂ
def Diag23 (D : V →L[ℂ] V) (κ : ℕ → ℝ) := ∀ x k, D x k = (κ k : ℂ) * x k

def modal23 (D : V →L[ℂ] V) (x : Bank21 2) : Bank21 2 :=
  coupled21 root21 x + ![Complex.I • D (x 0), -(Complex.I • D (x 1))]

def shear23 (r : Frequency 2) (x : Bank21 2) : Bank21 2 :=
  ![x 0 + (r 1:ℂ) • x 1, x 1 - (r 0:ℂ) • x 0]

def place23 (r : Frequency 2) (x : Bank21 2) := split21 (shear23 r x)

end KAMDrift.MatrixNF

end
end

/- KAMModal.Energy -/
section

/-! Hamiltonian perturbation by an arbitrary bounded self-adjoint operator.
Only the quadratic part changes. The skew identity concerns total mass. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {D : V →L[ℂ] V}

def modalEnergy23 (D : V →L[ℂ] V) (x : Bank21 2) :=
  rootEnergy21 x + (1/2:ℝ) * (⟪D (x 0),x 0⟫_ℝ - ⟪D (x 1),x 1⟫_ℝ)

theorem Sym23.real (hd : Sym23 D) (x y : V) : ⟪D x,y⟫_ℝ = ⟪x,D y⟫_ℝ := by
  rw [real_complex22,real_complex22,hd]

theorem grad_I23 (x : V) : (-Complex.I) • (Complex.I • x) = x := by
  rw [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]

theorem hasFDerivAt_modalEnergy23 (hd : Sym23 D) (x : Bank21 2) :
    HasFDerivAt (modalEnergy23 D) (pairing21 ((-Complex.I) • modal23 D x)) x := by
  have hs (j : Fin 2) : HasFDerivAt (fun y : Bank21 2 => ⟪D (y j),y j⟫_ℝ)
      ((2:ℝ) • (innerSL ℝ (D (x j))).comp (ContinuousLinearMap.proj j)) x := by
    let p := (ContinuousLinearMap.proj j : Bank21 2 →L[ℝ] V)
    convert! (HasFDerivAt.inner ℝ (((D.restrictScalars ℝ).comp p).hasFDerivAt (x:=x))
      p.hasFDerivAt) using 1
    ext v
    change (2:ℝ) * ⟪D (x j),v j⟫_ℝ = ⟪D (x j),v j⟫_ℝ + ⟪D (v j),x j⟫_ℝ
    rw [hd.real (v j),real_inner_comm (v j),two_mul]
  have hf := (hasFDerivAt_coupledEnergy21 matrix21_symm x).add
    (((hs 0).sub (hs 1)).const_mul (1/2:ℝ))
  convert! hf using 1
  ext v
  simp only [pairing21_apply,root21,Fin.sum_univ_two,Pi.smul_apply,modal23,Pi.add_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,smul_add,smul_neg,grad_I23,
    inner_add_left,inner_neg_left,add_apply,smul_apply,smul_eq_mul,
    sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,innerSL_apply_apply]
  ring

theorem hamilton23 (hd : Sym23 D) (x v : Bank21 2) :
    fderiv ℝ (modalEnergy23 D) x v = ∑ j, ⟪(-Complex.I) • modal23 D x j,v j⟫_ℝ := by
  rw [(hasFDerivAt_modalEnergy23 hd x).fderiv,pairing21_apply]
  rfl

theorem detune22_zero : detune22 0 = coupled21 root21 := by
  funext x j
  fin_cases j <;> simp [detune22,symbol]

theorem modal23_contDiff (D : V →L[ℂ] V) : ContDiff ℝ 1 (modal23 D) := by
  have hc := detune22_contDiff 0
  rw [detune22_zero] at hc
  refine hc.add (contDiff_pi.mpr fun j => ?_)
  have hd (k : Fin 2) : ContDiff ℝ 1 (fun x : Bank21 2 => Complex.I • D (x k)) :=
    (((D.restrictScalars ℝ).contDiff).comp (contDiff_apply ℝ V k)).const_smul Complex.I
  fin_cases j
  · exact hd 0
  · exact (hd 1).neg

theorem modal23_skew (hd : Sym23 D) (x : Bank21 2) :
    ∑ j, (⟪x j,modal23 D x j⟫_ℂ + ⟪modal23 D x j,x j⟫_ℂ) = 0 := by
  have hs := detune22_skew 0 x
  rw [detune22_zero] at hs
  refine Eq.trans ?_ hs
  simp only [modal23,Fin.sum_univ_two,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    inner_add_right,inner_add_left,inner_neg_right,inner_neg_left,inner_smul_left,
    inner_smul_right,Complex.conj_I,hd (x 0) (x 0),hd (x 1) (x 1)]
  ring

end KAMDrift.MatrixNF

end
end

/- KAMModal.Law -/
section

/-! Sufficient conditions on a time-independent field on two Hilbert
components. The Lipschitz estimate is uniform on each closed ball, with
no global Lipschitz hypothesis. The mass condition is imposed on the sum. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

structure Law23 (N : Bank21 2 → Bank21 2) (L : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 N
  zero : N 0 = 0
  nonneg : ∀ R, 0 ≤ L R
  bound : ∀ {R : ℝ} {x y : Bank21 2}, ‖x‖ ≤ R → ‖y‖ ≤ R →
    ‖N x - N y‖ ≤ L R * ‖x-y‖
  skew : ∀ x, ∑ j, (⟪x j,N x j⟫_ℂ + ⟪N x j,x j⟫_ℂ) = 0

def modalLip23 (D : V →L[ℂ] V) (R : ℝ) := 32*(3+Real.sqrt 2)*R^2 + ‖D‖

theorem modal23_bound {x y : Bank21 2} {R : ℝ} (D : V →L[ℂ] V)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖modal23 D x - modal23 D y‖ ≤ modalLip23 D R * ‖x-y‖ := by
  have hh := detune22_bound 0 hx hy
  rw [detune22_zero,abs_zero,add_zero] at hh
  rw [modal23,modal23,add_sub_add_comm,modalLip23,add_mul]
  refine (norm_add_le _ _).trans (add_le_add hh ?_)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have hb (k : Fin 2) : ‖Complex.I • D (x k) - Complex.I • D (y k)‖ ≤ ‖D‖*‖x-y‖ := by
    rw [← smul_sub,← map_sub,norm_smul,Complex.norm_I,one_mul]
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) k)
      (norm_nonneg _))
  fin_cases j
  · exact hb 0
  · change ‖-(Complex.I • D (x 1)) - -(Complex.I • D (y 1))‖ ≤ _
    rw [neg_sub_neg,norm_sub_rev]
    exact hb 1

theorem modal23_law {D : V →L[ℂ] V} (hd : Sym23 D) :
    Law23 (modal23 D) (modalLip23 D) := by
  refine ⟨modal23_contDiff D,?_,fun R => ?_,fun hx hy => modal23_bound D hx hy,modal23_skew hd⟩
  · funext j
    fin_cases j <;> simp [modal23,coupled21,spin21]
  · unfold modalLip23
    positivity

variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS} {ρ : ℝ}
  {F : MatrixData d} {N : Bank21 2 → Bank21 2} {L : ℝ → ℝ}

theorem Physical21.law_mass23 {u : ℝ → Bank21 2}
    (hu : Physical21 ω a P b N u) (hn : Law23 N L)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (t : ℝ) : ∑ j, mass21 (u t) j = ∑ j, mass21 (u 0) j := by
  have hd (s : ℝ) : HasDerivAt (fun r => ∑ j, ⟪u r j,u r j⟫_ℂ) 0 s := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => hu.pair22 hp ha hn.smooth.continuous s j)
    rw [hn.skew] at hsum
    exact hsum
  have he := is_const_of_deriv_eq_zero (f := fun r => ∑ j, ⟪u r j,u r j⟫_ℂ)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have hr := congrArg Complex.re he
  simp only [Fin.sum_univ_two,Complex.add_re] at hr
  simp only [Fin.sum_univ_two,mass21,@norm_sq_eq_re_inner ℂ]
  exact hr

theorem Physical21.law_radius23 {u : ℝ → Bank21 2}
    (hu : Physical21 ω a (synth F) b N u) (hn : Law23 N L)
    (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F) (t : ℝ) :
    ‖u t‖ ≤ radius22 (u 0) := by
  obtain ⟨hp,hs⟩ := field22_data hr hw ha ω b
  have hm := hu.law_mass23 hn hp hs t
  unfold radius22
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
  rw [← hm,← Real.sqrt_sq (norm_nonneg (u t j))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f:=mass21 (u t)) (fun i _ => sq_nonneg _) (Finset.mem_univ j))

end KAMDrift.MatrixNF

end
end

/- KAMModal.Frame -/
section

/-! Remove the unbounded generator and apply a radial cutoff on the full
product. The sum of masses is constant even with the cutoff, so the
constructed trajectory remains in the region where the cutoff equals one. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {C : ℝ → HS} {M : ℝ} {N : Bank21 2 → Bank21 2} {J : ℝ → ℝ}

theorem Law23.frame_cont (hn : Law23 N J) (a : ℕ → ℝ) {C : ℝ → HS} (hc : Continuous C)
    (x : Bank21 2) : Continuous (fun t => frameField22 a C N t x) := by
  have hx : Continuous (fun t => turnBank22 a t x) := turnBank22_cont a continuous_const continuous_id
  refine turnBank22_cont a ?_ continuous_id.neg
  refine continuous_pi fun j => ?_
  exact ((mv.continuous.comp hc).clm_apply ((continuous_apply j).comp hx)).add
    ((continuous_apply j).comp (hn.smooth.continuous.comp hx))

theorem Law23.frame_lip_ball (hn : Law23 N J) (a : ℕ → ℝ) {C : ℝ → HS} {M : ℝ} (hM : ∀ t, ‖C t‖ ≤ M)
    (R : ℝ) (hr : 0 ≤ R) :
    ∃ K L : NNReal, (∀ t, LipschitzOnWith K (frameField22 a C N t) {x | ‖x‖ ≤ R}) ∧
      ∀ t x, ‖x‖ ≤ R → ‖frameField22 a C N t x‖ ≤ L := by
  let B : NNReal := ⟨M,(norm_nonneg _).trans (hM 0)⟩
  let D : NNReal := ⟨J R,hn.nonneg R⟩
  have hD : LipschitzOnWith D N {x | ‖x‖ ≤ R} := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm,dist_eq_norm]
    exact hn.bound hx hy
  have hK (t : ℝ) :
      LipschitzOnWith (B+D) (frameField22 a C N t) {x | ‖x‖ ≤ R} := by
    refine (frameField22_lip (M:=B) (C:=C) (t:=t) a (hM t) hD).mono ?_
    intro x hx
    change ‖turnBank22 a t x‖ ≤ R
    rw [turnBank22_norm]
    exact hx
  refine ⟨B+D,⟨(↑(B+D : NNReal):ℝ) * R,by positivity⟩,hK,fun t x hx => ?_⟩
  have hz : frameField22 a C N t 0 = 0 := by
    simp only [frameField22,turnBank22_zero,hn.zero,Pi.zero_apply,map_zero,add_zero]
    exact turnBank22_zero _ _
  have h0 : (0 : Bank21 2) ∈ {x | ‖x‖ ≤ R} := by simp [hr]
  have hd := (hK t).dist_le_mul x hx 0 h0
  rw [hz,dist_zero_right,dist_zero_right] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left hx (B+D).2)

theorem Law23.frame_skew (hn : Law23 N J)
    (ha : ∀ t i j, star (C t (j,i)) = -C t (i,j))
    (a : ℕ → ℝ) (t : ℝ) (x : Bank21 2) :
    let z := frameField22 a C N t x
    ∑ j, (⟪x j,z j⟫_ℂ + ⟪z j,x j⟫_ℂ) = 0 := by
  intro z
  let y := turnBank22 a t x
  have he (j : Fin 2) : x j = rotateR a (-t) (y j) := by
    simp only [y,turnBank22,← rotateR_add,neg_add_cancel,rotateR_zero]
  have hi (v w : V) : ⟪rotateR a (-t) v,rotateR a (-t) w⟫_ℂ = ⟪v,w⟫_ℂ :=
    (freeUnitary a (-t)).inner_map_map v w
  refine Eq.trans (b:=∑ j, (⟪y j,N y j⟫_ℂ + ⟪N y j,y j⟫_ℂ))
    (Finset.sum_congr rfl fun j _ => ?_) (hn.skew y)
  have hz : z j = rotateR a (-t) (mv (C t) (y j) + N y j) := rfl
  rw [hz,he,hi,hi,inner_add_right,inner_add_left,mv_skew_inner (ha t),
    add_add_add_comm,add_neg_cancel,zero_add]

theorem Law23.frame_mass (hn : Law23 N J) {w : ℝ → Bank21 2} {q : ℝ → ℝ}
    (ha : ∀ t i j, star (C t (j,i)) = -C t (i,j))
    (hw : ∀ t, HasDerivAt w (q t • frameField22 a C N t (w t)) t)
    (t : ℝ) : ∑ j, mass21 (w t) j = ∑ j, mass21 (w 0) j := by
  have hd (s : ℝ) : HasDerivAt (fun r => ∑ j, ⟪w r j,w r j⟫_ℂ) 0 s := by
    have hh := hasDerivAt_pi.mp (hw s)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => HasDerivAt.inner ℂ (hh j) (hh j))
    simp only [Pi.smul_apply,inner_smul_left_eq_smul,inner_smul_right_eq_smul,← smul_add,
      ← Finset.smul_sum,hn.frame_skew ha,smul_zero] at hsum
    exact hsum
  have he := is_const_of_deriv_eq_zero (f := fun r => ∑ j, ⟪w r j,w r j⟫_ℂ)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have hr := congrArg Complex.re he
  simp only [Fin.sum_univ_two,Complex.add_re] at hr
  simp only [Fin.sum_univ_two,mass21,@norm_sq_eq_re_inner ℂ]
  exact hr

theorem Law23.frame_all (hn : Law23 N J) (hc : Continuous C)
    (ha : ∀ t i j, star (C t (j,i)) = -C t (i,j))
    (hM : ∀ t, ‖C t‖ ≤ M) (a : ℕ → ℝ) (x : Bank21 2) :
    ∃ w : ℝ → Bank21 2, w 0 = x ∧
      ∀ t, HasDerivAt w (frameField22 a C N t (w t)) t := by
  let R := Real.sqrt (∑ j, mass21 x j)
  let G := frameField22 a C N
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨K,L,hK,hB⟩ := hn.frame_lip_ball a hM (R+1) (by positivity)
  obtain ⟨w,h0,hw⟩ := bounded_global22 (F:=fun s y => clip22 R y • G s y)
    (L:=L) (K:=K+L) (fun y => (continuous_const (y:=clip22 R y)).smul (hn.frame_cont a hc y))
    (fun s => clip22_bound (hB s)) (fun s => clip22_global (hB s) (hK s)) x
  refine ⟨w,h0,fun t => ?_⟩
  have hm := hn.frame_mass (a:=a) (q:=fun s => clip22 R (w s)) ha hw t
  rw [h0] at hm
  have hwt : ‖w t‖ ≤ R := by
    refine (pi_norm_le_iff_of_nonneg hR).mpr fun j => ?_
    unfold R
    rw [← hm,← Real.sqrt_sq (norm_nonneg (w t j))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f:=mass21 (w t)) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
  have hd := hw t
  rw [clip22_one hwt,one_smul] at hd
  exact hd

theorem Law23.global_exists (hn : Law23 N J)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (hM : ∀ t, ‖P (path ω (lift b) t)‖ ≤ M) (a : ℕ → ℝ) (x : Bank21 2) :
    ∃! u : ℝ → Bank21 2, Physical21 ω a P b N u ∧ u 0 = x := by
  obtain ⟨w,h0,hw⟩ := hn.frame_all hp ha hM a x
  let u := fun t => turnBank22 a t (w t)
  have hu : u 0 = x := by
    funext j
    simp only [u,h0,turnBank22,rotateR_zero]
  have hc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  have hs : Physical21 ω a P b N u := by
    refine ⟨turnBank22_cont a hc continuous_id,fun t j i => ?_⟩
    have hd : HasDerivAt (fun s => rotateR a (-s) (u s j))
        (rotateR a (-t) (mv (P (path ω (lift b) t)) (u t j) + N (u t) j)) t := by
      have he : (fun s => rotateR a (-s) (u s j)) = fun s => w s j := by
        funext s
        simp only [u,turnBank22,← rotateR_add,neg_add_cancel,rotateR_zero]
      rw [he]
      exact hasDerivAt_pi.mp (hw t) j
    have hm := unframe a (u:=fun s => u s j)
      (v:=fun s => mv (P (path ω (lift b) s)) (u s j) + N (u s) j) hd i
    simp only [lp.coeFn_add,Pi.add_apply] at hm
    convert! hm using 1
    abel
  exact ⟨u,⟨hs,hu⟩,fun _ hv =>
    hv.1.localLip_unique22 hs hp hn.smooth.locallyLipschitz (hv.2.trans hu.symm)⟩

end KAMDrift.MatrixNF

end
end

/- KAMModal.Dependence -/
section

/-! A quantitative estimate allows the driving phase, the initial point,
and the bounded operator to vary simultaneously. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {a : ℕ → ℝ} {ω b b' : Frequency d} {P : Point d → HS}
  {N N' : Bank21 2 → Bank21 2} {J : ℝ → ℝ} {u v : ℝ → Bank21 2}
  {T M R E δ τ : ℝ}

theorem Law23.compare_field (hn : Law23 N J) {X Y : Bank21 2} {B C : HS}
    (hM : ‖B‖ ≤ M) (hE : ‖B-C‖ ≤ E) (hx : ‖X‖ ≤ R) (hy : ‖Y‖ ≤ R)
    (hδ : ‖N Y - N' Y‖ ≤ δ) :
    ‖(fun j => mv B (X j) + N X j) - (fun j => mv C (Y j) + N' Y j)‖ ≤
      (M+J R)*‖X-Y‖+(E*R+δ) := by
  have hm := (norm_nonneg _).trans hM
  have he := (norm_nonneg _).trans hE
  have hr := (norm_nonneg _).trans hy
  have hd := (norm_nonneg _).trans hδ
  have hj := hn.nonneg R
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply,add_sub_add_comm]
  have h1 : ‖mv B (X j) - mv C (Y j)‖ ≤ M*‖X-Y‖ + E*R := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mv B (Y j)) _).trans ?_
    rw [← map_sub,← sub_apply,← map_sub]
    exact add_le_add ((mv_bound _ _).trans (mul_le_mul hM (norm_le_pi_norm (X-Y) j)
      (norm_nonneg _) hm)) ((mv_bound _ _).trans (mul_le_mul hE
        ((norm_le_pi_norm Y j).trans hy) (norm_nonneg _) he))
  have h2 : ‖N X j - N' Y j‖ ≤ J R * ‖X-Y‖ + δ :=
    (norm_le_pi_norm (N X-N' Y) j).trans
      ((norm_sub_le_norm_sub_add_norm_sub _ (N Y) _).trans (add_le_add (hn.bound hx hy) hδ))
  exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)

theorem Physical21.law_compare23
    (hu : Physical21 ω a P b N u) (hv : Physical21 ω a P b' N' v)
    (hn : Law23 N J) (hn' : Continuous N')
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (hp' : Continuous (fun t => P (path ω (lift b') t)))
    (hM : ∀ t, ‖P (path ω (lift b) t)‖ ≤ M)
    (hE : ∀ t, ‖P (path ω (lift b) t)-P (path ω (lift b') t)‖ ≤ E)
    (hr : ∀ t, ‖u t‖ ≤ R) (hr' : ∀ t, ‖v t‖ ≤ R)
    (hδ : ∀ t, ‖N (v t) - N' (v t)‖ ≤ δ) (ht : |τ| ≤ T) :
    ‖u τ - v τ‖ ≤ gronwallBound ‖u 0-v 0‖ (T*(M+J R)) (T*(E*R+δ)) 1 := by
  let w := fun t => turnBank22 a (-t) (u t) - turnBank22 a (-t) (v t)
  let g := fun (c : Frequency d) (Q : Bank21 2 → Bank21 2) (x : ℝ → Bank21 2) (t : ℝ) =>
    turnBank22 a (-t) (fun j => mv (P (path ω (lift c) t)) (x t j) + Q (x t) j)
  have hd (t : ℝ) : HasDerivAt w (g b N u t - g b' N' v t) t := by
    have hh := (hu.frame22 hp hn.smooth.continuous t).sub (hv.frame22 hp' hn' t)
    simp only [frameField22,turnBank22_inv] at hh
    exact hh
  have he (s : ℝ) (x y : Bank21 2) :
      ‖turnBank22 a (-s) x - turnBank22 a (-s) y‖ = ‖x-y‖ := by
    rw [← dist_eq_norm,turnBank22_dist,dist_eq_norm]
  have hb (s : ℝ) :
      ‖g b N u s - g b' N' v s‖ ≤ (M+J R)*‖w s‖ + (E*R+δ) := by
    unfold g w
    rw [he,he]
    exact hn.compare_field (hM s) (hE s) (hr s) (hr' s) (hδ s)
  simpa only [w,he] using signed_gronwall22 hd hb ht

theorem modal_gap23 (D D' : V →L[ℂ] V) (x : Bank21 2) :
    ‖modal23 D x - modal23 D' x‖ ≤ ‖D-D'‖*‖x‖ := by
  rw [modal23,modal23,add_sub_add_left_eq_sub]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have hb (k : Fin 2) : ‖Complex.I • D (x k) - Complex.I • D' (x k)‖ ≤ ‖D-D'‖*‖x‖ := by
    rw [← smul_sub,norm_smul,Complex.norm_I,one_mul]
    exact ((D-D').le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm x k)
      (norm_nonneg _))
  fin_cases j
  · exact hb 0
  · change ‖-(Complex.I • D (x 1)) - -(Complex.I • D' (x 1))‖ ≤ _
    rw [neg_sub_neg,norm_sub_rev]
    exact hb 1

theorem Physical21.modal_compare23 {ρ : ℝ} {F : MatrixData d} {D D' : V →L[ℂ] V}
    (hu : Physical21 ω a (synth F) b (modal23 D) u)
    (hv : Physical21 ω a (synth F) b' (modal23 D') v)
    (hd : Sym23 D) (hd' : Sym23 D') (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F)
    (hE : ∀ t, ‖synth F (path ω (lift b) t)-synth F (path ω (lift b') t)‖ ≤ E)
    (hx : radius22 (u 0) ≤ R) (hy : radius22 (v 0) ≤ R) (ht : |τ| ≤ T) :
    ‖u τ - v τ‖ ≤ gronwallBound ‖u 0-v 0‖ (T*(size ρ F+modalLip23 D R))
      (T*(E*R+‖D-D'‖*R)) 1 := by
  have hc (c : Frequency d) := (field22_data hr hw ha ω c).1
  have hm (s : ℝ) : ‖synth F (path ω (lift b) s)‖ ≤ size ρ F :=
    hw.norm_synth (path_mem ((real_lift b).mem hr) ω s)
  have hv' (t : ℝ) := (hv.law_radius23 (modal23_law hd') hr hw ha t).trans hy
  exact hu.law_compare23 hv (modal23_law hd) (modal23_contDiff D').continuous
    (hc b) (hc b') hm hE (fun t => (hu.law_radius23 (modal23_law hd) hr hw ha t).trans hx) hv'
    (fun t => (modal_gap23 D D' _).trans (mul_le_mul_of_nonneg_left (hv' t) (norm_nonneg _))) ht

end KAMDrift.MatrixNF

end
end

/- KAMModal.Global -/
section

/-! Global flow and conservation of total mass for all initial data and
arbitrary bounded self-adjoint shifts, with no commutation hypothesis. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {a : ℕ → ℝ} {ω : Frequency d} {ρ : ℝ} {F : MatrixData d}
  {N : Bank21 2 → Bank21 2} {J : ℝ → ℝ}

theorem Law23.joint (hn : Law23 N J)
    (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F)
    {U : Frequency d → Bank21 2 → ℝ → Bank21 2}
    (hsol : ∀ b x, Physical21 ω a (synth F) b N (U b x))
    (h0 : ∀ b x, U b x 0 = x) :
    Continuous (fun p : Frequency d × ℝ × Bank21 2 => U p.1 p.2.2 p.2.1) := by
  obtain ⟨K,_,hK⟩ := drive22_lip hr hw
  refine joint22_of_gronwall (fun b x => (hsol b x).1) ?_
  intro T R _ _
  refine ⟨T*(size ρ F + J R),K,?_⟩
  intro b b' x y t hx hy ht
  have hb (c : Frequency d) (z : Bank21 2) (hz : radius22 z ≤ R) (s : ℝ) :
      ‖U c z s‖ ≤ R := by
    have hh := (hsol c z).law_radius23 hn hr hw ha s
    rw [h0] at hh
    exact hh.trans hz
  have hm (s : ℝ) : ‖synth F (path ω (lift b) s)‖ ≤ size ρ F :=
    hw.norm_synth (path_mem ((real_lift b).mem hr) ω s)
  have hc (c : Frequency d) := (field22_data hr hw ha ω c).1
  have he := (hsol b x).law_compare23 (hsol b' y) hn hn.smooth.continuous
    (hc b) (hc b') hm (hK ω b b') (hb b x hx) (hb b' y hy) (δ:=0) (fun _ => by simp) ht
  rwa [h0,h0,add_zero] at he

theorem Law23.flow (hn : Law23 N J)
    (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F) (ω : Frequency d) (a : ℕ → ℝ) :
    ∃ Φ, Flow21 ω a (synth F) N Φ ∧ ∀ t p, ∑ j, mass21 (Φ t p).2 j = ∑ j, mass21 p.2 j := by
  have hex (b x) : ∃ u : ℝ → Bank21 2, Physical21 ω a (synth F) b N u ∧ u 0 = x := by
    obtain ⟨hp,hs⟩ := field22_data hr hw ha ω b
    exact (hn.global_exists hp hs
      (fun t => hw.norm_synth (path_mem ((real_lift b).mem hr) ω t)) a x).exists
  choose U hsol h0 using hex
  have huniq (b x u) (hu : Physical21 ω a (synth F) b N u)
      (hinit : u 0 = x) : u = U b x :=
    hu.localLip_unique22 (hsol b x) (field22_data hr hw ha ω b).1 hn.smooth.locallyLipschitz
      (hinit.trans (h0 b x).symm)
  obtain ⟨Φ,hΦ,_⟩ := quotient_flow21 (hn.joint hr hw ha hsol h0) hsol h0 huniq
  refine ⟨Φ,hΦ,?_⟩
  rintro t ⟨p,x⟩
  obtain ⟨b,rfl⟩ := baseCircle19_surj d p
  obtain ⟨hp,hs⟩ := field22_data hr hw ha ω b
  simpa only [hΦ.zero] using (hΦ.solves b x).law_mass23 hn hp hs t

theorem flow23 (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F)
    (ω : Frequency d) (a : ℕ → ℝ) (D : V →L[ℂ] V) (hd : Sym23 D) :
    ∃ Φ, Flow21 ω a (synth F) (modal23 D) Φ ∧
      ∀ t p, ∑ j, mass21 (Φ t p).2 j = ∑ j, mass21 p.2 j :=
  (modal23_law hd).flow hr hw ha ω a

end KAMDrift.MatrixNF

end
end

/- KAMModal.ParamFlow -/
section

/-! Continuity in the detuning operator as well as the base angle, time
and initial state. This estimate is valid on the entire phase space. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {a : ℕ → ℝ} {ω : Frequency d} {ρ : ℝ} {F : MatrixData d}

theorem Flow21.modal_vary23 {D E : V →L[ℂ] V} {U W : Time21 d 2}
    (hu : Flow21 ω a (synth F) (modal23 D) U) (hw : Flow21 ω a (synth F) (modal23 E) W)
    (hd : Sym23 D) (he : Sym23 E) (hr : 0 < ρ) (hf : Wiener ρ F) (ha : Anti F)
    {t T R : ℝ} {p : Angles19 d × Bank21 2} (ht : |t| ≤ T) (hp : radius22 p.2 ≤ R) :
    ‖(U t p).2 - (W t p).2‖ ≤ gronwallBound 0 (T*(size ρ F + modalLip23 D R))
      (T*(‖D-E‖*R)) 1 := by
  rcases p with ⟨b,x⟩
  obtain ⟨c,rfl⟩ := baseCircle19_surj d b
  have hx : radius22 (U 0 (baseCircle19 c,x)).2 ≤ R := by rw [hu.zero]; exact hp
  have hy : radius22 (W 0 (baseCircle19 c,x)).2 ≤ R := by rw [hw.zero]; exact hp
  have h := (hu.solves c x).modal_compare23 (hw.solves c x) hd he hr hf ha
    (E:=0) (fun t => by simp) hx hy ht
  simpa only [hu.zero,hw.zero,sub_self,norm_zero,zero_mul,zero_add] using h

theorem continuous_modal23 {ι : Type*} [TopologicalSpace ι] {D : ι → V →L[ℂ] V}
    {U : ι → Time21 d 2} (hd : ∀ i, Sym23 (D i)) (hc : Continuous D)
    (hu : ∀ i, Flow21 ω a (synth F) (modal23 (D i)) (U i))
    (hr : 0 < ρ) (hf : Wiener ρ F) (ha : Anti F) :
    Continuous (fun p : ι × ℝ × Angles19 d × Bank21 2 => U p.1 p.2.1 p.2.2) := by
  refine Continuous.prodMk ?_ ?_
  · have hbase : (fun p : ι × ℝ × Angles19 d × Bank21 2 => (U p.1 p.2.1 p.2.2).1) =
        fun p => rotate19 ω p.2.2.1 p.2.1 := funext fun p => (hu p.1).base _ _
    change Continuous (fun p : ι × ℝ × Angles19 d × Bank21 2 => (U p.1 p.2.1 p.2.2).1)
    rw [hbase]
    exact continuous_pi fun j => (Circle.exp.continuous.comp
      (continuous_const.mul continuous_snd.fst)).mul ((continuous_apply j).comp continuous_snd.snd.fst)
  apply continuous_iff_continuousAt.mpr
  intro p
  let T := |p.2.1| + 1
  let R := radius22 p.2.2.2 + 1
  let L := T * (size ρ F + modalLip23 (D p.1) R)
  let B := fun q : ι × ℝ × Angles19 d × Bank21 2 =>
    gronwallBound 0 L (T * (‖D p.1 - D q.1‖ * R)) 1
  let A := fun q : ι × ℝ × Angles19 d × Bank21 2 =>
    dist (U p.1 q.2.1 q.2.2).2 (U p.1 p.2.1 p.2.2).2
  have ht : ∀ᶠ q in 𝓝 p, |q.2.1| < T :=
    continuous_snd.fst.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have hx : ∀ᶠ q in 𝓝 p, radius22 q.2.2.2 < R :=
    (radius22_cont.comp continuous_snd.snd.snd).continuousAt.eventually
      (gt_mem_nhds (lt_add_one _))
  have hb : Continuous B := (gronwallBound_continuous_ε 0 L 1).comp
    (continuous_const.mul ((continuous_const.sub (hc.comp continuous_fst)).norm.mul continuous_const))
  have hA : Continuous A := ((hu p.1).joint.snd.comp continuous_snd).dist continuous_const
  have hz : B p + A p = 0 := by simp [B,A,gronwallBound_ε0_δ0]
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (g:=fun q => B q + A q) ?_ ?_
  · filter_upwards [ht,hx] with q hq hrq
    refine (dist_triangle _ (U p.1 q.2.1 q.2.2).2 _).trans (add_le_add_left ?_ _)
    rw [dist_comm,dist_eq_norm]
    exact (hu p.1).modal_vary23 (hu q.1) (hd p.1) (hd q.1) hr hf ha hq.le hrq.le
  · have hs : Continuous (fun q => B q + A q) := hb.add hA
    simpa only [ContinuousAt,hz] using hs.continuousAt (x := p)

theorem flow_family23 {ι : Type*} [TopologicalSpace ι] {D : ι → V →L[ℂ] V}
    (hr : 0 < ρ) (hf : Wiener ρ F) (ha : Anti F) (ω : Frequency d) (a : ℕ → ℝ)
    (hd : ∀ i, Sym23 (D i)) (hc : Continuous D) :
    ∃ U : ι → Time21 d 2, (∀ i, Flow21 ω a (synth F) (modal23 (D i)) (U i)) ∧
      (∀ i t p, ∑ j, mass21 (U i t p).2 j = ∑ j, mass21 p.2 j) ∧
      Continuous (fun p : ι × ℝ × Angles19 d × Bank21 2 => U p.1 p.2.1 p.2.2) := by
  choose U hu hm using fun i => flow23 hr hf ha ω a (D i) (hd i)
  exact ⟨U,hu,hm,continuous_modal23 hd hc hu hr hf ha⟩

end KAMDrift.MatrixNF

end
end

/- KAMModal.Power -/
section

/-! Exact balance of the bounded Hamiltonian in the presence of a common
skew drive. The operator need only commute with the free rotations here.
The drive contributes through its commutator with the detuning. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d : ℕ} {a κ : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {D : V →L[ℂ] V} {B : HS} {u : ℝ → Bank21 2}

def FreeComm23 (D : V →L[ℂ] V) (a : ℕ → ℝ) : Prop :=
  ∀ t x, D (rotateR a t x) = rotateR a t (D x)

theorem Diag23.free (hD : Diag23 D κ) (a : ℕ → ℝ) : FreeComm23 D a := by
  intro t x
  apply lp.ext
  funext i
  rw [hD,rotateR_apply,rotateR_apply,hD]
  ring

def power23 (D : V →L[ℂ] V) (B : HS) (x : Bank21 2) : ℝ :=
  ⟪D (x 0),mv B (x 0)⟫_ℝ - ⟪D (x 1),mv B (x 1)⟫_ℝ

def commutator23 (D : V →L[ℂ] V) (B : HS) : V →L[ℂ] V :=
  D.comp (mv B) - (mv B).comp D

theorem power_commutator23 (hd : Sym23 D) (hb : ∀ i j, star (B (j,i)) = -B (i,j))
    (x : Bank21 2) :
    2 * power23 D B x =
      ⟪x 0,commutator23 D B (x 0)⟫_ℝ - ⟪x 1,commutator23 D B (x 1)⟫_ℝ := by
  have h (y : V) : ⟪y,commutator23 D B y⟫_ℝ = 2 * ⟪D y,mv B y⟫_ℝ := by
    have he : ⟪y,mv B (D y)⟫_ℝ = - ⟪D y,mv B y⟫_ℝ := by
      rw [real_inner_comm,real_complex22,real_complex22,mv_skew_inner hb,Complex.neg_re]
    change ⟪y,D (mv B y) - mv B (D y)⟫_ℝ = _
    rw [inner_sub_right,← hd.real,he,sub_neg_eq_add,two_mul]
  rw [h,h,power23,mul_sub]

theorem modal_pairing23 (D : V →L[ℂ] V) (x y : Bank21 2) :
    pairing21 ((-Complex.I) • modal23 D x) y =
      pairing21 ((-Complex.I) • detune22 0 x) y + (⟪D (x 0),y 0⟫_ℝ - ⟪D (x 1),y 1⟫_ℝ) := by
  simp only [pairing21_apply,Fin.sum_univ_two,Pi.smul_apply,modal23,Pi.add_apply,
    detune22_zero,Matrix.cons_val_zero,Matrix.cons_val_one,smul_add,smul_neg,grad_I23,
    inner_add_left,inner_neg_left]
  ring

theorem modalEnergy23_map (L : V ≃ₗᵢ[ℂ] V) (hL : ∀ z, D (L z) = L (D z)) (x : Bank21 2) :
    modalEnergy23 D (fun j => L (x j)) = modalEnergy23 D x := by
  have he := mass_map22 L x
  unfold merge21 at he
  simp only [modalEnergy23,rootEnergy21,coupledEnergy21,energy21,he,hL,real_complex22,
    L.inner_map_map]

theorem modal_pairing23_map (L : V ≃ₗᵢ[ℂ] V) (hL : ∀ z, D (L z) = L (D z))
    (x y : Bank21 2) :
    pairing21 ((-Complex.I) • modal23 D (fun j => L (x j))) (fun j => L (y j)) =
      pairing21 ((-Complex.I) • modal23 D x) y := by
  simp only [modal_pairing23,detune_pairing22_map,hL,real_complex22,L.inner_map_map]

theorem modal_power23 (hb : ∀ i j, star (B (j,i)) = -B (i,j))
    (D : V →L[ℂ] V) (x : Bank21 2) :
    pairing21 ((-Complex.I) • modal23 D x) (fun j => mv B (x j) + modal23 D x j) =
      power23 D B x := by
  change pairing21 _ ((fun j => mv B (x j)) + modal23 D x) = _
  rw [map_add,modal_pairing23 D x (fun j => mv B (x j)),skew_energy22 hb,zero_add,
    pairing21_apply]
  simp only [Pi.smul_apply,skew_self22,Finset.sum_const_zero,add_zero,power23]

theorem Physical21.modal_power (hu : Physical21 ω a P b (modal23 D) u)
    (hd : Sym23 D) (hf : FreeComm23 D a)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (s : ℝ) :
    HasDerivAt (fun t => modalEnergy23 D (u t)) (power23 D (P (path ω (lift b) s)) (u s)) s := by
  have he := hu.frame22 hp (modal23_contDiff D).continuous s
  simp only [frameField22,turnBank22_inv] at he
  have hw := (hasFDerivAt_modalEnergy23 hd _).comp_hasDerivAt s he
  have hm (r : ℝ) (x : Bank21 2) : modalEnergy23 D (turnBank22 a r x) =
      modalEnergy23 D x := modalEnergy23_map (freeUnitary a r) (hf r) x
  have hg (x y : Bank21 2) :
      pairing21 ((-Complex.I) • modal23 D (turnBank22 a (-s) x)) (turnBank22 a (-s) y) =
        pairing21 ((-Complex.I) • modal23 D x) y :=
    modal_pairing23_map (freeUnitary a (-s)) (hf (-s)) x y
  simpa only [Function.comp_def,hm,hg,modal_power23 (ha s)] using hw

end KAMDrift.MatrixNF

end
end

/- KAMModal.Diagonal -/
section

/-! A bounded real profile determines a unique self-adjoint operator on the
whole normal space. Its operator norm and eigenspaces can be read sitewise. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {D E : V →L[ℂ] V} {κ : ℕ → ℝ} {C : ℝ}

private theorem site_bound23 (hk : ∀ k, |κ k| ≤ C) (x : V) (k : ℕ) :
    ‖(κ k : ℂ) * x k‖ ≤ C * ‖x k‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hk k) (norm_nonneg _)

private def sites23 (hk : ∀ k, |κ k| ≤ C) (x : V) : V :=
  ⟨fun k => (κ k : ℂ) * x k,
    mem_bound (x := x) ((abs_nonneg _).trans (hk 0)) (site_bound23 hk x)⟩

def diagOp23 (κ : ℕ → ℝ) {C : ℝ} (hk : ∀ k, |κ k| ≤ C) : V →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := sites23 hk
      map_add' := by
        intro x y
        apply lp.ext
        funext k
        exact mul_add (κ k : ℂ) (x k) (y k)
      map_smul' := by
        intro c x
        apply lp.ext
        funext k
        exact mul_left_comm (κ k : ℂ) c (x k) }
    C (fun x => norm_bound ((abs_nonneg _).trans (hk 0)) (site_bound23 hk x))

theorem diagOp23_diag (κ : ℕ → ℝ) {C : ℝ} (hk : ∀ k, |κ k| ≤ C) :
    Diag23 (diagOp23 κ hk) κ := fun _ _ => rfl

theorem Diag23.unique (hd : Diag23 D κ) (he : Diag23 E κ) : D = E := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  exact (hd x k).trans (he x k).symm

theorem Diag23.symm (hd : Diag23 D κ) : Sym23 D := by
  intro x y
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro k
  rw [hd x k,hd y k,RCLike.inner_apply,RCLike.inner_apply]
  simp only [map_mul,Complex.conj_ofReal]
  ring

theorem Diag23.eigen_iff (hd : Diag23 D κ) (x : V) (s : ℝ) :
    D x = (s : ℂ) • x ↔ ∀ k, κ k ≠ s → x k = 0 := by
  constructor
  · intro h k hk
    by_contra hx
    have he : (κ k : ℂ) * x k = (s : ℂ) * x k := (hd x k).symm.trans
      (congrArg (fun y : V => y k) h)
    exact hk (Complex.ofReal_injective (mul_right_cancel₀ hx he))
  · intro h
    apply lp.ext
    funext k
    change D x k = (s : ℂ) * x k
    rw [hd x k]
    by_cases he : κ k = s
    · rw [he]
    · rw [h k he,mul_zero,mul_zero]

theorem Diag23.eigen_single (hd : Diag23 D κ) (i : ℕ) (z : ℂ) :
    D (lp.single 2 i z) = (κ i : ℂ) • (lp.single 2 i z : V) := by
  apply (hd.eigen_iff _ _).2
  intro k hk
  exact lp.single_apply_ne _ _ _ (fun e => hk (congrArg κ e))

theorem Diag23.norm_le_iff (hd : Diag23 D κ) (C : ℝ) :
    ‖D‖ ≤ C ↔ ∀ k, |κ k| ≤ C := by
  constructor
  · intro h k
    have he := D.le_of_opNorm_le h (lp.single 2 k 1 : V)
    rw [hd.eigen_single,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      lp.norm_single (by norm_num : (0:ENNReal) < 2),norm_one,mul_one,mul_one] at he
    exact he
  · intro hk
    have hc := (abs_nonneg _).trans (hk 0)
    refine D.opNorm_le_bound hc fun x => norm_bound hc fun k => ?_
    rw [hd x k]
    exact site_bound23 hk x k

end KAMDrift.MatrixNF

end
end

/- KAMModal.Criterion -/
section

/-! A sharp vanishing criterion for the energy derivative. On a real
diagonal profile the drive may mix sites exactly within level sets. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {D : V →L[ℂ] V} {B : HS} {κ : ℕ → ℝ}

theorem power23_iff_commute (hd : Sym23 D) (hb : ∀ i j, star (B (j,i)) = -B (i,j)) :
    (∀ x, power23 D B x = 0) ↔ ∀ y, D (mv B y) = mv B (D y) := by
  constructor
  · intro h y
    have hz (x : V) : ⟪D x,mv B x⟫_ℝ = 0 := by
      simpa only [power23,Matrix.cons_val_zero,Matrix.cons_val_one,map_zero,inner_zero_right,
        sub_zero] using h ![x,0]
    apply ext_inner_left ℝ
    intro x
    have he := hz (x+y)
    rw [map_add,map_add,inner_add_left,inner_add_right,inner_add_right,hz,hz,zero_add,
      add_zero] at he
    have hs : ⟪D y,mv B x⟫_ℝ = -⟪x,mv B (D y)⟫_ℝ := by
      rw [real_inner_comm,real_complex22,real_complex22,mv_skew_inner hb,Complex.neg_re]
    rw [hs,← sub_eq_add_neg,sub_eq_zero,hd.real] at he
    exact he
  · intro h x
    have hc : commutator23 D B = 0 := sub_eq_zero.mpr (ContinuousLinearMap.ext h)
    have he := power_commutator23 hd hb x
    rw [hc,zero_apply,zero_apply,inner_zero_right,
      inner_zero_right,sub_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem Diag23.commutes_iff (hD : Diag23 D κ) (B : HS) :
    (∀ y, D (mv B y) = mv B (D y)) ↔ ∀ i j, κ i ≠ κ j → B (i,j) = 0 := by
  constructor
  · intro hc i j hij
    have he := congrArg (fun z : V => z i) (hc (lp.single 2 j 1))
    change D (mv B (lp.single 2 j 1)) i = mv B (D (lp.single 2 j 1)) i at he
    rw [hD.eigen_single,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
      hD _ i,mv_single,mul_one] at he
    by_contra hn
    exact hij (Complex.ofReal_injective (mul_right_cancel₀ hn he))
  · intro h y
    apply lp.ext
    funext i
    rw [hD _ i,mv_apply,mv_apply,← tsum_mul_left]
    apply tsum_congr
    intro j
    rw [hD y j]
    by_cases he : κ i = κ j
    · rw [he]
      ring
    rw [h i j he,zero_mul,zero_mul,mul_zero]

end KAMDrift.MatrixNF

end
end

/- KAMModal.EnergyDrift -/
section

/-! Exact conservation for commuting drives and a quantitative drift bound
for noncommuting drives. Both apply to coordinatewise Hilbert trajectories
with an unbounded free generator. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {D : V →L[ℂ] V} {B : HS} {u : ℝ → Bank21 2} {M : ℝ}

theorem power23_bound (hd : Sym23 D) (hb : ∀ i j, star (B (j,i)) = -B (i,j))
    (x : Bank21 2) :
    ‖power23 D B x‖ ≤ ‖commutator23 D B‖ * (∑ j, mass21 x j) / 2 := by
  let W := commutator23 D B
  have h (y : V) : ‖⟪y,W y⟫_ℝ‖ ≤ ‖W‖ * ‖y‖^2 :=
    (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (W.le_opNorm y) (norm_nonneg _)).trans_eq (by ring))
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm,
    show (2:ℝ) * ‖power23 D B x‖ = ‖2 * power23 D B x‖ by rw [norm_mul]; norm_num,
    power_commutator23 hd hb,Fin.sum_univ_two,mass21,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (h (x 0)) (h (x 1)))

theorem Physical21.modal_drift (hu : Physical21 ω a P b (modal23 D) u)
    (hd : Sym23 D) (hf : FreeComm23 D a)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (hM : ∀ t, ‖commutator23 D (P (path ω (lift b) t))‖ ≤ M) (t : ℝ) :
    |modalEnergy23 D (u t) - modalEnergy23 D (u 0)| ≤
      M * (∑ j, mass21 (u 0) j) / 2 * |t| := by
  have h (s : ℝ) : ‖power23 D (P (path ω (lift b) s)) (u s)‖ ≤
      M * (∑ j, mass21 (u 0) j) / 2 := by
    refine (power23_bound hd (ha s) (u s)).trans ?_
    rw [hu.law_mass23 (modal23_law hd) hp ha s]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hM s)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hu.modal_power hd hf hp ha s).hasDerivWithinAt) (fun s _ => h s)
    (show Convex ℝ (Set.univ : Set ℝ) from convex_univ) (Set.mem_univ 0) (Set.mem_univ t)
  simpa only [sub_zero,Real.norm_eq_abs] using he

theorem Physical21.modal_energy (hu : Physical21 ω a P b (modal23 D) u)
    (hd : Sym23 D) (hf : FreeComm23 D a)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (hc : ∀ t x, D (mv (P (path ω (lift b) t)) x) = mv (P (path ω (lift b) t)) (D x))
    (t : ℝ) : modalEnergy23 D (u t) = modalEnergy23 D (u 0) := by
  have hM (s : ℝ) : ‖commutator23 D (P (path ω (lift b) s))‖ ≤ 0 := by
    apply le_of_eq
    apply norm_eq_zero.mpr
    exact sub_eq_zero.mpr (ContinuousLinearMap.ext (hc s))
  have h := hu.modal_drift hd hf hp ha hM t
  simpa only [zero_mul,zero_div,abs_nonpos_iff,sub_eq_zero] using h

section Exact
variable {κ : ℕ → ℝ}
  {ρ : ℝ} {F : MatrixData d} {Φ : Time21 d 2}

/-- Conversely, conservation on the full flow forces commutation at every
real external phase. It suffices to test the derivative at time zero. -/
theorem Flow21.modal_energy_iff23 (H : Flow21 ω a (synth F) (modal23 D) Φ)
    (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F) (hd : Sym23 D) (hf : FreeComm23 D a) :
    (∀ t p, modalEnergy23 D (Φ t p).2 = modalEnergy23 D p.2) ↔
      ∀ b x, D (mv (synth F (lift b)) x) = mv (synth F (lift b)) (D x) := by
  constructor
  · intro e b
    obtain ⟨hp,hs⟩ := field22_data hr hw ha ω b
    apply (power23_iff_commute hd (synth_anti_real hw ha b ((real_lift b).mem hr))).mp
    intro x
    have h := (H.solves b x).modal_power hd hf hp hs 0
    have he : (fun t => modalEnergy23 D (Φ t (baseCircle19 b,x)).2) =
        fun _ : ℝ => modalEnergy23 D x := funext fun t => e t _
    rw [he,path_zero,H.zero] at h
    exact h.unique (hasDerivAt_const _ _)
  · rintro hc t ⟨p,x⟩
    obtain ⟨b,rfl⟩ := baseCircle19_surj d p
    obtain ⟨hp,hs⟩ := field22_data hr hw ha ω b
    have h := (H.solves b x).modal_energy hd hf hp hs
      (fun s y => by rw [path_eq20]; exact hc _ _) t
    simpa only [H.zero] using h

theorem Flow21.diag_energy_iff23 (H : Flow21 ω a (synth F) (modal23 D) Φ)
    (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F) (hD : Diag23 D κ) :
    (∀ t p, modalEnergy23 D (Φ t p).2 = modalEnergy23 D p.2) ↔
      ∀ b i j, κ i ≠ κ j → synth F (lift b) (i,j) = 0 := by
  rw [H.modal_energy_iff23 hr hw ha hD.symm (hD.free a)]
  exact forall_congr' fun b => hD.commutes_iff _

/-- Testing the Fourier data dispenses with quantification over real
phases. Every cross-level Fourier entry must vanish, and this suffices. -/
theorem Flow21.diag_energy_modes23 (H : Flow21 ω a (synth F) (modal23 D) Φ)
    (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F) (hD : Diag23 D κ) :
    (∀ t p, modalEnergy23 D (Φ t p).2 = modalEnergy23 D p.2) ↔
      ∀ k i j, κ i ≠ κ j → F k (i,j) = 0 := by
  rw [H.diag_energy_iff23 hr hw ha hD]
  constructor
  · intro h k i j hij
    rw [← modes_entry hr hw (i,j) k,modes,as_integral]
    simp only [sectionAt,add_zero,h _ i j hij,mul_zero,MeasureTheory.integral_zero]
  · intro h b i j hij
    have hz := (real_lift b).mem hr
    have he : synth F (lift b) (i,j) = ∑' n, plane n (lift b) * F n (i,j) :=
      ((hw.summable hz).hasSum.mapL (atSite (i,j))).tsum_eq.symm
    simp only [he,h _ i j hij,mul_zero,tsum_zero]

end Exact
end KAMDrift.MatrixNF

end
end
