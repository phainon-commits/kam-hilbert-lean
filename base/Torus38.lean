import Gram38

/-!
The beat clock on the actual tori. The spatial carrier contributes to the
internal frequencies but cancels in the root gap. The complex overlap is
zero on the shell, yet its real part has a nonzero normal derivative.
-/

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

variable {d : ℕ} {x : Pair25} {z : Frequency 2 × ℝ × ℝ}
  {T : Point d → V →L[ℂ] V} {v : Fin 2 → V}
  {Ψ : Flows24 d} {Ω : Frequency d} {ξ : Frequency 2} {ρ : ℝ}

structure Profile38 (x : Pair25) (z : Frequency 2 × ℝ × ℝ) : Prop where
  beat : beat38 x = 0
  mass : total37 x = shellMass37 z
  gap : gap38 x = gap21 z.1 - z.2.1 * (angle24 z 0 + angle24 z 1)

theorem Profile38.gap_zero (h : Profile38 x z) (hz : z.2.1 = 0) :
    gap38 x = gap21 z.1 := by rw [h.gap,hz,zero_mul,sub_zero]

theorem Profile38.gap_carrier (h : Profile38 x z) (ξ : Frequency 2) :
    let ν := ξ + root21 z.1
    gap38 x = ν 1 - ν 0 - (ξ 1 - ξ 0) - z.2.1 * (angle24 z 0 + angle24 z 1) := by
  simp only [h.gap,gap21,Pi.add_apply]
  ring

theorem Profile38.gap_line {u l : ℝ} (h : Profile38 x (same21 u,0,l)) :
    gap38 x = Real.sqrt 2 * u := by
  rw [h.gap_zero rfl,gap21_eq]
  simp only [same21]
  ring

theorem beat38_place {r : Frequency 2} (ho : ⟪x 0,x 1⟫_ℂ = 0) :
    beat38 (place24 r x) = 0 := by
  have hrev : ⟪x 1,x 0⟫_ℂ = 0 := by rw [← inner_conj_symm,ho,map_zero]
  have he (a b : V) : ⟪odd24 a,even24 b⟫_ℂ = 0 := by
    rw [← inner_conj_symm,orth24,map_zero]
  rw [beat38,place24,merge21_split21]
  simp only [mix24,Matrix.cons_val_zero,Matrix.cons_val_one,inner_add_left,
    inner_sub_right,inner_smul_left,inner_smul_right,LinearIsometry.inner_map_map,
    he,orth24,ho,hrev,mul_zero,sub_zero,add_zero]

theorem Continuation24.profile38 (H : Continuation24 Ψ Ω ξ ρ (shell24 T v))
    (ho : ∀ b, Orthonormal ℂ (wave20 T v b)) (hz : z ∈ plate24)
    (p : Ang25 d) (q : Ang25 2) : Profile38 (shell24 T v z p q) z := by
  refine ⟨beat38_place (state22_orth ho _ _ _),H.total37_eq hz p q,?_⟩
  rw [gap38,H.mass _ hz,(fit_plate24 hz).minus,(fit_plate24 hz).plus,gap21]
  ring

theorem Profile38.act (h : Profile38 x z) (U : Train26 d) (p : Ang25 d) :
    Profile38 (U.act p x) z := by
  refine ⟨?_,?_,?_⟩
  · let L : Space25 →ₗᵢ[ℂ] Space25 := ⟨(U.top p).toLinearMap,U.top_norm p⟩
    rw [beat38,U.merge]
    exact (L.inner_map_map (merge21 x 0) (merge21 x 1)).trans h.beat
  · rw [total37,U.mass]
    exact h.mass
  rw [gap38,U.merge,U.mass]
  exact h.gap

theorem Profile38.kick (h : Profile38 x z) (a : ℝ) :
    Profile38 (kick37 a x) z := by
  have hm : merge21 (kick37 a x) = turn37 (a * total37 x) (merge21 x) := by
    funext j
    fin_cases j
    · exact (smul_add (Complex.exp (symbol (a * total37 x))) (x 0) (x 1)).symm
    exact (smul_sub (Complex.exp (symbol (a * total37 x))) (x 0) (x 1)).symm
  refine ⟨?_,(kick37_total _ _).trans h.mass,?_⟩
  · have he : ⟪merge21 x 0,merge21 x 1⟫_ℂ = 0 := h.beat
    rw [beat38,hm]
    simp only [turn37,Pi.smul_apply,inner_smul_left,inner_smul_right,he,mul_zero]
  rw [gap38,hm,turn37_mass]
  exact h.gap

namespace TwoAngles

/-- Keep the mass parameter explicit. A subsequent gap exclusion may choose it
anywhere on the existing admissible line, before any layers or forces. -/
theorem selected38 {S : Set (Frequency 2)} {Ω : Frequency 2} {u : ℝ}
    {J : Set (Frequency 2 × Frequency 2)} {K : Set (Frequency 2 × ℝ)}
    {T : Point 2 → V →L[ℂ] V}
    (hR : Region21 S (1/100) J K) (hu : (Ω,u) ∈ K)
    (H : Cross24 Ω sizes20 (forcing amplitude20) repeats18 T (1/2) (mass 1 amplitude20)
      (maxGamma 4) 5 J) :
    ∃ (Ψ : Flows24 2) (ξ : Frequency 2) (δ : ℝ) (Z : Chart24 2),
      Dynamics24 Ω levels25 drive23 Ψ ∧ Family37 Ω (ξ + root21 (same21 u)) δ Ψ Z u ∧
      ∀ h, Window24 h → ∀ p q, Profile38 (Z (same21 u,h) p q) (same21 u,h) := by
  obtain ⟨Ψ,ξ,hΨ,_,hi⟩ := H
  obtain ⟨v,δ,hv,hc,_,_,ha,ht,hd,_,hf⟩ := hi (sites19 2) (sites19_inj 2)
  have hj := hR.includes _ hu
  have hI : same21 u ∈ cube20 2 := (hR.square hj).2
  refine ⟨Ψ,ξ (sites19 2),δ,shell24 T v,hΨ,⟨?_,hd,?_,?_⟩,?_⟩
  · intro ρ hle L hr
    let U := L.train
    have hh := L.frame.hol
    have hb : Train26.SameBase Ψ Ω := fun p => (hΨ.flow p).base
    refine ⟨hh.1,hh.2,hr.domain,domain28_inv hr.1.some hr.2.some,
      hΨ.ordered28 drive_cont27 hr.1.some,U.time_uniform hΨ,fun h hw => ?_⟩
    have hz := plate24_pair hI hw
    have hc' : Torus21 (Ψ h) Ω (ξ (sites19 2) + root21 (same21 u)) ρ
        (shell24 T v (same21 u,h)) := by
      have hf' := hc.tori _ hz
      obtain ⟨F,hF,he⟩ := hf'.analytic
      exact ⟨hf'.embedding,⟨F,hF.mono (fun _ hx =>
        ⟨fun j => (hx.1 j).trans_le hle,hx.2⟩),he⟩,hf'.rotate⟩
    refine ⟨U.torus hh.1 hc',?_,?_⟩
    · intro t p q
      rw [Train26.family,Train26.atlas,← Train26.graph,Train26.intertwine]
      exact U.active _ (ha _ hz t p q)
    intro t p q
    dsimp only [Train26.atlas]
    rw [Train26.track _ hb]
    exact ht _ hz t p q
  · have hn := hf (same21 u) hj
    rw [show (5:ℝ) + 1 = 6 by norm_num] at hn
    exact hn
  · intro h hh
    have hp := plate24_pair hI hh
    exact ⟨shellMass37 (same21 u,h),(shellMass37_bounds hp).1,(shellMass37_bounds hp).2,
      hc.total37_eq hp⟩
  intro h hh p q
  exact hc.profile38 hv.2.on (plate24_pair hI hh) p q

theorem Family37.profile38 {Ω ν : Frequency 2} {γ u ρ : ℝ} {Ψ : Flows24 2}
    {Z : Chart24 2} {L : Layers32 2 ρ} {h : ℝ × ℝ} (f : Family37 Ω ν γ Ψ Z u)
    (hZ : ∀ p q, Profile38 (Z (same21 u,h) p q) (same21 u,h))
    (hle : ρ ≤ 1/2) (hr : Regular28 L.train levels25 Ω) (hh : Window24 h)
    (S : Signal32 2) (hS : S.Good ρ) (hn : ∀ i, S.k i ≠ 0) (ε : ℝ) :
    ∃ (U : Time25 2) (Y : Graph25 2),
      Flow37 Ω (L.train.generator Ω levels25 drive23 h.1 h.2) (force37 ε S) U ∧
      Torus21 U Ω ν ρ Y ∧ ∀ p q, Profile38 (Y p q) (same21 u,h) := by
  obtain ⟨_,_,_,ha⟩ := f.all hle hr hh
  obtain ⟨A,_,_,hU,_,_,ht,_⟩ := ha S hS hn ε
  exact ⟨_,_,hU,ht,fun p q => ((hZ p q).act L.train p).kick (A.phase p)⟩

end TwoAngles

/-- The real beat equals the signed mass contrast in physical coordinates. -/
theorem beat38_real_torus (x : Pair25) :
    (beat38 x).re = mass21 x 0 - mass21 x 1 := by
  change (⟪x 0+x 1,x 0-x 1⟫_ℂ).re = ‖x 0‖^2 - ‖x 1‖^2
  rw [← real_complex22,inner_add_left,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm (x 1) (x 0)]
  ring

def contrastEnergy38 (x : Pair25) := total37 x * (beat38 x).re

theorem contrastEnergy38_eq (x : Pair25) :
    contrastEnergy38 x = (mass21 x 0)^2 - (mass21 x 1)^2 := by
  rw [contrastEnergy38,beat38_real_torus,total37,Fin.sum_univ_two]
  ring

theorem contrastEnergy38_deriv (x : Pair25) :
    fderiv ℝ contrastEnergy38 x ![x 0,-x 1] =
      4*((mass21 x 0)^2 + (mass21 x 1)^2) := by
  have ha (i : Fin 2) : HasFDerivAt (fun y : Pair25 => mass21 y i)
      ((2:ℝ) • (innerSL ℝ (x i)).comp (ContinuousLinearMap.proj i)) x := by
    convert! ((ContinuousLinearMap.proj i : Pair25 →L[ℝ] V).hasFDerivAt
      (x := x)).norm_sq using 1
    ext h
    change (2:ℝ) • ⟪x i,h i⟫_ℝ = (2:ℕ) • ⟪x i,h i⟫_ℝ
    rw [smul_eq_mul,two_smul,two_mul]
  have hd := ((ha 0).fun_mul (ha 0)).fun_sub ((ha 1).fun_mul (ha 1))
  rw [show contrastEnergy38 = fun y => mass21 y 0 * mass21 y 0 - mass21 y 1 * mass21 y 1
    by funext y; rw [contrastEnergy38_eq,pow_two,pow_two],hd.fderiv]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,innerSL_apply_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    inner_neg_right,real_inner_self_eq_norm_sq,mass21]
  ring

theorem Profile38.transverse (h : Profile38 x z) (hz : z ∈ plate24) :
    contrastEnergy38 x = 0 ∧
    fderiv ℝ contrastEnergy38 x ![x 0,-x 1] = 2 * (shellMass37 z)^2 ∧
    9/8 ≤ fderiv ℝ contrastEnergy38 x ![x 0,-x 1] := by
  have hm : mass21 x 0 = mass21 x 1 := by
    apply sub_eq_zero.mp
    rw [← beat38_real_torus,h.beat,Complex.zero_re]
  have he : fderiv ℝ contrastEnergy38 x ![x 0,-x 1] = 2 * (shellMass37 z)^2 := by
    rw [contrastEnergy38_deriv,← h.mass,total37,Fin.sum_univ_two,hm]
    ring
  refine ⟨by rw [contrastEnergy38_eq,hm,sub_self],he,?_⟩
  rw [he]
  nlinarith [(shellMass37_bounds hz).1]

def contrastField38 (x : Pair25) : Pair25 :=
  ![symbol (4*mass21 x 0) • x 0, symbol (-4*mass21 x 1) • x 1]

theorem contrastHamilton38 (x : Pair25) :
    HasFDerivAt contrastEnergy38 (pairing21 ((-Complex.I) • contrastField38 x)) x := by
  let W : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then (if i = 0 then 4 else -4) else 0
  have hw (i j : Fin 2) : W i j = W j i := by fin_cases i <;> fin_cases j <;> norm_num [W]
  have he : contrastEnergy38 = energy21 W := by
    funext y
    rw [contrastEnergy38_eq]
    norm_num [W,energy21,Fin.sum_univ_two]
    ring
  have hf : contrastField38 x = spin21 (mix20 W) x := by
    funext j
    fin_cases j <;> norm_num [contrastField38,spin21,mix20,W,Fin.sum_univ_two]
  rw [hf,he]
  exact hasFDerivAt_energy21 hw x

theorem Profile38.active (h : Profile38 x z) (hz : z ∈ plate24) :
    contrastField38 x ≠ 0 := by
  intro hh
  have h0 := (h.transverse hz).2.2
  rw [(contrastHamilton38 x).fderiv,hh,smul_zero,pairing21_apply] at h0
  norm_num at h0

theorem Profile38.opposite (h : Profile38 x z) :
    contrastField38 x =
      ![symbol (2*shellMass37 z) • x 0, symbol (-(2*shellMass37 z)) • x 1] := by
  have hm : mass21 x 0 = mass21 x 1 := by
    apply sub_eq_zero.mp
    rw [← beat38_real_torus,h.beat,Complex.zero_re]
  have he := h.mass
  rw [total37,Fin.sum_univ_two] at he
  rw [contrastField38,show 4 * mass21 x 0 = 2 * shellMass37 z by linarith,
    show -4 * mass21 x 1 = -(2 * shellMass37 z) by linarith]

end KAMDrift.MatrixNF
