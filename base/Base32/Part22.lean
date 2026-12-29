import Base32.Part21

/- KAMModal.Continue -/
section

/-! A family indexed by two independent real detunings. Every action gives
the same rotation vector on its entire detuning square. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a a' : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P P' : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c : ℝ}
  {v : Fin 2 → V} {A I R ν ξ h r : Frequency 2} {D : V →L[ℂ] V}
  {z : Frequency 2 × Frequency 2}
variable {L : Fin 2 → V →ₗᵢ[ℂ] V}

abbrev Flows23 (d : ℕ) := Frequency 2 → Time21 d 2

structure Continuation23 (Ψ : Flows23 d) (ω : Frequency d)
    (ξ : Frequency 2) (ρ : ℝ) (Z : Chart23 d) : Prop where
  tori : ∀ z ∈ plate23, Torus21 (Ψ z.2) ω (ξ + root21 z.1) ρ (Z z)
  realAnalytic : ∀ p q, AnalyticOnNhd ℝ (fun z => Z z p q) plate23
  mass : ∀ z ∈ plate23, ∀ p q,
    mass21 (merge21 (Z z p q)) = mixed23 (angle23 z) (actions23 z)
  bias : ∀ z ∈ plate23, ∀ p q j, |mass21 (merge21 (Z z p q)) j - z.1 j| ≤ 10*‖z.2‖^2
  close : ∀ z ∈ plate23, ∀ p q, ‖Z z p q - Z (z.1,0) p q‖ ≤ 14*‖z.2‖

variable {Z : Chart23 d} {Ψ : Flows23 d}

theorem plate23_pair (hi : I ∈ cube20 2) (hh : ‖h‖ ≤ 1/64) : (I,h) ∈ plate23 :=
  ⟨hi,hh⟩

theorem Modes20.view23_zero (H : Modes20 ω a P (wave20 T v) ξ ρ) (L : Fin 2 → V →ₗᵢ[ℂ] V)
    (hi : I ∈ cube20 2) (b : Frequency d) (q : Angles19 2) :
    view23 L T v (I,0) b q = split21 (pack23 L (state21 T v (radii20 I) b q)) := by
  have he := view23_close L H.on (plate23_pair hi (h:=0) (by norm_num)) b q
  rw [norm_zero,mul_zero] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

theorem BlockFlow.continue23 (G : BlockFlow ω a P B T ρ c)
    (hv : ∀ j, ‖v j‖ = 1) (H : Modes20 ω a P (wave20 T v) ξ ρ)
    (W : Transport23 ω a a' P P' (wave20 T v) L)
    (hΨ : ∀ h, ‖h‖ ≤ 1/64 → ∃ D, Orbit23 D (wave20 T v) L h ∧
      Flow21 ω a' P' (modal23 D) (Ψ h)) :
    Continuation23 Ψ ω ξ ρ (shell23 L T v) := by
  have hm (w : Frequency 2 × Frequency 2) (hw : w ∈ plate23) (p : Angles19 d)
      (q : Angles19 2) : mass21 (merge21 (shell23 L T v w p q)) =
      mixed23 (angle23 w) (actions23 w) := by
    unfold shell23 view23 place23
    rw [merge21_split21]
    exact H.mass23 W (fit_plate23 hw) _ _
  refine ⟨?_,?_,hm,?_,?_⟩
  · intro w hw
    obtain ⟨D,hD,hf⟩ := hΨ w.2 hw.2
    exact G.shell23_torus hv H W hw hD hf
  · intro p q w hw
    exact (smoothAt_place23 (n:=⊤) hw (smoothAt_pack23 (L:=L) (T:=T) (v:=v) hw
      (Function.surjInv (baseCircle19_surj d) p) q)).analyticAt
  · intro w hw p q j
    rw [hm w hw,mixed_actions23 hw]
    exact target23_close _ (angle23_small hw) j
  intro w hw p q
  unfold shell23
  rw [H.view23_zero L hw.1]
  exact view23_close L H.on hw _ _

theorem Continuation23.track (H : Continuation23 Ψ ω ξ ρ Z)
    (hi : I ∈ cube20 2) (hh : ‖h‖ ≤ 1/64) (t : ℝ) (p : Angles19 d) (q : Angles19 2) :
    ‖(Ψ h t (p,Z (I,h) p q)).2 - (Ψ 0 t (p,Z (I,0) p q)).2‖ ≤ 14*‖h‖ := by
  have ha := H.tori _ (plate23_pair hi hh)
  have hb := H.tori _ (plate23_pair hi (h:=0) (by norm_num))
  rw [ha.rotate,hb.rotate]
  exact H.close _ (plate23_pair hi hh) _ _

end KAMDrift.MatrixNF

end
end

/- KAMModal.Dynamics -/
section

/-! A common physical flow for all carrier choices at fixed h. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a a' : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P P' : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c : ℝ}
  {v : Fin 2 → V} {A I R ν ξ h r : Frequency 2} {D : V →L[ℂ] V}
  {z : Frequency 2 × Frequency 2}
variable {L : Fin 2 → V →ₗᵢ[ℂ] V}

variable {F : MatrixData d}

theorem lane_commutes23 (h : Frequency 2) (B : HS) (x : V) :
    laneDiag23 h (mv (twin23 B) x) = mv (twin23 B) (laneDiag23 h x) := by
  apply lp.ext
  funext n
  rw [laneDiag23_diag h _ n,mv_apply,mv_apply,← tsum_mul_left]
  apply tsum_congr
  intro m
  rw [laneDiag23_diag h _ m]
  by_cases he : side23 n = side23 m
  · simp only [Function.comp_apply,he]
    ring
  rw [twin_entry23 B _ _ he,zero_mul,zero_mul,mul_zero]

structure Dynamics23 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (Ψ : Flows23 d) : Prop where
  flow : ∀ h, Flow21 ω a P (modal23 (laneDiag23 h)) (Ψ h)
  joint : Continuous (fun p : Frequency 2 × ℝ × Angles19 d × Bank21 2 => Ψ p.1 p.2.1 p.2.2)
  shifted : ∀ h b x, Shifted23 ω a P b (h ∘ side23) (fun t => (Ψ h t (baseCircle19 b,x)).2)
  conserved : ∀ h t p, (∑ j, mass21 (Ψ h t p).2 j = ∑ j, mass21 p.2 j) ∧
    modalEnergy23 (laneDiag23 h) (Ψ h t p).2 = modalEnergy23 (laneDiag23 h) p.2

theorem dynamics23 (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F)
    (ω : Frequency d) (a : ℕ → ℝ) :
    ∃ Ψ, Dynamics23 ω a (synth (twin23 ∘ F)) Ψ := by
  have hf := twin_wiener23 hw
  have hs := twin_anti23 ha
  obtain ⟨Ψ,hΨ,hm,hj⟩ := flow_family23 (D:=laneDiag23) hr hf hs ω a
    (fun h => (laneDiag23_diag h).symm) laneDiag23_isometry.continuous
  refine ⟨Ψ,hΨ,hj,fun h b x => (modal23_iff_shifted (laneDiag23_diag h)).mp
    ((hΨ h).solves b x),?_⟩
  rintro h t ⟨p,x⟩
  obtain ⟨b,rfl⟩ := baseCircle19_surj d p
  obtain ⟨hp,hk⟩ := field22_data hr hf hs ω b
  have hc (s : ℝ) (y : V) :
      laneDiag23 h (mv (synth (twin23 ∘ F) (path ω (lift b) s)) y) =
        mv (synth (twin23 ∘ F) (path ω (lift b) s)) (laneDiag23 h y) := by
    have hz : path ω (lift b) s ∈ strip d ρ := by
      rw [path_eq20]
      exact (real_lift _).mem hr
    rw [twin_synth23 hw hz]
    exact lane_commutes23 h _ _
  refine ⟨hm h t _,?_⟩
  simpa only [(hΨ h).zero] using ((hΨ h).solves b x).modal_energy (laneDiag23_diag h).symm
    ((laneDiag23_diag h).free a) hp hk hc t

end KAMDrift.MatrixNF

end
end

/- KAMModal.Observation -/
section

/-! Stability of slope recovery using only the two interleaved components.
No angular data or information about the KAM solution is needed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace

theorem lane_contract23 {x y : V} {i j : Fin 2} (h : i ≠ j) :
    ‖lane23 i x‖ ≤ ‖lane23 i x + lane23 j y‖ := by
  apply lp.norm_mono (by norm_num)
  intro n
  change ‖lane23 i x n‖ ≤ ‖lane23 i x n + lane23 j y n‖
  by_cases e : side23 n = i
  · simp [lane_apply23,e,h]
  simp [lane_apply23,e]

theorem lane_pair23 (x y : V) :
    ‖x‖ ≤ ‖lane23 0 x + lane23 1 y‖ ∧ ‖y‖ ≤ ‖lane23 0 x + lane23 1 y‖ := by
  constructor
  · simpa only [LinearIsometry.norm_map] using
      (lane_contract23 (x:=x) (y:=y) (by decide : (0:Fin 2) ≠ 1))
  rw [add_comm]
  simpa only [LinearIsometry.norm_map] using
    (lane_contract23 (x:=y) (y:=x) (by decide : (1:Fin 2) ≠ 0))

theorem lane_slope23 {x y : V} {r s e : ℝ} (he : 0 ≤ e) (hx : 1/2 ≤ ‖x‖)
    (hs : |s| ≤ 1/8) (hxy : ‖x-y‖ ≤ 2*e)
    (hp : ‖(r:ℂ) • x - (s:ℂ) • y‖ ≤ 2*e) : |r-s| ≤ 5*e := by
  have ht := norm_sub_le_norm_sub_add_norm_sub ((r:ℂ) • x) ((s:ℂ) • y) ((s:ℂ) • x)
  rw [← sub_smul,← Complex.ofReal_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    ← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev y x] at ht
  linarith only [ht,hp,he,mul_le_mul hs hxy (norm_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_left hx (abs_nonneg (r-s))]

theorem detuning_inverse23 {r s g k h l e : ℝ} (he : 0 ≤ e)
    (hg : |g| ≤ 5) (hr : |r| ≤ 1/8) (hs : |s| ≤ 1/8) (hl : |l| ≤ 1/64)
    (h1 : (1-r^2)*h = g*r) (h2 : (1-s^2)*l = k*s)
    (hd : |r-s| ≤ 5*e) (hk : |g-k| ≤ 48*e) : |h-l| ≤ 40*e := by
  have heq : (1-r^2)*(h-l) = (g+(r+s)*l)*(r-s) + (g-k)*s := by
    linear_combination h1 - h2
  have hu : |g+(r+s)*l| ≤ 6 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have ha := (abs_add_le r s).trans (add_le_add hr hs)
    linarith only [hg,mul_le_mul ha hl (abs_nonneg _) (by norm_num)]
  have hp : 9/10 ≤ 1-r^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg r) hr 2
    rw [sq_abs] at hh
    linarith only [hh]
  have hb := (congrArg abs heq).trans_le (abs_add_le _ _)
  rw [abs_mul,abs_of_pos (show 0 < 1-r^2 by linarith only [hp]),abs_mul,abs_mul] at hb
  linarith only [he,hb,mul_le_mul_of_nonneg_right hp (abs_nonneg (h-l)),
    mul_le_mul hu hd (abs_nonneg _) (by norm_num),mul_le_mul hk hs (abs_nonneg _) (by positivity)]

end KAMDrift.MatrixNF

end
end

/- KAMModal.Family -/
section

/-! A compact family of disjoint tori at each fixed detuning. Including
the detuning coordinate gives a joint closed embedding of the full plate. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c : ℝ} {h : Frequency 2}
  {v : Fin 2 → V} {A I R ν ξ : Frequency 2}

variable {Ψ : Flows23 d} {L : Fin 2 → V →ₗᵢ[ℂ] V}
theorem Continuation23.disjoint {Z : Chart23 d} (H : Continuation23 Ψ ω ξ ρ Z)
    {I' : Frequency 2} (hi : I ∈ cube20 2) (hi' : I' ∈ cube20 2) (hn : I ≠ I')
    (hh : ‖h‖ ≤ 1/64) : Disjoint (image22 (Z (I,h))) (image22 (Z (I',h))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,he⟩
  have ha := plate23_pair hi hh
  have hb := plate23_pair hi' hh
  have he' : Z (I',h) q.1 q.2 = Z (I,h) p.1 p.2 := congrArg Prod.snd he
  exact hn (recover23 ha hb
    ((H.mass _ ha p.1 p.2).symm.trans ((congrArg (mass21 ∘ merge21) he'.symm).trans
      (H.mass _ hb q.1 q.2))))

theorem Continuation23.fiber_injective {Z : Chart23 d} (H : Continuation23 Ψ ω ξ ρ Z)
    (hh : ‖h‖ ≤ 1/64) (p : Angles19 d) :
    Function.Injective (fun z : ↥(cube20 2) × Angles19 2 => Z (z.1,h) p z.2) := by
  rintro ⟨⟨I,hi⟩,q⟩ ⟨⟨I',hi'⟩,q'⟩ he
  change Z (I,h) p q = Z (I',h) p q' at he
  have hiq : I = I' := by
    by_contra hn
    exact (Set.disjoint_left.mp (H.disjoint hi hi' hn hh)) ⟨(p,q),rfl⟩
      ⟨(p,q'),Prod.ext rfl he.symm⟩
  subst I'
  have heq : (p,q) = (p,q') := (H.tori _ (plate23_pair hi hh)).embedding.injective
    (Prod.ext rfl he)
  obtain rfl := (Prod.mk.inj heq).2
  rfl

abbrev Domain23 (d : ℕ) := ↥plate23 × Angles19 d × Angles19 2

def graph23 (Z : Chart23 d) (p : Domain23 d) :=
  (p.1.val.2,p.2.1,Z p.1.val p.2.1 p.2.2)

theorem plate23_compact : IsCompact plate23 := by
  have he : {h : Frequency 2 | ‖h‖ ≤ 1/64} = Metric.closedBall 0 (1/64) := by
    ext h
    simp [Metric.mem_closedBall]
  rw [plate23,he]
  exact (isCompact_Icc : IsCompact (cube20 2)).prod (isCompact_closedBall _ _)

theorem Continuation23.graph_injective {Z : Chart23 d} (H : Continuation23 Ψ ω ξ ρ Z) :
    Function.Injective (graph23 Z) := by
  rintro ⟨⟨⟨I,h⟩,hi⟩,p,q⟩ ⟨⟨⟨I',h'⟩,hi'⟩,p',q'⟩ he
  change (h,p,Z (I,h) p q) = (h',p',Z (I',h') p' q') at he
  obtain ⟨rfl,he'⟩ := Prod.mk.inj he
  obtain ⟨rfl,he''⟩ := Prod.mk.inj he'
  have e : ((⟨I,hi.1⟩ : ↥(cube20 2)),q) = (⟨I',hi'.1⟩,q') :=
    H.fiber_injective hi.2 p he''
  obtain ⟨es,rfl⟩ := Prod.mk.inj e
  have : I = I' := congrArg Subtype.val es
  subst I'
  rfl

theorem BlockFlow.graph_continuous23 (G : BlockFlow ω a P B T ρ c) (v : Fin 2 → V) :
    Continuous (graph23 (shell23 L T v)) := by
  obtain ⟨U,hU,hθ⟩ := G.descend19
  have hangle : Continuous (fun p : Domain23 d => angle23 p.1.val) :=
    (analytic_fit23.1.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
      fun p => p.1.property)
  have hrad : Continuous (fun p : Domain23 d => radii23 p.1.val) :=
    analytic_fit23.2.2.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_fst)
      fun p => p.1.property
  let X := fun (p : Domain23 d) (j : Fin 2) =>
    amplitudes19 (radii23 p.1.val) p.2.2 j • U p.2.1 (v j)
  have hx : Continuous X := by
    refine continuous_pi fun j => ?_
    have hq : Continuous (fun p : Domain23 d => (p.2.2 j : ℂ)) := by fun_prop
    exact (((Complex.continuous_ofReal.comp ((continuous_apply j).comp hrad)).mul hq).smul
      ((hU.comp continuous_snd.fst).clm_apply (continuous_const (y:=v j))))
  have he : graph23 (shell23 L T v) = fun p : Domain23 d =>
      (p.1.val.2,p.2.1,place23 (angle23 p.1.val) (pack23 L (X p))) := by
    funext p
    have hid : U p.2.1 = T (lift (Function.surjInv (baseCircle19_surj d) p.2.1)) := by
      rw [← hθ,Function.surjInv_eq (baseCircle19_surj d)]
    simp only [graph23,shell23,view23,X,hid]
    rfl
  rw [he]
  refine ((continuous_subtype_val.comp continuous_fst).snd).prodMk
    (continuous_snd.fst.prodMk (continuous_split21.comp (continuous_pi fun j => ?_)))
  have hx' := (pack23 L).continuous.comp hx
  have h0 := (continuous_apply 0).comp hx'
  have h1 := (continuous_apply 1).comp hx'
  have hc (j : Fin 2) := Complex.continuous_ofReal.comp ((continuous_apply j).comp hangle)
  fin_cases j
  · exact h0.add ((hc 1).smul h1)
  · exact h1.sub ((hc 0).smul h0)

theorem BlockFlow.graph_embedding23 (G : BlockFlow ω a P B T ρ c)
    (H : Continuation23 Ψ ω ξ ρ (shell23 L T v)) :
    IsClosedEmbedding (graph23 (shell23 L T v)) := by
  let inst : CompactSpace ↥plate23 := isCompact_iff_compactSpace.mp plate23_compact
  exact (G.graph_continuous23 (L:=L) v).isClosedEmbedding H.graph_injective

end KAMDrift.MatrixNF

end
end

/- KAMModal.Decode -/
section

/-! The physical bank reveals the signed slope and hence the detuning
without having to know either nominal action or any of the phases. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a a' : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P P' : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c : ℝ}
  {v : Fin 2 → V} {A I R ν ξ h r : Frequency 2} {D : V →L[ℂ] V}
  {z : Frequency 2 × Frequency 2}
variable {L : Fin 2 → V →ₗᵢ[ℂ] V}

def offsetGap23 (z : Frequency 2 × Frequency 2) :=
  gap21 (mixed23 (angle23 z) (actions23 z))

theorem small_angle23 (hz : z ∈ plate23) (j : Fin 2) : |angle23 z j| ≤ 1/8 := by
  linarith only [angle23_small hz j,show ‖z.2‖ ≤ 1/64 from hz.2]

theorem offsetGap23_eq (hz : z ∈ plate23) :
    offsetGap23 z = gap21 z.1 - z.2 0*angle23 z 0 - z.2 1*angle23 z 1 := by
  unfold offsetGap23 gap21
  rw [(fit_plate23 hz).plus,(fit_plate23 hz).minus]
  ring

theorem offsetGap23_bound (hz : z ∈ plate23) : |offsetGap23 z| ≤ 5 := by
  have hb (j : Fin 2) : |z.2 j*angle23 z j| ≤ 1/64*(1/8) := by
    rw [abs_mul]
    exact mul_le_mul (plate23_small hz j) (small_angle23 hz j) (abs_nonneg _) (by norm_num)
  have hr : Real.sqrt 2 ≤ 3/2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [offsetGap23_eq hz]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) (hb 1)).trans ?_)
  rw [abs_of_pos (gap21_pos hz.1)]
  linarith only [hr,(gap21_bound hz.1).2,hb 0]

theorem decode_h23 (hz : z ∈ plate23) (j : Fin 2) :
    (1-(angle23 z j)^2)*z.2 j = offsetGap23 z * angle23 z j := by
  rw [offsetGap23_eq hz]
  fin_cases j
  · change (1-(angle23 z 0)^2)*z.2 0 = _ * angle23 z 0
    linear_combination -(fit_plate23 hz).turn0
  · change (1-(angle23 z 1)^2)*z.2 1 = _ * angle23 z 1
    linear_combination -(fit_plate23 hz).turn1

theorem merge_distance23 (x y : Bank21 2) (j : Fin 2) :
    ‖merge21 x j - merge21 y j‖ ≤ 2*‖x-y‖ := by
  have he : merge21 x j - merge21 y j = merge21 (x-y) j := by
    fin_cases j <;> simp [merge21] <;> abel
  rw [he]
  exact (norm_le_pi_norm _ j).trans (merge_lip21 _)

theorem merge_norm23 {x : Bank21 2} (hz : z ∈ plate23)
    (hx : mass21 (merge21 x) = mixed23 (angle23 z) (actions23 z)) (j : Fin 2) :
    ‖merge21 x j‖ ≤ 3 := by
  have ht := congrFun hx j
  rw [mixed_actions23 hz] at ht
  change ‖merge21 x j‖^2 = _ at ht
  have hu := (abs_le.mp (target23_close z.1 (angle23_small hz) j)).2
  nlinarith only [ht,hu,small_sq22 (normSmall23 hz),sq_abs ‖z.2‖,show z.1 j ≤ 2 from hz.1.2 j,
    sq_nonneg (‖merge21 x j‖-3)]

theorem obs_gap23 {x y : Bank21 2} {w : Frequency 2 × Frequency 2}
    (hz : z ∈ plate23) (hw : w ∈ plate23)
    (hx : mass21 (merge21 x) = mixed23 (angle23 z) (actions23 z))
    (hy : mass21 (merge21 y) = mixed23 (angle23 w) (actions23 w)) :
    |offsetGap23 z - offsetGap23 w| ≤ 48*‖x-y‖ := by
  have hb (j : Fin 2) : |mass21 (merge21 x) j - mass21 (merge21 y) j| ≤ 12*‖x-y‖ := by
    have ha := (abs_norm_sub_norm_le (merge21 x j) (merge21 y j)).trans (merge_distance23 x y j)
    unfold mass21
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖merge21 x j‖ + ‖merge21 y j‖)]
    linarith only [mul_le_mul (add_le_add (merge_norm23 hz hx j) (merge_norm23 hw hy j))
      ha (abs_nonneg _) (by norm_num)]
  unfold offsetGap23
  rw [← hx,← hy,gap21_eq,gap21_eq,sub_sub_sub_comm,← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+Real.sqrt 2)]
  have ht : 1+Real.sqrt 2 ≤ 3 := by nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith only [mul_le_mul ht (hb 1) (abs_nonneg _) (by norm_num),hb 0]

end KAMDrift.MatrixNF

end
end

/- KAMModal.Separation -/
section

/-! Label-free separation. The estimate compares different actions,
different angles, and even different carriers. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a a' : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P P' : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c : ℝ}
  {v : Fin 2 → V} {A I R ν ξ h r : Frequency 2} {D : V →L[ℂ] V}
  {z : Frequency 2 × Frequency 2}

variable {w : Frequency 2 × Frequency 2}

theorem lane_dist23 {x y : Bank21 2} (hw : w ∈ plate23)
    (hx : ∀ j, 1/2 ≤ ‖x j‖)
    (j : Fin 2) :
    |angle23 z j - angle23 w j| ≤ 5 * ‖place23 (angle23 z) (pack23 lane23 x) -
      place23 (angle23 w) (pack23 lane23 y)‖ := by
  have h := merge_distance23 (place23 (angle23 z) (pack23 lane23 x))
    (place23 (angle23 w) (pack23 lane23 y))
  let e := ‖place23 (angle23 z) (pack23 lane23 x) - place23 (angle23 w) (pack23 lane23 y)‖
  have he : 0 ≤ e := norm_nonneg _
  have hl (i : Fin 2) : ‖shear23 (angle23 z) (pack23 lane23 x) i -
      shear23 (angle23 w) (pack23 lane23 y) i‖ ≤ 2 * e := by
    specialize h i
    unfold place23 at h
    rw [merge21_split21,merge21_split21] at h
    exact h
  have h0 := hl 0
  have h1 := hl 1
  simp only [shear23,Matrix.cons_val_zero,Matrix.cons_val_one,pack_apply23,
    add_sub_add_comm,sub_sub_sub_comm] at h0 h1
  rw [← map_sub,← map_smul,← map_smul,← map_sub] at h0
  rw [← map_sub,← map_smul,← map_smul,← map_sub,sub_eq_neg_add,← map_neg] at h1
  have ha := (lane_pair23 _ _).1.trans h0
  have hb := (lane_pair23 _ _).2.trans h0
  have hc := (lane_pair23 _ _).1.trans h1
  have hd := (lane_pair23 _ _).2.trans h1
  rw [norm_neg] at hc
  fin_cases j
  · exact lane_slope23 (r:=angle23 z 0) (y:=y 0) he (hx 0) (small_angle23 hw 0) ha hc
  · exact lane_slope23 (r:=angle23 z 1) (y:=y 1) he (hx 1) (small_angle23 hw 1) hd hb

theorem shell_slope23 (ho : ∀ b, Orthonormal ℂ (wave20 T v b))
    (hz : z ∈ plate23) (hw : w ∈ plate23) (p p' : Angles19 d) (q q' : Angles19 2)
    {T' : Point d → V →L[ℂ] V} {v' : Fin 2 → V} (j : Fin 2) :
    |angle23 z j - angle23 w j| ≤
      5*‖shell23 lane23 T v z p q - shell23 lane23 T' v' w p' q'‖ := by
  unfold shell23 view23
  apply lane_dist23 hw
  intro i
  rw [state22_norm ho]
  unfold radii23 radii20
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have ht := (abs_le.mp (actions23_close hz i)).1
  have hb : 1/4 ≤ actions23 z i := by
    linarith only [ht,show 1 ≤ z.1 i from hz.1.1 i,small_sq22 (normSmall23 hz)]
  exact (Real.le_sqrt (by norm_num) ((actions23_bounds hz i).1.le)).mpr (by linarith only [hb])

theorem Continuation23.inverse {Ψ Ψ' : Flows23 d} {ω' : Frequency d} {ρ' : ℝ}
    {T' : Point d → V →L[ℂ] V} {v' : Fin 2 → V}
    (H : Continuation23 Ψ ω ξ ρ (shell23 lane23 T v))
    (H' : Continuation23 Ψ' ω' ν ρ' (shell23 lane23 T' v'))
    (ho : ∀ b, Orthonormal ℂ (wave20 T v b))
    (hz : z ∈ plate23) (hw : w ∈ plate23) (p p' : Angles19 d) (q q' : Angles19 2) :
    ‖z.2 - w.2‖ ≤ 40*‖shell23 lane23 T v z p q - shell23 lane23 T' v' w p' q'‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact detuning_inverse23 (norm_nonneg _) (offsetGap23_bound hz)
    (small_angle23 hz j) (small_angle23 hw j) (plate23_small hw j)
    (decode_h23 hz j) (decode_h23 hw j) (shell_slope23 ho hz hw p p' q q' j)
    (obs_gap23 hz hw (H.mass _ hz p q) (H'.mass _ hw p' q'))

def physicalGraph23 (Z : Chart23 d) (p : Domain23 d) :=
  (p.2.1,Z p.1.val p.2.1 p.2.2)

theorem BlockFlow.physical_embedding23 (G : BlockFlow ω a P B T ρ c)
    {Ψ : Flows23 d} (H : Continuation23 Ψ ω ξ ρ (shell23 lane23 T v))
    (ho : ∀ b, Orthonormal ℂ (wave20 T v b)) :
    IsClosedEmbedding (physicalGraph23 (shell23 lane23 T v)) := by
  let inst : CompactSpace ↥plate23 := isCompact_iff_compactSpace.mp plate23_compact
  apply (G.graph_continuous23 (L:=lane23) v).snd.isClosedEmbedding
  intro x y he
  apply H.graph_injective
  refine Prod.ext ?_ he
  have hd := H.inverse H ho x.1.property y.1.property x.2.1 y.2.1 x.2.2 y.2.2
  have hs : shell23 lane23 T v x.1.val x.2.1 x.2.2 = shell23 lane23 T v y.1.val y.2.1 y.2.2 :=
    congrArg Prod.snd he
  rw [hs,sub_self,norm_zero,mul_zero] at hd
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hd)


theorem Continuation23.track_both {Ψ : Flows23 d}
    (H : Continuation23 Ψ ω ξ ρ (shell23 lane23 T v))
    (ho : ∀ b, Orthonormal ℂ (wave20 T v b))
    (hz : z ∈ plate23) (t : ℝ) (p : Angles19 d) (q : Angles19 2) :
    let e := ‖(Ψ z.2 t (p,shell23 lane23 T v z p q)).2 -
      (Ψ 0 t (p,shell23 lane23 T v (z.1,0) p q)).2‖
    ‖z.2‖/40 ≤ e ∧ e ≤ 14*‖z.2‖ := by
  refine ⟨?_,H.track hz.1 hz.2 t p q⟩
  have h0 := plate23_pair hz.1 (h:=0) (by norm_num)
  rw [(H.tori z hz).rotate,(H.tori _ h0).rotate]
  have hi := H.inverse H ho hz h0 (rotate19 ω p t) (rotate19 ω p t)
    (rotate19 (ξ + root21 z.1) q t) (rotate19 (ξ + root21 z.1) q t)
  rw [sub_zero] at hi
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 40)).mpr (by rw [mul_comm]; exact hi)

end KAMDrift.MatrixNF

end
end

/- KAMModal.Bundle -/
section

/-! A common Diophantine set and one common physical flow per detuning.
The prescribed input drive is duplicated on even and odd coordinates.
The two physical components retain their fixed quartic interaction. -/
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

def Modal23 (ω : Frequency d) (a : ℕ → ℝ) (f : MatrixData d) (φ : ℕ → ℕ)
    (T : Point d → V →L[ℂ] V) (ρ M γ t : ℝ) (J : Set (Frequency d × Frequency 2)) :=
  ∃ (Ψ : Flows23 d) (ξ : Site22 → Frequency 2),
    Dynamics23 ω (a ∘ key23) (synth (twin23 ∘ f)) Ψ ∧ Simul22 ω ξ γ t ∧
    ∀ i : Site22, Function.Injective (φ ∘ i) →
      ∃ (v : Fin 2 → V) (δ : ℝ), Selected20 ω a (synth f) T i ρ M v (ξ i) ∧
        Continuation23 Ψ ω (ξ i) ρ (shell23 lane23 T v) ∧
        IsClosedEmbedding (physicalGraph23 (shell23 lane23 T v)) ∧
        (∀ z ∈ plate23, ∀ t p q,
          let e := ‖(Ψ z.2 t (p,shell23 lane23 T v z p q)).2 -
            (Ψ 0 t (p,shell23 lane23 T v (z.1,0) p q)).2‖
          ‖z.2‖/40 ≤ e ∧ e ≤ 14*‖z.2‖) ∧
        0 < δ ∧ δ ≤ γ ∧ ∀ I, (ω,I) ∈ J →
          Free18 (Fin.append (ξ i + root21 I) ω) δ (t+1)

def Bundle23 (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ) (φ : ℕ → ℕ)
    (F : Frequency d → MatrixData d) (G : Frequency d → Point d → V →L[ℂ] V)
    (ρ M γ t ε : ℝ) :=
  ∃ J K, Region21 S ε J K ∧
    ∀ ω ∈ S, Modal23 ω (A ω ∘ φ) (F ω) φ (G ω) (ρ/2) M γ t J

theorem Atlas20.bundle23 (H : Atlas20 S A φ F D G Q ρ γ τ M b c L s)
    (hr : 0 < ρ) (hf : ∀ x ∈ S, Wiener ρ (F x) ∧ Anti (F x))
    (ht : 2+(d:ℝ) < t) (hst : s ≤ t) (he : 0 < ε) (he' : ε < 1) :
    Bundle23 S A φ F G ρ M γ t ε := by
  obtain ⟨J,K,hJ,hf'⟩ := H.detune ht hst he he'
  refine ⟨J,K,hJ,fun x hx => ?_⟩
  obtain ⟨ξ,hs,hm⟩ := hf' x hx
  obtain ⟨hw,ha⟩ := hf x hx
  obtain ⟨Ψ,hΨ⟩ := dynamics23 hr hw ha x ((A x ∘ φ) ∘ key23)
  refine ⟨Ψ,ξ,hΨ,hs,fun i hi => ?_⟩
  obtain ⟨v,δ,hv,_,hd,hg,hF⟩ := hm i hi
  have g := H.base.family.flow x hx
  have htori : Continuation23 Ψ x (ξ i) (ρ/2) (shell23 lane23 (G x) v) :=
    g.continue23 (fun j => (hv.1 j).1) hv.2 (twin_transport23 hw hr _)
      (fun h _ => ⟨laneDiag23 h,twin_orbit23 _ _,hΨ.flow h⟩)
  exact ⟨v,δ,hv,htori,g.physical_embedding23 htori hv.2.on,
    fun _ hz => htori.track_both hv.2.on hz,hd,hg,hF⟩

variable {R₀ : ℝ} {Ω : Set (Frequency (d+1))} {A₀ : Frequency (d+1) → ℕ → ℝ}
  {F₀ : Frequency (d+1) → MatrixData (d+1)}

theorem modal_kam23 (hD : 0 ≤ R₀) (ht : (d:ℝ)+2 < s) (hτ : 13*s ≤ τ)
    (hg : 0 < γ) (hγ : γ ≤ 1/5)
    (hc : IsCompact Ω) (hb : ∀ x ∈ Ω, ∀ j, |x j| ≤ R₀)
    (hv : ENNReal.ofReal (80*pairCost d R₀ s * γ) < volume Ω)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ τ * γ^2)
    (h : Seed19 Ω A₀ F₀ ρ M (γ^2/1024)) (φ : ℕ → ℕ) :
    ∃ S, Large Ω S (80*pairCost d R₀ s * γ) ∧
      ∃ G, ∀ ε : ℝ, 0 < ε → ε < 1 → Bundle23 S A₀ φ F₀ G ρ M γ (s+1) ε := by
  obtain ⟨S,hS,B,T,Q,H,_⟩ := twisted_kam20 hD ht hτ hg hγ hc hb hv hr hm hs h φ
  refine ⟨S,hS,T,fun _ he he' => H.bundle23 hr ?_ (by push_cast; linarith)
    (by linarith) he he'⟩
  intro x hx
  have hw := h.input x (hS.sub hx)
  exact ⟨hw.1,hw.2.1⟩

end KAMDrift.MatrixNF

end
end

/- KAMModal.Example -/
section

/-! A fixed infinite-rank example. We explicitly instantiate the
distinct-level requirement to rule out a vacuous family. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
open scoped InnerProductSpace

def drive23 := synth (twin23 ∘ forcing amplitude20)

def Witness23 (ω : Frequency 2) (K : Set (Frequency 2 × ℝ)) :=
  ∃ (Ψ : Flows23 2) (ν : Frequency 2) (δ u : ℝ) (Z : Chart23 2),
    Dynamics23 ω (sizes20 ∘ key23) drive23 Ψ ∧ (ω,u) ∈ K ∧ 0 < δ ∧
    Free18 (Fin.append ν ω) δ 6 ∧
    ∀ h : Frequency 2, ‖h‖ ≤ 1/64 →
      Torus21 (Ψ h) ω ν (1/2) (Z (same21 u,h)) ∧
      ∀ t p q,
        let e := ‖(Ψ h t (p,Z (same21 u,h) p q)).2 - (Ψ 0 t (p,Z (same21 u,0) p q)).2‖
        ‖h‖/40 ≤ e ∧ e ≤ 14*‖h‖

theorem witness23 {S : Set (Frequency 2)} {ω : Frequency 2}
    {J : Set (Frequency 2 × Frequency 2)} {K : Set (Frequency 2 × ℝ)}
    {T : Point 2 → V →L[ℂ] V}
    (hR : Region21 S (1/100) J K) (hw : ω ∈ S)
    (H : Modal23 ω sizes20 (forcing amplitude20) repeats18 T (1/2) (mass 1 amplitude20)
      (maxGamma 4) 5 J) : Witness23 ω K := by
  obtain ⟨u,hu⟩ := hR.line_nonempty (by norm_num) hw
  obtain ⟨Ψ,ξ,hΨ,_,hi⟩ := H
  obtain ⟨v,δ,_,hc,_,ht,hd,_,hf⟩ := hi (sites19 2) (sites19_inj 2)
  have hj := hR.includes _ hu
  let I := same21 u
  have hI : I ∈ cube20 2 := (hR.square hj).2
  refine ⟨Ψ,ξ (sites19 2) + root21 I,δ,u,shell23 lane23 T v,hΨ,hu,hd,?_,?_⟩
  · have hn := hf I hj
    norm_num at hn
    exact hn
  intro h hh
  exact ⟨hc.tori _ (plate23_pair hI hh),ht _ (plate23_pair hI hh)⟩

theorem modal_example23 :
    0 < amplitude20 ∧
    (∀ i, Set.Infinite {j | sizes20 j = levels20 i}) ∧
    (∀ θ, ¬ Module.Finite ℂ (LinearMap.range (mv (drive23 (lift θ))).toLinearMap)) ∧
    (∀ h : Frequency 2, ‖laneDiag23 h‖ = ‖h‖) ∧
    (∀ h x v, fderiv ℝ (modalEnergy23 (laneDiag23 h)) x v =
      ∑ j, ⟪(-Complex.I) • modal23 (laneDiag23 h) x j,v j⟫_ℝ) ∧
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    (∀ ω ∈ S, ∀ b : Frequency 2, ∀ T : ℝ, T ≠ 0 →
      ¬ Function.Periodic (fun t : ℝ => drive23 (lift (b+t • ω))) T) ∧
    ∃ G : Frequency 2 → Point 2 → V →L[ℂ] V, ∃ J K, Region21 S (1/100) J K ∧
      ∀ ω ∈ S, Modal23 ω sizes20 (forcing amplitude20) repeats18 (G ω) (1/2)
        (mass 1 amplitude20) (maxGamma 4) 5 J ∧ Witness23 ω K := by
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
  obtain ⟨J,K,hJ,hF⟩ := H.bundle23 (t:=5) zero_lt_one (fun _ _ => ⟨hw,ha'⟩)
    (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 1/100) (by norm_num)
  have eq (b : Frequency 2) : drive23 (lift b) = twin23 (drive20 (lift b)) :=
    twin_synth23 hw ((real_lift _).mem zero_lt_one)
  refine ⟨he,hi,fun θ => ?_,norm_laneDiag23,
    fun h => hamilton23 (laneDiag23_diag h).symm,S,hS,?_,
    T,J,K,hJ,fun x hx => ⟨hF x hx,witness23 hJ hx (hF x hx)⟩⟩
  · rw [eq]
    exact twin_rank23 _ (hr θ)
  intro x hx b t ht hp
  apply (haper x hx).2 b t ht
  intro s
  apply twin_inj23
  change twin23 (drive20 (lift (b + (s+t) • x))) = twin23 (drive20 (lift (b + s • x)))
  rw [← eq,← eq]
  exact hp s

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMModal.Edge -/
section

noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory

def edge23 : Frequency 2 := ![1/64,-1/128]

theorem edge23_norm : ‖edge23‖ = 1/64 := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j => ?_
    fin_cases j <;> norm_num [edge23,Real.norm_eq_abs]
  simpa [edge23,Real.norm_eq_abs] using norm_le_pi_norm edge23 0

theorem Witness23.edge {ω : Frequency 2} {K : Set (Frequency 2 × ℝ)}
    (hw : Witness23 ω K) :
    ∃ (Ψ : Flows23 2) (ν : Frequency 2) (δ u : ℝ) (Z : Chart23 2),
      Dynamics23 ω (sizes20 ∘ key23) drive23 Ψ ∧ (ω,u) ∈ K ∧
      0 < δ ∧ Free18 (Fin.append ν ω) δ 6 ∧
      Torus21 (Ψ edge23) ω ν (1/2) (Z (same21 u,edge23)) ∧
      Torus21 (Ψ 0) ω ν (1/2) (Z (same21 u,0)) ∧
      ∀ t p q,
        let e := ‖(Ψ edge23 t (p,Z (same21 u,edge23) p q)).2 -
          (Ψ 0 t (p,Z (same21 u,0) p q)).2‖
        1/2560 ≤ e ∧ e ≤ 7/32 := by
  obtain ⟨Ψ,ν,δ,u,Z,hΨ,hu,hd,hf,ht⟩ := hw
  obtain ⟨he,hb⟩ := ht edge23 edge23_norm.le
  refine ⟨Ψ,ν,δ,u,Z,hΨ,hu,hd,hf,he,(ht 0 (by norm_num)).1,?_⟩
  intro t p q
  have h := hb t p q
  rw [edge23_norm] at h
  norm_num at h ⊢
  exact h

end KAMDrift.MatrixNF.TwoAngles

end
end

/- KAMCross.Spec -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace

def plate24 := cube20 2 ×ˢ {h : ℝ | |h| ≤ 1/64} ×ˢ {l : ℝ | |l| ≤ 1/64}

structure Fit24 (I : Frequency 2) (h l : ℝ) (r A : Frequency 2) : Prop where
  turn0 : (gap21 I - 2*l - h*r 1)*r 0 = h
  turn1 : (gap21 I + 2*l - h*r 0)*r 1 = h
  plus : root21 (mixed23 r A) 0 = root21 I 0 - l + h*r 0
  minus : root21 (mixed23 r A) 1 = root21 I 1 - l - h*r 1
  small : ∀ j, |r j| ≤ 6*|h|
  close : ∀ j, |A j - I j| ≤ |l|+118*h^2
  pos : ∀ j, 0 < A j

def det24 (h : ℝ) := laneDiag23 (![h,-h])

end KAMDrift.MatrixNF

end
end

/- KAMCross.Exchange -/
section

/-! Exchange the entire pair of interleaved subspaces, preserving every coefficient. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

def mate24 (n : ℕ) := slot23 (1 - side23 n) (key23 n)

theorem mate24_slot (j : Fin 2) (n : ℕ) :
    mate24 (slot23 j n) = slot23 (1-j) n := by simp [mate24]

theorem mate24_inv : Function.Involutive mate24 := by
  apply at_slots23
  intro j n
  rw [mate24_slot,mate24_slot,sub_sub_cancel]

def swapIso24 : V →ₗᵢ[ℂ] V :=
  copy23 mate24 mate24_inv.injective mate24 mate24_inv (fun _ => True)
    (fun n => iff_of_true trivial ⟨mate24 n,mate24_inv n⟩)

def flip24 : V →L[ℂ] V := swapIso24.toContinuousLinearMap

theorem flip24_slot (x : V) (j : Fin 2) (n : ℕ) :
    flip24 x (slot23 j n) = x (slot23 (1-j) n) := by
  change x (mate24 (slot23 j n)) = _
  rw [mate24_slot]

theorem flip24_norm (x : V) : ‖flip24 x‖ = ‖x‖ := swapIso24.norm_map x

theorem flip24_inv (x : V) : flip24 (flip24 x) = x := by
  apply lp.ext
  funext n
  change x (mate24 (mate24 n)) = _
  rw [mate24_inv n]

theorem flip24_symm : Sym23 flip24 := by
  intro x y
  have he : ⟪flip24 x,flip24 (flip24 y)⟫_ℂ = ⟪x,flip24 y⟫_ℂ :=
    swapIso24.inner_map_map x (flip24 y)
  rw [flip24_inv] at he
  exact he

theorem flip24_lane (j : Fin 2) (x : V) : flip24 (lane23 j x) = lane23 (1-j) x := by
  apply lp.ext
  funext i
  revert i
  apply at_slots23
  intro k n
  rw [flip24_slot,lane_slot23,lane_slot23]
  fin_cases j <;> fin_cases k <;> simp

end KAMDrift.MatrixNF

end
end

/- KAMCross.ExchangeModes -/
section

/-! The two orthogonal standing-wave copies of the carrier Hilbert space. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

private def standing24 (s : ℂ) (hs : ‖s‖ = 1) : V →ₗᵢ[ℂ] V where
  toFun x := (Real.sqrt 2 : ℂ)⁻¹ • (lane23 0 x + s • lane23 1 x)
  map_add' x y := by simp only [map_add,smul_add]; abel
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply, smul_add]
    rw [smul_comm s c, smul_comm (Real.sqrt 2 : ℂ)⁻¹ c,smul_comm (Real.sqrt 2 : ℂ)⁻¹ c]
  norm_map' x := by
    have ho : ⟪lane23 0 x, s • lane23 1 x⟫_ℂ = 0 := by
      rw [inner_smul_right,lane_orth23 (by decide),mul_zero]
    change ‖(Real.sqrt 2 : ℂ)⁻¹ • (lane23 0 x + s • lane23 1 x)‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_smul,mul_pow,norm_inv,inv_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (by norm_num),sq (‖_ + _‖),
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,norm_smul,hs,
      LinearIsometry.norm_map,LinearIsometry.norm_map]
    ring

def even24 : V →ₗᵢ[ℂ] V := standing24 1 (by simp)
def odd24 : V →ₗᵢ[ℂ] V := standing24 (-1) (by simp)

theorem even24_apply (x : V) :
    even24 x = (Real.sqrt 2 : ℂ)⁻¹ • (lane23 0 x + lane23 1 x) := by
  change (Real.sqrt 2 : ℂ)⁻¹ • (lane23 0 x + (1:ℂ) • lane23 1 x) = _
  rw [one_smul]

theorem odd24_apply (x : V) :
    odd24 x = (Real.sqrt 2 : ℂ)⁻¹ • (lane23 0 x - lane23 1 x) := by
  change (Real.sqrt 2 : ℂ)⁻¹ • (lane23 0 x + (-1:ℂ) • lane23 1 x) = _
  rw [neg_smul,one_smul,sub_eq_add_neg]

theorem flip24_even (x : V) : flip24 (even24 x) = even24 x := by
  rw [even24_apply,map_smul,map_add,flip24_lane,flip24_lane,sub_zero,sub_self,add_comm]

theorem flip24_odd (x : V) : flip24 (odd24 x) = -odd24 x := by
  rw [odd24_apply,map_smul,map_sub,flip24_lane,flip24_lane,sub_zero,sub_self,← smul_neg,neg_sub]

theorem det24_even (h : ℝ) (x : V) : det24 h (even24 x) = (h:ℂ) • odd24 x := by
  rw [even24_apply,odd24_apply,det24,map_smul,map_add,laneDiag23_lane,laneDiag23_lane,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_zero,Complex.ofReal_neg,neg_smul,← sub_eq_add_neg,
    ← smul_sub,smul_comm]

theorem det24_odd (h : ℝ) (x : V) : det24 h (odd24 x) = (h:ℂ) • even24 x := by
  rw [even24_apply,odd24_apply,det24,map_smul,map_sub,laneDiag23_lane,laneDiag23_lane,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_zero,Complex.ofReal_neg,neg_smul,sub_neg_eq_add,
    ← smul_add,smul_comm]

theorem orth24 (x y : V) : ⟪even24 x,odd24 y⟫_ℂ = 0 := by
  rw [even24_apply,odd24_apply,inner_smul_left,inner_smul_right,inner_add_left,
    inner_sub_right,inner_sub_right,lane_orth23 (show (0:Fin 2) ≠ 1 by decide),
    lane_orth23 (show (1:Fin 2) ≠ 0 by decide),LinearIsometry.inner_map_map,
    LinearIsometry.inner_map_map]
  ring

end KAMDrift.MatrixNF

end
end

/- KAMCross.Chart -/
section

/-! A graph over the symmetric sector. The graph correction is in the
antisymmetric sector and is carried by the opposite normal mode. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {ρ : ℝ}

def mix24 (r : Frequency 2) (x : Bank21 2) : Bank21 2 :=
  ![even24 (x 0) + (r 1:ℂ) • odd24 (x 1),even24 (x 1) - (r 0:ℂ) • odd24 (x 0)]

def place24 (r : Frequency 2) (x : Bank21 2) := split21 (mix24 r x)

theorem mix24_hol (r : Frequency 2) : Differentiable ℂ (mix24 r) := by
  refine differentiable_pi.mpr fun j => ?_
  fin_cases j <;> simp [mix24] <;> fun_prop

theorem ortho24_sq (x y : V) :
    ‖even24 x + odd24 y‖^2 = ‖x‖^2 + ‖y‖^2 := by
  rw [sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (orth24 x y),
    LinearIsometry.norm_map,LinearIsometry.norm_map,sq,sq]

theorem pair24 (x y : V) :
    ‖x‖ ≤ ‖even24 x + odd24 y‖ ∧ ‖y‖ ≤ ‖even24 x + odd24 y‖ := by
  constructor <;> nlinarith [ortho24_sq x y,norm_nonneg (even24 x + odd24 y)]

theorem mix24_mass (r : Frequency 2) (x : Bank21 2) :
    mass21 (mix24 r x) = mixed23 r (mass21 x) := by
  funext j
  fin_cases j
  · change ‖even24 (x 0) + (r 1:ℂ) • odd24 (x 1)‖^2 = ‖x 0‖^2 + (r 1)^2 * ‖x 1‖^2
    rw [← map_smul,ortho24_sq,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · change ‖even24 (x 1) - (r 0:ℂ) • odd24 (x 0)‖^2 = ‖x 1‖^2 + (r 0)^2 * ‖x 0‖^2
    rw [sub_eq_add_neg,← map_smul,← map_neg,ortho24_sq,norm_neg,norm_smul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem mix24_read (r : Frequency 2) (x : Bank21 2) (j : Fin 2) :
    mix24 r x j + flip24 (mix24 r x j) = (2:ℂ) • even24 (x j) := by
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp only [mix24,Matrix.cons_val_zero,Matrix.cons_val_one,map_add,map_sub,map_smul,
      flip24_even,flip24_odd,smul_neg,two_smul] <;> abel

theorem mix24_injective (r : Frequency 2) : Function.Injective (mix24 r) := by
  intro x y he
  funext j
  have e := mix24_read r x j
  rw [he,mix24_read] at e
  exact even24.injective (smul_right_injective V (by norm_num : (2:ℂ) ≠ 0) e.symm)

theorem place24_chart {Z : Angles19 d → Angles19 2 → Bank21 2}
    (he : IsClosedEmbedding (fun p : Angles19 d × Angles19 2 => (p.1,Z p.1 p.2)))
    (ha : analytic21 Z ρ) (r : Frequency 2) :
    IsClosedEmbedding (fun p : Angles19 d × Angles19 2 => (p.1,place24 r (Z p.1 p.2))) ∧
    analytic21 (fun p q => place24 r (Z p q)) ρ := by
  have hd : Differentiable ℂ (place24 r) := hol_split21.comp (mix24_hol r)
  constructor
  · refine (continuous_fst.prodMk (hd.continuous.comp he.continuous.snd)).isClosedEmbedding ?_
    intro x y hxy
    have hinj : Function.Injective (place24 r) :=
      mixHomeo21.symm.injective.comp (mix24_injective r)
    change (x.1,place24 r (Z x.1 x.2)) = (y.1,place24 r (Z y.1 y.2)) at hxy
    obtain ⟨hfst,hsnd⟩ := Prod.mk.inj hxy
    exact he.injective (Prod.ext hfst (hinj hsnd))
  obtain ⟨U,hU,hu⟩ := ha
  exact ⟨place24 r ∘ U,hd.comp_differentiableOn hU,fun b q => congrArg (place24 r) (hu b q)⟩

end KAMDrift.MatrixNF

end
end

/- KAMCross.Field -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

def field24 (h l : ℝ) (x : Bank21 2) : Bank21 2 :=
  modal23 (det24 h) x + fun j => symbol l • flip24 (x j)

end KAMDrift.MatrixNF

end
end

/- KAMCross.Motion -/
section

/-! Exact conjugacy on the fitted graph with exchange in both components. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {u : ℝ → Bank21 2} {r I A : Frequency 2} {h l : ℝ}

def cross24 (h l : ℝ) (y : Bank21 2) : Bank21 2 :=
  cross23 (det24 h) y + fun j => symbol l • flip24 (y j)

theorem field24_split (h l : ℝ) (x : Bank21 2) :
    field24 h l (split21 x) = split21 (cross24 h l x) := by
  unfold field24 cross24
  rw [modal_split23]
  funext j
  apply lp.ext
  funext i
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp only [split21,map_smul,map_add,map_sub,Pi.add_apply,Matrix.cons_val_zero,
      Matrix.cons_val_one,lp.coeFn_add,lp.coeFn_smul,lp.coeFn_sub,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul] <;> ring

theorem Physical21.split_field24 (hu : Physical21 ω a P b (cross24 h l) u) :
    Physical21 ω a P b (field24 h l) (fun t => split21 (u t)) := by
  refine ⟨continuous_split21.comp hu.1,fun t j i => ?_⟩
  rw [field24_split]
  fin_cases j
  · change HasDerivAt (fun s => ((2:ℂ)⁻¹ • (u s 0+u s 1)) i)
      (mv (P (path ω (lift b) t)) ((2:ℂ)⁻¹ • (u t 0+u t 1)) i -
        symbol (a i) * ((2:ℂ)⁻¹ • (u t 0+u t 1)) i +
        ((2:ℂ)⁻¹ • (cross24 h l (u t) 0+cross24 h l (u t) 1)) i) t
    simp only [map_smul,map_add,lp.coeFn_smul,lp.coeFn_add,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul]
    convert! ((hu.2 t 0 i).add (hu.2 t 1 i)).const_mul ((2:ℂ)⁻¹) using 1
    ring
  · change HasDerivAt (fun s => ((2:ℂ)⁻¹ • (u s 0-u s 1)) i)
      (mv (P (path ω (lift b) t)) ((2:ℂ)⁻¹ • (u t 0-u t 1)) i -
        symbol (a i) * ((2:ℂ)⁻¹ • (u t 0-u t 1)) i +
        ((2:ℂ)⁻¹ • (cross24 h l (u t) 0-cross24 h l (u t) 1)) i) t
    simp only [map_smul,map_sub,lp.coeFn_smul,lp.coeFn_sub,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul]
    convert! ((hu.2 t 0 i).sub (hu.2 t 1 i)).const_mul ((2:ℂ)⁻¹) using 1
    ring

theorem Fit24.cross_mix (hf : Fit24 I h l r A) (x : Bank21 2) (hm : mass21 x = A) :
    cross24 h l (mix24 r x) = mix24 r (spin21 (fun _ => root21 I) x) := by
  have ht0 := congrArg (fun z : ℝ => (z : ℂ)) hf.turn0
  have ht1 := congrArg (fun z : ℝ => (z : ℂ)) hf.turn1
  simp only [gap21,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_ofNat] at ht0 ht1
  funext j
  apply lp.ext
  funext i
  unfold cross24 cross23 spin21
  rw [mix24_mass,hm,hf.plus,hf.minus]
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp only [mix24,symbol,map_add,map_sub,map_smul,Matrix.cons_val_zero,Matrix.cons_val_one,
      det24_even,det24_odd,flip24_even,flip24_odd,lp.coeFn_add,lp.coeFn_neg,lp.coeFn_smul,
      lp.coeFn_sub,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul,
      Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add]
  · linear_combination -(Complex.I * odd24 (x 1) i) * ht1
  · linear_combination -(Complex.I * odd24 (x 0) i) * ht0

theorem Fit24.motion (hf : Fit24 I h l r A)
    (hpos : Physical21 ω a P b (spin21 (fun _ => root21 I))
      (fun s => pack23 (fun _ => even24) (u s)))
    (hneg : Physical21 ω a P b (spin21 (fun _ => root21 I))
      (fun s => pack23 (fun _ => odd24) (u s)))
    (hm : ∀ t, mass21 (u t) = A) :
    Physical21 ω a P b (field24 h l) (fun t => place24 r (u t)) := by
  refine Physical21.split_field24 (u:=fun t => mix24 r (u t))
    ⟨?_,fun t j i => ?_⟩
  · refine continuous_pi fun j => ?_
    fin_cases j
    · exact ((continuous_apply 0).comp hpos.1).add
        ((continuous_const (y:=(r 1:ℂ))).smul ((continuous_apply 1).comp hneg.1))
    · exact ((continuous_apply 1).comp hpos.1).sub
        ((continuous_const (y:=(r 0:ℂ))).smul ((continuous_apply 0).comp hneg.1))
  rw [hf.cross_mix _ (hm t)]
  have hp := hpos.2 t
  have hn := hneg.2 t
  simp only [pack_apply23,spin21,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul] at hp hn
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp only [mix24,spin21,Matrix.cons_val_zero,Matrix.cons_val_one,map_add,map_sub,map_smul,
      lp.coeFn_smul,lp.coeFn_add,lp.coeFn_sub,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
      smul_eq_mul]
  · convert! (hp 0 i).add ((hn 1 i).const_mul (r 1:ℂ)) using 1
    ring
  · convert! (hp 1 i).sub ((hn 0 i).const_mul (r 0:ℂ)) using 1
    ring

end KAMDrift.MatrixNF

end
end

/- KAMCross.Carrier -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c h l : ℝ}
  {v : Fin 2 → V} {A I R ν ξ r : Frequency 2} {F : MatrixData d}
  {z : Frequency 2 × ℝ × ℝ}

theorem Modes20.even24_transport (H : Modes20 ω a (synth F) (wave20 T v) ξ ρ)
    {σ : ℝ} (hw : Wiener σ F) (hr : 0 < σ) :
    Transport23 ω a (a ∘ key23) (synth F) (synth (twin23 ∘ F)) (wave20 T v) (fun _ => even24) := by
  refine ⟨fun b _ u hu => ?_,fun b => ?_⟩
  · have h0 := lane_trajectory23 hw hr 0 hu
    have h1 := lane_trajectory23 hw hr 1 hu
    simp only [even24_apply]
    apply linear_smul21
    refine ⟨h0.1.add h1.1,fun t i => ?_⟩
    simp only [map_add,lp.coeFn_add,Pi.add_apply]
    convert! (h0.2 t i).add (h1.2 t i) using 1
    ring
  rw [LinearIsometry.inner_map_map]
  exact (H.on b).2 (by decide : (0:Fin 2) ≠ 1)

theorem Modes20.odd24_transport (H : Modes20 ω a (synth F) (wave20 T v) ξ ρ)
    {σ : ℝ} (hw : Wiener σ F) (hr : 0 < σ) :
    Transport23 ω a (a ∘ key23) (synth F) (synth (twin23 ∘ F)) (wave20 T v) (fun _ => odd24) := by
  refine ⟨fun b _ u hu => ?_,fun b => ?_⟩
  · have h0 := lane_trajectory23 hw hr 0 hu
    have h1 := lane_trajectory23 hw hr 1 hu
    simp only [odd24_apply]
    apply linear_smul21
    refine ⟨h0.1.sub h1.1,fun t i => ?_⟩
    simp only [map_sub,lp.coeFn_sub,Pi.sub_apply]
    convert! (h0.2 t i).sub (h1.2 t i) using 1
    ring
  rw [LinearIsometry.inner_map_map]
  exact (H.on b).2 (by decide : (0:Fin 2) ≠ 1)


theorem Modes20.power24 (H : Modes20 ω a P (wave20 T v) ξ ρ)
    (hf : Fit24 I h l r A) (b : Frequency d) (q : Angles19 2) :
    mass21 (state21 T v (radii20 A) b q) = A := by
  funext j
  have h1 : ‖T (lift b) (v j)‖ = 1 := (H.on _).1 j
  simp only [state21,mass21,amplitudes19,norm_smul,h1,norm_mul,Circle.norm_coe,mul_one,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,radii20,Real.sq_sqrt (hf.pos j).le]

theorem Modes20.fitted24 (H : Modes20 ω a (synth F) (wave20 T v) ξ ρ)
    {σ : ℝ} (hw : Wiener σ F) (hr : 0 < σ) (hf : Fit24 I h l r A)
    (b : Frequency d) (q : Angles19 2) :
    Physical21 ω (a ∘ key23) (synth (twin23 ∘ F)) b (field24 h l) (fun s => place24 r
      (state21 T v (radii20 A) (b+s • ω) (rotate19 (ξ + root21 I) q s))) := by
  exact hf.motion (u:=fun s => state21 T v (radii20 A) (b+s • ω)
    (rotate19 (ξ + root21 I) q s))
    (H.bank23 (H.even24_transport hw hr) _ I b q)
    (H.bank23 (H.odd24_transport hw hr) _ I b q)
    (fun _ => H.power24 hf _ _)

end KAMDrift.MatrixNF

end
end

/- KAMCross.Scalar -/
section

/-! On each fibre the two effective gaps are different. Their geometric mean
reduces the two coupled angle equations to a single scalar small branch. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def gaps24 (z : Frequency 2 × ℝ × ℝ) : Frequency 2 :=
  ![gap21 z.1 - 2*z.2.2, gap21 z.1 + 2*z.2.2]

def mean24 (z : Frequency 2 × ℝ × ℝ) := Real.sqrt (gaps24 z 0 * gaps24 z 1)

def angle24 (z : Frequency 2 × ℝ × ℝ) : Frequency 2 :=
  fun j => mean24 z * tilt22 (mean24 z) z.2.1 / gaps24 z j

variable {z : Frequency 2 × ℝ × ℝ}

theorem gaps24_bound (hz : z ∈ plate24) (j : Fin 2) : 1/3 ≤ gaps24 z j := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hr : 7/5 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hd : 2/5 ≤ gap21 z.1 := by linarith only [hr,(gap21_bound hz.1).1]
  obtain ⟨hl,hu⟩ := abs_le.mp (show |z.2.2| ≤ 1/64 from hz.2.2)
  fin_cases j
  · change _ ≤ gap21 z.1 - 2*z.2.2
    linarith only [hd,hu]
  · change _ ≤ gap21 z.1 + 2*z.2.2
    linarith only [hd,hl]

theorem gaps24_pos (hz : z ∈ plate24) (j : Fin 2) : 0 < gaps24 z j :=
  lt_of_lt_of_le (by norm_num) (gaps24_bound hz j)

theorem mean24_bound (hz : z ∈ plate24) : 1/3 ≤ mean24 z := by
  apply (Real.le_sqrt (by norm_num) (mul_pos (gaps24_pos hz 0) (gaps24_pos hz 1)).le).2
  rw [sq]
  exact mul_le_mul (gaps24_bound hz 0) (gaps24_bound hz 1) (by norm_num) (gaps24_pos hz 0).le

theorem discr24_pos (hz : z ∈ plate24) :
    0 < (mean24 z)^2 - 4*z.2.1^2 := by
  nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) (mean24_bound hz) 2,
    small_sq22 (h:=z.2.1) hz.2.1]

theorem angle24_small (hz : z ∈ plate24) (j : Fin 2) :
    |angle24 z j| ≤ 6*|z.2.1| := by
  have hc := tilt22_match (h:=z.2.1) (mean24_bound hz) hz.2.1
  have hb := tilt22_small hz.2.1 hc.2
  rw [angle24,hc.1,abs_div,abs_mul,abs_of_pos (gaps24_pos hz j),
    abs_of_pos (by positivity : 0 < 1 + tilt22 (mean24 z) z.2.1 ^ 2),
    div_le_iff₀ (gaps24_pos hz j),mul_comm 6,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  linarith only [hb.2,gaps24_bound hz j]

theorem angle24_sq (hz : z ∈ plate24) (j : Fin 2) :
    angle24 z j ^ 2 ≤ 36*z.2.1^2 ∧ angle24 z j ^ 2 ≤ 1/64 :=
  tilt22_small hz.2.1 (angle24_small hz j)

theorem angle24_product (hz : z ∈ plate24) :
    angle24 z 0 * angle24 z 1 = tilt22 (mean24 z) z.2.1 ^ 2 := by
  have hg : (mean24 z)^2 = gaps24 z 0 * gaps24 z 1 :=
    Real.sq_sqrt (mul_pos (gaps24_pos hz 0) (gaps24_pos hz 1)).le
  unfold angle24
  rw [div_mul_div_comm,← sq,mul_pow,hg,mul_div_cancel_left₀ _
    (mul_pos (gaps24_pos hz 0) (gaps24_pos hz 1)).ne']

theorem angle24_balance (hz : z ∈ plate24) (j : Fin 2) :
    gaps24 z j * angle24 z j = z.2.1 * (1 + angle24 z 0 * angle24 z 1) := by
  rw [angle24_product hz,angle24,mul_div_cancel₀ _ (gaps24_pos hz j).ne']
  exact (tilt22_match (mean24_bound hz) hz.2.1).1

theorem angle24_turn (hz : z ∈ plate24) :
    (gap21 z.1 - 2*z.2.2 - z.2.1*angle24 z 1)*angle24 z 0 = z.2.1 ∧
    (gap21 z.1 + 2*z.2.2 - z.2.1*angle24 z 0)*angle24 z 1 = z.2.1 := by
  have h0 := angle24_balance hz 0
  have h1 := angle24_balance hz 1
  change (gap21 z.1 - 2*z.2.2) * _ = _ at h0
  change (gap21 z.1 + 2*z.2.2) * _ = _ at h1
  constructor
  · linear_combination h0
  · linear_combination h1

end KAMDrift.MatrixNF

end
end

/- KAMCross.ScalarFit -/
section

/-! Compensation of the common exchange by the inverse twist, then inversion
of both intensity transfers. The same small plate works for both signs. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def weights24 : Frequency 2 :=
  ![(1 + Real.sqrt 2)/(3 + 2*Real.sqrt 2), 1/(3 + 2*Real.sqrt 2)]

def shift24 (I : Frequency 2) (l : ℝ) : Frequency 2 :=
  fun j => I j - l * weights24 j

def target24 (I : Frequency 2) (h l : ℝ) (r : Frequency 2) : Frequency 2 :=
  target23 (shift24 I l) (same21 h) r

def actions24 (z : Frequency 2 × ℝ × ℝ) :=
  amplitudes23 (angle24 z) (target24 z.1 z.2.1 z.2.2 (angle24 z))

def radii24 (z : Frequency 2 × ℝ × ℝ) := radii20 (actions24 z)

theorem weights24_bound (j : Fin 2) : |weights24 j| ≤ 1 := by
  have hd : 0 < 3 + 2*Real.sqrt 2 := by positivity
  fin_cases j <;> simp only [weights24, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, abs_div, abs_of_pos hd, div_le_iff₀ hd] <;>
    apply abs_le.mpr <;> constructor <;> linarith only [Real.sqrt_nonneg (2:ℝ)]

theorem shift24_root (I : Frequency 2) (l : ℝ) (j : Fin 2) :
    root21 (shift24 I l) j = root21 I j - l := by
  have hd : 0 < 3 + 2*Real.sqrt 2 := by positivity
  fin_cases j <;> norm_num [shift24,weights24,root21,mix20,Fin.sum_univ_two,matrix21] <;>
    field_simp <;> ring

theorem target24_root (I : Frequency 2) (h l : ℝ) (r : Frequency 2) :
    root21 (target24 I h l r) = ![root21 I 0 - l + h*r 0,root21 I 1 - l - h*r 1] := by
  rw [target24,target23_root,shift24_root,shift24_root]
  rfl

theorem target24_close (I : Frequency 2) {h : ℝ} (l : ℝ) {r : Frequency 2}
    (hr : ∀ i, |r i| ≤ 6*|h|) (j : Fin 2) :
    |target24 I h l r j - I j| ≤ |l| + 10*h^2 := by
  have hn : ‖same21 h‖ = |h| :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      fun _ => (Real.norm_eq_abs h).le) (coord23 (same21 h) 0)
  have hc := target23_close (shift24 I l) (h:=same21 h) (r:=r) (by rw [hn]; exact hr) j
  rw [hn,sq_abs] at hc
  have ha : |shift24 I l j - I j| ≤ |l| := by
    rw [shift24,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (weights24_bound j)
  apply (abs_sub_le _ (shift24 I l j) _).trans
  rw [add_comm |l|]
  exact add_le_add hc ha

variable {z : Frequency 2 × ℝ × ℝ}

theorem target24_bounds (hz : z ∈ plate24) (j : Fin 2) :
    3/4 ≤ target24 z.1 z.2.1 z.2.2 (angle24 z) j ∧
      target24 z.1 z.2.1 z.2.2 (angle24 z) j ≤ 9/4 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (target24_close z.1 z.2.2 (angle24_small hz) j)
  have hh := small_sq22 (h:=z.2.1) hz.2.1
  have he : |z.2.2| ≤ 1/64 := hz.2.2
  constructor
  · linarith only [hl,show 1 ≤ z.1 j from hz.1.1 j,hh,he]
  · linarith only [hu,show z.1 j ≤ 2 from hz.1.2 j,hh,he]

theorem mixed_actions24 (hz : z ∈ plate24) :
    mixed23 (angle24 z) (actions24 z) = target24 z.1 z.2.1 z.2.2 (angle24 z) :=
  mixed_amplitudes23 (fun j => (angle24_sq hz j).2) _

theorem mixed24_close (hz : z ∈ plate24) (j : Fin 2) :
    |mixed23 (angle24 z) (actions24 z) j - z.1 j| ≤ |z.2.2| + 10*z.2.1^2 := by
  rw [mixed_actions24 hz]
  exact target24_close _ _ (angle24_small hz) _

theorem actions24_bounds (hz : z ∈ plate24) (j : Fin 2) :
    0 < actions24 z j ∧ actions24 z j ≤ 3 :=
  amplitudes23_bounds (fun k => (angle24_sq hz k).2) (target24_bounds hz) j

theorem actions24_close (hz : z ∈ plate24) (j : Fin 2) :
    |actions24 z j - z.1 j| ≤ |z.2.2| + 118*z.2.1^2 := by
  let J := target24 z.1 z.2.1 z.2.2 (angle24 z)
  have hc (k : Fin 2) : 0 ≤ (angle24 z k)^2*actions24 z k ∧
      (angle24 z k)^2*actions24 z k ≤ 108*z.2.1^2 := by
    have ha := actions24_bounds hz k
    refine ⟨mul_nonneg (sq_nonneg _) ha.1.le,?_⟩
    linarith only [mul_le_mul (angle24_sq hz k).1 ha.2 ha.1.le (by positivity)]
  have hs : ∃ k, actions24 z j + (angle24 z k)^2*actions24 z k = J j := by
    fin_cases j
    · exact ⟨1,congrFun (mixed_actions24 hz) 0⟩
    · exact ⟨0,congrFun (mixed_actions24 hz) 1⟩
  obtain ⟨k,hk⟩ := hs
  obtain ⟨hl,hu⟩ := abs_le.mp (target24_close z.1 z.2.2 (angle24_small hz) j)
  apply abs_le.mpr
  constructor
  · linarith only [hk,hl,(hc k).2]
  · linarith only [hk,hu,(hc k).1,sq_nonneg z.2.1]

theorem fit_plate24 (hz : z ∈ plate24) :
    Fit24 z.1 z.2.1 z.2.2 (angle24 z) (actions24 z) := by
  refine ⟨(angle24_turn hz).1,(angle24_turn hz).2,?_,?_,angle24_small hz,
    actions24_close hz,fun j => (actions24_bounds hz j).1⟩
  · rw [mixed_actions24 hz,target24_root]
    rfl
  · rw [mixed_actions24 hz,target24_root]
    rfl

end KAMDrift.MatrixNF

end
end

/- KAMCross.ScalarSmooth -/
section

/-! Joint analyticity holds through both zero axes and up to the boundary
of the four-real-parameter plate. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff ENat

variable {z : Frequency 2 × ℝ × ℝ} {n : WithTop ℕ∞}

theorem smoothAt_gaps24 : ContDiffAt ℝ n gaps24 z := by
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j <;> simp only [gaps24,gap21_eq,Fin.zero_eta,Fin.mk_one,
    Matrix.cons_val_zero,Matrix.cons_val_one] <;> fun_prop

theorem smoothAt_mean24 (hz : z ∈ plate24) : ContDiffAt ℝ n mean24 z := by
  have hs := contDiffAt_pi.mp (smoothAt_gaps24 (n:=n) (z:=z))
  exact ((hs 0).mul (hs 1)).sqrt (mul_pos (gaps24_pos hz 0) (gaps24_pos hz 1)).ne'

theorem smoothAt_angle24 (hz : z ∈ plate24) : ContDiffAt ℝ n angle24 z := by
  have hs := smoothAt_mean24 (n:=n) hz
  have ht : ContDiffAt ℝ n (fun x : Frequency 2 × ℝ × ℝ =>
      (mean24 x)^2 - 4*x.2.1^2) z := (hs.pow 2).sub (by fun_prop)
  have hq := ht.sqrt (discr24_pos hz).ne'
  have hpos : 0 < mean24 z + Real.sqrt ((mean24 z)^2 - 4*z.2.1^2) :=
    add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num) (mean24_bound hz))
      (Real.sqrt_nonneg _)
  have hc : ContDiffAt ℝ n (fun x : Frequency 2 × ℝ × ℝ => 2*x.2.1) z := by fun_prop
  apply contDiffAt_pi.mpr
  intro j
  exact (hs.mul (hc.div (hs.add hq) hpos.ne')).div (contDiffAt_pi.mp smoothAt_gaps24 j)
    (gaps24_pos hz j).ne'

theorem smoothAt_target24 (hz : z ∈ plate24) :
    ContDiffAt ℝ n (fun x : Frequency 2 × ℝ × ℝ =>
      target24 x.1 x.2.1 x.2.2 (angle24 x)) z := by
  have hr : ContDiffAt ℝ n angle24 z := smoothAt_angle24 hz
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j <;> simp only [target24,shift24,same21,target23,correction23,Fin.zero_eta,
    Fin.mk_one,Matrix.cons_val_zero,Matrix.cons_val_one] <;> fun_prop

theorem smoothAt_actions24 (hz : z ∈ plate24) : ContDiffAt ℝ n actions24 z := by
  let J := fun x : Frequency 2 × ℝ × ℝ => target24 x.1 x.2.1 x.2.2 (angle24 x)
  have hJ : ContDiffAt ℝ n J z := smoothAt_target24 hz
  have hs (j : Fin 2) : ContDiffAt ℝ n (fun x => J x j) z := contDiffAt_pi.mp hJ j
  have hr (j : Fin 2) : ContDiffAt ℝ n (fun x => (angle24 x j)^2) z :=
    (contDiffAt_pi.mp (smoothAt_angle24 hz) j).pow 2
  have hd (i j : Fin 2) : 0 < 1 - (angle24 z j)^2 * (angle24 z i)^2 :=
    lt_trans (by norm_num) (unmix23_denom (sq_nonneg _) (angle24_sq hz j).2 (angle24_sq hz i).2)
  have hk (i j : Fin 2) : ContDiffAt ℝ n
      (fun x => unmix23 ((angle24 x j)^2) ((angle24 x i)^2) (J x i) (J x j)) z :=
    ((hs i).sub ((hr j).mul (hs j))).div (contDiffAt_const.sub ((hr j).mul (hr i))) (hd i j).ne'
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j
  · exact hk 0 1
  · exact hk 1 0

theorem smoothAt_radii24 (hz : z ∈ plate24) : ContDiffAt ℝ n radii24 z := by
  apply contDiffAt_pi.mpr
  intro j
  exact (contDiffAt_pi.mp (smoothAt_actions24 hz) j).sqrt ((fit_plate24 hz).pos j).ne'

theorem smooth_angle24 : ContDiffOn ℝ ∞ angle24 plate24 :=
  fun _ hz => (smoothAt_angle24 hz).contDiffWithinAt

theorem smooth_actions24 : ContDiffOn ℝ ∞ actions24 plate24 :=
  fun _ hz => (smoothAt_actions24 hz).contDiffWithinAt

theorem smooth_radii24 : ContDiffOn ℝ ∞ radii24 plate24 :=
  fun _ hz => (smoothAt_radii24 hz).contDiffWithinAt

theorem analytic_fit24 : AnalyticOnNhd ℝ angle24 plate24 ∧
    AnalyticOnNhd ℝ actions24 plate24 ∧ AnalyticOnNhd ℝ radii24 plate24 :=
  ⟨fun _ hz => (smoothAt_angle24 (n:=⊤) hz).analyticAt,
    fun _ hz => (smoothAt_actions24 (n:=⊤) hz).analyticAt,
    fun _ hz => (smoothAt_radii24 (n:=⊤) hz).analyticAt⟩

end KAMDrift.MatrixNF

end
end

/- KAMCross.Regular -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c h l : ℝ}
  {v : Fin 2 → V} {A I R ν ξ r : Frequency 2} {F : MatrixData d}
  {z : Frequency 2 × ℝ × ℝ}

open scoped ContDiff ENat
variable {n : WithTop ℕ∞}

def view24 (T : Point d → V →L[ℂ] V)
    (v : Fin 2 → V) (z : Frequency 2 × ℝ × ℝ) (b : Frequency d) (q : Angles19 2) :=
  place24 (angle24 z) (state21 T v (radii24 z) b q)

theorem smoothAt_carrier24 (hp : z ∈ plate24) (b : Frequency d) (q : Angles19 2) :
    ContDiffAt ℝ n (fun w => state21 T v (radii24 w) b q) z := by
  apply contDiffAt_pi.mpr
  intro j
  have hr := contDiffAt_pi.mp (smoothAt_radii24 (n:=n) hp) j
  have hc : ContDiffAt ℝ n (fun w => (radii24 w j : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hr
  exact (hc.mul contDiffAt_const).smul contDiffAt_const

theorem smoothAt_place24 (hp : z ∈ plate24) {f : Frequency 2 × ℝ × ℝ → Bank21 2}
    (hf : ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (fun w => place24 (angle24 w) (f w)) z := by
  have hs : ContDiff ℝ n split21 := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j <;> simp [split21] <;> fun_prop
  have hr (j : Fin 2) : ContDiffAt ℝ n (fun w => (angle24 w j : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (contDiffAt_pi.mp (smoothAt_angle24 (n:=n) hp) j)
  have hm (L : V →ₗᵢ[ℂ] V) (j : Fin 2) : ContDiffAt ℝ n (fun w => L (f w j)) z :=
    (L.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt.comp z (contDiffAt_pi.mp hf j)
  have hd : ContDiffAt ℝ n (fun w => mix24 (angle24 w) (f w)) z := by
    apply contDiffAt_pi.mpr
    intro j
    fin_cases j
    · exact (hm even24 0).add ((hr 1).smul (hm odd24 1))
    · exact (hm even24 1).sub ((hr 0).smul (hm odd24 0))
  exact hs.contDiffAt.comp z hd

theorem mix24_cost (hp : z ∈ plate24) (x : Bank21 2) (hx : ∀ j, ‖x j‖ ≤ 2) :
    ‖mix24 (angle24 z) x - pack23 (fun _ => even24) x‖ ≤ 12*|z.2.1| := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have hc (k : Fin 2) : ‖(angle24 z k : ℂ) • odd24 (x k)‖ ≤ 12*|z.2.1| := by
    rw [norm_smul,LinearIsometry.norm_map,Complex.norm_real,Real.norm_eq_abs]
    linarith only [mul_le_mul (angle24_small hp k) (hx k) (norm_nonneg _) (by positivity)]
  fin_cases j
  · change ‖even24 (x 0) + (angle24 z 1:ℂ) • odd24 (x 1) - even24 (x 0)‖ ≤ _
    rw [add_sub_cancel_left]
    exact hc 1
  · change ‖even24 (x 1) - (angle24 z 0:ℂ) • odd24 (x 0) - even24 (x 1)‖ ≤ _
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact hc 0

theorem view24_close (ho : ∀ b, Orthonormal ℂ (wave20 T v b))
    (hp : z ∈ plate24) (b : Frequency d) (q : Angles19 2) :
    ‖view24 T v z b q - split21 (pack23 (fun _ => even24) (state21 T v (radii20 z.1) b q))‖ ≤
      14*|z.2.1| + |z.2.2| := by
  let L : Fin 2 → V →ₗᵢ[ℂ] V := fun _ => even24
  let x := pack23 L (state21 T v (radii24 z) b q)
  let y := pack23 L (state21 T v (radii20 z.1) b q)
  have hx (j : Fin 2) : ‖x j‖ ≤ 2 := by
    unfold x
    rw [pack_apply23,LinearIsometry.norm_map,state22_norm ho]
    unfold radii24 radii20
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    obtain ⟨h0,h1⟩ := actions24_bounds hp j
    nlinarith only [Real.sq_sqrt h0.le,h1,sq_nonneg (Real.sqrt (actions24 z j)-2)]
  have he : ‖x-y‖ ≤ |z.2.2| + 118*z.2.1^2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    unfold x y
    rw [Pi.sub_apply,pack_apply23,pack_apply23,← map_sub,LinearIsometry.norm_map,state22_dist ho]
    exact (sqrt_lip22 ((actions24_bounds hp j).1.le) (hp.1.1 j)).trans (actions24_close hp j)
  refine (split_lip21 (mix24 (angle24 z) (state21 T v (radii24 z) b q)) y).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ x _).trans ((add_le_add (mix24_cost hp (state21 T v (radii24 z) b q) (by
      intro j; specialize hx j; unfold x at hx; rw [pack_apply23,LinearIsometry.norm_map] at hx; exact hx)) he).trans ?_))
  have hh := mul_le_mul_of_nonneg_left (show |z.2.1| ≤ 1/64 from hp.2.1) (abs_nonneg z.2.1)
  rw [← sq,sq_abs] at hh
  linarith only [hh,abs_nonneg z.2.1]

end KAMDrift.MatrixNF

end
end

/- KAMCross.Tori -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c h l : ℝ}
  {v : Fin 2 → V} {A I R ν ξ r : Frequency 2} {F : MatrixData d}
  {z : Frequency 2 × ℝ × ℝ}

abbrev Chart24 (d : ℕ) := Frequency 2 × ℝ × ℝ → Shell22 d

def shell24 (T : Point d → V →L[ℂ] V) (v : Fin 2 → V) :
    Chart24 d :=
  fun z p q => view24 T v z (Function.surjInv (baseCircle19_surj d) p) q

theorem BlockFlow.shell24_chart (G : BlockFlow ω a P B T ρ c)
    (hv : ∀ j, ‖v j‖ = 1) (hz : z ∈ plate24) :
    (∀ b q, shell24 T v z (baseCircle19 b) q = view24 T v z b q) ∧
    IsClosedEmbedding (fun p : Angles19 d × Angles19 2 => (p.1,shell24 T v z p.1 p.2)) ∧
    analytic21 (shell24 T v z) ρ := by
  have hr (j : Fin 2) : 0 < radii24 z j := Real.sqrt_pos.mpr ((fit_plate24 hz).pos j)
  obtain ⟨Z,hZ,he,ha⟩ := G.state_chart21 hv hr
  have hid : shell24 T v z = fun p q => place24 (angle24 z) (Z p q) := by
    funext p q
    unfold shell24 view24
    rw [← hZ,Function.surjInv_eq (baseCircle19_surj d) p]
  rw [hid]
  exact ⟨fun b q => congrArg (place24 (angle24 z)) (hZ b q),place24_chart he ha _⟩

theorem BlockFlow.shell24_torus (G : BlockFlow ω a (synth F) B T ρ c)
    (hv : ∀ j, ‖v j‖ = 1) (H : Modes20 ω a (synth F) (wave20 T v) ξ ρ)
    {σ : ℝ} (hw : Wiener σ F) (hr : 0 < σ) (hz : z ∈ plate24)
    {Φ : Time21 d 2} (hΦ : Flow21 ω (a ∘ key23) (synth (twin23 ∘ F)) (field24 z.2.1 z.2.2) Φ) :
    Torus21 Φ ω (ξ + root21 z.1) ρ (shell24 T v z) := by
  obtain ⟨hs,he,ha⟩ := G.shell24_chart hv hz
  refine ⟨he,ha,?_⟩
  intro t p q
  obtain ⟨b,rfl⟩ := baseCircle19_surj d p
  let ν := ξ + root21 z.1
  let Z := shell24 T v z
  have ht : Physical21 ω (a ∘ key23) (synth (twin23 ∘ F)) b (field24 z.2.1 z.2.2) (chartPath22 ω ν Z b q) := by
    have e : chartPath22 ω ν Z b q =
        fun s => view24 T v z (b+s • ω) (rotate19 ν q s) := funext fun _ => hs _ _
    rw [e]
    exact H.fitted24 hw hr (fit_plate24 hz) b q
  refine Prod.ext (hΦ.base t _) ?_
  rw [rotate_base20]
  exact (congrFun (hΦ.unique b _ _ ht (chartPath22_zero _ _ _ b q)) t).symm


end KAMDrift.MatrixNF

end
end

/- KAMCross.Global -/
section

/-! The exchange is a bounded self-adjoint perturbation of the Hamiltonian.
No smallness or resonance restriction is needed for the all-data flow. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

theorem det24_sym (h : ℝ) : Sym23 (det24 h) := (laneDiag23_diag _).symm

def energy24 (h l : ℝ) (x : Bank21 2) :=
  modalEnergy23 (det24 h) x +
    l/2 * (⟪flip24 (x 0),x 0⟫_ℝ + ⟪flip24 (x 1),x 1⟫_ℝ)

theorem hasFDerivAt_energy24 (h l : ℝ) (x : Bank21 2) :
    HasFDerivAt (energy24 h l) (pairing21 ((-Complex.I) • field24 h l x)) x := by
  have hs (j : Fin 2) : HasFDerivAt (fun y : Bank21 2 => ⟪flip24 (y j),y j⟫_ℝ)
      ((2:ℝ) • (innerSL ℝ (flip24 (x j))).comp (ContinuousLinearMap.proj j)) x := by
    let p := (ContinuousLinearMap.proj j : Bank21 2 →L[ℝ] V)
    convert! (HasFDerivAt.inner ℝ (((flip24.restrictScalars ℝ).comp p).hasFDerivAt (x:=x))
      p.hasFDerivAt) using 1
    ext v
    change (2:ℝ) * ⟪flip24 (x j),v j⟫_ℝ =
      ⟪flip24 (x j),v j⟫_ℝ + ⟪flip24 (v j),x j⟫_ℝ
    rw [flip24_symm.real (v j),real_inner_comm (v j),two_mul]
  have hf := (hasFDerivAt_modalEnergy23 (det24_sym h) x).add
    (((hs 0).add (hs 1)).const_mul (l/2))
  convert! hf using 1
  ext v
  simp only [pairing21_apply,Fin.sum_univ_two,Pi.smul_apply,field24,Pi.add_apply,
    smul_add,grad_symbol22,real_inner_smul_left,inner_add_left,add_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,innerSL_apply_apply]
  ring

theorem hamilton24 (h l : ℝ) (x v : Bank21 2) :
    fderiv ℝ (energy24 h l) x v = ∑ j, ⟪(-Complex.I) • field24 h l x j,v j⟫_ℝ := by
  rw [(hasFDerivAt_energy24 h l x).fderiv,pairing21_apply]
  rfl

def lip24 (h l R : ℝ) := modalLip23 (det24 h) R + |l|

theorem field24_law (h l : ℝ) : Law23 (field24 h l) (lip24 h l) := by
  have hm := modal23_law (det24_sym h)
  constructor
  · exact hm.smooth.add (contDiff_pi.mpr fun j =>
      (((flip24.restrictScalars ℝ).contDiff).comp (contDiff_apply ℝ V j)).const_smul (symbol l))
  · funext j
    simp [field24,hm.zero]
  · exact fun R => add_nonneg (hm.nonneg R) (abs_nonneg l)
  · intro R x y hx hy
    rw [field24,field24,add_sub_add_comm,lip24,add_mul]
    refine (norm_add_le _ _).trans (add_le_add (hm.bound hx hy) ?_)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    rw [Pi.sub_apply,← smul_sub,← map_sub,norm_smul,norm_symbol,flip24_norm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (x-y) j) (abs_nonneg _)
  · intro x
    refine Eq.trans ?_ (hm.skew x)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [field24,Pi.add_apply,inner_add_right,inner_add_left,inner_smul_left,
      inner_smul_right,flip24_symm (x j) (x j),symbol,map_mul,Complex.conj_I,Complex.conj_ofReal]
    ring

variable {d : ℕ} {ρ : ℝ} {F : MatrixData d}

theorem flow24 (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F)
    (ω : Frequency d) (a : ℕ → ℝ) (h l : ℝ) :
    ∃ Φ, Flow21 ω a (synth F) (field24 h l) Φ ∧
      ∀ t p, ∑ j, mass21 (Φ t p).2 j = ∑ j, mass21 p.2 j :=
  (field24_law h l).flow hr hw ha ω a

def Shifted24 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (b : Frequency d) (h l : ℝ) (u : ℝ → Bank21 2) : Prop :=
  Continuous u ∧ ∀ t (j k : Fin 2) n, HasDerivAt (fun s => u s j (slot23 k n))
    (mv (P (path ω (lift b) t)) (u t j) (slot23 k n) -
      symbol (if j = k then a (slot23 k n) - h else a (slot23 k n) + h) *
        u t j (slot23 k n) +
      coupled21 root21 (u t) j (slot23 k n) +
      symbol l * u t j (slot23 (1-k) n)) t

theorem field24_iff_shifted {ω b : Frequency d} {a : ℕ → ℝ} {P : Point d → HS}
    {h l : ℝ} {u : ℝ → Bank21 2} :
    Physical21 ω a P b (field24 h l) u ↔ Shifted24 ω a P b h l u := by
  unfold Physical21 Shifted24
  have slots (Q : ℕ → Prop) : (∀ i, Q i) ↔ ∀ k n, Q (slot23 k n) :=
    ⟨fun hQ k n => hQ _,at_slots23⟩
  refine and_congr_right fun _ => forall_congr' fun t => forall_congr' fun j => ?_
  rw [slots]
  refine forall_congr' fun k => forall_congr' fun n => ?_
  apply iff_of_eq
  congr 1
  have hd := laneDiag23_diag ![h,-h]
  unfold Diag23 at hd
  have hj : j = 0 ∨ j = 1 := by omega
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp only [field24,modal23,det24,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      lp.coeFn_add,lp.coeFn_neg,lp.coeFn_smul,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
      hd,Function.comp_apply,side_slot23,flip24_slot,symbol,ite_true,one_ne_zero,zero_ne_one,
      ite_false,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_neg] <;> ring

end KAMDrift.MatrixNF

end
end
