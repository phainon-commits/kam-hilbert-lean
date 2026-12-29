import Base32.Part20

/- KAMModal.Balance -/
section

/-! The support graph of all Fourier matrices controls conservation.
Connectivity is undirected and includes paths of length zero. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ω : Frequency d} {a κ : ℕ → ℝ} {D : V →L[ℂ] V}
  {ρ ε : ℝ} {F : MatrixData d} {Φ : Time21 d 2}

def Linked23 (F : MatrixData d) : ℕ → ℕ → Prop :=
  Relation.EqvGen (fun i j => ∃ k, F k (i,j) ≠ 0)

theorem Flow21.diag_energy_components23 (H : Flow21 ω a (synth F) (modal23 D) Φ)
    (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F) (hD : Diag23 D κ) :
    (∀ t p, modalEnergy23 D (Φ t p).2 = modalEnergy23 D p.2) ↔
      ∀ i j, Linked23 F i j → κ i = κ j := by
  rw [H.diag_energy_modes23 hr hw ha hD]
  constructor
  · intro h i j hij
    induction hij with
    | rel i j he =>
      obtain ⟨k,hk⟩ := he
      exact by_contra fun ne => hk (h k i j ne)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ hij hjk => exact hij.trans hjk
  · intro h k i j ne
    by_contra he
    exact ne (h i j (.rel i j ⟨k,he⟩))

theorem Flow21.diag_energy_connected23 (H : Flow21 ω a (synth F) (modal23 D) Φ)
    (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F) (hD : Diag23 D κ)
    (hc : ∀ i j, Linked23 F i j) :
    (∀ t p, modalEnergy23 D (Φ t p).2 = modalEnergy23 D p.2) ↔ ∃ c, ∀ i, κ i = c := by
  rw [H.diag_energy_components23 hr hw ha hD]
  exact ⟨fun h => ⟨κ 0,fun i => h i 0 (hc i 0)⟩,fun ⟨_,h⟩ i j _ => (h i).trans (h j).symm⟩

/-- A disconnected support graph is necessary and sufficient for a
nonconstant diagonal shift of *any prescribed positive operator norm*
whose bounded Hamiltonian is conserved for every initial state. -/
theorem disconnected_iff_shift23 (hr : 0 < ρ) (hw : Wiener ρ F) (ha : Anti F)
    (ω : Frequency d) (a : ℕ → ℝ) (he : 0 < ε) :
    (∃ i j, ¬ Linked23 F i j) ↔
      ∃ (κ : ℕ → ℝ) (D : V →L[ℂ] V) (Φ : Time21 d 2), Diag23 D κ ∧ ‖D‖ = ε ∧
        (∃ i j, κ i ≠ κ j) ∧ Flow21 ω a (synth F) (modal23 D) Φ ∧
          ∀ t p, modalEnergy23 D (Φ t p).2 = modalEnergy23 D p.2 := by
  classical
  constructor
  · rintro ⟨i,j,hij⟩
    let f := fun k => if Linked23 F i k then ε else (0:ℝ)
    have hi : f i = ε := if_pos (.refl i)
    have hj : f j = 0 := if_neg hij
    have hb (k : ℕ) : |f k| ≤ ε := by
      unfold f
      split
      · exact (abs_of_pos he).le
      · exact abs_zero.trans_le he.le
    let A := diagOp23 f hb
    have hd : Diag23 A f := diagOp23_diag _ _
    have hn : ‖A‖ = ε := by
      refine le_antisymm ((hd.norm_le_iff ε).2 hb) ?_
      have h := ((hd.norm_le_iff _).1 le_rfl) i
      rwa [hi,abs_of_pos he] at h
    obtain ⟨U,hU,_⟩ := flow23 hr hw ha ω a A hd.symm
    refine ⟨f,A,U,hd,hn,⟨i,j,by rw [hi,hj]; exact he.ne'⟩,hU,?_⟩
    apply (hU.diag_energy_components23 hr hw ha hd).2
    intro k l hkl
    have h : Linked23 F i k ↔ Linked23 F i l :=
      ⟨fun h => .trans _ _ _ h hkl,fun h => .trans _ _ _ h (.symm _ _ hkl)⟩
    simp only [f,h]
  · rintro ⟨f,A,U,hd,_,⟨i,j,hij⟩,hU,hE⟩
    exact ⟨i,j,fun h => hij ((hU.diag_energy_components23 hr hw ha hd).1 hE i j h)⟩

end KAMDrift.MatrixNF

end
end

/- KAMModal.Copy -/
section

/-! Extend by zero along an injection, isometrically. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

section
variable {α β : Type}
private theorem copy_sum23 (f : α → β) (hf : Function.Injective f) (g : β → α)
    (hg : Function.LeftInverse g f) (p : β → Prop) [DecidablePred p]
    (hp : ∀ b, p b ↔ b ∈ Set.range f) (x : H α) :
    HasSum (fun b => ‖if p b then x (g b) else (0:ℂ)‖ ^ (2:ENNReal).toReal)
      (‖x‖ ^ (2:ENNReal).toReal) := by
  have ht : 0 < (2:ENNReal).toReal := by norm_num
  rw [← hf.hasSum_iff (by
    intro b hb
    simp [mt (hp b).mp hb])]
  rw [lp.norm_rpow_eq_tsum ht]
  refine ((lp.memℓp x).summable ht).hasSum.congr_fun ?_
  intro a
  simp only [Function.comp_apply,if_pos ((hp _).mpr ⟨a,rfl⟩),hg a]

def copy23 (f : α → β) (hf : Function.Injective f) (g : β → α)
    (hg : Function.LeftInverse g f) (p : β → Prop) [DecidablePred p]
    (hp : ∀ b, p b ↔ b ∈ Set.range f) : H α →ₗᵢ[ℂ] H β where
  toFun x := ⟨fun b => if p b then x (g b) else 0,
    memℓp_gen (copy_sum23 f hf g hg p hp x).summable⟩
  map_add' x y := by
    apply lp.ext
    funext b
    change (if p b then x (g b) + y (g b) else (0:ℂ)) =
      (if p b then x (g b) else 0) + (if p b then y (g b) else 0)
    by_cases h : p b <;> simp [h]
  map_smul' c x := by
    apply lp.ext
    funext b
    change (if p b then c • x (g b) else (0:ℂ)) = c • (if p b then x (g b) else 0)
    by_cases h : p b <;> simp [h]
  norm_map' x := by
    have ht : 0 < (2:ENNReal).toReal := by norm_num
    apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) ht.ne').mp
    rw [lp.norm_rpow_eq_tsum ht]
    exact (copy_sum23 f hf g hg p hp x).tsum_eq
end

def slot23 (j : Fin 2) (n : ℕ) := 2*n + j.val
def side23 (n : ℕ) : Fin 2 := ⟨n%2,by omega⟩
def key23 (n : ℕ) := n/2

@[simp] theorem side_slot23 (j : Fin 2) (n : ℕ) : side23 (slot23 j n) = j := by
  apply Fin.ext
  simp only [side23,slot23]
  omega

@[simp] theorem key_slot23 (j : Fin 2) (n : ℕ) : key23 (slot23 j n) = n := by
  unfold key23 slot23
  omega

@[simp] theorem slot_key23 (n : ℕ) : slot23 (side23 n) (key23 n) = n := by
  simp only [slot23,side23,key23]
  omega

theorem slot_inj23 (j : Fin 2) : Function.Injective (slot23 j) :=
  Function.LeftInverse.injective (g:=key23) (key_slot23 j)

def lane23 (j : Fin 2) : V →ₗᵢ[ℂ] V :=
  copy23 _ (slot_inj23 j) key23 (key_slot23 j) (fun n => side23 n = j) (by
    intro n
    constructor
    · intro hn
      exact ⟨key23 n,by rw [← hn,slot_key23]⟩
    · rintro ⟨k,rfl⟩
      exact side_slot23 _ _)

theorem lane_apply23 (j : Fin 2) (x : V) (n : ℕ) :
    lane23 j x n = if side23 n = j then x (key23 n) else 0 := rfl

@[simp] theorem lane_slot23 (j k : Fin 2) (x : V) (n : ℕ) :
    lane23 j x (slot23 k n) = if k = j then x n else 0 := by
  rw [lane_apply23,side_slot23,key_slot23]

end KAMDrift.MatrixNF

end
end

/- KAMModal.Twin -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

def tile23 (j : Fin 2) : HS →ₗᵢ[ℂ] HS :=
  copy23 (Prod.map (slot23 j) (slot23 j))
    (by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      exact Prod.ext ((slot_inj23 j) (congrArg Prod.fst h)) ((slot_inj23 j) (congrArg Prod.snd h)))
    (Prod.map key23 key23) (by rintro ⟨a,b⟩; simp)
    (fun n => side23 n.1 = j ∧ side23 n.2 = j) (by
      rintro ⟨a,b⟩
      constructor
      · rintro ⟨ha,hb⟩
        refine ⟨(key23 a,key23 b),?_⟩
        change (slot23 j (key23 a),slot23 j (key23 b)) = (a,b)
        change side23 a = j at ha
        change side23 b = j at hb
        exact Prod.ext (by rw [← ha,slot_key23]) (by rw [← hb,slot_key23])
      · rintro ⟨⟨a,b⟩,e⟩
        rw [← e]
        simp)

def twin23 : HS →L[ℂ] HS :=
  (tile23 0).toContinuousLinearMap + (tile23 1).toContinuousLinearMap

theorem twin_slot23 (B : HS) (j k : Fin 2) (n m : ℕ) :
    twin23 B (slot23 j n,slot23 k m) = if j = k then B (n,m) else 0 := by
  have h (s : Fin 2) : tile23 s B (slot23 j n,slot23 k m) =
      if j = s ∧ k = s then B (n,m) else 0 := by
    change (if side23 (slot23 j n) = s ∧ side23 (slot23 k m) = s then
      B (key23 (slot23 j n),key23 (slot23 k m)) else 0) = _
    simp
  change tile23 0 B (slot23 j n,slot23 k m) + tile23 1 B (slot23 j n,slot23 k m) = _
  rw [h,h]
  fin_cases j <;> fin_cases k <;> simp

theorem twin_inj23 : Function.Injective twin23 := by
  intro B C h
  apply lp.ext
  funext p
  simpa only [twin_slot23,if_true] using
    congrArg (fun X : HS => X (slot23 0 p.1,slot23 0 p.2)) h

theorem at_slots23 {p : ℕ → Prop} (hp : ∀ j n, p (slot23 j n)) (i : ℕ) : p i := by
  simpa only [slot_key23] using hp (side23 i) (key23 i)

theorem mv_lane23 (B : HS) (j : Fin 2) (x : V) :
    mv (twin23 B) (lane23 j x) = lane23 j (mv B x) := by
  apply lp.ext
  funext i
  revert i
  apply at_slots23
  intro k n
  rw [lane_slot23,mv_apply,← (slot_inj23 j).tsum_eq (by
    intro i hi
    by_contra hn
    have h : side23 i ≠ j := fun e => hn ⟨key23 i,by rw [← e,slot_key23]⟩
    exact hi (by simp [lane_apply23,h]))]
  by_cases h : k = j <;> simp [h,twin_slot23,mv_apply]

theorem lane_orth23 {j k : Fin 2} (hne : j ≠ k) (x y : V) :
    ⟪lane23 j x,lane23 k y⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr (g := fun _ : ℕ => (0:ℂ)) ?_).trans tsum_zero
  intro n
  by_cases h : side23 n = j
  · simp [lane_apply23,h,hne]
  · simp [lane_apply23,h]

end KAMDrift.MatrixNF

end
end

/- KAMModal.Lift -/
section

/-! A doubled drive acts separately on the two copies. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a a' : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P P' : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c : ℝ}
  {v : Fin 2 → V} {A I R ν ξ h r : Frequency 2} {D : V →L[ℂ] V}
  {z : Frequency 2 × Frequency 2}

variable {F : MatrixData d}

theorem twin_bound23 (M : HS) : ‖twin23 M‖ ≤ 2*‖M‖ := by
  change ‖tile23 0 M + tile23 1 M‖ ≤ _
  simpa only [LinearIsometry.norm_map,two_mul] using norm_add_le (tile23 0 M) (tile23 1 M)

theorem twin_wiener23 (hf : Wiener ρ F) : Wiener ρ (twin23 ∘ F) := by
  apply Summable.of_nonneg_of_le _ _ (Summable.mul_left 2 hf)
  · exact fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  intro k
  change stripWeight ρ k * ‖twin23 (F k)‖ ≤ 2 * (stripWeight ρ k * ‖F k‖)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (twin_bound23 _) (Real.exp_pos _).le

theorem twin_anti23 (hf : Anti F) : Anti (twin23 ∘ F) := by
  intro k
  refine at_slots23 fun i n => at_slots23 fun j m => ?_
  simp only [Function.comp_apply,twin_slot23]
  by_cases h : j = i
  · subst j
    simp [hf k n m]
  simp [h,Ne.symm h]

theorem twin_synth23 (hf : Wiener ρ F) {z : Point d} (hz : z ∈ strip d ρ) :
    synth (twin23 ∘ F) z = twin23 (synth F z) := by
  unfold synth
  rw [twin23.map_tsum (hf.summable hz)]
  exact tsum_congr fun k => (map_smul twin23 _ _).symm

theorem lane_trajectory23 (hf : Wiener ρ F) (hr : 0 < ρ) (j : Fin 2) {u : ℝ → V}
    (hu : IsTrajectory ω a (synth F) (lift b) u) :
    IsTrajectory ω (a ∘ key23) (synth (twin23 ∘ F)) (lift b) (fun t => lane23 j (u t)) := by
  refine ⟨(lane23 j).continuous.comp hu.1,fun t => ?_⟩
  have hz : path ω (lift b) t ∈ strip d ρ := by
    have he : path ω (lift b) t = lift (b+t • ω) := by
      funext i
      simp [path,lift,Complex.real_smul]
    rw [he]
    intro j
    simpa only [lift,Complex.ofReal_im,abs_zero] using hr
  refine at_slots23 fun k n => ?_
  rw [twin_synth23 hf hz,mv_lane23]
  by_cases h : k = j
  · subst k
    simpa only [lane_slot23,if_true,Function.comp_apply,key_slot23] using hu.2 t n
  simp only [lane_slot23,if_neg h,mul_zero,sub_zero]
  exact hasDerivAt_const _ _

end KAMDrift.MatrixNF

end
end

/- KAMModal.Rank -/
section

/-! Doubling cannot collapse an infinite-rank drive. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a a' : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P P' : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c : ℝ}
  {v : Fin 2 → V} {A I R ν ξ h r : Frequency 2} {D : V →L[ℂ] V}
  {z : Frequency 2 × Frequency 2}

theorem twin_rank23 (B : HS)
    (hb : ¬ Module.Finite ℂ (LinearMap.range (mv B).toLinearMap)) :
    ¬ Module.Finite ℂ (LinearMap.range (mv (twin23 B)).toLinearMap) := by
  intro h
  let U := LinearMap.range (mv B).toLinearMap
  let W := LinearMap.range (mv (twin23 B)).toLinearMap
  let g : U →ₗ[ℂ] V := (lane23 0).toLinearMap.comp U.subtype
  have hg (x : U) : g x ∈ W := by
    obtain ⟨y,hy⟩ := x.property
    change mv B y = x.val at hy
    exact ⟨lane23 0 y,(mv_lane23 B 0 y).trans (congrArg (lane23 0) hy)⟩
  let f : U →ₗ[ℂ] W := g.codRestrict W hg
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext ((lane23 0).injective (congrArg Subtype.val hxy))
  exact hb (Module.Finite.of_injective f hinj)

theorem twin_period23 (f : ℝ → HS) {s : ℝ} (hf : ¬ Function.Periodic f s) :
    ¬ Function.Periodic (twin23 ∘ f) s :=
  fun h => hf (fun t => twin_inj23 (h t))

theorem twin_entry23 (B : HS) (n m : ℕ) (hne : side23 n ≠ side23 m) :
    twin23 B (n,m) = 0 := by
  simpa only [slot_key23] using
    (twin_slot23 B (side23 n) (side23 m) (key23 n) (key23 m)).trans (if_neg hne)

end KAMDrift.MatrixNF

end
end

/- KAMModal.Geometry -/
section

/-! Geometry of the two-channel change on orthogonal carrier waves. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {ρ : ℝ}

theorem shear23_hol (r : Frequency 2) : Differentiable ℂ (shear23 r) := by
  refine differentiable_pi.mpr fun j => ?_
  fin_cases j <;> simp [shear23] <;> fun_prop

theorem shear23_injective (r : Frequency 2) (hr : ∀ j, |r j| ≤ 1/2) :
    Function.Injective (shear23 r) := by
  intro x y e
  have hn : 1 + (r 0:ℂ)*(r 1:ℂ) ≠ 0 := by
    have hm : |r 0 * r 1| ≤ (1/2)*(1/2) := by
      rw [abs_mul]
      exact mul_le_mul (hr 0) (hr 1) (abs_nonneg _) (by norm_num)
    have hp : 0 < 1 + r 0*r 1 := by linarith [(abs_le.mp hm).1]
    exact_mod_cast hp.ne'
  funext j
  apply lp.ext
  funext i
  have h0 := congrArg (fun z : Bank21 2 => z 0 i) e
  have h1 := congrArg (fun z : Bank21 2 => z 1 i) e
  simp only [shear23,Matrix.cons_val_zero,Matrix.cons_val_one,lp.coeFn_add,
    lp.coeFn_sub,lp.coeFn_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at h0 h1
  apply mul_left_cancel₀ hn
  fin_cases j
  · change _ * x 0 i = _ * y 0 i
    linear_combination h0 - (r 1:ℂ) * h1
  · change _ * x 1 i = _ * y 1 i
    linear_combination (r 0:ℂ) * h0 + h1

theorem shear23_mass {x : Bank21 2} (ho : ⟪x 0,x 1⟫_ℂ = 0) (r : Frequency 2) :
    mass21 (shear23 r x) = mixed23 r (mass21 x) := by
  have h1 : ⟪x 0, (r 1:ℂ) • x 1⟫_ℂ = 0 := by rw [inner_smul_right,ho,mul_zero]
  have h2 : ⟪x 1, -((r 0:ℂ) • x 0)⟫_ℂ = 0 := by
    rw [inner_neg_right,inner_smul_right,← inner_conj_symm,ho,map_zero,mul_zero,neg_zero]
  funext j
  fin_cases j
  · change ‖x 0 + (r 1:ℂ) • x 1‖^2 = ‖x 0‖^2 + (r 1)^2 * ‖x 1‖^2
    rw [sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1,
      ← sq,← sq,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · change ‖x 1 - (r 0:ℂ) • x 0‖^2 = ‖x 1‖^2 + (r 0)^2 * ‖x 0‖^2
    rw [sub_eq_add_neg,sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h2,
      ← sq,← sq,norm_neg,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem place23_chart {Z : Angles19 d → Angles19 2 → Bank21 2}
    (he : IsClosedEmbedding (fun p : Angles19 d × Angles19 2 => (p.1,Z p.1 p.2)))
    (ha : analytic21 Z ρ) (r : Frequency 2) (hr : ∀ j, |r j| ≤ 1/2) :
    IsClosedEmbedding (fun p : Angles19 d × Angles19 2 => (p.1,place23 r (Z p.1 p.2))) ∧
    analytic21 (fun p q => place23 r (Z p q)) ρ := by
  have hd : Differentiable ℂ (place23 r) := hol_split21.comp (shear23_hol r)
  constructor
  · refine (continuous_fst.prodMk (hd.continuous.comp he.continuous.snd)).isClosedEmbedding ?_
    intro x y hxy
    have hinj : Function.Injective (place23 r) :=
      mixHomeo21.symm.injective.comp (shear23_injective r hr)
    change (x.1,place23 r (Z x.1 x.2)) = (y.1,place23 r (Z y.1 y.2)) at hxy
    obtain ⟨hfst,hsnd⟩ := Prod.mk.inj hxy
    exact he.injective (Prod.ext hfst (hinj hsnd))
  obtain ⟨U,hU,hu⟩ := ha
  exact ⟨place23 r ∘ U,hd.comp_differentiableOn hU,fun b q => congrArg (place23 r) (hu b q)⟩

end KAMDrift.MatrixNF

end
end

/- KAMModal.Motion -/
section

/-! Exact equations with operator detuning. Two eigenmodes may have
different eigenvalues. No commutation with the drive is used. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {a : ℕ → ℝ} {ω b : Frequency d} {P : Point d → HS}
  {u : ℝ → Bank21 2} {h r I A : Frequency 2}
  {D : V →L[ℂ] V} {κ : ℕ → ℝ}

/-- Same physical nonlinearity, with diagonal spectra a-κ and a+κ. -/
def Shifted23 (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS)
    (b : Frequency d) (κ : ℕ → ℝ) (u : ℝ → Bank21 2) : Prop :=
  Continuous u ∧ ∀ t (j : Fin 2) i, HasDerivAt (fun s => u s j i)
    (mv (P (path ω (lift b) t)) (u t j) i -
      symbol (if j = 0 then a i - κ i else a i + κ i) * u t j i +
        coupled21 root21 (u t) j i) t

theorem modal23_iff_shifted (hd : Diag23 D κ) :
    Physical21 ω a P b (modal23 D) u ↔ Shifted23 ω a P b κ u := by
  unfold Physical21 Shifted23
  unfold Diag23 at hd
  refine and_congr_right fun _ => forall_congr' fun t => forall_congr' fun j =>
    forall_congr' fun i => ?_
  apply iff_of_eq
  congr 1
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp only [modal23,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      lp.coeFn_add,lp.coeFn_neg,lp.coeFn_smul,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
      hd,symbol,ite_true,one_ne_zero,ite_false,Complex.ofReal_add,Complex.ofReal_sub] <;> ring

/-- Extra coupling in the sum and difference variables. -/
def cross23 (D : V →L[ℂ] V) (x : Bank21 2) : Bank21 2 :=
  ![spin21 root21 x 0 + Complex.I • D (x 1), spin21 root21 x 1 + Complex.I • D (x 0)]

theorem merge23_modal (D : V →L[ℂ] V) (x : Bank21 2) :
    merge21 (modal23 D x) = cross23 D (merge21 x) := by
  unfold cross23
  rw [← merge21_coupled21]
  funext j
  apply lp.ext
  funext i
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp only [merge21,modal23,map_add,map_sub,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      lp.coeFn_add,lp.coeFn_neg,lp.coeFn_smul,lp.coeFn_sub,Pi.neg_apply,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul] <;> ring

theorem modal_split23 (D : V →L[ℂ] V) (x : Bank21 2) :
    modal23 D (split21 x) = split21 (cross23 D x) := by
  have e := merge23_modal D (split21 x)
  rw [merge21_split21] at e
  rw [← e,split21_merge21]

theorem Physical21.merge_modal23 (hu : Physical21 ω a P b (modal23 D) u) :
    Physical21 ω a P b (cross23 D) (fun t => merge21 (u t)) := by
  refine ⟨continuous_merge21.comp hu.1,fun t j i => ?_⟩
  rw [← merge23_modal]
  fin_cases j
  · simp [merge21]
    convert! (hu.2 t 0 i).add (hu.2 t 1 i) using 1
    ring
  · simp [merge21]
    convert! (hu.2 t 0 i).sub (hu.2 t 1 i) using 1
    ring

theorem Physical21.split_modal23 (hu : Physical21 ω a P b (cross23 D) u) :
    Physical21 ω a P b (modal23 D) (fun t => split21 (u t)) := by
  refine ⟨continuous_split21.comp hu.1,fun t j i => ?_⟩
  rw [modal_split23]
  fin_cases j
  · change HasDerivAt (fun s => ((2:ℂ)⁻¹ • (u s 0+u s 1)) i)
      (mv (P (path ω (lift b) t)) ((2:ℂ)⁻¹ • (u t 0+u t 1)) i -
        symbol (a i) * ((2:ℂ)⁻¹ • (u t 0+u t 1)) i +
        ((2:ℂ)⁻¹ • (cross23 D (u t) 0+cross23 D (u t) 1)) i) t
    simp only [map_smul,map_add,lp.coeFn_smul,lp.coeFn_add,Pi.smul_apply,
      Pi.add_apply,smul_eq_mul]
    convert! ((hu.2 t 0 i).add (hu.2 t 1 i)).const_mul ((2:ℂ)⁻¹) using 1
    ring
  · change HasDerivAt (fun s => ((2:ℂ)⁻¹ • (u s 0-u s 1)) i)
      (mv (P (path ω (lift b) t)) ((2:ℂ)⁻¹ • (u t 0-u t 1)) i -
        symbol (a i) * ((2:ℂ)⁻¹ • (u t 0-u t 1)) i +
        ((2:ℂ)⁻¹ • (cross23 D (u t) 0-cross23 D (u t) 1)) i) t
    simp only [map_smul,map_sub,lp.coeFn_smul,lp.coeFn_sub,Pi.smul_apply,
      Pi.sub_apply,smul_eq_mul]
    convert! ((hu.2 t 0 i).sub (hu.2 t 1 i)).const_mul ((2:ℂ)⁻¹) using 1
    ring

theorem modal23_iff_cross :
    Physical21 ω a P b (modal23 D) u ↔
      Physical21 ω a P b (cross23 D) (fun t => merge21 (u t)) :=
  ⟨Physical21.merge_modal23,fun h => by simpa only [split21_merge21] using h.split_modal23⟩


theorem Fit23.cross_shear_residual (hf : Fit23 I h r A) (x : Bank21 2)
    (hm : mass21 (shear23 r x) = mixed23 r A) :
    let e := shear23 r (fun j => D (x j) - (h j : ℂ) • x j)
    cross23 D (shear23 r x) = shear23 r (spin21 (fun _ => root21 I) x) +
      ![Complex.I • e 1, Complex.I • e 0] := by
  intro e
  unfold e
  have ht0 := congrArg (fun z : ℝ => (z : ℂ)) hf.turn0
  have ht1 := congrArg (fun z : ℝ => (z : ℂ)) hf.turn1
  simp only [gap21,Complex.ofReal_sub,Complex.ofReal_mul] at ht0 ht1
  funext j
  apply lp.ext
  funext i
  unfold cross23 spin21
  rw [hm,hf.plus,hf.minus]
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;>
    simp only [shear23,symbol,map_add,map_sub,map_smul,Matrix.cons_val_zero,Matrix.cons_val_one,lp.coeFn_add,
      lp.coeFn_smul,lp.coeFn_sub,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
      Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_add]
  · linear_combination -(Complex.I * x 1 i) * ht1
  · linear_combination -(Complex.I * x 0 i) * ht0

theorem Fit23.cross_shear (hf : Fit23 I h r A) (x : Bank21 2)
    (hv : ∀ j, D (x j) = (h j : ℂ) • x j)
    (hm : mass21 (shear23 r x) = mixed23 r A) :
    cross23 D (shear23 r x) = shear23 r (spin21 (fun _ => root21 I) x) := by
  rw [hf.cross_shear_residual x hm]
  funext j
  fin_cases j <;> simp [shear23,hv]

private theorem twist_norm23 (x : Bank21 2) :
    ‖(![Complex.I • x 1,Complex.I • x 0] : Bank21 2)‖ = ‖x‖ := by
  let y : Bank21 2 := ![Complex.I • x 1,Complex.I • x 0]
  have e0 : ‖y 0‖ = ‖x 1‖ := by
    change ‖Complex.I • x 1‖ = _
    rw [norm_smul,Complex.norm_I,one_mul]
  have e1 : ‖y 1‖ = ‖x 0‖ := by
    change ‖Complex.I • x 0‖ = _
    rw [norm_smul,Complex.norm_I,one_mul]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    fin_cases j
    · exact e0.trans_le (norm_le_pi_norm x 1)
    · exact e1.trans_le (norm_le_pi_norm x 0)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    fin_cases j
    · exact e1.symm.trans_le (norm_le_pi_norm y 1)
    · exact e0.symm.trans_le (norm_le_pi_norm y 0)

theorem Fit23.cross_error (hf : Fit23 I h r A) (D : V →L[ℂ] V) (x : Bank21 2)
    (hm : mass21 (shear23 r x) = mixed23 r A) :
    ‖cross23 D (shear23 r x) - shear23 r (spin21 (fun _ => root21 I) x)‖ =
      ‖shear23 r (fun j => D (x j) - (h j : ℂ) • x j)‖ := by
  rw [hf.cross_shear_residual x hm,add_sub_cancel_left,twist_norm23]

/-- Quantitative obstruction, with the same small parameter as in the fit. -/
theorem Fit23.cross_error_bound (hf : Fit23 I h r A) (D : V →L[ℂ] V) (x : Bank21 2)
    (hm : mass21 (shear23 r x) = mixed23 r A) :
    let e : Bank21 2 := fun j => D (x j) - (h j : ℂ) • x j
    |‖cross23 D (shear23 r x) - shear23 r (spin21 (fun _ => root21 I) x)‖ - ‖e‖| ≤
      6 * ‖h‖ * ‖e‖ := by
  intro e
  rw [hf.cross_error D x hm]
  refine (abs_norm_sub_norm_le (shear23 r e) e).trans ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have hb (k : Fin 2) : ‖(r k:ℂ) • e k‖ ≤ 6 * ‖h‖ * ‖e‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hf.small k) (norm_le_pi_norm e k) (norm_nonneg _) (by positivity)
  fin_cases j
  · change ‖e 0 + (r 1:ℂ) • e 1 - e 0‖ ≤ _
    rw [add_sub_cancel_left]
    exact hb 1
  · change ‖e 1 - (r 0:ℂ) • e 0 - e 1‖ ≤ _
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact hb 0

theorem Fit23.cross_shear_iff (hf : Fit23 I h r A) (x : Bank21 2)
    (hm : mass21 (shear23 r x) = mixed23 r A) (hr : ∀ j, |r j| ≤ 1/2) :
    cross23 D (shear23 r x) = shear23 r (spin21 (fun _ => root21 I) x) ↔
      ∀ j, D (x j) = (h j : ℂ) • x j := by
  refine ⟨fun H => ?_,fun hv => hf.cross_shear x hv hm⟩
  have he := hf.cross_error D x hm
  rw [H,sub_self,norm_zero,eq_comm,norm_eq_zero] at he
  have hz : (fun j => D (x j) - (h j : ℂ) • x j) = (0 : Bank21 2) := by
    apply shear23_injective r hr
    rw [he]
    funext j
    fin_cases j <;> simp [shear23]
  exact fun j => sub_eq_zero.mp (congrFun hz j)

/-- The shear also transports the unbounded diagonal part, in coordinates. -/
theorem Physical21.shear23_iff {N M : Bank21 2 → Bank21 2}
    (hu : Physical21 ω a P b N u) (r : Frequency 2) :
    Physical21 ω a P b M (fun t => shear23 r (u t)) ↔
      ∀ t, M (shear23 r (u t)) = shear23 r (N (u t)) := by
  have deriv (t : ℝ) (j : Fin 2) (i : ℕ) :
      HasDerivAt (fun s => shear23 r (u s) j i)
        (mv (P (path ω (lift b) t)) (shear23 r (u t) j) i -
          symbol (a i) * shear23 r (u t) j i + shear23 r (N (u t)) j i) t := by
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;>
      simp only [shear23,Matrix.cons_val_zero,Matrix.cons_val_one,map_add,map_sub,map_smul,
        lp.coeFn_smul,lp.coeFn_add,lp.coeFn_sub,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
        smul_eq_mul]
    · convert! (hu.2 t 0 i).add ((hu.2 t 1 i).const_mul (r 1:ℂ)) using 1
      ring
    · convert! (hu.2 t 1 i).sub ((hu.2 t 0 i).const_mul (r 0:ℂ)) using 1
      ring

  constructor
  · intro hv t
    funext j
    apply lp.ext
    funext i
    exact add_left_cancel ((hv.2 t j i).unique (deriv t j i))
  · intro he
    refine ⟨(shear23_hol r).continuous.comp hu.1,fun t j i => ?_⟩
    rw [he t]
    exact deriv t j i

theorem Physical21.shear23_of_fit (hu : Physical21 ω a P b (spin21 (fun _ => root21 I)) u)
    (hm : ∀ t, mass21 (shear23 r (u t)) = mixed23 r A)
    (hv : ∀ t j, D (u t j) = (h j : ℂ) • u t j) (hf : Fit23 I h r A) :
    Physical21 ω a P b (cross23 D) (fun t => shear23 r (u t)) :=
  (hu.shear23_iff r).2 fun t => hf.cross_shear _ (hv t) (hm t)

theorem Physical21.modal23_of_fit (hu : Physical21 ω a P b (spin21 (fun _ => root21 I)) u)
    (hm : ∀ t, mass21 (shear23 r (u t)) = mixed23 r A)
    (hv : ∀ t j, D (u t j) = (h j : ℂ) • u t j) (hf : Fit23 I h r A) :
    Physical21 ω a P b (modal23 D) (fun t => split21 (shear23 r (u t))) :=
  (hu.shear23_of_fit hm hv hf).split_modal23

/-- Necessity as well as sufficiency for this fitted shear ansatz. -/
theorem Physical21.modal23_iff_fit (hu : Physical21 ω a P b (spin21 (fun _ => root21 I)) u)
    (hm : ∀ t, mass21 (shear23 r (u t)) = mixed23 r A)
    (hf : Fit23 I h r A) (hr : ∀ j, |r j| ≤ 1/2) :
    Physical21 ω a P b (modal23 D) (fun t => split21 (shear23 r (u t))) ↔
      ∀ t j, D (u t j) = (h j : ℂ) • u t j := by
  rw [modal23_iff_cross]
  simp only [merge21_split21]
  rw [hu.shear23_iff]
  exact forall_congr' fun t => hf.cross_shear_iff _ (hm t) hr

/-- For a diagonal shift, the criterion is exactly support on a level set. -/
theorem Physical21.modal23_iff_support (hu : Physical21 ω a P b (spin21 (fun _ => root21 I)) u)
    (hm : ∀ t, mass21 (shear23 r (u t)) = mixed23 r A)
    (hf : Fit23 I h r A) (hr : ∀ j, |r j| ≤ 1/2) (hd : Diag23 D κ) :
    Physical21 ω a P b (modal23 D) (fun t => split21 (shear23 r (u t))) ↔
      ∀ t j k, κ k ≠ h j → u t j k = 0 := by
  rw [hu.modal23_iff_fit hm hf hr]
  exact forall_congr' fun t => forall_congr' fun j => hd.eigen_iff _ _

/-- Two occupied sites with distinct shifts give a positive lower bound on
the defect of this ansatz. This does not rule out other embeddings. -/
theorem Fit23.two_site_obstruction (hf : Fit23 I h r A) (hh : ‖h‖ ≤ 1/64)
    (hd : Diag23 D κ) (x : Bank21 2) (hm : mass21 (shear23 r x) = mixed23 r A)
    (j : Fin 2) (k l : ℕ) :
    (1 - 6 * ‖h‖) * (|κ k - κ l| * min ‖x j k‖ ‖x j l‖) ≤
      2 * ‖cross23 D (shear23 r x) - shear23 r (spin21 (fun _ => root21 I) x)‖ := by
  let e : Bank21 2 := fun m => D (x m) - (h m : ℂ) • x m
  have he (n : ℕ) : |κ n - h j| * ‖x j n‖ ≤ ‖e‖ := by
    refine le_trans ?_ ((small_coord (e j) n).trans (norm_le_pi_norm e j))
    change _ ≤ ‖(D (x j) n) - (h j:ℂ) * x j n‖
    rw [hd (x j) n,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have ht := abs_sub_le (κ k) (h j) (κ l)
  rw [abs_sub_comm (h j) (κ l)] at ht
  have hg : |κ k - κ l| * min ‖x j k‖ ‖x j l‖ ≤ ‖e‖ + ‖e‖ := by
    refine (mul_le_mul_of_nonneg_right ht (le_min (norm_nonneg _) (norm_nonneg _))).trans ?_
    rw [add_mul]
    exact add_le_add
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)).trans (he k))
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)).trans (he l))
  have hb := (abs_le.mp (hf.cross_error_bound D x hm)).1
  refine (mul_le_mul_of_nonneg_left hg (by linarith only [hh] : 0 ≤ 1 - 6 * ‖h‖)).trans ?_
  unfold e
  linarith only [hb]

end KAMDrift.MatrixNF

end
end

/- KAMModal.Profile -/
section

/-! A single real profile on the two interleaved copies of the normal
space. The parameter norm is exactly the operator norm. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

private theorem profile_bound23 (h : Frequency 2) (k : ℕ) :
    |(h ∘ side23) k| ≤ ‖h‖ :=
  (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm h (side23 k))

def laneDiag23 (h : Frequency 2) : V →L[ℂ] V :=
  diagOp23 (h ∘ side23) (profile_bound23 h)

theorem laneDiag23_diag (h : Frequency 2) : Diag23 (laneDiag23 h) (h ∘ side23) :=
  diagOp23_diag _ (profile_bound23 h)

theorem laneDiag23_lane (h : Frequency 2) (j : Fin 2) (x : V) :
    laneDiag23 h (lane23 j x) = (h j:ℂ) • lane23 j x := by
  apply ((laneDiag23_diag h).eigen_iff _ _).2
  intro k hk
  exact (lane_apply23 j x k).trans (if_neg (fun e => hk (congrArg h e)))

theorem norm_laneDiag23 (h : Frequency 2) : ‖laneDiag23 h‖ = ‖h‖ := by
  apply le_antisymm (((laneDiag23_diag h).norm_le_iff _).2 (profile_bound23 h))
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  have e := ((laneDiag23_diag h).norm_le_iff _).1 le_rfl (slot23 j 0)
  simpa only [Function.comp_apply,side_slot23,Real.norm_eq_abs] using e

def laneIsometry23 : Frequency 2 →ₗᵢ[ℝ] (V →L[ℂ] V) where
  toFun := laneDiag23
  map_add' h k := by
    refine (laneDiag23_diag _).unique ?_
    intro x n
    change (laneDiag23 h x + laneDiag23 k x) n = ((h (side23 n)+k (side23 n) : ℝ) : ℂ) * x n
    rw [lp.coeFn_add,Pi.add_apply,laneDiag23_diag h x n,laneDiag23_diag k x n,
      Complex.ofReal_add,add_mul]
    rfl
  map_smul' c h := by
    refine (laneDiag23_diag _).unique ?_
    intro x n
    change c • (laneDiag23 h x n) = ((c * h (side23 n) : ℝ) : ℂ) * x n
    rw [laneDiag23_diag h x n,Complex.real_smul,Complex.ofReal_mul,mul_assoc]
    rfl
  norm_map' := norm_laneDiag23

theorem laneDiag23_sub (h k : Frequency 2) :
    laneDiag23 (h-k) = laneDiag23 h - laneDiag23 k :=
  map_sub laneIsometry23 h k

theorem laneDiag23_isometry : Isometry laneDiag23 := laneIsometry23.isometry

theorem analytic_laneDiag23 : AnalyticOnNhd ℝ laneDiag23 Set.univ :=
  laneIsometry23.toContinuousLinearMap.analyticOnNhd _

theorem derivative_laneDiag23 (h : Frequency 2) :
    HasFDerivAt laneDiag23 laneIsometry23.toContinuousLinearMap h :=
  laneIsometry23.toContinuousLinearMap.hasFDerivAt

theorem laneDiag23_flat (s : ℝ) (x : V) : laneDiag23 (fun _ => s) x = (s:ℂ) • x :=
  ((laneDiag23_diag _).eigen_iff x s).2 fun _ he => False.elim (he rfl)

theorem modal23_flat (s : ℝ) : modal23 (laneDiag23 (fun _ => s)) = detune22 s := by
  funext x
  simp only [modal23,detune22,laneDiag23_flat,smul_smul,symbol]

end KAMDrift.MatrixNF

end
end

/- KAMModal.Carrier -/
section

/-! Transfer two carrier waves by isometries. The original equation uses
the identity. The interleaved model uses a different copy for each wave. -/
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

def pack23 (L : Fin 2 → V →ₗᵢ[ℂ] V) : Bank21 2 →L[ℂ] Bank21 2 :=
  ContinuousLinearMap.pi fun j =>
    (L j).toContinuousLinearMap.comp (ContinuousLinearMap.proj j)

theorem pack_apply23 (L : Fin 2 → V →ₗᵢ[ℂ] V) (x : Bank21 2) (j : Fin 2) :
    pack23 L x j = L j (x j) := rfl

theorem pack_inj23 (L : Fin 2 → V →ₗᵢ[ℂ] V) : Function.Injective (pack23 L) := by
  intro x y he
  exact funext fun j => (L j).injective (congrFun he j)

structure Transport23 (ω : Frequency d) (a a' : ℕ → ℝ) (P P' : Point d → HS)
    (E : Frequency d → Fin 2 → V) (L : Fin 2 → V →ₗᵢ[ℂ] V) : Prop where
  liftRay : ∀ b j u, IsTrajectory ω a P (lift b) u →
    IsTrajectory ω a' P' (lift b) (fun t => L j (u t))
  orth : ∀ b, ⟪L 0 (E b 0), L 1 (E b 1)⟫_ℂ = 0

def Orbit23 (D : V →L[ℂ] V) (E : Frequency d → Fin 2 → V)
    (L : Fin 2 → V →ₗᵢ[ℂ] V) (h : Frequency 2) :=
  ∀ b j, D (L j (E b j)) = (h j : ℂ) • L j (E b j)

theorem twin_transport23 {F : MatrixData d} (hw : Wiener ρ F) (hr : 0 < ρ)
    (E : Frequency d → Fin 2 → V) :
    Transport23 ω a (a ∘ key23) (synth F) (synth (twin23 ∘ F)) E lane23 :=
  ⟨fun _ j _ hu => lane_trajectory23 hw hr j hu,
    fun _ => lane_orth23 (by decide) _ _⟩

theorem twin_orbit23 (h : Frequency 2) (E : Frequency d → Fin 2 → V) :
    Orbit23 (laneDiag23 h) E lane23 h := fun _ j => laneDiag23_lane h j _

theorem Modes20.bank23 (H : Modes20 ω a P (wave20 T v) ξ ρ)
    (W : Transport23 ω a a' P P' (wave20 T v) L)
    (R I : Frequency 2) (b : Frequency d) (q : Angles19 2) :
    Physical21 ω a' P' b (spin21 (fun _ => root21 I))
      (fun s => pack23 L (state21 T v R (b+s • ω) (rotate19 (ξ + root21 I) q s))) := by
  let w := fun t j => L j (amplitudes19 R q j • rays20 ω b (wave20 T v) ξ t j)
  have hw : ∀ j, IsTrajectory ω a' P' (lift b) (fun s => w s j) :=
    fun j => W.liftRay b j _ (linear_smul21 ((H.moving b).motion j) _)
  have hm (t : ℝ) : mass21 (w t) = mass21 (w 0) := by
    funext j
    simp only [w,mass21,LinearIsometry.norm_map,norm_smul,(H.moving b).on t |>.1 j,
      (H.moving b).on 0 |>.1 j]
  have hd := Physical21.of_linear hw hm (fun _ => root21 I)
  have he (t : ℝ) : pack23 L (state21 T v R (b+t • ω) (rotate19 (ξ + root21 I) q t)) =
      fun j => Complex.exp (symbol (root21 I j * t)) • w t j := by
    funext j
    rw [pack_apply23]
    change L j _ = _ • L j _
    rw [← map_smul]
    apply congrArg (L j)
    simp only [rays20,wave20,state21,amplitudes19,rotate19,Circle.coe_mul,Circle.coe_exp,
      smul_smul,Pi.add_apply]
    rw [mul_left_comm (Complex.exp _) _ (Complex.exp _),← Complex.exp_add]
    simp only [symbol,Complex.ofReal_mul,Complex.ofReal_add]
    ring_nf
  rw [funext he]
  exact hd

theorem Modes20.mass23 (H : Modes20 ω a P (wave20 T v) ξ ρ)
    (W : Transport23 ω a a' P P' (wave20 T v) L)
    (hf : Fit23 I h r A) (b : Frequency d) (q : Angles19 2) :
    mass21 (shear23 r (pack23 L (state21 T v (radii20 A) b q))) = mixed23 r A := by
  have ho := W.orth b
  unfold wave20 at ho
  rw [shear23_mass (by
    simp only [pack_apply23,state21,map_smul,inner_smul_left,inner_smul_right,ho,mul_zero])]
  apply congrArg (mixed23 r)
  funext j
  have h1 : ‖T (lift b) (v j)‖ = 1 := (H.on _).1 j
  simp only [pack_apply23,state21,mass21,LinearIsometry.norm_map,amplitudes19,norm_smul,h1,
    norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,radii20,
    Real.sq_sqrt (hf.pos j).le]

theorem Modes20.fitted23 (H : Modes20 ω a P (wave20 T v) ξ ρ)
    (W : Transport23 ω a a' P P' (wave20 T v) L)
    (hd : Orbit23 D (wave20 T v) L h) (hf : Fit23 I h r A)
    (b : Frequency d) (q : Angles19 2) :
    Physical21 ω a' P' b (modal23 D) (fun s => place23 r
      (pack23 L (state21 T v (radii20 A) (b+s • ω) (rotate19 (ξ + root21 I) q s)))) := by
  refine (H.bank23 W (radii20 A) I b q).modal23_of_fit (fun _ => H.mass23 W hf _ _) ?_ hf
  intro t j
  have he := hd (b+t • ω) j
  unfold wave20 at he
  rw [pack_apply23,state21,map_smul,map_smul,he,smul_comm]

end KAMDrift.MatrixNF

end
end

/- KAMModal.Branches -/
section

/-! Two signed detunings share a discriminant after shifting the nominal gap.
The small roots remain regular when either detuning vanishes. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def offset23 (p : Frequency 2 × Frequency 2) : ℝ :=
  ((p.2 0)^2 - (p.2 1)^2) / gap21 p.1

def gaps23 (p : Frequency 2 × Frequency 2) : Frequency 2 :=
  ![gap21 p.1 + offset23 p, gap21 p.1 - offset23 p]

def angle23 (p : Frequency 2 × Frequency 2) : Frequency 2 :=
  fun j => tilt22 (gaps23 p j) (p.2 j)

variable {p : Frequency 2 × Frequency 2}

theorem coord23 (h : Frequency 2) (j : Fin 2) : |h j| ≤ ‖h‖ :=
  (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm h j)

theorem plate23_small (hp : p ∈ plate23) (j : Fin 2) : |p.2 j| ≤ 1/64 :=
  (coord23 p.2 j).trans hp.2

theorem normSmall23 (hp : p ∈ plate23) : |‖p.2‖| ≤ 1/64 := by
  rw [abs_of_nonneg (norm_nonneg _)]
  exact hp.2

theorem gaps23_bound (hp : p ∈ plate23) (j : Fin 2) : 1/3 ≤ gaps23 p j := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hr : 7/5 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have hd : 2/5 ≤ gap21 p.1 := by linarith only [hr,(gap21_bound hp.1).1]
  have he : |offset23 p| ≤ 1/15 := by
    rw [offset23,abs_div,abs_of_pos (gap21_pos hp.1),div_le_iff₀ (gap21_pos hp.1)]
    apply abs_le.mpr
    constructor
    · linarith only [hd,sq_nonneg (p.2 0),small_sq22 (plate23_small hp 1)]
    · linarith only [hd,sq_nonneg (p.2 1),small_sq22 (plate23_small hp 0)]
  fin_cases j
  · change _ ≤ gap21 p.1 + offset23 p
    linarith only [hd,(abs_le.mp he).1]
  · change _ ≤ gap21 p.1 - offset23 p
    linarith only [hd,(abs_le.mp he).2]

theorem gaps23_discr (hp : p ∈ plate23) :
    (gaps23 p 0)^2 - 4*(p.2 0)^2 = (gaps23 p 1)^2 - 4*(p.2 1)^2 := by
  have he : gap21 p.1 * offset23 p = (p.2 0)^2 - (p.2 1)^2 :=
    mul_div_cancel₀ _ (gap21_pos hp.1).ne'
  change (gap21 p.1 + offset23 p)^2 - _ = (gap21 p.1 - offset23 p)^2 - _
  linear_combination 4 * he

theorem discr23_pos (hp : p ∈ plate23) (j : Fin 2) :
    0 < (gaps23 p j)^2 - 4*(p.2 j)^2 := by
  nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) (gaps23_bound hp j) 2,
    small_sq22 (plate23_small hp j)]

theorem angle23_small (hp : p ∈ plate23) (j : Fin 2) :
    |angle23 p j| ≤ 6*‖p.2‖ :=
  (tilt22_match (gaps23_bound hp j) (plate23_small hp j)).2.trans
    (mul_le_mul_of_nonneg_left (coord23 p.2 j) (by norm_num))

theorem angle23_root (hp : p ∈ plate23) (j : Fin 2) :
    2 * (p.2 j * angle23 p j) =
      gaps23 p j - Real.sqrt ((gaps23 p j)^2 - 4*(p.2 j)^2) := by
  have hd : 0 < gaps23 p j + Real.sqrt ((gaps23 p j)^2 - 4*(p.2 j)^2) :=
    add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num) (gaps23_bound hp j))
      (Real.sqrt_nonneg _)
  have hs := Real.sq_sqrt (discr23_pos hp j).le
  unfold angle23 tilt22
  rw [← mul_div_assoc,← mul_div_assoc,div_eq_iff hd.ne']
  linear_combination hs

theorem angle23_offset (hp : p ∈ plate23) :
    p.2 0 * angle23 p 0 - p.2 1 * angle23 p 1 = offset23 p := by
  have h0 := angle23_root hp 0
  have h1 := angle23_root hp 1
  rw [gaps23_discr hp] at h0
  have he : gaps23 p 0 - gaps23 p 1 = 2 * offset23 p := by
    change gap21 p.1 + offset23 p - (gap21 p.1 - offset23 p) = _
    ring
  linarith only [h0,h1,he]

theorem angle23_turn (hp : p ∈ plate23) :
    (gap21 p.1 - p.2 1*angle23 p 1)*angle23 p 0 = p.2 0 ∧
    (gap21 p.1 - p.2 0*angle23 p 0)*angle23 p 1 = p.2 1 := by
  have ht (j : Fin 2) : gaps23 p j * angle23 p j = p.2 j * (1 + (angle23 p j)^2) :=
    (tilt22_match (gaps23_bound hp j) (plate23_small hp j)).1
  have h0 := ht 0
  have h1 := ht 1
  change (gap21 p.1 + offset23 p) * _ = _ at h0
  change (gap21 p.1 - offset23 p) * _ = _ at h1
  constructor
  · linear_combination h0 + angle23 p 0 * angle23_offset hp
  · linear_combination h1 - angle23 p 1 * angle23_offset hp

end KAMDrift.MatrixNF

end
end

/- KAMModal.Target -/
section

/-! The two modal frequency corrections enter the same fixed inverse twist. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def correction23 (h r : Frequency 2) (j : Fin 2) :=
  h j * r j / (3 + 2*Real.sqrt 2)

def target23 (I h r : Frequency 2) : Frequency 2 :=
  ![I 0 + ((2+Real.sqrt 2)*correction23 h r 0 + correction23 h r 1),
    I 1 - (correction23 h r 0 + 2*correction23 h r 1)]

theorem target23_root (I h r : Frequency 2) :
    root21 (target23 I h r) = ![root21 I 0 + h 0*r 0,root21 I 1 - h 1*r 1] := by
  have hd : 0 < 3 + 2*Real.sqrt 2 := by positivity
  funext j
  fin_cases j <;> norm_num [target23,correction23,root21,mix20,Fin.sum_univ_two,matrix21] <;>
    field_simp <;> ring

theorem correction23_close {h r : Frequency 2} (hr : ∀ i, |r i| ≤ 6*‖h‖) (j : Fin 2) :
    |correction23 h r j| ≤ 2*‖h‖^2 := by
  have hd : 0 < 3 + 2*Real.sqrt 2 := by positivity
  rw [correction23,abs_div,abs_mul,abs_of_pos hd,div_le_iff₀ hd]
  have hk := mul_le_mul (coord23 h j) (hr j) (abs_nonneg _) (norm_nonneg _)
  linarith only [hk,show 0 ≤ ‖h‖^2 * Real.sqrt 2 by positivity]

theorem target23_close (I : Frequency 2) {h r : Frequency 2} (hr : ∀ i, |r i| ≤ 6*‖h‖)
    (j : Fin 2) : |target23 I h r j - I j| ≤ 10*‖h‖^2 := by
  have hu : 2 + Real.sqrt 2 ≤ 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  fin_cases j
  · change |I 0 + ((2+Real.sqrt 2)*correction23 h r 0 + correction23 h r 1) - I 0| ≤ _
    rw [add_sub_cancel_left]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2 + Real.sqrt 2)]
    linarith only [mul_le_mul hu (correction23_close hr 0) (abs_nonneg _) (by norm_num),
      correction23_close hr 1]
  · change |I 1 - (correction23 h r 0 + 2*correction23 h r 1) - I 1| ≤ _
    rw [sub_right_comm,sub_self,zero_sub,abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [correction23_close hr 0,correction23_close hr 1,sq_nonneg ‖h‖]

theorem target23_bounds {I h r : Frequency 2} (hI : I ∈ cube20 2) (hh : |‖h‖| ≤ 1/64)
    (hr : ∀ i, |r i| ≤ 6*‖h‖) (j : Fin 2) :
    3/4 ≤ target23 I h r j ∧ target23 I h r j ≤ 9/4 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (target23_close I hr j)
  constructor
  · linarith only [hl,show 1 ≤ I j from hI.1 j,small_sq22 hh]
  · linarith only [hu,show I j ≤ 2 from hI.2 j,small_sq22 hh]

end KAMDrift.MatrixNF

end
end

/- KAMModal.Unmix -/
section

/-! Inverting the two unequal intensity transfers. The uniform denominator
bound does not depend on any relation between the two signed detunings. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def unmix23 (z w x y : ℝ) := (x - z*y)/(1 - z*w)

theorem unmix23_denom {z w : ℝ} (hw : 0 ≤ w) (hz : z ≤ 1/64) (hw' : w ≤ 1/64) :
    3/4 < 1 - z*w := by
  linarith only [mul_le_mul hz hw' hw (by norm_num)]

theorem unmix23_spec {z w : ℝ} (hw : 0 ≤ w) (hz : z ≤ 1/64) (hw' : w ≤ 1/64)
    (x y : ℝ) : unmix23 z w x y + z * unmix23 w z y x = x := by
  have hd : 0 < 1-z*w := by linarith only [unmix23_denom hw hz hw']
  unfold unmix23
  rw [mul_comm w z]
  field_simp
  ring

theorem unmix23_bounds {z w x y : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hz' : z ≤ 1/64) (hw' : w ≤ 1/64)
    (hx : 3/4 ≤ x ∧ x ≤ 9/4) (hy : 3/4 ≤ y ∧ y ≤ 9/4) :
    0 < unmix23 z w x y ∧ unmix23 z w x y ≤ 3 := by
  have hd := unmix23_denom hw hz' hw'
  have hd' : 0 < 1-z*w := by linarith
  have hy' : 0 ≤ y := by linarith
  unfold unmix23
  refine ⟨div_pos ?_ hd', (div_le_iff₀ hd').mpr ?_⟩
  · linarith only [hx.1,mul_le_mul hz' hy.2 hy' (by norm_num)]
  · linarith only [hx.2,hd,mul_nonneg hz hy']

def amplitudes23 (r J : Frequency 2) : Frequency 2 :=
  ![unmix23 (r 1 ^ 2) (r 0 ^ 2) (J 0) (J 1), unmix23 (r 0 ^ 2) (r 1 ^ 2) (J 1) (J 0)]

theorem mixed_amplitudes23 {r : Frequency 2} (hr : ∀ j, r j ^ 2 ≤ 1/64) (J : Frequency 2) :
    mixed23 r (amplitudes23 r J) = J := by
  funext j
  fin_cases j
  · exact unmix23_spec (sq_nonneg _) (hr 1) (hr 0) _ _
  · exact unmix23_spec (sq_nonneg _) (hr 0) (hr 1) _ _

theorem amplitudes23_bounds {r : Frequency 2} (hr : ∀ j, r j ^ 2 ≤ 1/64) {J : Frequency 2}
    (hJ : ∀ j, 3/4 ≤ J j ∧ J j ≤ 9/4) (j : Fin 2) :
    0 < amplitudes23 r J j ∧ amplitudes23 r J j ≤ 3 := by
  fin_cases j
  · exact unmix23_bounds (sq_nonneg _) (sq_nonneg _) (hr 1) (hr 0) (hJ 0) (hJ 1)
  · exact unmix23_bounds (sq_nonneg _) (sq_nonneg _) (hr 0) (hr 1) (hJ 1) (hJ 0)

end KAMDrift.MatrixNF

end
end

/- KAMModal.Fit -/
section

/-! A signed, independently detuned pair at its original internal frequencies. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def actions23 (p : Frequency 2 × Frequency 2) :=
  amplitudes23 (angle23 p) (target23 p.1 p.2 (angle23 p))

def radii23 (p : Frequency 2 × Frequency 2) := radii20 (actions23 p)

variable {p : Frequency 2 × Frequency 2}

theorem angle23_sq (hp : p ∈ plate23) (j : Fin 2) :
    angle23 p j ^ 2 ≤ 36*‖p.2‖^2 ∧ angle23 p j ^ 2 ≤ 1/64 := by
  apply tilt22_small (normSmall23 hp)
  rw [abs_of_nonneg (norm_nonneg _)]
  exact angle23_small hp j

theorem mixed_actions23 (hp : p ∈ plate23) :
    mixed23 (angle23 p) (actions23 p) = target23 p.1 p.2 (angle23 p) :=
  mixed_amplitudes23 (fun j => (angle23_sq hp j).2) _

theorem actions23_bounds (hp : p ∈ plate23) (j : Fin 2) :
    0 < actions23 p j ∧ actions23 p j ≤ 3 :=
  amplitudes23_bounds (fun k => (angle23_sq hp k).2)
    (target23_bounds hp.1 (normSmall23 hp) (angle23_small hp)) j

theorem actions23_close (hp : p ∈ plate23) (j : Fin 2) :
    |actions23 p j - p.1 j| ≤ 118*‖p.2‖^2 := by
  let J := target23 p.1 p.2 (angle23 p)
  have hc (k : Fin 2) : 0 ≤ (angle23 p k)^2*actions23 p k ∧
      (angle23 p k)^2*actions23 p k ≤ 108*‖p.2‖^2 := by
    have ha := actions23_bounds hp k
    refine ⟨mul_nonneg (sq_nonneg _) ha.1.le,?_⟩
    linarith only [mul_le_mul (angle23_sq hp k).1 ha.2 ha.1.le (by positivity)]
  have hs : ∃ k, actions23 p j + (angle23 p k)^2*actions23 p k = J j := by
    fin_cases j
    · exact ⟨1,congrFun (mixed_actions23 hp) 0⟩
    · exact ⟨0,congrFun (mixed_actions23 hp) 1⟩
  obtain ⟨k,hk⟩ := hs
  have ht : |J j - p.1 j| ≤ 10*‖p.2‖^2 := target23_close p.1 (angle23_small hp) j
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  apply abs_le.mpr
  constructor
  · linarith only [hk,hl,(hc k).2]
  · linarith only [hk,hu,(hc k).1,sq_nonneg ‖p.2‖]

theorem fit_plate23 (hp : p ∈ plate23) : Fit23 p.1 p.2 (angle23 p) (actions23 p) := by
  refine ⟨(angle23_turn hp).1,(angle23_turn hp).2,?_,?_,angle23_small hp,
    fun j => ?_,fun j => (actions23_bounds hp j).1⟩
  · rw [mixed_actions23 hp,target23_root]
    rfl
  · rw [mixed_actions23 hp,target23_root]
    rfl
  · exact (actions23_close hp j).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

end KAMDrift.MatrixNF

end
end

/- KAMModal.Rigidity -/
section

/-! Rigidity in the real two-shear ansatz. We compare only fits satisfying
the stated smallness condition, without a uniqueness claim for general tori. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {I h r s A B : Frequency 2}

private theorem turn23_bound {d u v x y z w : ℝ}
    (hd : 1/3 ≤ d) (hu : |u| ≤ 1/64) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (he : (d - u*y)*x = v) (hf : (d - u*w)*z = v) :
    (1/3)*|x-z| ≤ (1/64)*|x-z| + (1/64)*|y-w| := by
  have hq (a : ℝ) (ha : |a| ≤ 1) : |u*a| ≤ 1/64 := by
    rw [abs_mul]
    exact (mul_le_mul hu ha (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have hdiff : d*(x-z) = u*y*(x-z) + u*z*(y-w) := by
    linear_combination he - hf
  refine (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (show 0 ≤ d by linarith only [hd]),← abs_mul,hdiff]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (u*y),abs_mul (u*z)]
  exact add_le_add (mul_le_mul_of_nonneg_right (hq _ hy) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (hq _ hz) (abs_nonneg _))

theorem Fit23.angle_eq (f : Fit23 I h r A) (g : Fit23 I h s B)
    (hI : I ∈ cube20 2) (hh : ‖h‖ ≤ 1/64) : r = s := by
  have hr (j : Fin 2) : |r j| ≤ 1 := by linarith only [f.small j,hh]
  have hs (j : Fin 2) : |s j| ≤ 1 := by linarith only [g.small j,hh]
  have h0 := turn23_bound (lower_gap22 hI) ((coord23 h 1).trans hh)
    (hr 1) (hs 0) f.turn0 g.turn0
  have h1 := turn23_bound (lower_gap22 hI) ((coord23 h 0).trans hh)
    (hr 0) (hs 1) f.turn1 g.turn1
  funext j
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one] <;>
    linarith only [h0,h1,abs_nonneg (r 0 - s 0),abs_nonneg (r 1 - s 1)]

theorem root21_injective23 : Function.Injective root21 := by
  intro X Y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  norm_num [root21,mix20,Fin.sum_univ_two,matrix21] at h0 h1
  funext j
  apply mul_left_cancel₀ (show 3 + 2*Real.sqrt 2 ≠ 0 by positivity)
  fin_cases j
  · change _ * X 0 = _ * Y 0
    linear_combination (2 + Real.sqrt 2) * h0 - h1
  · change _ * X 1 = _ * Y 1
    linear_combination 2 * h1 - h0

theorem mixed23_injective (hr : ∀ j, r j ^ 2 ≤ 1/64) : Function.Injective (mixed23 r) := by
  have hd : 0 < 1 - (r 1)^2 * (r 0)^2 :=
    lt_trans (by norm_num) (unmix23_denom (sq_nonneg _) (hr 1) (hr 0))
  intro X Y he
  have h0 : X 0 + (r 1)^2*X 1 = Y 0 + (r 1)^2*Y 1 := congrFun he 0
  have h1 : X 1 + (r 0)^2*X 0 = Y 1 + (r 0)^2*Y 0 := congrFun he 1
  funext j
  apply mul_left_cancel₀ hd.ne'
  fin_cases j
  · change _ * X 0 = _ * Y 0
    linear_combination h0 - (r 1)^2 * h1
  · change _ * X 1 = _ * Y 1
    linear_combination h1 - (r 0)^2 * h0

theorem Fit23.angle_sq (f : Fit23 I h r A) (hh : ‖h‖ ≤ 1/64) (j : Fin 2) :
    r j ^ 2 ≤ 1/64 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (f.small j) 2
  rw [sq_abs] at he
  linarith only [he,pow_le_pow_left₀ (norm_nonneg _) hh 2]

theorem Fit23.gap_identity (f : Fit23 I h r A) :
    (gap21 I)^2*((r 0)^2 - (r 1)^2) = ((h 0)^2 - (h 1)^2)*(1 - (r 1)^2*(r 0)^2) := by
  have hp : gap21 I*(r 0+r 1) = (h 0+h 1)*(1+r 0*r 1) := by
    linear_combination f.turn0 + f.turn1
  have hm : gap21 I*(r 0-r 1) = (h 0-h 1)*(1-r 0*r 1) := by
    linear_combination f.turn0 - f.turn1
  linear_combination gap21 I*(r 0-r 1)*hp + (h 0+h 1)*(1+r 0*r 1)*hm

theorem Fit23.unequal (f : Fit23 I h r A)
    (hh : ‖h‖ ≤ 1/64) (hne : (h 0)^2 ≠ (h 1)^2) : (r 0)^2 ≠ (r 1)^2 := by
  have hd : 0 < 1 - (r 1)^2 * (r 0)^2 :=
    lt_trans (by norm_num) (unmix23_denom (sq_nonneg _) (f.angle_sq hh 1) (f.angle_sq hh 0))
  intro he
  have heq := f.gap_identity
  rw [sub_eq_zero.mpr he, mul_zero] at heq
  exact mul_ne_zero (sub_ne_zero.mpr hne) hd.ne' heq.symm

theorem Fit23.unique (f : Fit23 I h r A) (g : Fit23 I h s B)
    (hI : I ∈ cube20 2) (hh : ‖h‖ ≤ 1/64) : r = s ∧ A = B := by
  obtain rfl := f.angle_eq g hI hh
  refine ⟨rfl,mixed23_injective (f.angle_sq hh) (root21_injective23 ?_)⟩
  funext j
  fin_cases j
  · exact f.plus.trans g.plus.symm
  · exact f.minus.trans g.minus.symm

theorem fit23_iff (hp : (I,h) ∈ plate23) :
    Fit23 I h r A ↔ r = angle23 (I,h) ∧ A = actions23 (I,h) := by
  refine ⟨fun f => f.unique (fit_plate23 hp) hp.1 hp.2,?_⟩
  rintro ⟨rfl,rfl⟩
  exact fit_plate23 hp

end KAMDrift.MatrixNF

end
end

/- KAMModal.Taylor -/
section

/-! Explicit first-order tilt and second-order action approximants.
The remainders are uniform on the entire four-dimensional plate. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def linearAngle23 (p : Frequency 2 × Frequency 2) : Frequency 2 :=
  fun j => p.2 j / gap21 p.1

def quadratic23 (p : Frequency 2 × Frequency 2) : Frequency 2 :=
  let q := linearAngle23 p
  target23 p.1 p.2 q - ![(q 1)^2 * p.1 1,(q 0)^2 * p.1 0]

theorem quadratic23_scale (I h : Frequency 2) (t : ℝ) :
    quadratic23 (I,t • h) - I = t^2 • (quadratic23 (I,h) - I) := by
  funext j
  fin_cases j <;>
    simp only [quadratic23,target23,linearAngle23,correction23,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,Fin.zero_eta,Fin.mk_one,Matrix.cons_val_zero,Matrix.cons_val_one] <;> ring

variable {p : Frequency 2 × Frequency 2}

theorem linearAngle23_bound (hp : p ∈ plate23) (j : Fin 2) :
    |linearAngle23 p j| ≤ 3 * ‖p.2‖ := by
  rw [linearAngle23,abs_div,abs_of_pos (gap21_pos hp.1),div_le_iff₀ (gap21_pos hp.1)]
  linarith only [coord23 p.2 j,
    mul_le_mul_of_nonneg_left (lower_gap22 hp.1) (norm_nonneg p.2)]

theorem angle23_cubic (hp : p ∈ plate23) (j : Fin 2) :
    |angle23 p j - linearAngle23 p j| ≤ 108 * ‖p.2‖^3 := by
  have h : ∃ k, gap21 p.1 * (angle23 p j - linearAngle23 p j) =
      p.2 k * angle23 p k * angle23 p j := by
    rw [linearAngle23,mul_sub,mul_div_cancel₀ _ (gap21_pos hp.1).ne']
    fin_cases j
    · refine ⟨1,?_⟩
      simp only [Fin.zero_eta]
      linear_combination (angle23_turn hp).1
    · refine ⟨0,?_⟩
      simp only [Fin.mk_one]
      linear_combination (angle23_turn hp).2
  obtain ⟨k,hk⟩ := h
  have he := congrArg abs hk
  rw [abs_mul,abs_of_pos (gap21_pos hp.1),abs_mul,abs_mul] at he
  have hu := mul_le_mul (coord23 p.2 k) (angle23_small hp k) (abs_nonneg _) (norm_nonneg _)
  have hv := mul_le_mul hu (angle23_small hp j) (abs_nonneg _) (by positivity)
  linarith only [he,hv,mul_le_mul_of_nonneg_right (lower_gap22 hp.1)
    (abs_nonneg (angle23 p j - linearAngle23 p j))]

private theorem correction23_quartic (hp : p ∈ plate23) (j : Fin 2) :
    |correction23 p.2 (angle23 p) j - correction23 p.2 (linearAngle23 p) j| ≤ 36 * ‖p.2‖^4 := by
  have hd : 0 < 3 + 2*Real.sqrt 2 := by positivity
  rw [correction23,correction23,← sub_div,← mul_sub,abs_div,abs_mul,
    abs_of_pos hd,div_le_iff₀ hd]
  linarith only [mul_le_mul (coord23 p.2 j) (angle23_cubic hp j) (abs_nonneg _) (norm_nonneg _),
    show 0 ≤ ‖p.2‖^4 * Real.sqrt 2 by positivity]

private theorem target23_quartic (hp : p ∈ plate23) (j : Fin 2) :
    |target23 p.1 p.2 (angle23 p) j - target23 p.1 p.2 (linearAngle23 p) j| ≤
      180 * ‖p.2‖^4 := by
  let a := correction23 p.2 (angle23 p)
  let b := correction23 p.2 (linearAngle23 p)
  have hc (k : Fin 2) : |a k - b k| ≤ 36 * ‖p.2‖^4 := correction23_quartic hp k
  fin_cases j
  · have hu : 2 + Real.sqrt 2 ≤ 4 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    change |p.1 0 + ((2+Real.sqrt 2)*a 0 + a 1) -
      (p.1 0 + ((2+Real.sqrt 2)*b 0 + b 1))| ≤ _
    rw [add_sub_add_left_eq_sub,add_sub_add_comm,← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2 + Real.sqrt 2)]
    linarith only [mul_le_mul hu (hc 0) (abs_nonneg _) (by norm_num),hc 1]
  · change |p.1 1 - (a 0 + 2*a 1) - (p.1 1 - (b 0 + 2*b 1))| ≤ _
    rw [sub_sub_sub_cancel_left,abs_sub_comm,add_sub_add_comm,← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hc 0,hc 1,show 0 ≤ ‖p.2‖^4 by positivity]

private theorem transfer23_quartic (hp : p ∈ plate23) (j : Fin 2) :
    |(angle23 p j)^2 * actions23 p j - (linearAngle23 p j)^2 * p.1 j| ≤ 6192 * ‖p.2‖^4 := by
  let r := angle23 p j
  let q := linearAngle23 p j
  have hs : |r+q| ≤ 9*‖p.2‖ := (abs_add_le _ _).trans
    (by unfold r q; linarith only [angle23_small hp j,linearAngle23_bound hp j])
  have hd : |r^2-q^2| ≤ 972*‖p.2‖^4 := by
    rw [sq_sub_sq,abs_mul]
    have he : |r-q| ≤ 108 * ‖p.2‖^3 := angle23_cubic hp j
    linarith only [mul_le_mul hs he (abs_nonneg _) (by positivity)]
  have he : r^2 * actions23 p j - q^2 * p.1 j =
      r^2 * (actions23 p j - p.1 j) + (r^2 - q^2) * p.1 j := by ring
  change |r^2 * actions23 p j - q^2 * p.1 j| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have hi : 0 ≤ p.1 j := le_trans (by norm_num : (0:ℝ) ≤ 1) (hp.1.1 j)
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg r),abs_of_nonneg hi]
  have hu : r^2 ≤ 36*‖p.2‖^2 := (angle23_sq hp j).1
  linarith only [mul_le_mul hu (actions23_close hp j) (abs_nonneg _) (by positivity),
    mul_le_mul hd (show p.1 j ≤ 2 from hp.1.2 j) hi (by positivity)]

theorem actions23_quartic (hp : p ∈ plate23) (j : Fin 2) :
    |actions23 p j - quadratic23 p j| ≤ 6400 * ‖p.2‖^4 := by
  have h : ∃ k, actions23 p j - quadratic23 p j =
      (target23 p.1 p.2 (angle23 p) j - target23 p.1 p.2 (linearAngle23 p) j) -
      ((angle23 p k)^2 * actions23 p k - (linearAngle23 p k)^2 * p.1 k) := by
    rw [← mixed_actions23 hp]
    fin_cases j
    · refine ⟨1,?_⟩
      simp only [mixed23,quadratic23,Pi.sub_apply,Fin.zero_eta,Matrix.cons_val_zero]
      ring
    · refine ⟨0,?_⟩
      simp only [mixed23,quadratic23,Pi.sub_apply,Fin.mk_one,Matrix.cons_val_one,Matrix.cons_val_zero]
      ring
  obtain ⟨k,hk⟩ := h
  rw [hk]
  refine (abs_sub _ _).trans ?_
  linarith only [target23_quartic hp j,transfer23_quartic hp k,show 0 ≤ ‖p.2‖^4 by positivity]

end KAMDrift.MatrixNF

end
end

/- KAMModal.Smooth -/
section

/-! All four real variables may move independently in a neighborhood of every
point of the plate. The discriminant and mixing denominator stay nonzero. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped ContDiff ENat

variable {p : Frequency 2 × Frequency 2} {n : WithTop ℕ∞}

theorem smoothAt_gaps23 (hp : p ∈ plate23) : ContDiffAt ℝ n gaps23 p := by
  have hs : ContDiffAt ℝ n (fun x : Frequency 2 × Frequency 2 => gap21 x.1) p := by
    simp only [gap21_eq]
    fun_prop
  have he : ContDiffAt ℝ n offset23 p := by
    unfold offset23
    exact ContDiffAt.div (by fun_prop) hs (gap21_pos hp.1).ne'
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j
  · exact hs.add he
  · exact hs.sub he

theorem smoothAt_angle23 (hp : p ∈ plate23) : ContDiffAt ℝ n angle23 p := by
  apply contDiffAt_pi.mpr
  intro j
  have hs := contDiffAt_pi.mp (smoothAt_gaps23 (n:=n) hp) j
  have ht : ContDiffAt ℝ n (fun x : Frequency 2 × Frequency 2 =>
      (gaps23 x j)^2 - 4*(x.2 j)^2) p := (hs.pow 2).sub (by fun_prop)
  have hq := ht.sqrt (discr23_pos hp j).ne'
  have hpos : 0 < gaps23 p j + Real.sqrt ((gaps23 p j)^2 - 4*(p.2 j)^2) :=
    add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by norm_num) (gaps23_bound hp j))
      (Real.sqrt_nonneg _)
  have hc : ContDiffAt ℝ n (fun x : Frequency 2 × Frequency 2 => 2*x.2 j) p := by fun_prop
  exact hc.div (hs.add hq) hpos.ne'

theorem smoothAt_target23 (hp : p ∈ plate23) :
    ContDiffAt ℝ n (fun x : Frequency 2 × Frequency 2 => target23 x.1 x.2 (angle23 x)) p := by
  have hr : ContDiffAt ℝ n angle23 p := smoothAt_angle23 hp
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j <;> simp only [target23,correction23,Fin.zero_eta,Fin.mk_one,
    Matrix.cons_val_zero,Matrix.cons_val_one] <;> fun_prop

theorem smoothAt_actions23 (hp : p ∈ plate23) : ContDiffAt ℝ n actions23 p := by
  let J := fun x : Frequency 2 × Frequency 2 => target23 x.1 x.2 (angle23 x)
  have hJ : ContDiffAt ℝ n J p := smoothAt_target23 hp
  have hs (j : Fin 2) : ContDiffAt ℝ n (fun x => J x j) p := contDiffAt_pi.mp hJ j
  have hr (j : Fin 2) : ContDiffAt ℝ n (fun x => (angle23 x j)^2) p :=
    (contDiffAt_pi.mp (smoothAt_angle23 hp) j).pow 2
  have hd (i j : Fin 2) : 0 < 1 - (angle23 p j)^2 * (angle23 p i)^2 :=
    lt_trans (by norm_num) (unmix23_denom (sq_nonneg _) (angle23_sq hp j).2 (angle23_sq hp i).2)
  have hk (i j : Fin 2) : ContDiffAt ℝ n
      (fun x => unmix23 ((angle23 x j)^2) ((angle23 x i)^2) (J x i) (J x j)) p :=
    ((hs i).sub ((hr j).mul (hs j))).div (contDiffAt_const.sub ((hr j).mul (hr i))) (hd i j).ne'
  apply contDiffAt_pi.mpr
  intro j
  fin_cases j
  · exact hk 0 1
  · exact hk 1 0

theorem smoothAt_radii23 (hp : p ∈ plate23) : ContDiffAt ℝ n radii23 p := by
  apply contDiffAt_pi.mpr
  intro j
  exact (contDiffAt_pi.mp (smoothAt_actions23 hp) j).sqrt ((fit_plate23 hp).pos j).ne'

theorem smooth_angle23 : ContDiffOn ℝ ∞ angle23 plate23 :=
  fun _ hp => (smoothAt_angle23 hp).contDiffWithinAt

theorem smooth_actions23 : ContDiffOn ℝ ∞ actions23 plate23 :=
  fun _ hp => (smoothAt_actions23 hp).contDiffWithinAt

theorem smooth_radii23 : ContDiffOn ℝ ∞ radii23 plate23 :=
  fun _ hp => (smoothAt_radii23 hp).contDiffWithinAt

theorem analytic_fit23 : AnalyticOnNhd ℝ angle23 plate23 ∧
    AnalyticOnNhd ℝ actions23 plate23 ∧ AnalyticOnNhd ℝ radii23 plate23 :=
  ⟨fun _ hp => (smoothAt_angle23 (n:=⊤) hp).analyticAt,
    fun _ hp => (smoothAt_actions23 (n:=⊤) hp).analyticAt,
    fun _ hp => (smoothAt_radii23 (n:=⊤) hp).analyticAt⟩

end KAMDrift.MatrixNF

end
end

/- KAMModal.Recover -/
section

/-! The two shifted gaps can both be reconstructed from the physical
masses and the known detunings. The resulting decoder needs no angles. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {a a' : ℕ → ℝ} {B : HS} {ω b : Frequency d}
  {P P' : Point d → HS} {T : Point d → V →L[ℂ] V} {ρ c : ℝ}
  {v : Fin 2 → V} {A I R ν ξ h r : Frequency 2} {D : V →L[ℂ] V}
  {z : Frequency 2 × Frequency 2}

def decodeGap23 (J h : Frequency 2) (j : Fin 2) :=
  Real.sqrt ((gap21 J)^2 + 4*(h j)^2)

theorem mixed_gap23 (hz : z ∈ plate23) (j : Fin 2) :
    gap21 (mixed23 (angle23 z) (actions23 z)) =
      Real.sqrt ((gaps23 z j)^2 - 4*(z.2 j)^2) := by
  have ha := fit_plate23 hz
  have ht := angle23_root hz j
  have hoff := angle23_offset hz
  unfold gap21
  rw [ha.plus,ha.minus]
  fin_cases j
  · change _ = Real.sqrt ((gaps23 z 0)^2 - 4*(z.2 0)^2)
    change 2 * (z.2 0 * angle23 z 0) =
      gap21 z.1 + offset23 z - Real.sqrt ((gaps23 z 0)^2 - 4*(z.2 0)^2) at ht
    unfold gap21 at ht
    linarith only [ht,hoff]
  · change _ = Real.sqrt ((gaps23 z 1)^2 - 4*(z.2 1)^2)
    change 2 * (z.2 1 * angle23 z 1) =
      gap21 z.1 - offset23 z - Real.sqrt ((gaps23 z 1)^2 - 4*(z.2 1)^2) at ht
    unfold gap21 at ht
    linarith only [ht,hoff]

theorem decode23 (hz : z ∈ plate23) :
    decodeGap23 (mixed23 (angle23 z) (actions23 z)) z.2 = gaps23 z := by
  funext j
  unfold decodeGap23
  rw [mixed_gap23 hz j,Real.sq_sqrt (discr23_pos hz j).le,sub_add_cancel,
    Real.sqrt_sq (show 0 ≤ gaps23 z j by linarith only [gaps23_bound hz j])]

theorem recover23 {I' : Frequency 2} (hi : (I,h) ∈ plate23) (hi' : (I',h) ∈ plate23)
    (he : mixed23 (angle23 (I,h)) (actions23 (I,h)) =
      mixed23 (angle23 (I',h)) (actions23 (I',h))) : I = I' := by
  have e : gaps23 (I,h) = gaps23 (I',h) :=
    (decode23 hi).symm.trans ((congrArg (fun J => decodeGap23 J h) he).trans (decode23 hi'))
  have er : angle23 (I,h) = angle23 (I',h) := by unfold angle23; rw [e]
  have hp := (fit_plate23 hi).plus
  have hm := (fit_plate23 hi).minus
  rw [he,(fit_plate23 hi').plus,er] at hp
  rw [he,(fit_plate23 hi').minus,er] at hm
  apply root22_inj
  funext j
  fin_cases j
  · exact (add_right_cancel hp).symm
  · exact (sub_left_inj.mp hm).symm

end KAMDrift.MatrixNF

end
end

/- KAMModal.Regular -/
section

/-! Real analyticity and a time-independent chart error. -/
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

open scoped ContDiff ENat
variable {n : WithTop ℕ∞}

def view23 (L : Fin 2 → V →ₗᵢ[ℂ] V) (T : Point d → V →L[ℂ] V)
    (v : Fin 2 → V) (z : Frequency 2 × Frequency 2) (b : Frequency d) (q : Angles19 2) :=
  place23 (angle23 z) (pack23 L (state21 T v (radii23 z) b q))

theorem smoothAt_pack23 (hp : z ∈ plate23) (b : Frequency d) (q : Angles19 2) :
    ContDiffAt ℝ n (fun w => pack23 L (state21 T v (radii23 w) b q)) z := by
  suffices h : ContDiffAt ℝ n (fun w => state21 T v (radii23 w) b q) z from
    ((pack23 L).restrictScalars ℝ).contDiff.contDiffAt.comp z h
  apply contDiffAt_pi.mpr
  intro j
  have hr := contDiffAt_pi.mp (smoothAt_radii23 (n:=n) hp) j
  have hc : ContDiffAt ℝ n (fun w => (radii23 w j : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hr
  exact (hc.mul contDiffAt_const).smul contDiffAt_const

theorem smoothAt_place23 (hp : z ∈ plate23) {f : Frequency 2 × Frequency 2 → Bank21 2}
    (hf : ContDiffAt ℝ n f z) :
    ContDiffAt ℝ n (fun w => place23 (angle23 w) (f w)) z := by
  have hs : ContDiff ℝ n split21 := by
    apply contDiff_pi.mpr
    intro j
    fin_cases j <;> simp [split21] <;> fun_prop
  have hr (j : Fin 2) : ContDiffAt ℝ n (fun w => (angle23 w j : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (contDiffAt_pi.mp (smoothAt_angle23 (n:=n) hp) j)
  have h0 := contDiffAt_pi.mp hf 0
  have h1 := contDiffAt_pi.mp hf 1
  have hd : ContDiffAt ℝ n (fun w => shear23 (angle23 w) (f w)) z := by
    apply contDiffAt_pi.mpr
    intro j
    fin_cases j
    · exact h0.add ((hr 1).smul h1)
    · exact h1.sub ((hr 0).smul h0)
  exact hs.contDiffAt.comp z hd

theorem shear23_cost (hp : z ∈ plate23) (x : Bank21 2) (hx : ∀ j, ‖x j‖ ≤ 2) :
    ‖shear23 (angle23 z) x - x‖ ≤ 12*‖z.2‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have hc (k : Fin 2) : ‖(angle23 z k : ℂ) • x k‖ ≤ 12*‖z.2‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    linarith only [mul_le_mul (angle23_small hp k) (hx k) (norm_nonneg _) (by positivity)]
  fin_cases j
  · change ‖x 0 + (angle23 z 1:ℂ) • x 1 - x 0‖ ≤ _
    rw [add_sub_cancel_left]
    exact hc 1
  · change ‖x 1 - (angle23 z 0:ℂ) • x 0 - x 1‖ ≤ _
    rw [sub_right_comm,sub_self,zero_sub,norm_neg]
    exact hc 0

theorem view23_close (L : Fin 2 → V →ₗᵢ[ℂ] V) (ho : ∀ b, Orthonormal ℂ (wave20 T v b))
    (hp : z ∈ plate23) (b : Frequency d) (q : Angles19 2) :
    ‖view23 L T v z b q - split21 (pack23 L (state21 T v (radii20 z.1) b q))‖ ≤
      14*‖z.2‖ := by
  let x := pack23 L (state21 T v (radii23 z) b q)
  let y := pack23 L (state21 T v (radii20 z.1) b q)
  have hx (j : Fin 2) : ‖x j‖ ≤ 2 := by
    unfold x
    rw [pack_apply23,LinearIsometry.norm_map,state22_norm ho]
    unfold radii23 radii20
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    obtain ⟨h0,h1⟩ := actions23_bounds hp j
    nlinarith only [Real.sq_sqrt h0.le,h1,sq_nonneg (Real.sqrt (actions23 z j)-2)]
  have he : ‖x-y‖ ≤ 118*‖z.2‖^2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    unfold x y
    rw [Pi.sub_apply,pack_apply23,pack_apply23,← map_sub,LinearIsometry.norm_map,state22_dist ho]
    exact (sqrt_lip22 ((actions23_bounds hp j).1.le) (hp.1.1 j)).trans (actions23_close hp j)
  refine (split_lip21 (shear23 (angle23 z) x) y).trans
    ((norm_sub_le_norm_sub_add_norm_sub _ x _).trans ((add_le_add (shear23_cost hp x hx) he).trans ?_))
  have hh := mul_le_mul_of_nonneg_left (show ‖z.2‖ ≤ 1/64 from hp.2) (norm_nonneg z.2)
  nlinarith only [hh,norm_nonneg z.2]

end KAMDrift.MatrixNF

end
end

/- KAMModal.Tori -/
section

/-! A common parameter chart, independent of any choice of physical flow. -/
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

abbrev Chart23 (d : ℕ) := Frequency 2 × Frequency 2 → Shell22 d

def shell23 (L : Fin 2 → V →ₗᵢ[ℂ] V) (T : Point d → V →L[ℂ] V) (v : Fin 2 → V) :
    Chart23 d :=
  fun z p q => view23 L T v z (Function.surjInv (baseCircle19_surj d) p) q

theorem pack_chart23 {Z : Shell22 d}
    (he : IsClosedEmbedding (fun p : Angles19 d × Angles19 2 => (p.1,Z p.1 p.2)))
    (ha : analytic21 Z ρ) (L : Fin 2 → V →ₗᵢ[ℂ] V) :
    IsClosedEmbedding (fun p : Angles19 d × Angles19 2 => (p.1,pack23 L (Z p.1 p.2))) ∧
    analytic21 (fun p q => pack23 L (Z p q)) ρ := by
  constructor
  · refine (continuous_fst.prodMk ((pack23 L).continuous.comp he.continuous.snd)).isClosedEmbedding ?_
    intro x y hxy
    change (x.1,pack23 L (Z x.1 x.2)) = (y.1,pack23 L (Z y.1 y.2)) at hxy
    obtain ⟨hfst,hsnd⟩ := Prod.mk.inj hxy
    exact he.injective (Prod.ext hfst (pack_inj23 L hsnd))
  obtain ⟨U,hU,hu⟩ := ha
  exact ⟨pack23 L ∘ U,(pack23 L).differentiable.comp_differentiableOn hU,
    fun b q => congrArg (pack23 L) (hu b q)⟩

theorem BlockFlow.shell23_chart (G : BlockFlow ω a P B T ρ c)
    (hv : ∀ j, ‖v j‖ = 1) (hz : z ∈ plate23) (L : Fin 2 → V →ₗᵢ[ℂ] V) :
    (∀ b q, shell23 L T v z (baseCircle19 b) q = view23 L T v z b q) ∧
    IsClosedEmbedding (fun p : Angles19 d × Angles19 2 => (p.1,shell23 L T v z p.1 p.2)) ∧
    analytic21 (shell23 L T v z) ρ := by
  have hr (j : Fin 2) : 0 < radii23 z j := Real.sqrt_pos.mpr ((fit_plate23 hz).pos j)
  obtain ⟨Z,hZ,he,ha⟩ := G.state_chart21 hv hr
  have hid : shell23 L T v z = fun p q => place23 (angle23 z) (pack23 L (Z p q)) := by
    funext p q
    unfold shell23 view23
    rw [← hZ,Function.surjInv_eq (baseCircle19_surj d) p]
  obtain ⟨he',ha'⟩ := pack_chart23 he ha L
  rw [hid]
  refine ⟨fun b q => congrArg (place23 (angle23 z) ∘ pack23 L) (hZ b q),
    place23_chart he' ha' _ (fun j => (angle23_small hz j).trans ?_)⟩
  linarith only [show ‖z.2‖ ≤ 1/64 from hz.2]

theorem BlockFlow.shell23_torus (G : BlockFlow ω a P B T ρ c)
    (hv : ∀ j, ‖v j‖ = 1) (H : Modes20 ω a P (wave20 T v) ξ ρ)
    (W : Transport23 ω a a' P P' (wave20 T v) L)
    (hz : z ∈ plate23) (hd : Orbit23 D (wave20 T v) L z.2)
    {Φ : Time21 d 2} (hΦ : Flow21 ω a' P' (modal23 D) Φ) :
    Torus21 Φ ω (ξ + root21 z.1) ρ (shell23 L T v z) := by
  obtain ⟨hs,he,ha⟩ := G.shell23_chart hv hz L
  refine ⟨he,ha,?_⟩
  intro t p q
  obtain ⟨b,rfl⟩ := baseCircle19_surj d p
  let ν := ξ + root21 z.1
  let Z := shell23 L T v z
  have ht : Physical21 ω a' P' b (modal23 D) (chartPath22 ω ν Z b q) := by
    have e : chartPath22 ω ν Z b q =
        fun s => view23 L T v z (b+s • ω) (rotate19 ν q s) := funext fun _ => hs _ _
    rw [e]
    exact H.fitted23 W hd (fit_plate23 hz) b q
  refine Prod.ext (hΦ.base t _) ?_
  rw [rotate_base20]
  exact (congrFun (hΦ.unique b _ _ ht (chartPath22_zero _ _ _ b q)) t).symm

/-- Original phase space, no copy. Only the two selected waves must be
eigenvectors at all real angles. No commutator is assumed on the complement. -/
theorem BlockFlow.original23 (G : BlockFlow ω a P B T ρ c)
    (hv : ∀ j, ‖v j‖ = 1) (H : Modes20 ω a P (wave20 T v) ξ ρ)
    (hz : z ∈ plate23) (hd : ∀ b j, D (wave20 T v b j) = (z.2 j:ℂ) • wave20 T v b j)
    {Φ : Time21 d 2} (hΦ : Flow21 ω a P (modal23 D) Φ) :
    Torus21 Φ ω (ξ + root21 z.1) ρ (shell23 (fun _ => LinearIsometry.id) T v z) :=
  G.shell23_torus (a':=a) (P':=P) (D:=D) (L:=fun _ => LinearIsometry.id) hv H ⟨fun _ _ _ hu => hu,fun b => (H.on b).2 (by decide : (0:Fin 2) ≠ 1)⟩
    hz hd hΦ

end KAMDrift.MatrixNF

end
end
