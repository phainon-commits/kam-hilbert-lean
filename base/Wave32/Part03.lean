import Wave32.Part02

/- KAMLimit.Graphs -/
section

/-! Analytic invariant graphs for the limit homeomorphism. No locality
is needed for this geometric argument. -/
noncomputable section
namespace KAMDrift.MatrixNF.Train26
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Topology
variable {d : ℕ} {ω : Frequency d} {ν : Frequency 2} {ρ : ℝ}
  {U : Time25 d} {Ψ : Flows24 d} {Z : Chart24 d} {X : Graph25 d}
  (T : Train26 d)

def chart (X : Graph25 d) : Graph25 d := fun p q => T.act p (X p q)
def atlas (Z : Chart24 d) : Chart24 d := fun z => T.chart (Z z)

theorem graph (p : Ang25 d) (q : Ang25 2) (X : Graph25 d) :
    T.homeo (p,X p q) = (p,T.chart X p q) := rfl

theorem torus (hh : Hol ρ T.top) (H : Torus21 U ω ν ρ X) :
    Torus21 (T.orbit U) ω ν ρ (T.chart X) := by
  refine ⟨T.homeo.isClosedEmbedding.comp H.embedding,T.chart_analytic hh H.analytic,?_⟩
  intro t p q
  rw [← T.graph,T.intertwine,H.rotate]
  rfl

theorem continuation (hh : Hol ρ T.top) (H : Continuation24 Ψ ω ν ρ Z) :
    Continuation24 (T.family Ψ) ω ν ρ (T.atlas Z) := by
  refine ⟨fun z hz => T.torus hh (H.tori z hz),?_,?_,?_,?_⟩
  · intro p q z hz
    exact (((T.act p).restrictScalars ℝ).analyticAt _).comp (H.realAnalytic p q z hz)
  · intro z hz p q
    rw [atlas,chart,T.merge,T.mass,H.mass z hz]
  · intro z hz p q j
    rw [atlas,chart,T.merge,T.mass]
    exact H.bias z hz p q j
  intro z hz p q
  simp only [atlas,chart,T.act_dist]
  exact H.close z hz p q

theorem closed_graph (H : IsClosedEmbedding (graph24 Z)) :
    IsClosedEmbedding (graph24 (T.atlas Z)) :=
  ((Homeomorph.refl (ℝ × ℝ)).prodCongr T.homeo).isClosedEmbedding.comp H

theorem closed_band {η : ℝ}
    (H : IsClosedEmbedding (fun p : ↥(band24 d η) => physicalGraph24 Z p.val)) :
    IsClosedEmbedding (fun p : ↥(band24 d η) => physicalGraph24 (T.atlas Z) p.val) :=
  T.homeo.isClosedEmbedding.comp H

theorem active {h l : ℝ} (x : State25 d) (H : Active24 h l x.2) :
    Active24 h l (T.homeo x).2 := by
  intro j
  let y := (T.homeo x).2
  have hb : 1/2 ≤ ‖y j‖ := (H j).1.trans_eq (T.act_norm x.1 x.2 j).symm
  refine ⟨hb,?_,?_⟩
  · change _ ≤ ‖modal23 (det24 h) y j + symbol l • flip24 (y j) - modal23 (det24 h) y j‖
    rw [add_sub_cancel_left,norm_smul,symbol,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,flip24_norm]
    linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg l)]
  rw [block24_commutator]
  change _ ≤ 4 * _ * ‖y j‖
  linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg (h*l))]

def SameBase (Ψ : Flows24 d) (ω : Frequency d) : Prop :=
  ∀ h t x, (Ψ h t x).1 = rot25 ω x.1 t

theorem track (hs : SameBase Ψ ω) (h k : ℝ × ℝ) (X Y : Graph25 d)
    (t : ℝ) (p : Ang25 d) (q r : Ang25 2) :
    ‖(T.family Ψ h t (p,T.chart X p q)).2 - (T.family Ψ k t (p,T.chart Y p r)).2‖ =
      ‖(Ψ h t (p,X p q)).2 - (Ψ k t (p,Y p r)).2‖ := by
  rw [family,family,← T.graph,← T.graph,T.intertwine,T.intertwine]
  change ‖T.act (Ψ h t _).1 _ - T.act (Ψ k t _).1 _‖ = _
  rw [hs,hs,T.act_dist]

theorem tori (hh : Hol ρ T.top) (hs : SameBase Ψ ω) (H : Tori25 Ψ ω ν ρ Z) :
    Tori25 (T.family Ψ) ω ν ρ (T.atlas Z) := by
  obtain ⟨hc,hg,hb,ha,ht⟩ := H
  refine ⟨T.continuation hh hc,T.closed_graph hg,fun η hη => T.closed_band (hb η hη),?_,?_⟩
  · intro z hz t p q
    rw [family,atlas,← T.graph,T.intertwine]
    exact T.active _ (ha z hz t p q)
  intro z hz t p q
  dsimp only [atlas]
  rw [T.track hs]
  exact ht z hz t p q

end KAMDrift.MatrixNF.Train26

end
end

/- KAMLimit.Passage -/
section

/-! Limits of the actual finite conjugate flows. Fixed initial data allow
simultaneous limits in time and state. Matching the initial charts also
gives a tail estimate independent of time. -/
noncomputable section
namespace KAMDrift.MatrixNF.Train26
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ} {P : Point d → HS}
  {Ψ : Flows24 d} (T : Train26 d)

theorem net_lim {u : ℕ → State25 d} {x : State25 d} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => net25 (T.steps n) (u n)) atTop (𝓝 (T.homeo x)) := by
  apply (Prod.tendsto_iff _ _).mpr
  refine ⟨?_,tendsto_pi_nhds.mpr fun m => ?_⟩
  · simp only [net25_fst]
    exact hu.fst_nhds
  have h := op26_tendsto (T.front_uniform.tendsto_comp T.top_cont.continuousAt hu.fst_nhds)
    (tendsto_pi_nhds.mp hu.snd_nhds m)
  exact h.congr' (Eventually.of_forall fun n => (T.net_front n (u n).1 (u n).2 m).symm)

theorem symm_lim {u : ℕ → State25 d} {x : State25 d} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => (net25 (T.steps n)).symm (u n)) atTop (𝓝 (T.homeo.symm x)) := by
  apply (Prod.tendsto_iff _ _).mpr
  refine ⟨?_,tendsto_pi_nhds.mpr fun m => ?_⟩
  · apply hu.fst_nhds.congr'
    filter_upwards with n
    simpa only [Homeomorph.apply_symm_apply] using
      net25_fst (T.steps n) ((net25 (T.steps n)).symm (u n))
  have h := op26_tendsto (T.back_uniform.tendsto_comp T.bottom_cont.continuousAt hu.fst_nhds)
    (tendsto_pi_nhds.mp hu.snd_nhds m)
  exact h.congr' (Eventually.of_forall fun n => (T.net_back n (u n).1 (u n).2 m).symm)

theorem family_lim (H : Dynamics24 ω a P Ψ) {q : ℕ → (ℝ × ℝ) × ℝ × State25 d}
    {y : (ℝ × ℝ) × ℝ × State25 d} (hq : Tendsto q atTop (𝓝 y)) :
    Tendsto (fun n => family25 (T.steps n) Ψ (q n).1 (q n).2.1 (q n).2.2)
      atTop (𝓝 (T.family Ψ y.1 y.2.1 y.2.2)) :=
  T.net_lim (H.joint.continuousAt.tendsto.comp
    (hq.fst_nhds.prodMk_nhds (hq.snd_nhds.fst_nhds.prodMk_nhds (T.symm_lim hq.snd_nhds.snd_nhds))))

def radius (x : Pair25) := Real.sqrt (∑ m, mass21 x m)

theorem radius_le (x : Pair25) : ‖x‖ ≤ radius x := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro m
  have e : ‖x m‖^2 ≤ ∑ j, mass21 x j :=
    Finset.single_le_sum (f:=mass21 x) (fun j _ => sq_nonneg _) (Finset.mem_univ m)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt e

theorem all_time (H : Dynamics24 ω a P Ψ) (h : ℝ × ℝ) (n : ℕ) (t : ℝ) (x : State25 d) :
    ‖(family25 (T.steps n) Ψ h t (net25 (T.steps n) x)).2 -
      (T.family Ψ h t (T.homeo x)).2‖ ≤ (∑' i, T.cost (n+i)) * radius x.2 := by
  simp only [family,T.intertwine,family25,orbit25,Homeomorph.trans_apply,
    Homeomorph.symm_apply_apply]
  have he : radius (Ψ h t x).2 = radius x.2 := by rw [radius,radius,(H.conserved h t x).1]
  exact (T.net_tail n (Ψ h t x).1 (Ψ h t x).2).trans (mul_le_mul_of_nonneg_left
    ((radius_le _).trans_eq he) (tsum_nonneg fun _ => T.cost_nn _))

theorem time_uniform (H : Dynamics24 ω a P Ψ) (x : State25 d) :
    TendstoUniformly (fun n (w : (ℝ × ℝ) × ℝ) =>
      (family25 (T.steps n) Ψ w.1 w.2 (net25 (T.steps n) x)).2)
      (fun w => (T.family Ψ w.1 w.2 (T.homeo x)).2) atTop := by
  have he := T.tail_zero.mul_const (radius x.2)
  rw [zero_mul] at he
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn w
  rw [dist_comm,dist_eq_norm]
  exact (T.all_time H w.1 n w.2 x).trans_lt hn

end KAMDrift.MatrixNF.Train26

end
end

/- KAMLimit.Generator -/
section

/-! Convergence with a fixed input (not just along moving coordinates).
Every row is a continuous functional even when the full diagonal is unbounded.
The estimates use a row-specific norm and apply in the dual norm. -/
noncomputable section
namespace KAMDrift.MatrixNF.Train26
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} {T : Train26 d} {G : Lin25 d}

def Rows (G : Lin25 d) := ∀ b m k, Continuous (fun x : Space25 => G b m x k)

theorem source_rows (a : ℕ → ℝ) (P : Point d → HS) (B : Fin 2 → Op26) :
    Rows (source25 a P B) := by
  intro b m k
  have he : Continuous (fun x : Space25 => x k) :=
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).continuous
  exact ((he.comp (mv (P (lift b))).continuous).sub (continuous_const.mul he)).add
    (he.comp (f:=fun x => Complex.I • (B m x)) (by fun_prop))

theorem jet_cont (T : Train26 d) (hr : Rows G) (ω b : Frequency d) (m : Fin 2)
    (n k : ℕ) :
    Continuous (fun x => T.jet ω (base25 b) x (G b m x) n k) := by
  induction n generalizing k with
  | zero => exact hr b m k
  | succ n ih =>
    have he (i : ℕ) : Continuous (fun x => T.front (base25 b) n x i) :=
      (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i).continuous.comp (T.front _ n).continuous
    simp only [jet]
    cases (T.link n).mask with
    | pair i j _ =>
      exact (ih k).add (((continuous_const.mul (((ih i).add (ih j)).div_const _)).add
        (continuous_const.mul (((he i).add (he j)).div_const _))).mul continuous_const)
    | bank f _ =>
      exact (ih k).add ((continuous_const.mul (((ih k).add (ih (f k))).div_const _)).add
        (continuous_const.mul (((he k).add (he (f k))).div_const _)))

def prefixRow (T : Train26 d) (hl : Linear25 G) (hr : Rows G) (ω b : Frequency d)
    (m : Fin 2) (n k : ℕ) : Space25 →L[ℂ] ℂ where
  toFun x := T.jet ω (base25 b) x (G b m x) n k
  map_add' x y := by
    have e := T.jet_linear ω (base25 b) 1 x y (G b m x) (G b m y) n k
    rw [← funext (hl b m x y 1)] at e
    simpa only [one_smul,one_mul] using e
  map_smul' a x := by
    have e := T.jet_linear ω (base25 b) a x 0 (G b m x) (G b m 0) n k
    rw [← funext (hl b m x 0 a)] at e
    have ez : T.jet ω (base25 b) 0 (G b m 0) n k = 0 := by
      have t := T.jet_linear ω (base25 b) 1 0 0 (G b m 0) (G b m 0) n k
      rw [← funext (hl b m 0 0 1)] at t
      simp only [one_smul,add_zero,one_mul] at t
      let z := T.jet ω (base25 b) 0 (G b m 0) n k
      exact (add_left_cancel (show z + 0 = z + z from (add_zero z).trans t)).symm
    simpa only [add_zero,ez,RingHom.id_apply,smul_eq_mul] using e
  cont := T.jet_cont hr ω b m n k

/-- One row factorizes through the inverse product, exactly from its cut onward. -/
theorem Local.factor (H : T.Local) (hl : Linear25 G) (hr : Rows G) (ω b : Frequency d)
    (m : Fin 2) (k : ℕ) :
    ∃ R : Space25 →L[ℂ] ℂ,
      (∀ y, T.change ω G b m y k = R (T.bottom (base25 b) y)) ∧
      ∀ᶠ n in atTop, ∀ y, system25 ω G (T.steps n) b m y k = R (T.back (base25 b) n y) := by
  obtain ⟨C,N,hk,h⟩ := H.cut k
  refine ⟨T.prefixRow hl hr ω b m N k,fun y => h.vel _ _ _ _ k hk,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro y
  have e := T.jet_system ω b G m (T.back (base25 b) n y) n
  rw [T.front_back] at e
  rw [e]
  exact h.tangent _ _ _ _ n hn k hk

theorem Local.row_bound (H : T.Local) (hl : Linear25 G) (hr : Rows G)
    (ω b : Frequency d) (m : Fin 2) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ y,
      ‖system25 ω G (T.steps n) b m y k - T.change ω G b m y k‖ ≤
        D * (∑' i, T.cost (n+i)) * ‖y‖ := by
  obtain ⟨R,h₁,h₂⟩ := H.factor hl hr ω b m k
  refine ⟨‖R‖,norm_nonneg _,?_⟩
  filter_upwards [h₂] with n hn
  intro y
  rw [h₁,hn,← map_sub,← sub_apply,mul_assoc]
  exact (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((((T.back _ n) - T.bottom _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (T.back_tail _ _) (norm_nonneg _))) (norm_nonneg _))

theorem Local.generator_lim (H : T.Local) (ω b : Frequency d) (a : ℕ → ℝ)
    (P : Point d → HS) (h l : ℝ) (m : Fin 2) (k : ℕ)
    {Y : ℕ → Space25} {y : Space25} (hy : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun n => generator25 (T.steps n) ω a P h l b m (Y n) k)
      atTop (𝓝 (T.generator ω a P h l b m y k)) := by
  obtain ⟨R,h₁,h₂⟩ := H.factor (source25_linear a P (blocks25 h l))
    (source_rows _ _ _) ω b m k
  unfold generator
  rw [h₁]
  apply (R.continuous.continuousAt.tendsto.comp
    (op26_tendsto (T.back_lim (base25 b)) hy)).congr'
  filter_upwards [h₂] with n hn
  exact (hn (Y n)).symm

end KAMDrift.MatrixNF.Train26

end
end

/- KAMLimit.Composite -/
section

/-! A finite, completely unrestricted network (including parallel banks)
may be applied before the infinite product. We distinguish statements
about the homeomorphism from those about the coordinate ODE. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ} {P : Point d → HS}
  {Ψ : Flows24 d} {ls : List (Link25 d)}

structure Group26 (ω : Frequency d) (E : ℝ × ℝ → State25 d → ℝ) (Ψ : Flows24 d) : Prop where
  joint : Continuous (fun q : (ℝ × ℝ) × ℝ × State25 d => Ψ q.1 q.2.1 q.2.2)
  zero : ∀ h x, Ψ h 0 x = x
  add : ∀ h s t x, Ψ h t (Ψ h s x) = Ψ h (s+t) x
  inverse : ∀ h t, (Ψ h t).symm = Ψ h (-t)
  base : Train26.SameBase Ψ ω
  conserved : ∀ h t x, (∑ j, mass21 (Ψ h t x).2 j = ∑ j, mass21 x.2 j) ∧ E h (Ψ h t x) = E h x

def dressed26 (T : Train26 d) (ls : List (Link25 d)) (ω : Frequency d) (a : ℕ → ℝ)
    (P : Point d → HS) (Ψ : Flows24 d) :=
  Group26 ω (fun h x => integral25 ls h (T.homeo.symm x)) Ψ ∧
  (T.Local → ∀ h : ℝ × ℝ,
    let G := T.change ω (generator25 ls ω a P h.1 h.2)
    Linear25 G ∧ Flow25 ω G (coupled21 root21) (Ψ h))

theorem Dynamics25.attach (H : Dynamics25 ls ω a P Ψ) (T : Train26 d) :
    dressed26 T ls ω a P (T.family Ψ) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,fun h p =>
    ⟨h.linear (H.linear p) ω,h.flow (H.flow p)⟩⟩
  · have he : Continuous (fun u : (ℝ × ℝ) × ℝ × State25 d =>
        (u.1,u.2.1,T.homeo.symm u.2.2)) := by fun_prop
    exact T.homeo.continuous.comp (H.joint.comp he)
  · intro p x
    rw [Train26.family,T.orbit_apply,(H.flow p).zero,T.homeo.apply_symm_apply]
  · intro p s t x
    simp only [Train26.family,T.orbit_apply,Homeomorph.symm_apply_apply,(H.flow p).add]
  · intro p t
    apply Homeomorph.ext
    intro x
    change T.homeo ((Ψ p t).symm (T.homeo.symm x)) = T.homeo (Ψ p (-t) (T.homeo.symm x))
    rw [(H.flow p).inverse]
  · exact fun p t x => (H.flow p).base t (T.homeo.symm x)
  intro p t x
  obtain ⟨y,rfl⟩ := T.homeo.surjective x
  have hm (u : State25 d) : mass21 (T.homeo u).2 = mass21 u.2 := T.mass _ _
  simp only [Train26.family,T.intertwine,Homeomorph.symm_apply_apply,hm]
  exact H.conserved p t y

theorem Dynamics24.stack (H : Dynamics24 ω a P Ψ) (T : Train26 d) :
    (T.Local → Dynamics26 T ω a P (T.family Ψ)) ∧
    ∀ ls, dressed26 T ls ω a P (T.family (family25 ls Ψ)) :=
  ⟨H.limit T,fun ls => (H.wave ls).attach T⟩

theorem Tori25.stack {Z : Chart24 d} {ν : Frequency 2} {ρ : ℝ}
    (H : Tori25 Ψ ω ν ρ Z) (HΨ : Dynamics24 ω a P Ψ) (hr : 0 < ρ)
    (T : Train26 d) (hs : T.OnStrip ρ) (ls : List (Link25 d)) (hl : Extends25 ls ρ) :
    Tori25 (T.family (family25 ls Ψ)) ω ν ρ (T.atlas (atlas25 ls Z)) :=
  T.tori (T.hol_of_strip hr hs _ T.front_lim) (fun p => ((HΨ.wave ls).flow p).base) (H.move HΨ ls hl)

end KAMDrift.MatrixNF

end
end

/- KAMLimit.Measure -/
section

/-! The new parameters occur in every good fibre. This is a cylinder
identity for product measures. It applies in particular to an arbitrary
probability law on the admissible amplitude sequences. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory

def Amplitudes26 := {a : ℕ → ℝ // Summable fun n => |a n|}

instance : MeasurableSpace Amplitudes26 :=
  MeasurableSpace.comap (fun a : Amplitudes26 => a.val) inferInstance

def cylinder26 {X : Type} [MeasureSpace X] (B A : Set X) (C : ENNReal) : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ],
    (volume.prod μ) ((B ×ˢ Set.univ) \ (A ×ˢ Set.univ)) = volume (B \ A) ∧
    (volume.prod μ) ((B ×ˢ Set.univ) \ (A ×ˢ Set.univ)) ≤ C

theorem cylinder26_of_loss {X : Type} [MeasureSpace X] [SigmaFinite (volume (α:=X))]
    {B A : Set X} {C : ENNReal} (h : volume (B \ A) ≤ C) : cylinder26 B A C := by
  intro Y _ μ _
  have e : ((B ×ˢ (Set.univ : Set Y)) \ (A ×ˢ Set.univ)) = (B \ A) ×ˢ Set.univ := by
    ext p
    simp
  rw [e,Measure.prod_prod,measure_univ,mul_one]
  exact ⟨rfl,h⟩

variable {d : ℕ} {Ω S : Set (Frequency d)} {C ε : ℝ}
  {J : Set (Frequency d × Frequency 2)} {K : Set (Frequency d × ℝ)}

def budget26 (S : Set (Frequency d)) (C ε : ℝ) :=
  (ENNReal.ofReal C + volume S * ENNReal.ofReal ε) * ENNReal.ofReal (1/1024)

structure Loss26 (Ω S : Set (Frequency d)) (C ε : ℝ)
    (J : Set (Frequency d × Frequency 2)) (K : Set (Frequency d × ℝ)) : Prop extends
    Loss25 Ω S C ε J K where
  squareLaw : cylinder26 ((Ω ×ˢ cube20 2) ×ˢ windowSet24) (J ×ˢ windowSet24) (budget26 S C ε)
  lineLaw : cylinder26 ((Ω ×ˢ Set.Icc (1:ℝ) 2) ×ˢ windowSet24) (K ×ˢ windowSet24) (budget26 S C ε)

theorem Loss25.limit (H : Loss25 Ω S C ε J K) : Loss26 Ω S C ε J K :=
  ⟨H,cylinder26_of_loss H.square,cylinder26_of_loss H.line⟩

theorem Loss26.sequence (H : Loss26 Ω S C ε J K)
    (μ : Measure Amplitudes26) [IsProbabilityMeasure μ] :
    (volume.prod μ) ((((Ω ×ˢ cube20 2) ×ˢ windowSet24) ×ˢ Set.univ) \
      ((J ×ˢ windowSet24) ×ˢ Set.univ)) ≤ budget26 S C ε ∧
    (volume.prod μ) ((((Ω ×ˢ Set.Icc (1:ℝ) 2) ×ˢ windowSet24) ×ˢ Set.univ) \
      ((K ×ˢ windowSet24) ×ˢ Set.univ)) ≤ budget26 S C ε :=
  ⟨(H.squareLaw _ μ).2,(H.lineLaw _ μ).2⟩

end KAMDrift.MatrixNF

end
end

/- KAMLimit.Bundle -/
section

/-! The frame, constants, labels and good sets are fixed before every
finite network, infinite product and optional probability law. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite MeasureTheory
variable {d : ℕ} {S : Set (Frequency d)} {A : Frequency d → ℕ → ℝ} {φ : ℕ → ℕ}
  {F : Frequency d → MatrixData d} {G : Frequency d → Point d → V →L[ℂ] V}
  {ρ γ τ M s t ε : ℝ} {J : Set (Frequency d × Frequency 2)}

def Limit26 (ω : Frequency d) (a : ℕ → ℝ) (f : MatrixData d) (φ : ℕ → ℕ)
    (B : Point d → V →L[ℂ] V) (ρ M γ t : ℝ) (J : Set (Frequency d × Frequency 2)) :=
  ∃ (Ψ : Flows24 d) (ξ : Site22 → Frequency 2),
    Dynamics24 ω (a ∘ key23) (synth (twin23 ∘ f)) Ψ ∧
    (∀ T : Train26 d,
      (T.Local → Dynamics26 T ω (a ∘ key23) (synth (twin23 ∘ f)) (T.family Ψ)) ∧
      ∀ ls, dressed26 T ls ω (a ∘ key23) (synth (twin23 ∘ f)) (T.family (family25 ls Ψ))) ∧
    Simul22 ω ξ γ t ∧ ∀ i : Site22, Function.Injective (φ ∘ i) →
      ∃ (v : Fin 2 → V) (δ : ℝ), Selected20 ω a (synth f) B i ρ M v (ξ i) ∧
        0 < δ ∧ δ ≤ γ ∧ (∀ I, (ω,I) ∈ J →
          Free18 (Fin.append (ξ i + root21 I) ω) δ (t+1)) ∧
        ∀ T : Train26 d, T.OnStrip ρ → ∀ ls, Extends25 ls ρ →
          Tori25 (T.family (family25 ls Ψ)) ω (ξ i) ρ (T.atlas (atlas25 ls (shell24 B v)))

theorem Cross24.limit {ω : Frequency d} {a : ℕ → ℝ} {f : MatrixData d}
    {B : Point d → V →L[ℂ] V} (H : Cross24 ω a f φ B ρ M γ t J) (hr : 0 < ρ) :
    Limit26 ω a f φ B ρ M γ t J := by
  obtain ⟨Ψ,ξ,hΨ,hs,h⟩ := H
  refine ⟨Ψ,ξ,hΨ,hΨ.stack,hs,fun i hi => ?_⟩
  obtain ⟨v,δ,hv,hc,hg,hb,ha,ht,hd,hγ,hf⟩ := h i hi
  have Ht : Tori25 Ψ ω (ξ i) ρ (shell24 B v) := ⟨hc,hg,hb,ha,ht⟩
  exact ⟨v,δ,hv,hd,hγ,hf,Ht.stack hΨ hr⟩

def Bundle26 (S : Set (Frequency d)) (A : Frequency d → ℕ → ℝ) (φ : ℕ → ℕ)
    (F : Frequency d → MatrixData d) (G : Frequency d → Point d → V →L[ℂ] V)
    (ρ M γ t ε : ℝ) :=
  ∃ J K, Region21 S ε J K ∧ (∀ Ω C, Large Ω S C → Loss26 Ω S C ε J K) ∧
    ∀ ω ∈ S, Limit26 ω (A ω ∘ φ) (F ω) φ (G ω) (ρ/2) M γ t J

theorem Bundle24.limit (H : Bundle24 S A φ F G ρ M γ t ε) (hr : 0 < ρ) :
    Bundle26 S A φ F G ρ M γ t ε := by
  obtain ⟨J,K,hJ,hL,h⟩ := H
  exact ⟨J,K,hJ,fun Ω C hS => (hL Ω C hS).wave.limit,fun ω hw => (h ω hw).limit (by positivity)⟩

variable {R₀ : ℝ} {Ω : Set (Frequency (d+1))} {A₀ : Frequency (d+1) → ℕ → ℝ}
  {F₀ : Frequency (d+1) → MatrixData (d+1)}

theorem limit_kam26 (hD : 0 ≤ R₀) (ht : (d:ℝ)+2 < s) (hτ : 13*s ≤ τ)
    (hg : 0 < γ) (hγ : γ ≤ 1/5)
    (hc : IsCompact Ω) (hb : ∀ x ∈ Ω, ∀ j, |x j| ≤ R₀)
    (hv : ENNReal.ofReal (80*pairCost d R₀ s * γ) < volume Ω)
    (hr : 0 < ρ) (hm : 0 ≤ M) (hs : M ≤ sizeConst18 ρ τ * γ^2)
    (h : Seed19 Ω A₀ F₀ ρ M (γ^2/1024)) (φ : ℕ → ℕ) :
    ∃ S, Large Ω S (80*pairCost d R₀ s * γ) ∧
      ∃ G, ∀ ε : ℝ, 0 < ε → ε < 1 → Bundle26 S A₀ φ F₀ G ρ M γ (s+1) ε := by
  obtain ⟨S,hS,B,hB⟩ := cross_kam24 hD ht hτ hg hγ hc hb hv hr hm hs h φ
  exact ⟨S,hS,B,fun ε he he' => (hB ε he he').limit hr⟩

end KAMDrift.MatrixNF

end
end

/- KAMLimit.Example -/
section

/-! Each new step introduces a fresh edge from level 1 to level 8.
The n-th amplitude is independent of all the earlier amplitudes. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology
variable {d : ℕ}

def lane26 (k : ℕ) : ℕ := (Nat.unpair (key23 k)).2

theorem lane26_start (n : ℕ) : lane26 (start25 n) = n := by simp [lane26,start25]

theorem lane26_stop (n : ℕ) : lane26 (stop25 n) = n := by simp [lane26,stop25]

theorem separate26 (n : ℕ) : start25 n ≠ stop25 n := by
  intro h
  have hh := congrArg side23 h
  simp [start25,stop25] at hh

def ladder26 (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|) : Train26 d where
  link n := ⟨.pair (start25 n) (stop25 n) (separate26 n),ripple25 c (a n)⟩
  cost n := |a n|
  summable := ha
  bound n := ripple25_small c (a n)

theorem ladder26_local (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|) :
    (ladder26 c a ha).Local := by
  intro k
  refine ⟨{i | lane26 i = lane26 k},lane26 k + 1,rfl,fun n =>
    ⟨start25 n,stop25 n,separate26 n,rfl,?_,?_⟩⟩
  · simp only [Set.mem_ofPred_eq,lane26_start,lane26_stop]
  simp only [Set.mem_ofPred_eq,lane26_start]
  omega

def geometric26 (r : ℝ) (n : ℕ) := r * (1/2:ℝ)^n

theorem geometric26_sum (r : ℝ) : Summable fun n => |geometric26 r n| := by
  simpa only [geometric26,abs_mul,abs_pow,abs_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num)]
    using (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1:ℝ)/2 < 1)).mul_left |r|

theorem geometric26_cost (r : ℝ) : (∑' n, |geometric26 r n|) = 2*|r| := by
  simp only [geometric26,abs_mul,abs_pow,abs_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num)]
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  ring

theorem geometric26_small {r : ℝ} (hr : 0 < r) (hs : r < Real.pi) (n : ℕ) :
    0 < geometric26 r n ∧ geometric26 r n < Real.pi := by
  unfold geometric26
  exact ⟨by positivity,(mul_le_of_le_one_right hr.le
    (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt hs⟩

theorem geometric26_inj {r : ℝ} (hr : 0 < r) : Function.Injective (geometric26 r) := by
  intro m n h
  have hm := mul_left_cancel₀ hr.ne' (show r * ((1/2:ℝ)^m) = r * ((1/2:ℝ)^n) from h)
  exact (pow_right_strictAnti₀ (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).injective hm

section
variable (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)
  (p : Ang25 d) (x : Space25) (n : ℕ)

theorem ladder26_before (m : ℕ) (hm : m ≤ n) {k : ℕ} (hk : lane26 k = n) :
    (ladder26 c a ha).front p m x k = x k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
    have h1 : k ≠ start25 m := fun e => (Nat.ne_of_lt hm)
      ((lane26_start m).symm.trans ((congrArg lane26 e.symm).trans hk))
    have h2 : k ≠ stop25 m := fun e => (Nat.ne_of_lt hm)
      ((lane26_stop m).symm.trans ((congrArg lane26 e.symm).trans hk))
    exact (turn25_off h1 h2 _ _).trans (ih (Nat.le_of_succ_le hm))

theorem ladder26_after (m : ℕ) (hm : n < m) {k : ℕ} (hk : lane26 k = n) :
    (ladder26 c a ha).front p m x k =
      turn25 (start25 n) (stop25 n) ((ripple25 c (a n)).val p) x k := by
  induction m,hm using Nat.le_induction with
  | base =>
    rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
    change turn25 (start25 n) (stop25 n) ((ripple25 c (a n)).val p)
      ((ladder26 c a ha).front p n x) k = _
    simp only [turn25_apply,avg25,ladder26_before c a ha p x n n le_rfl hk,
      ladder26_before c a ha p x n n le_rfl (lane26_start n),
      ladder26_before c a ha p x n n le_rfl (lane26_stop n)]
  | succ m h ih =>
    rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply]
    have h1 : k ≠ start25 m := fun e => (Nat.ne_of_lt h)
      (hk.symm.trans ((congrArg lane26 e).trans (lane26_start m)))
    have h2 : k ≠ stop25 m := fun e => (Nat.ne_of_lt h)
      (hk.symm.trans ((congrArg lane26 e).trans (lane26_stop m)))
    exact (turn25_off h1 h2 _ _).trans ih

variable (top : Ang25 d → Op26)
  (ht : ∀ p, Tendsto ((ladder26 c a ha).front p) atTop (𝓝 (top p)))

include ht in
theorem ladder26_row {k : ℕ} (hk : lane26 k = n) :
    top p x k = turn25 (start25 n) (stop25 n) ((ripple25 c (a n)).val p) x k := by
  have ev : Continuous (fun B : Op26 => B x k) :=
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 k).continuous.comp (continuous_id.clm_apply continuous_const)
  refine tendsto_nhds_unique (ev.continuousAt.tendsto.comp (ht p))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop n] with m hm
  exact (ladder26_after c a ha p x n m hm hk).symm

def crest26 (d : ℕ) : Ang25 d := fun _ => Circle.exp (Real.pi/2)

include ht in
theorem ladder26_read :
    top (crest26 d) (atom25 (start25 n)) (stop25 n) = ((Circle.exp (a n) : ℂ)-1)/2 := by
  rw [ladder26_row c a ha _ _ _ top ht (lane26_stop n),turn25_apply,beam25_right (separate26 n)]
  unfold crest26
  rw [ripple25_quarter,avg25,atom25,lp.single_apply_self,
      lp.single_apply_ne _ _ _ (separate26 n).symm]
  ring

include ht in
theorem ladder26_visible (hs : 0 < a n ∧ a n < Real.pi) :
    0 < (top (crest26 d) (atom25 (start25 n)) (stop25 n)).im := by
  rw [ladder26_read c a ha n top ht,← ripple25_quarter c,Complex.div_ofNat_im,
    Complex.sub_im,Complex.one_im,sub_zero]
  exact div_pos (ripple25_im_pos c hs.1 hs.2) (by norm_num)

include ht in
theorem ladder26_diff (hs : 0 < a n ∧ a n < Real.pi) :
    (ladder26 c a ha).front (crest26 d) n ≠ top (crest26 d) := by
  intro h
  have hy := ladder26_visible c a ha n top ht hs
  rw [← h,ladder26_before c a ha _ _ _ _ le_rfl (lane26_stop n),
    atom25,lp.single_apply_ne _ _ _ (separate26 n).symm,Complex.zero_im] at hy
  exact lt_irrefl 0 hy

theorem ladder26_moves (hs : 0 < a n ∧ a n < Real.pi) :
    (ladder26 c a ha).front (crest26 d) n ≠ (ladder26 c a ha).front (crest26 d) (n+1) := by
  intro h
  have he := congrArg (fun U : Op26 => U (atom25 (start25 n)) (stop25 n)) h
  dsimp only at he
  rw [ladder26_before c a ha _ _ _ _ le_rfl (lane26_stop n),
    ladder26_after c a ha _ _ _ _ (Nat.lt_succ_self n) (lane26_stop n),turn25_apply,
    beam25_right (separate26 n),avg25,atom25,lp.single_apply_self,
    lp.single_apply_ne _ _ _ (separate26 n).symm] at he
  have hz : ((ripple25 c (a n)).val (crest26 d) : ℂ) = 1 := by linear_combination -2 * he
  have hy := ripple25_im_pos c hs.1 hs.2
  exact (show (0:ℝ) < (1:ℂ).im from (congrArg Complex.im hz) ▸ hy).false

end
end KAMDrift.MatrixNF

end
end

/- KAMLimit.ExampleFinite -/
section

/-! At a fixed angle, each finite stack of v25 masks has only finitely
many distinct matrix entries, even if each mask is a whole bank. The
summable ladder can have infinitely many distinct entries. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology
variable {d : ℕ}

theorem mask26_values (M : Mask25) (z : ℂ) {S : Set ℂ} (hs : S.Finite) :
    ∃ R : Set ℂ, R.Finite ∧ ∀ x : Space25, (∀ k, x k ∈ S) → ∀ k, M.turn z x k ∈ R := by
  let f := fun t : ℂ × ℂ => t.1 + (z-1)*((t.1 + t.2)/2)
  refine ⟨S ∪ f '' (S ×ˢ S),hs.union ((hs.prod hs).image f),?_⟩
  intro x h k
  cases M with
  | pair i j hij =>
    rw [Mask25.turn]
    by_cases h1 : k = i
    · right
      refine ⟨(x i,x j),⟨h i,h j⟩,?_⟩
      rw [h1,turn25_apply,beam25_left hij,mul_one]
      rfl
    by_cases h2 : k = j
    · right
      refine ⟨(x j,x i),⟨h j,h i⟩,?_⟩
      rw [h2,turn25_apply,beam25_right hij,mul_one,avg25,add_comm (x i)]
    left
    rw [turn25_off h1 h2]
    exact h k
  | bank g hg =>
    right
    refine ⟨(x k,x (g k)),⟨h k,h (g k)⟩,?_⟩
    rw [Mask25.turn,par25_apply]
    rfl

def unit26 (i : ℕ) : Pair25 := fun _ => atom25 i

theorem finite26_values (p : Ang25 d) (ls : List (Link25 d)) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ i m k, (net25 ls (p,unit26 i)).2 m k ∈ S := by
  induction ls with
  | nil =>
    refine ⟨{0,1},(Set.finite_singleton 1).insert _,?_⟩
    intro i m k
    change atom25 i k ∈ ({0,1} : Set ℂ)
    unfold atom25
    by_cases h : k = i
    · simp [h]
    rw [lp.single_apply_ne _ _ _ h]
    exact Set.mem_insert _ _
  | cons L ls ih =>
    obtain ⟨S,hs,h⟩ := ih
    obtain ⟨R,hr,hR⟩ := mask26_values L.mask (L.phase.val p) hs
    refine ⟨R,hr,fun i m k => ?_⟩
    rw [net25_cons]
    exact hR _ (h i m) k

variable (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)
  (top : Ang25 d → Op26)
  (ht : ∀ p, Tendsto ((ladder26 c a ha).front p) atTop (𝓝 (top p)))

include ht in
theorem ladder26_injective (hi : Function.Injective a) (hs : ∀ n, 0 < a n ∧ a n < Real.pi) :
    Function.Injective fun n => top (crest26 d) (atom25 (start25 n)) (stop25 n) := by
  intro i j he
  dsimp only at he
  rw [ladder26_read c a ha i top ht,ladder26_read c a ha j top ht] at he
  apply hi
  apply Circle.exp_injOn_Icc (show Real.pi - 0 < 2 * Real.pi by linarith [Real.pi_pos])
    ⟨(hs i).1.le,(hs i).2.le⟩ ⟨(hs j).1.le,(hs j).2.le⟩
  apply Subtype.ext
  linear_combination 2 * he

include ht in
theorem ladder26_not_finite (hi : Function.Injective a) (hs : ∀ n, 0 < a n ∧ a n < Real.pi)
    (ls : List (Link25 d)) (m : Fin 2) :
    ∃ n, (net25 ls (crest26 d,unit26 (start25 n))).2 m (stop25 n) ≠
      top (crest26 d) (atom25 (start25 n)) (stop25 n) := by
  obtain ⟨S,hS,h⟩ := finite26_values (crest26 d) ls
  by_contra! hc
  apply Set.infinite_range_of_injective (ladder26_injective c a ha top ht hi hs)
  apply hS.subset
  rintro _ ⟨n,rfl⟩
  dsimp only
  rw [← hc n]
  exact h _ _ _

theorem geometric26_not_finite (c : Fin d) {r : ℝ} (hr : 0 < r) (hs : r < Real.pi)
    (U : Ang25 d → Op26)
    (hU : ∀ p, Tendsto ((ladder26 c (geometric26 r) (geometric26_sum r)).front p) atTop (𝓝 (U p)))
    (ls : List (Link25 d)) (m : Fin 2) :
    ∃ n, (net25 ls (crest26 d,unit26 (start25 n))).2 m (stop25 n) ≠
      U (crest26 d) (atom25 (start25 n)) (stop25 n) :=
  ladder26_not_finite c _ _ U hU (geometric26_inj hr) (geometric26_small hr hs) ls m

end KAMDrift.MatrixNF

end
end

/- KAMLimit.ExampleChannels -/
section

/-! A finite chain leaves only finitely many possible entries for the
difference of the two channels. The unbounded diagonal, common drive
and phase velocities cancel before the finite-set argument. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ}

def Channel26 (G : Lin25 d) (b : Frequency d) : Prop :=
  ∀ S : Set ℂ, S.Finite → ∃ R : Set ℂ, R.Finite ∧
    ∀ x : Space25, (∀ k, x k ∈ S) → ∃ y : Space25, (∀ k, y k ∈ R) ∧
      ∀ k, G b 0 x k = G b 1 x k + y k

theorem channel26_source (a : ℕ → ℝ) (P : Point d → HS) (h l : ℝ) (b : Frequency d) :
    Channel26 (source25 a P (blocks25 h l)) b := by
  let f := fun t : Fin 2 × ℂ =>
      Complex.I * (((![h,-h] t.1 : ℝ):ℂ)*t.2) - Complex.I * (((![-h,- -h] t.1 : ℝ):ℂ)*t.2)
  intro S hS
  refine ⟨f '' (Set.univ ×ˢ S),((Set.finite_univ).prod hS).image f,?_⟩
  intro x hx
  let y : Space25 := Complex.I • (det24 h x) - Complex.I • (det24 (-h) x)
  refine ⟨y,?_,?_⟩
  · intro k
    refine ⟨(side23 k,x k),⟨Set.mem_univ _,hx k⟩,?_⟩
    simp only [f,y,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,det24,
      laneDiag23_diag _ x k,Function.comp_apply]
  intro k
  have h0 : blocks25 h l 0 = block24 h l := rfl
  have h1 : blocks25 h l 1 = block24 (-h) l := rfl
  simp only [source25,h0,h1,block24_apply,y,lp.coeFn_smul,lp.coeFn_add,lp.coeFn_sub,
    Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

theorem Channel26.change {G : Lin25 d} {b : Frequency d} (hG : Channel26 G b)
    (L : Link25 d) (ω : Frequency d) : Channel26 (L.change ω G) b := by
  intro S hS
  let p := base25 b
  let z : ℂ := L.phase.val p
  let w : ℂ := ((L.phase.val p)⁻¹ : Circle)
  obtain ⟨U,hU,hx⟩ := mask26_values L.mask w hS
  obtain ⟨V₁,hV,hy⟩ := hG U hU
  obtain ⟨R,hR,hz⟩ := mask26_values L.mask z hV
  refine ⟨R,hR,fun x h => ?_⟩
  let u := L.undo p x
  obtain ⟨y,hval,he⟩ := hy u (hx x h)
  refine ⟨L.mask.turn z y,hz y hval,fun k => ?_⟩
  let r := L.coeff ω p * z
  change L.mask.push z r u (G b 0 u) k = L.mask.push z r u (G b 1 u) k + L.mask.turn z y k
  rw [funext he,L.mask.push_add]

theorem Channel26.chain {G : Lin25 d} {b : Frequency d} (hG : Channel26 G b)
    (ls : List (Link25 d)) (ω : Frequency d) : Channel26 (system25 ω G ls) b := by
  induction ls with
  | nil => exact hG
  | cons L ls ih => exact ih.change L ω

theorem Channel26.entries {G : Lin25 d} {b : Frequency d} (hG : Channel26 G b) :
    ∃ R : Set ℂ, R.Finite ∧ ∀ i k, G b 0 (atom25 i) k - G b 1 (atom25 i) k ∈ R := by
  obtain ⟨S,hS,h⟩ := finite26_values (base25 b) []
  obtain ⟨R,hR,hg⟩ := hG S hS
  refine ⟨R,hR,fun i k => ?_⟩
  obtain ⟨y,hy,he⟩ := hg (atom25 i) (h i 0)
  rw [he k,add_sub_cancel_left]
  exact hy k

theorem channel26_generator (a : ℕ → ℝ) (P : Point d → HS) (h l : ℝ)
    (ω b : Frequency d) (ls : List (Link25 d)) :
    ∃ R : Set ℂ, R.Finite ∧ ∀ i k,
      generator25 ls ω a P h l b 0 (atom25 i) k -
      generator25 ls ω a P h l b 1 (atom25 i) k ∈ R :=
  ((channel26_source a P h l b).chain ls ω).entries

end KAMDrift.MatrixNF

end
end

/- KAMLimit.ExampleJet -/
section

/-! A tested coordinate, its exact inverse column, and its velocity
in the infinite ladder. These lemmas allow the source to mix all lanes. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
variable {d : ℕ}
  (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|) (n : ℕ) (p : Ang25 d)

theorem ladder26_cut : (ladder26 c a ha).Cut {k | lane26 k = n} (n+1) := by
  intro m
  refine ⟨start25 m,stop25 m,separate26 m,rfl,?_,?_⟩
  · simp only [Set.mem_ofPred_eq,lane26_start,lane26_stop]
  simp only [Set.mem_ofPred_eq,lane26_start]
  omega

theorem ladder26_jet (ω : Frequency d) (x : Space25) (v : ℕ → ℂ) (m : ℕ) (hm : m ≤ n)
    {k : ℕ} (hk : lane26 k = n) :
    (ladder26 c a ha).jet ω p x v m k = v k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : k ≠ start25 m := fun e => (Nat.ne_of_lt hm)
      ((lane26_start m).symm.trans ((congrArg lane26 e.symm).trans hk))
    have h2 : k ≠ stop25 m := fun e => (Nat.ne_of_lt hm)
      ((lane26_stop m).symm.trans ((congrArg lane26 e.symm).trans hk))
    rw [Train26.jet]
    simp only [show ((ladder26 c a ha).link m).mask =
      Mask25.pair (start25 m) (stop25 m) (separate26 m) from rfl,
      Mask25.push,push25,beam25_off h1 h2,mul_zero,add_zero,ih (Nat.le_of_succ_le hm)]

theorem ladder26_bottom :
    (ladder26 c a ha).bottom p (atom25 (start25 n)) =
      (sweep25 c (a n)).undo p (atom25 (start25 n)) := by
  let T := ladder26 c a ha
  let y := atom25 (start25 n)
  let w : ℂ := (((ripple25 c (a n)).val p)⁻¹ : Circle)
  let x := turn25 (start25 n) (stop25 n) w y
  have he : (sweep25 c (a n)).undo p y = x := (sweep25_edge c (a n) n).atom w
  change T.bottom p y = (sweep25 c (a n)).undo p y
  rw [he]
  apply Function.LeftInverse.injective (show Function.LeftInverse (T.bottom p) (T.top p)
    from T.bottom_top p)
  rw [T.top_bottom]
  have hx (k : ℕ) (hk : lane26 k ≠ n) : x k = 0 ∧ y k = 0 := by
    have h1 : k ≠ start25 n := fun e => hk ((congrArg lane26 e).trans (lane26_start n))
    have h2 : k ≠ stop25 n := fun e => hk ((congrArg lane26 e).trans (lane26_stop n))
    unfold x
    rw [turn25_off h1 h2]
    exact ⟨lp.single_apply_ne _ _ _ h1,lp.single_apply_ne _ _ _ h1⟩
  apply lp.ext
  funext k
  by_cases hk : lane26 k = n
  · have hz : ((ripple25 c (a n)).val p : ℂ)*w = 1 := by
      unfold w
      rw [← Circle.coe_mul,mul_inv_cancel,Circle.coe_one]
    rw [ladder26_row c a ha p x n T.top T.front_lim hk]
    unfold x
    rw [turn25_mul (separate26 n),hz,turn25_one]
  rw [ladder26_row c a ha p x (lane26 k) T.top T.front_lim rfl,turn25_apply,avg25,
    (hx _ ((lane26_start _).trans_ne hk)).1,(hx _ ((lane26_stop _).trans_ne hk)).1,
    (hx k hk).1,(hx k hk).2]
  ring

end KAMDrift.MatrixNF

end
end

/- KAMLimit.ExampleEdge -/
section

/-! Physical off-diagonal entries for the complete generator.
The observed amplitudes may all differ. The observing times do not. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ}
  (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)

theorem ladder26_velocity (n : ℕ) (ω : Frequency d) (p : Ang25 d)
    (x : Space25) (v : ℕ → ℂ) :
    let L := sweep25 c (a n)
    let z : ℂ := L.phase.val p
    (ladder26 c a ha).velocity ω p x v (stop25 n) =
      L.mask.push z (L.coeff ω p * z) x v (stop25 n) := by
  intro L z
  rw [(ladder26_cut c a ha n).vel ω p x v (stop25 n) (lane26_stop n),
    Train26.jet,(sweep25_edge c (a n) n).push_at]
  simp only [show ((ladder26 c a ha).link n).mask =
    Mask25.pair (start25 n) (stop25 n) (separate26 n) from rfl,
    Mask25.push,push25,beam25_right (separate26 n),avg25,
    ladder26_jet c a ha n p ω x v n le_rfl (lane26_start n),
    ladder26_jet c a ha n p ω x v n le_rfl (lane26_stop n),
    ladder26_before c a ha p x n n le_rfl (lane26_start n),
    ladder26_before c a ha p x n n le_rfl (lane26_stop n)]
  rfl

theorem ladder26_column (ω b : Frequency d) (G : Lin25 d) (m : Fin 2) (n : ℕ) :
    read25 ((ladder26 c a ha).change ω G) b m n =
      read25 ((sweep25 c (a n)).change ω G) b m n := by
  simp only [read25,Train26.change,ladder26_bottom,ladder26_velocity,Link25.change]

namespace TwoAngles
variable (c : Fin 2) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)

def driven26 (ω : Frequency 2) (h l : ℝ) :=
  (ladder26 c a ha).change ω (source25 levels25 drive23 (blocks25 h l))

theorem driven26_read (ω b : Frequency 2) (h l : ℝ) (m : Fin 2) (n : ℕ) :
    read25 (driven26 c a ha ω h l) b m n = contrast25 c (a n) ω b (gap25 h m) := by
  rw [driven26,ladder26_column]
  exact driven25_read c (a n) ω b h l m n

theorem driven26_visible (ω : Frequency 2) {h l : ℝ} (hw : Window24 (h,l)) (m : Fin 2) (n : ℕ)
    (hs : 0 < a n ∧ a n < Real.pi) :
    (read25 (driven26 c a ha ω h l) (crest25 2) m n).re ≤ -3 * Real.sin (a n) ∧
    (read25 (driven26 c a ha ω h l) (crest25 2) m n).re < 0 := by
  have e := ((driven25_nonHS c hs.1 hs.2 ω hw m).1 n).1
  rw [driven26,ladder26_column]
  exact ⟨e,e.trans_lt (mul_neg_of_neg_of_pos (by norm_num)
    (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2))⟩

def Timed26 (ω : Frequency 2) :=
  ∀ (b : Frequency 2) (c : Fin 2), ∃ t₀ t₁ : ℝ,
    ∀ (a : ℕ → ℝ) (ha : Summable fun n => |a n|),
    ∀ h l, Window24 (h,l) → ∀ m n, 0 < a n → a n < Real.pi →
      (read25 (driven26 c a ha ω h l) (b+t₀ • ω) m n).re = 0 ∧
      (read25 (driven26 c a ha ω h l) (b+t₁ • ω) m n).re ≤ -3 * Real.sin (a n)

theorem timed26 {ω : Frequency 2} (ht : Timed25 ω) : Timed26 ω := by
  intro b c
  obtain ⟨t₀,t₁,hh⟩ := ht b c
  refine ⟨t₀,t₁,fun a ha h l hw m n hp hs => ?_⟩
  simp only [driven26,ladder26_column]
  exact hh (a n) hp hs h l hw m n

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMLimit.ExampleObstruction -/
section

/-! At nonzero detuning, equality of two channels at one angle
on a tail of the tested entries forces eventual vanishing of the
ladder amplitudes. No restriction on their signs is needed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ}

theorem amplitude26_zero {a : ℕ → ℝ} (ha : Summable fun n => |a n|) :
    Tendsto a atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr ha.tendsto_atTop_zero

theorem finite26_zero {f : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 0))
    {S : Set ℂ} (hS : S.Finite) (hs : ∀ᶠ n in atTop, f n ∈ S) :
    ∀ᶠ n in atTop, f n = 0 := by
  have h : (S \ {0}).Finite := hS.subset Set.sdiff_subset
  have he : ∀ᶠ n in atTop, f n ∈ (S \ {0})ᶜ :=
    hf (h.isClosed.isOpen_compl.mem_nhds (by simp))
  filter_upwards [he,hs] with n hn hm
  by_contra hne
  exact hn ⟨hm,hne⟩

namespace TwoAngles

variable (c : Fin 2) (a : ℕ → ℝ) (ha : Summable fun n => |a n|) (ω : Frequency 2)
  (h l : ℝ)

theorem driven26_split (n : ℕ) :
    read25 (driven26 c a ha ω h l) (crest25 2) 0 n -
      read25 (driven26 c a ha ω h l) (crest25 2) 1 n =
        ((-2*h*Real.sin (a n) : ℝ) : ℂ) := by
  rw [driven26_read,driven26_read,contrast25_crest,contrast25_crest,← Complex.ofReal_sub]
  congr 1
  simp [gap25,signed25]
  ring

theorem driven26_rigid (hh : h ≠ 0) {F : Lin25 2} (hF : Channel26 F (crest25 2))
    (he : ∀ᶠ n in atTop, ∀ m,
      read25 F (crest25 2) m n = read25 (driven26 c a ha ω h l) (crest25 2) m n) :
    ∀ᶠ n in atTop, a n = 0 := by
  obtain ⟨S,hS,hs⟩ := hF.entries
  have ht := amplitude26_zero ha
  have hf : Tendsto (fun n => ((-2*h*Real.sin (a n) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hv := (Real.continuous_sin.continuousAt.tendsto.comp ht).const_mul (-2*h)
    simpa only [Function.comp_def,Real.sin_zero,mul_zero,Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hv
  have hz := finite26_zero hf hS (by
    filter_upwards [he] with n hn
    rw [← driven26_split c a ha ω h l n,← hn,← hn]
    exact hs _ _)
  have hp : 0 < Real.pi/2 := by positivity
  filter_upwards [hz,ht.eventually (Icc_mem_nhds (neg_lt_zero.mpr hp) hp)] with n hn hu
  have heq : -2*h*Real.sin (a n) = 0 := Complex.ofReal_eq_zero.mp hn
  exact Real.injOn_sin hu ⟨(neg_lt_zero.mpr hp).le,hp.le⟩
    (((mul_eq_zero.mp heq).resolve_left (mul_ne_zero (by norm_num) hh)).trans Real.sin_zero.symm)

theorem driven26_not_finite (hh : h ≠ 0) (hne : ∃ᶠ n in atTop, a n ≠ 0)
    (A : ℕ → ℝ) (P : Point 2 → HS) (H L : ℝ) (Ω : Frequency 2) (ls : List (Link25 2)) :
    ∃ᶠ n in atTop, ∃ m,
      read25 (generator25 ls Ω A P H L) (crest25 2) m n ≠
        read25 (driven26 c a ha ω h l) (crest25 2) m n := by
  by_contra! he
  have hz := driven26_rigid c a ha ω h l hh
    ((channel26_source A P H L (crest25 2)).chain ls Ω) he
  exact hne (hz.mono fun _ hn => not_not.mpr hn)

theorem geometric26_obstruction (c : Fin 2) {r : ℝ} (hr : r ≠ 0)
    (ω : Frequency 2) (h l : ℝ) (hh : h ≠ 0) (ls : List (Link25 2)) :
    ∃ᶠ n in atTop, ∃ m,
      read25 (generator25 ls ω levels25 drive23 h l) (crest25 2) m n ≠
        read25 (driven26 c (geometric26 r) (geometric26_sum r) ω h l) (crest25 2) m n := by
  refine driven26_not_finite c _ _ ω h l hh ?_ _ _ _ _ _ ls
  exact (Eventually.of_forall fun n =>
    mul_ne_zero hr (pow_ne_zero n (by norm_num : (1:ℝ)/2 ≠ 0))).frequently

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMLimit.ExampleCriterion -/
section

/-! For this ladder with nonzero detuning, exact representability
by a finite v25 stack is equivalent to finite amplitude support. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
variable {d : ℕ} (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)
  {N : ℕ} (hz : ∀ n ≥ N, a n = 0)

include hz in
theorem ladder26_truncate (p : Ang25 d) (n : ℕ) (hn : N ≤ n) :
    (ladder26 c a ha).front p n = (ladder26 c a ha).front p N := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    apply ContinuousLinearMap.ext
    intro x
    have he : ((ladder26 c a ha).link n).phase.val p = 1 := by
      change (ripple25 c (a n)).val p = 1
      rw [hz n hn,ripple25_zero]
    rw [Train26.front,ContinuousLinearMap.comp_apply,Mask25.clm_apply,he,
      Circle.coe_one,Mask25.one,ih]

include hz in
theorem ladder26_truncate_jet (ω : Frequency d) (p : Ang25 d)
    (x : Space25) (v : ℕ → ℂ) (n : ℕ) (hn : N ≤ n) :
    (ladder26 c a ha).jet ω p x v n = (ladder26 c a ha).jet ω p x v N := by
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have he : ((ladder26 c a ha).link n).phase.val p = 1 := by
      change (ripple25 c (a n)).val p = 1
      rw [hz n hn,ripple25_zero]
    have hd : ((ladder26 c a ha).link n).coeff ω p = 0 := by
      simp [ladder26,Link25.coeff,hz n hn,ripple25,symbol]
    simp only [Train26.jet,he,hd,Circle.coe_one,zero_mul,Mask25.push_id,ih]

include hz in
theorem ladder26_finite (ω : Frequency d) (G : Lin25 d) :
    (ladder26 c a ha).change ω G = system25 ω G ((ladder26 c a ha).steps N) := by
  let T := ladder26 c a ha
  have he (p : Ang25 d) : T.top p = T.front p N := by
    refine tendsto_nhds_unique (T.front_lim p) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (ladder26_truncate c a ha hz p n hn).symm
  funext b m x k
  let p := base25 b
  let u := T.bottom p x
  have hv : T.velocity ω p u (G b m u) k = T.jet ω p u (G b m u) N k := by
    apply Tendsto.limUnder_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (congrFun (ladder26_truncate_jet c a ha hz ω p u (G b m u) n hn) k).symm
  change T.velocity ω p u (G b m u) k = system25 ω G (T.steps N) b m x k
  rw [hv,← T.jet_system ω b G m u N,← he,show T.top (base25 b) u = x from T.top_bottom p x]

namespace TwoAngles

theorem driven26_finite_iff (c : Fin 2) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)
    (ω : Frequency 2) (h l : ℝ) (hh : h ≠ 0) :
    (∃ ls : List (Link25 2), driven26 c a ha ω h l = generator25 ls ω levels25 drive23 h l) ↔
      ∀ᶠ n in atTop, a n = 0 := by
  constructor
  · rintro ⟨ls,he⟩
    refine driven26_rigid c a ha ω h l hh
      ((channel26_source levels25 drive23 h l (crest25 2)).chain ls ω) ?_
    rw [he]
    exact Eventually.of_forall fun _ _ => rfl
  intro he
  obtain ⟨n,hn⟩ := eventually_atTop.1 he
  exact ⟨_,ladder26_finite c a ha hn ω (source25 levels25 drive23 (blocks25 h l))⟩

end TwoAngles
end KAMDrift.MatrixNF

end
end

/- KAMLimit.ExampleTransform -/
section

/-! Exact representability of the change of variables itself.
This test is independent of all parameters in the generator. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology
variable {d : ℕ} (c : Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)

theorem ladder26_rigid (ls : List (Link25 d)) (m : Fin 2)
    (h : ∀ᶠ n in atTop, (net25 ls (crest26 d,unit26 (start25 n))).2 m (stop25 n) =
      (ladder26 c a ha).top (crest26 d) (atom25 (start25 n)) (stop25 n)) :
    ∀ᶠ n in atTop, a n = 0 := by
  obtain ⟨S,hS,hs⟩ := finite26_values (crest26 d) ls
  let f := fun t : ℝ => ((Circle.exp t : ℂ) - 1)/2
  have hc : Continuous f :=
    ((continuous_subtype_val.comp Circle.exp.continuous).sub continuous_const).div_const _
  have ht := amplitude26_zero ha
  have hf : Tendsto (fun n => f (a n)) atTop (𝓝 0) := by
    have he : f 0 = 0 := by simp [f]
    exact he ▸ (hc.continuousAt.tendsto.comp ht : Tendsto (fun n => f (a n)) atTop (𝓝 (f 0)))
  have hz := finite26_zero hf hS (by
    filter_upwards [h] with n hn
    rw [ladder26_read c a ha n _ (ladder26 c a ha).front_lim] at hn
    have h0 := hs (start25 n) m (stop25 n)
    rw [hn] at h0
    exact h0)
  have hp : 0 < Real.pi/2 := by positivity
  filter_upwards [hz,ht.eventually (Icc_mem_nhds (neg_lt_zero.mpr hp) hp)] with n hn hu
  have he : (Circle.exp (a n) : ℂ) = 1 := by
    unfold f at hn
    linear_combination 2 * hn
  apply Circle.exp_injOn_Icc (show Real.pi/2 - -(Real.pi/2) < 2 * Real.pi by linarith)
    hu ⟨(neg_lt_zero.mpr hp).le,hp.le⟩
  apply Subtype.ext
  simpa using he

theorem ladder26_homeo_iff :
    (∃ ls : List (Link25 d), (ladder26 c a ha).homeo = net25 ls) ↔
      ∀ᶠ n in atTop, a n = 0 := by
  let T := ladder26 c a ha
  constructor
  · rintro ⟨ls,he⟩
    apply ladder26_rigid c a ha ls 0
    rw [← he]
    exact Eventually.of_forall fun _ => rfl
  intro hz
  obtain ⟨N,hN⟩ := eventually_atTop.1 hz
  have he (p : Ang25 d) : T.top p = T.front p N := by
    refine tendsto_nhds_unique (T.front_lim p) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (ladder26_truncate c a ha hN p n hn).symm
  refine ⟨T.steps N,?_⟩
  apply Homeomorph.ext
  rintro ⟨p,x⟩
  refine Prod.ext (net25_fst (T.steps N) (p,x)).symm ?_
  funext m
  change T.top p (x m) = _
  rw [T.net_front,he]

end KAMDrift.MatrixNF

end
end

/- KAMLimit.HolTail -/
section

/-! Effective bounds on a common strip for the ordered product, and on
every strictly smaller strip for its full complex angular differential. -/
noncomputable section
namespace KAMDrift.MatrixNF.Train26
open Filter Topology Metric KAMGeneral.Band KAMGeneral.Divisor
open scoped ContDiff
variable {d : ℕ} (T : Train26 d)

def complexTop (F : ℕ → Point d → ℂ) (z : Point d) : Op26 :=
  limUnder atTop (fun n => T.complexFront F n z)

def stripError (u : ℕ → ℝ) (n : ℕ) :=
  (∑' i, u (n+i)) * Real.exp (∑' i, u i)

theorem stripError_zero (u : ℕ → ℝ) : Tendsto (stripError u) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∑' i, u (n+i)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add u
  simpa only [zero_mul] using! h.mul_const (Real.exp (∑' i, u i))

variable {F : ℕ → Point d → ℂ} {z : Point d} {u : ℕ → ℝ} {ρ σ : ℝ}

theorem complexTop_real (hF : ∀ n b, F n (lift b) = ((T.link n).phase.val (base25 b) : ℂ))
    (b : Frequency d) : T.complexTop F (lift b) = T.top (base25 b) := by
  simp only [complexTop,T.complexFront_real hF,top]

theorem complexFront_step (hu : Summable u) (h : ∀ n, ‖F n z - 1‖ ≤ u n) (n : ℕ) :
    dist (T.complexFront F n z) (T.complexFront F (n+1) z) ≤
      u n * Real.exp (∑' i, u i) := by
  rw [dist_comm,dist_eq_norm]
  exact T.complexFront_inc hu h n

theorem complexFront_lim (hu : Summable u) (h : ∀ n, ‖F n z - 1‖ ≤ u n) :
    Tendsto (fun n => T.complexFront F n z) atTop (𝓝 (T.complexTop F z)) :=
  (cauchySeq_of_dist_le_of_summable (f := fun n => T.complexFront F n z)
    (fun n => u n * Real.exp (∑' i, u i))
    (T.complexFront_step hu h) (hu.mul_right _)).tendsto_limUnder

theorem complexFront_tail (hu : Summable u) (h : ∀ n, ‖F n z - 1‖ ≤ u n) (n : ℕ) :
    ‖T.complexFront F n z - T.complexTop F z‖ ≤ stripError u n := by
  rw [← dist_eq_norm,stripError,← tsum_mul_right]
  exact dist_le_tsum_of_dist_le_of_tendsto (f := fun n => T.complexFront F n z)
    (fun n => u n * Real.exp (∑' i, u i))
    (T.complexFront_step hu h) (hu.mul_right _) (T.complexFront_lim hu h) n

theorem complexTop_bound (hu : Summable u) (h : ∀ n, ‖F n z - 1‖ ≤ u n) :
    ‖T.complexTop F z‖ ≤ Real.exp (∑' i, u i) := by
  refine le_of_tendsto (T.complexFront_lim hu h).norm (Eventually.of_forall fun n => ?_)
  exact (T.complexFront_bound h n).trans (Real.exp_le_exp.mpr
    (hu.sum_le_tsum _ (fun i _ => (norm_nonneg _).trans (h i))))

theorem complexFront_uniform (hu : Summable u) (h : ∀ n z, z ∈ strip d ρ → ‖F n z - 1‖ ≤ u n) :
    TendstoUniformlyOn (T.complexFront F) (T.complexTop F) atTop (strip d ρ) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [(stripError_zero u).eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm,dist_eq_norm]
  exact (T.complexFront_tail hu (fun i => h i z hz) n).trans_lt hn

theorem complexTop_smooth (hu : Summable u) (hd : ∀ n, ContDiff ℂ ∞ (F n))
    (h : ∀ n z, z ∈ strip d ρ → ‖F n z - 1‖ ≤ u n) :
    ContDiffOn ℂ ∞ (T.complexTop F) (strip d ρ) :=
  KAMGeneral.Ten.hol_limit (strip_open d ρ)
    (fun n => (T.complexFront_smooth hd n).contDiffOn) (T.complexFront_uniform hu h)

theorem complexFront_derivative_tail (hu : Summable u) (hd : ∀ n, ContDiff ℂ ∞ (F n))
    (h : ∀ n z, z ∈ strip d ρ → ‖F n z - 1‖ ≤ u n)
    (hσ : 0 < σ) (hz : z ∈ strip d (ρ - σ)) (n : ℕ) :
    ‖fderiv ℂ (T.complexFront F n) z - fderiv ℂ (T.complexTop F) z‖ ≤ stripError u n / σ := by
  have hm : closedBall z σ ⊆ strip d ρ := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm] at hw
    simpa only [add_sub_cancel] using strip_shift hz hw
  have hz' := hm (mem_closedBall_self hσ.le)
  have ho := strip_open d ρ
  have hp := (T.complexFront_smooth hd n).differentiable (by simp)
  have hq := (T.complexTop_smooth hu hd h).differentiableOn (by simp)
  rw [← fderiv_sub (hp z) (hq.differentiableAt (ho.mem_nhds hz'))]
  exact KAMGeneral.Ten.hol_derivative_bound ho (hp.differentiableOn.sub hq)
    hσ hm ((norm_nonneg _).trans (T.complexFront_tail hu (fun i => h i z hz') n))
    (fun w hw => T.complexFront_tail hu (fun i => h i w hw) n)

theorem complexFront_derivative_uniform (hu : Summable u) (hd : ∀ n, ContDiff ℂ ∞ (F n))
    (h : ∀ n z, z ∈ strip d ρ → ‖F n z - 1‖ ≤ u n) (hσ : 0 < σ) :
    TendstoUniformlyOn (fun n => fderiv ℂ (T.complexFront F n))
      (fderiv ℂ (T.complexTop F)) atTop (strip d (ρ - σ)) := by
  have h₀ : Tendsto (fun n => stripError u n / σ) atTop (𝓝 0) := by
    simpa only [zero_div] using (stripError_zero u).div_const σ
  refine (Metric.tendstoUniformlyOn_iff (α := Point d →L[ℂ] Op26)).mpr fun ε hε => ?_
  filter_upwards [h₀.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm,dist_eq_norm (fderiv ℂ (T.complexFront F n) z) (fderiv ℂ (T.complexTop F) z)]
  exact (T.complexFront_derivative_tail hu hd h hσ hz n).trans_lt hn

end KAMDrift.MatrixNF.Train26

end
end

/- KAMLimit.HolInverse -/
section

/-! A reverse ordered product, evaluated at reciprocal phases. Both
inverse identities hold on the entire common complex strip. -/
noncomputable section
namespace KAMDrift.MatrixNF.Train26
open Filter Topology Metric KAMGeneral.Band KAMGeneral.Divisor
open scoped ContDiff
variable {d : ℕ} (T : Train26 d)

def complexBack (F : ℕ → Point d → ℂ) : ℕ → Point d → Op26
  | 0 => fun _ => ContinuousLinearMap.id ℂ _
  | n+1 => fun z => (complexBack F n z).comp ((T.link n).mask.clm (F n z))

theorem complexBack_smooth {F : ℕ → Point d → ℂ} (hF : ∀ n, ContDiff ℂ ∞ (F n)) (n : ℕ) :
    ContDiff ℂ ∞ (T.complexBack F n) := by
  induction n with
  | zero => exact contDiff_const
  | succ n ih =>
    rw [complexBack]
    exact ih.clm_comp (((T.link n).mask.clm_contDiff26).comp (hF n))

theorem complexBack_bound {F : ℕ → Point d → ℂ} {z : Point d} {u : ℕ → ℝ}
    (h : ∀ n, ‖F n z - 1‖ ≤ u n) (n : ℕ) :
    ‖T.complexBack F n z‖ ≤ Real.exp (∑ i ∈ Finset.range n, u i) := by
  induction n with
  | zero => simpa [complexBack] using
      (ContinuousLinearMap.norm_id_le (𝕜:=ℂ) (E:=Space25))
  | succ n ih =>
    rw [complexBack,Finset.sum_range_succ,Real.exp_add]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ih ?_ (norm_nonneg _) (Real.exp_pos _).le)
    have hb := ((T.link n).mask.clm_estimate26 (F n z)).trans (h n)
    have hi := (ContinuousLinearMap.norm_id_le (𝕜:=ℂ) (E:=Space25))
    exact (norm_le_norm_sub_add _ _).trans ((add_le_add hb hi).trans (Real.add_one_le_exp _))

theorem complexBack_inc {F : ℕ → Point d → ℂ} {z : Point d} {u : ℕ → ℝ}
    (hu : Summable u) (h : ∀ n, ‖F n z - 1‖ ≤ u n) (n : ℕ) :
    ‖T.complexBack F (n+1) z - T.complexBack F n z‖ ≤
      u n * Real.exp (∑' i, u i) := by
  let A := (T.link n).mask.clm (F n z)
  let I₀ : Op26 := ContinuousLinearMap.id ℂ _
  have hw (i : ℕ) : 0 ≤ u i := (norm_nonneg _).trans (h i)
  have e : T.complexBack F (n+1) z - T.complexBack F n z =
      (T.complexBack F n z).comp (A - I₀) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [complexBack,sub_apply,ContinuousLinearMap.comp_apply,map_sub,A,I₀,
      ContinuousLinearMap.id_apply]
  rw [e,mul_comm (u n)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul
      ((T.complexBack_bound h n).trans (Real.exp_le_exp.mpr
        (hu.sum_le_tsum _ (fun i _ => hw i))))
      (((T.link n).mask.clm_estimate26 _).trans (h n)) (norm_nonneg _) (Real.exp_pos _).le)

def complexBottom (F : ℕ → Point d → ℂ) (z : Point d) : Op26 :=
  limUnder atTop (fun n => T.complexBack F n z)

variable {F : ℕ → Point d → ℂ} {z : Point d} {u : ℕ → ℝ} {ρ σ : ℝ}

theorem complexBack_step (hu : Summable u) (h : ∀ n, ‖F n z - 1‖ ≤ u n) (n : ℕ) :
    dist (T.complexBack F n z) (T.complexBack F (n+1) z) ≤
      u n * Real.exp (∑' i, u i) := by
  rw [dist_comm,dist_eq_norm]
  exact T.complexBack_inc hu h n

theorem complexBack_lim (hu : Summable u) (h : ∀ n, ‖F n z - 1‖ ≤ u n) :
    Tendsto (fun n => T.complexBack F n z) atTop (𝓝 (T.complexBottom F z)) :=
  (cauchySeq_of_dist_le_of_summable (f := fun n => T.complexBack F n z)
    (fun n => u n * Real.exp (∑' i, u i))
    (T.complexBack_step hu h) (hu.mul_right _)).tendsto_limUnder

theorem complexBack_tail (hu : Summable u) (h : ∀ n, ‖F n z - 1‖ ≤ u n) (n : ℕ) :
    ‖T.complexBack F n z - T.complexBottom F z‖ ≤ stripError u n := by
  rw [← dist_eq_norm,stripError,← tsum_mul_right]
  exact dist_le_tsum_of_dist_le_of_tendsto (f := fun n => T.complexBack F n z)
    (fun n => u n * Real.exp (∑' i, u i))
    (T.complexBack_step hu h) (hu.mul_right _) (T.complexBack_lim hu h) n

theorem complexBottom_bound (hu : Summable u) (h : ∀ n, ‖F n z - 1‖ ≤ u n) :
    ‖T.complexBottom F z‖ ≤ Real.exp (∑' i, u i) := by
  refine le_of_tendsto (T.complexBack_lim hu h).norm (Eventually.of_forall fun n => ?_)
  exact (T.complexBack_bound h n).trans (Real.exp_le_exp.mpr
    (hu.sum_le_tsum _ (fun i _ => (norm_nonneg _).trans (h i))))

theorem complexBack_uniform (hu : Summable u) (h : ∀ n z, z ∈ strip d ρ → ‖F n z - 1‖ ≤ u n) :
    TendstoUniformlyOn (T.complexBack F) (T.complexBottom F) atTop (strip d ρ) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [(stripError_zero u).eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm,dist_eq_norm]
  exact (T.complexBack_tail hu (fun i => h i z hz) n).trans_lt hn

theorem complexBottom_smooth (hu : Summable u) (hd : ∀ n, ContDiff ℂ ∞ (F n))
    (h : ∀ n z, z ∈ strip d ρ → ‖F n z - 1‖ ≤ u n) :
    ContDiffOn ℂ ∞ (T.complexBottom F) (strip d ρ) :=
  KAMGeneral.Ten.hol_limit (strip_open d ρ)
    (fun n => (T.complexBack_smooth hd n).contDiffOn) (T.complexBack_uniform hu h)

theorem complexBack_derivative_tail (hu : Summable u) (hd : ∀ n, ContDiff ℂ ∞ (F n))
    (h : ∀ n z, z ∈ strip d ρ → ‖F n z - 1‖ ≤ u n)
    (hσ : 0 < σ) (hz : z ∈ strip d (ρ - σ)) (n : ℕ) :
    ‖fderiv ℂ (T.complexBack F n) z - fderiv ℂ (T.complexBottom F) z‖ ≤ stripError u n / σ := by
  have hm : closedBall z σ ⊆ strip d ρ := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm] at hw
    simpa only [add_sub_cancel] using strip_shift hz hw
  have hz' := hm (mem_closedBall_self hσ.le)
  have ho := strip_open d ρ
  have hp := (T.complexBack_smooth hd n).differentiable (by simp)
  have hq := (T.complexBottom_smooth hu hd h).differentiableOn (by simp)
  rw [← fderiv_sub (hp z) (hq.differentiableAt (ho.mem_nhds hz'))]
  exact KAMGeneral.Ten.hol_derivative_bound ho (hp.differentiableOn.sub hq)
    hσ hm ((norm_nonneg _).trans (T.complexBack_tail hu (fun i => h i z hz') n))
    (fun w hw => T.complexBack_tail hu (fun i => h i w hw) n)

theorem complexBack_derivative_uniform (hu : Summable u) (hd : ∀ n, ContDiff ℂ ∞ (F n))
    (h : ∀ n z, z ∈ strip d ρ → ‖F n z - 1‖ ≤ u n) (hσ : 0 < σ) :
    TendstoUniformlyOn (fun n => fderiv ℂ (T.complexBack F n))
      (fderiv ℂ (T.complexBottom F)) atTop (strip d (ρ - σ)) := by
  have h₀ : Tendsto (fun n => stripError u n / σ) atTop (𝓝 0) := by
    simpa only [zero_div] using (stripError_zero u).div_const σ
  refine (Metric.tendstoUniformlyOn_iff (α := Point d →L[ℂ] Op26)).mpr fun ε hε => ?_
  filter_upwards [h₀.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [dist_comm,dist_eq_norm (fderiv ℂ (T.complexBack F n) z) (fderiv ℂ (T.complexBottom F) z)]
  exact (T.complexBack_derivative_tail hu hd h hσ hz n).trans_lt hn

theorem complexFront_back {G : ℕ → Point d → ℂ} (he : ∀ i, F i z * G i z = 1)
    (n : ℕ) (x : Space25) : T.complexFront F n z (T.complexBack G n z x) = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [complexFront,complexBack,ContinuousLinearMap.comp_apply,ih,
      Mask25.clm_apply,Mask25.mul,he,Mask25.one]

theorem complexBack_front {G : ℕ → Point d → ℂ} (he : ∀ i, F i z * G i z = 1)
    (n : ℕ) (x : Space25) : T.complexBack G n z (T.complexFront F n z x) = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hg : G n z * F n z = 1 := (mul_comm _ _).trans (he n)
    simp only [complexBack,complexFront,ContinuousLinearMap.comp_apply,
      Mask25.clm_apply,Mask25.mul,hg,Mask25.one,ih]

theorem complexTop_bottom {G : ℕ → Point d → ℂ} (hu : Summable u)
    (h : ∀ n, ‖F n z - 1‖ ≤ u n) (g : ∀ n, ‖G n z - 1‖ ≤ u n)
    (he : ∀ i, F i z * G i z = 1) (x : Space25) :
    T.complexTop F z (T.complexBottom G z x) = x ∧ T.complexBottom G z (T.complexTop F z x) = x := by
  have hf := T.complexFront_lim hu h
  have hg := T.complexBack_lim hu g
  have h₁ := op26_tendsto hf (op26_tendsto hg (tendsto_const_nhds (x:=x)))
  have h₂ := op26_tendsto hg (op26_tendsto hf (tendsto_const_nhds (x:=x)))
  simp only [T.complexFront_back he] at h₁
  simp only [T.complexBack_front he] at h₂
  exact ⟨tendsto_nhds_unique h₁ tendsto_const_nhds,tendsto_nhds_unique h₂ tendsto_const_nhds⟩

end KAMDrift.MatrixNF.Train26

end
end

/- KAMLimit.HolRipple -/
section

/-! Freely varying ripple directions and masks. The bound below is valid
for arbitrary summable real amplitudes, without smallness at any fixed step. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
open scoped ContDiff
variable {d : ℕ}

def wavePhase26 (c : Fin d) (α : ℝ) (z : Point d) :=
  Complex.exp ((α : ℂ) * Complex.sin (z c) * Complex.I)

theorem wavePhase26_real (c : Fin d) (α : ℝ) (b : Frequency d) :
    wavePhase26 c α (lift b) = ((ripple25 c α).val (base25 b) : ℂ) := by
  simp only [wavePhase26,base25,lift,ripple25,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,
    Complex.ofReal_mul,Complex.ofReal_sin]

theorem wavePhase26_smooth (c : Fin d) (α : ℝ) :
    ContDiff ℂ ∞ (wavePhase26 c α) := by
  unfold wavePhase26
  fun_prop

theorem sine_strip26 {z : ℂ} {ρ : ℝ} (h : |z.im| < ρ) : ‖Complex.sin z‖ ≤ Real.exp ρ := by
  rw [Complex.sin,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_two]
  refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ((norm_sub_le _ _).trans ?_)
  rw [Complex.norm_exp,Complex.norm_exp,Complex.mul_I_re,Complex.mul_I_re,
    Complex.neg_im,neg_neg,mul_two]
  exact add_le_add (Real.exp_le_exp.mpr ((le_abs_self _).trans h.le))
    (Real.exp_le_exp.mpr ((neg_le_abs _).trans h.le))

theorem wavePhase26_bound (c : Fin d) {α S ρ : ℝ} {z : Point d} (ha : |α| ≤ S)
    (hz : z ∈ strip d ρ) :
    ‖wavePhase26 c α z - 1‖ ≤ |α| * Real.exp ρ * (Real.exp (S * Real.exp ρ) + 2) := by
  let w := (α : ℂ) * Complex.sin (z c) * Complex.I
  have hw : ‖w‖ ≤ |α| * Real.exp ρ := by
    unfold w
    rw [norm_mul,Complex.norm_I,mul_one,norm_mul,
      Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (sine_strip26 (hz c)) (abs_nonneg _)
  have hc : ‖w‖ ≤ S * Real.exp ρ :=
    hw.trans (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le)
  change ‖Complex.exp w - 1‖ ≤ _
  by_cases h : ‖w‖ ≤ 1
  · refine (Complex.norm_exp_sub_one_le h).trans ?_
    rw [mul_comm 2]
    exact mul_le_mul hw (le_add_of_nonneg_left (Real.exp_pos _).le) (by norm_num)
      (by positivity)
  have he := (Complex.norm_exp_le_exp_norm w).trans (Real.exp_le_exp.mpr hc)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  exact (add_le_add he (by norm_num : (1:ℝ) ≤ 2)).trans
    (le_mul_of_one_le_left (by positivity) ((le_of_not_ge h).trans hw))

theorem Train26.onStrip_ripple (T : Train26 d) (ρ : ℝ)
    (c : ℕ → Fin d) (a : ℕ → ℝ) (ha : Summable fun n => |a n|)
    (hp : ∀ n, (T.link n).phase = ripple25 (c n) (a n)) : T.OnStrip ρ := by
  let S := ∑' n, |a n|
  refine ⟨fun n => wavePhase26 (c n) (a n),_,
    (ha.mul_right (Real.exp ρ)).mul_right (Real.exp (S * Real.exp ρ) + 2),
    fun n => wavePhase26_smooth _ _,?_,?_⟩
  · intro n b
    rw [hp n]
    exact wavePhase26_real _ _ _
  intro n z hz
  exact wavePhase26_bound (c n) (ha.le_tsum n (fun _ _ => abs_nonneg _)) hz

end KAMDrift.MatrixNF

end
end

/- KAMLimit.HolBi -/
section

/-! Complex extension of both the frame and the exact inverse for
summable ripple layers. Their error budgets coincide, with at most a
single Cauchy loss for derivatives in all the external angles. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology KAMGeneral.Band KAMGeneral.Divisor
open scoped ContDiff
variable {d : ℕ}

def waveCost26 (a : ℕ → ℝ) (ρ : ℝ) (n : ℕ) :=
  |a n| * Real.exp ρ * (Real.exp ((∑' i, |a i|) * Real.exp ρ) + 2)

theorem waveCost26_sum {a : ℕ → ℝ} (ha : Summable fun n => |a n|) (ρ : ℝ) :
    Summable (waveCost26 a ρ) :=
  (ha.mul_right (Real.exp ρ)).mul_right (Real.exp ((∑' i, |a i|) * Real.exp ρ) + 2)

theorem wavePhase26_reciprocal (c : Fin d) (α : ℝ) (z : Point d) :
    wavePhase26 c α z * wavePhase26 c (-α) z = 1 := by
  rw [wavePhase26,wavePhase26,← Complex.exp_add,Complex.ofReal_neg,
    neg_mul,neg_mul,add_neg_cancel,Complex.exp_zero]

namespace Train26
variable (T : Train26 d)

structure JointStrip (F G : ℕ → Point d → ℂ) (u : ℕ → ℝ) (ρ : ℝ) : Prop where
  summable : Summable u
  direct : ContDiffOn ℂ ∞ (T.complexTop F) (strip d ρ)
  reverse : ContDiffOn ℂ ∞ (T.complexBottom G) (strip d ρ)
  slice : ∀ b, T.complexTop F (lift b) = T.top (base25 b) ∧
    T.complexBottom G (lift b) = T.bottom (base25 b)
  inverse : ∀ z ∈ strip d ρ, ∀ x, T.complexTop F z (T.complexBottom G z x) = x ∧
    T.complexBottom G z (T.complexTop F z x) = x
  size : ∀ z ∈ strip d ρ, ‖T.complexTop F z‖ ≤ Real.exp (∑' i, u i) ∧
    ‖T.complexBottom G z‖ ≤ Real.exp (∑' i, u i)
  tail : ∀ z ∈ strip d ρ, ∀ n, ‖T.complexFront F n z - T.complexTop F z‖ ≤ stripError u n ∧
    ‖T.complexBack G n z - T.complexBottom G z‖ ≤ stripError u n
  angular : ∀ σ : ℝ, 0 < σ → ∀ z ∈ strip d (ρ-σ), ∀ n,
    ‖fderiv ℂ (T.complexFront F n) z - fderiv ℂ (T.complexTop F) z‖ ≤ stripError u n / σ ∧
    ‖fderiv ℂ (T.complexBack G n) z - fderiv ℂ (T.complexBottom G) z‖ ≤ stripError u n / σ

theorem jointStrip_of_reciprocal {ρ : ℝ} (hr : 0 < ρ) {F G : ℕ → Point d → ℂ}
    {u : ℕ → ℝ} (hu : Summable u)
    (hf : ∀ n, ContDiff ℂ ∞ (F n)) (hg : ∀ n, ContDiff ℂ ∞ (G n))
    (he : ∀ n b, F n (lift b) = ((T.link n).phase.val (base25 b) : ℂ))
    (hinv : ∀ n z, z ∈ strip d ρ → F n z * G n z = 1)
    (h : ∀ n z, z ∈ strip d ρ → ‖F n z - 1‖ ≤ u n)
    (g : ∀ n z, z ∈ strip d ρ → ‖G n z - 1‖ ≤ u n) : T.JointStrip F G u ρ := by
  have H (z : Point d) (hz : z ∈ strip d ρ) :=
    T.complexTop_bottom hu (fun i => h i z hz) (fun i => g i z hz) (fun i => hinv i z hz)
  refine ⟨hu,T.complexTop_smooth hu hf h,T.complexBottom_smooth hu hg g,?_,H,?_,?_,?_⟩
  · intro b
    have hb : lift b ∈ strip d ρ := fun _ => by simpa [lift] using hr
    refine ⟨T.complexTop_real he b,ContinuousLinearMap.ext fun x => ?_⟩
    have e := (H _ hb x).1
    rw [T.complexTop_real he] at e
    exact (T.bottom_top _ _).symm.trans (congrArg (T.bottom _) e)
  · intro z hz
    exact ⟨T.complexTop_bound hu (fun i => h i z hz),
      T.complexBottom_bound hu (fun i => g i z hz)⟩
  · intro z hz n
    exact ⟨T.complexFront_tail hu (fun i => h i z hz) n,
      T.complexBack_tail hu (fun i => g i z hz) n⟩
  intro σ hσ z hz n
  exact ⟨T.complexFront_derivative_tail hu hf h hσ hz n,
    T.complexBack_derivative_tail hu hg g hσ hz n⟩

theorem ripple_bihol {ρ : ℝ} (hr : 0 < ρ) (c : ℕ → Fin d) (a : ℕ → ℝ)
    (ha : Summable fun n => |a n|) (hp : ∀ n, (T.link n).phase = ripple25 (c n) (a n)) :
    T.JointStrip (fun n => wavePhase26 (c n) (a n)) (fun n => wavePhase26 (c n) (-a n))
      (waveCost26 a ρ) ρ := by
  have hs (n : ℕ) : |a n| ≤ ∑' i, |a i| := ha.le_tsum n (fun _ _ => abs_nonneg _)
  refine T.jointStrip_of_reciprocal hr (waveCost26_sum ha ρ)
    (fun _ => wavePhase26_smooth _ _) (fun _ => wavePhase26_smooth _ _) ?_
    (fun _ _ _ => wavePhase26_reciprocal _ _ _) ?_ ?_
  · intro n b
    rw [hp n]
    exact wavePhase26_real _ _ _
  · exact fun n _ hz => wavePhase26_bound (c n) (hs n) hz
  intro n z hz
  have e : |-a n| ≤ ∑' i, |a i| := by rw [abs_neg]; exact hs n
  simpa only [abs_neg,waveCost26] using wavePhase26_bound (c n) e hz

end Train26
end KAMDrift.MatrixNF

end
end

/- KAMLimit.HolScale -/
section

/-! An entire scalar parameter multiplying an arbitrary absolutely summable
shape. Uniformity on each complex disk yields analytic dependence of the
full frame and its inverse in operator norm, for every fixed angle. -/
noncomputable section
namespace KAMDrift.MatrixNF
open Filter Topology Metric KAMGeneral.Band KAMGeneral.Divisor
open scoped ContDiff
variable {d : ℕ}

def scaleArg26 (d : ℕ) (w : ℂ) : Point d := fun _ => w

def scalePhase26 (p : Ang25 d) (c : Fin d) (a : ℝ) (z : Point d) :=
  Complex.exp (z c * (a : ℂ) * ((p c : ℂ).im : ℂ) * Complex.I)

theorem scalePhase26_real (p : Ang25 d) (c : Fin d) (a r : ℝ) :
    scalePhase26 p c a (scaleArg26 d r) = ((ripple25 c (r*a)).val p : ℂ) := by
  simp only [scalePhase26,scaleArg26,ripple25,Circle.coe_exp,Complex.ofReal_mul]

theorem scalePhase26_inv (p : Ang25 d) (c : Fin d) (a r : ℝ) :
    scalePhase26 p c (-a) (scaleArg26 d r) = ((((ripple25 c (r*a)).val p)⁻¹ : Circle) : ℂ) := by
  rw [scalePhase26_real,mul_neg]
  simp only [ripple25,neg_mul,Circle.exp_neg]

theorem scalePhase26_smooth (p : Ang25 d) (c : Fin d) (a : ℝ) :
    ContDiff ℂ ∞ (scalePhase26 p c a) := by
  unfold scalePhase26
  fun_prop

theorem scalePhase26_bound (p : Ang25 d) (c : Fin d) {a S R : ℝ} {w : ℂ}
    (ha : |a| ≤ S) (hw : w ∈ ball (0 : ℂ) R) :
    ‖scalePhase26 p c a (scaleArg26 d w) - 1‖ ≤ |a| * R * (Real.exp (S * R) + 2) := by
  let z := w * (a : ℂ) * ((p c : ℂ).im : ℂ) * Complex.I
  have hR := (mem_ball_zero_iff.mp hw).le
  have h₀ := (norm_nonneg _).trans hR
  have hz : ‖z‖ ≤ |a| * R := by
    unfold z
    rw [norm_mul,Complex.norm_I,mul_one,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_comm ‖w‖]
    exact (mul_le_of_le_one_right (by positivity) ((Complex.abs_im_le_norm _).trans
      (Circle.norm_coe (p c)).le)).trans (mul_le_mul_of_nonneg_left hR (abs_nonneg _))
  have hc := hz.trans (mul_le_mul_of_nonneg_right ha h₀)
  change ‖Complex.exp z - 1‖ ≤ _
  by_cases h : ‖z‖ ≤ 1
  · refine (Complex.norm_exp_sub_one_le h).trans ?_
    rw [mul_comm 2]
    exact mul_le_mul hz (le_add_of_nonneg_left (Real.exp_pos _).le) (by norm_num)
      (by positivity)
  have he := (Complex.norm_exp_le_exp_norm z).trans (Real.exp_le_exp.mpr hc)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  exact (add_le_add he (by norm_num : (1:ℝ) ≤ 2)).trans
    (le_mul_of_one_le_left (by positivity) ((le_of_not_ge h).trans hz))

namespace Train26

theorem entire_pair (T : Train26 d) (F G : ℕ → Point d → ℂ)
    (hf : ∀ n, ContDiff ℂ ∞ (F n)) (hg : ∀ n, ContDiff ℂ ∞ (G n))
    (hb : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n w, w ∈ ball (0 : ℂ) R →
      ‖F n (scaleArg26 d w) - 1‖ ≤ u n ∧ ‖G n (scaleArg26 d w) - 1‖ ≤ u n) :
    Differentiable ℂ (fun w => T.complexTop F (scaleArg26 d w)) ∧
      Differentiable ℂ (fun w => T.complexBottom G (scaleArg26 d w)) := by
  have hs : ContDiff ℂ ∞ (scaleArg26 d) := contDiff_pi.mpr fun _ => contDiff_id
  have h (v : ℂ) :
      DifferentiableAt ℂ (fun w => T.complexTop F (scaleArg26 d w)) v ∧
      DifferentiableAt ℂ (fun w => T.complexBottom G (scaleArg26 d w)) v := by
    let R := ‖v‖ + 1
    obtain ⟨u,hu,he⟩ := hb R
    have hv : v ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (lt_add_one _)
    have h₁ : TendstoUniformlyOn (fun n w => T.complexFront F n (scaleArg26 d w))
        (fun w => T.complexTop F (scaleArg26 d w)) atTop (ball (0 : ℂ) R) := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
      filter_upwards [(stripError_zero u).eventually (gt_mem_nhds hε)] with n hn w hw
      rw [dist_comm,dist_eq_norm]
      exact (T.complexFront_tail hu (fun i => (he i w hw).1) n).trans_lt hn
    have h₂ : TendstoUniformlyOn (fun n w => T.complexBack G n (scaleArg26 d w))
        (fun w => T.complexBottom G (scaleArg26 d w)) atTop (ball (0 : ℂ) R) := by
      refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
      filter_upwards [(stripError_zero u).eventually (gt_mem_nhds hε)] with n hn w hw
      rw [dist_comm,dist_eq_norm]
      exact (T.complexBack_tail hu (fun i => (he i w hw).2) n).trans_lt hn
    have ht := KAMGeneral.Ten.hol_limit isOpen_ball
      (fun n => ((T.complexFront_smooth hf n).comp hs).contDiffOn) h₁
    have hi := KAMGeneral.Ten.hol_limit isOpen_ball
      (fun n => ((T.complexBack_smooth hg n).comp hs).contDiffOn) h₂
    exact ⟨(ht.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hv),
      (hi.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hv)⟩
  exact ⟨fun w => (h w).1,fun w => (h w).2⟩

variable (T : ℝ → Train26 d) (c : ℕ → Fin d) (a : ℕ → ℝ)
  (ha : Summable fun n => |a n|) (hm : ∀ r n, ((T r).link n).mask = ((T 0).link n).mask)
  (hp : ∀ r n, ((T r).link n).phase = ripple25 (c n) (r * a n))

include ha hm hp in
theorem scaling_entire (p : Ang25 d) :
    ∃ A B : ℂ → Op26, Differentiable ℂ A ∧ Differentiable ℂ B ∧
      ∀ r : ℝ, A r = (T r).top p ∧ B r = (T r).bottom p := by
  let F n := scalePhase26 p (c n) (a n)
  let G n := scalePhase26 p (c n) (-a n)
  have hb (R : ℝ) : ∃ u : ℕ → ℝ, Summable u ∧ ∀ n w, w ∈ ball (0 : ℂ) R →
      ‖F n (scaleArg26 d w) - 1‖ ≤ u n ∧ ‖G n (scaleArg26 d w) - 1‖ ≤ u n := by
    let S := ∑' i, |a i|
    refine ⟨_,(ha.mul_right R).mul_right (Real.exp (S * R) + 2),fun n w hw => ?_⟩
    have hs : |a n| ≤ S := ha.le_tsum n (fun _ _ => abs_nonneg _)
    refine ⟨scalePhase26_bound p (c n) hs hw,?_⟩
    have hn : |-a n| ≤ S := by rw [abs_neg]; exact hs
    simpa only [abs_neg,G] using scalePhase26_bound p (c n) hn hw
  obtain ⟨ht,hi⟩ := (T 0).entire_pair F G (fun _ => scalePhase26_smooth _ _ _)
    (fun _ => scalePhase26_smooth _ _ _) hb
  refine ⟨_,_,ht,hi,fun r => ?_⟩
  have h₁ (n : ℕ) : (T 0).complexFront F n (scaleArg26 d r) = (T r).front p n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [complexFront,front,ih,hm r n,hp r n,F,scalePhase26_real]
  have h₂ (n : ℕ) : (T 0).complexBack G n (scaleArg26 d r) = (T r).back p n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [complexBack,back,ih,hm r n,hp r n,G,scalePhase26_inv]
  simp only [complexTop,complexBottom,h₁,h₂,top,bottom,and_self]

include ha hm hp in
theorem scaling_analytic (p : Ang25 d) (r : ℝ) :
    AnalyticAt ℝ (fun s => (T s).top p) r ∧ AnalyticAt ℝ (fun s => (T s).bottom p) r := by
  obtain ⟨A,B,hA,hB,h⟩ := scaling_entire T c a ha hm hp p
  have eA : (fun s => (T s).top p) = A ∘ Complex.ofRealCLM := funext fun s => (h s).1.symm
  have eB : (fun s => (T s).bottom p) = B ∘ Complex.ofRealCLM := funext fun s => (h s).2.symm
  rw [eA,eB]
  exact ⟨((hA.analyticAt _).restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt r),
    ((hB.analyticAt _).restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt r)⟩

end Train26
end KAMDrift.MatrixNF

end
end
