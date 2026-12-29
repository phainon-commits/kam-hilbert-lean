import Base32.Part05

/- KAMDrift.ConeSupport -/
section

/-! One-sided energy support. A divisor may be arbitrarily small outside
the support. Only the original forcing needs a gap condition. -/

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω : Frequency d} {ρ δ : ℝ} {z : Point d}
variable {a : ℕ → ℝ} {κ : ℝ} {F : MatrixData d}

/-- Every active entry is resonant or lies above a positive threshold. -/
def Forward (κ : ℝ) (ω : Frequency d) (a : ℕ → ℝ) (F : MatrixData d) : Prop :=
  ∀ k p, F k p ≠ 0 → energyGap ω a k p = 0 ∨ κ ≤ energyGap ω a k p

namespace Cone

def allowed (κ : ℝ) (ω : Frequency d) (a : ℕ → ℝ) (k : Mode d) (p : Pair) : Prop :=
  energyGap ω a k p = 0 ∨ κ ≤ energyGap ω a k p

def supported (κ : ℝ) (ω : Frequency d) (a : ℕ → ℝ) (f : W d) : Prop :=
  ∀ k p, f k p ≠ 0 → allowed κ ω a k p

theorem additive (ω : Frequency d) (a : ℕ → ℝ) (k l : Mode d) (i j n : ℕ) :
    energyGap ω a (k+l) (i,n) = energyGap ω a k (i,j) + energyGap ω a l (j,n) := by
  simp only [energyGap,diff,mode,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]
  ring

theorem compose (hk : 0 < κ) (k l : Mode d) (i j n : ℕ)
    (h : allowed κ ω a k (i,j)) (h' : allowed κ ω a l (j,n)) :
    allowed κ ω a (k+l) (i,n) := by
  unfold allowed
  rw [additive ω a k l i j n]
  rcases h with he | he <;> rcases h' with he' | he' <;> first | left; linarith | right; linarith

theorem mul_support (hk : 0 < κ) (hr : 0 ≤ ρ) {f b : W d} (h : supported κ ω a f)
    (h' : supported κ ω a b) : supported κ ω a (conv hr f b) :=
  conv_support hr (allowed κ ω a) (compose hk) h h'

def cut (κ : ℝ) (ω : Frequency d) (a : ℕ → ℝ) (k : Mode d) (p : Pair) : ℂ :=
  if κ ≤ energyGap ω a k p then quotient κ ω a k p else 0

theorem cut_bound (ω : Frequency d) (a : ℕ → ℝ) (hk : 0 < κ) (k : Mode d) (p : Pair) :
    ‖cut κ ω a k p‖ ≤ 1 := by
  unfold cut
  split
  · rename_i h
    have he := norm_solve hk (h.trans (le_abs_self _)) (κ : ℂ)
    simpa [quotient,Complex.norm_real,Real.norm_of_nonneg hk.le,hk.ne'] using he
  · simp

def scheme (ω : Frequency d) (a : ℕ → ℝ) (hr : 0 ≤ ρ) (hk : 0 < κ) : Scheme (W d) where
  mul := conv hr
  T := multiplier (cut κ ω a) (cut_bound ω a hk)
  P := multiplier (mask ω a) (mask_bound ω a)
  hm := conv_bound hr
  ht := transform_bound _ (cut_bound ω a hk)
  hp := transform_bound _ (mask_bound ω a)

theorem support_T (ω : Frequency d) (a : ℕ → ℝ) (hr : 0 ≤ ρ) (hk : 0 < κ) (b : W d) :
    supported κ ω a ((scheme ω a hr hk).T b) := by
  intro k p hn
  change cut κ ω a k p * b k p ≠ 0 at hn
  right
  by_contra h
  simp [cut,h] at hn

theorem support_P (ω : Frequency d) (a : ℕ → ℝ) (hr : 0 ≤ ρ) (hk : 0 < κ) (b : W d) :
    supported κ ω a ((scheme ω a hr hk).P b) := by
  intro k p hn
  change mask ω a k p * b k p ≠ 0 at hn
  left
  by_contra h
  simp [mask,h] at hn

theorem support_input (h : Forward κ ω a F) (hf : Wiener ρ F) :
    supported κ ω a ((κ : ℂ)⁻¹ • encode hf) := by
  intro k p hn
  apply h k p
  intro he
  apply hn
  change ((κ : ℂ)⁻¹ • ((stripWeight ρ k : ℂ) • F k)) p = 0
  simp only [lp.coeFn_smul,Pi.smul_apply,he,smul_zero]

/-- Support is automatic at the fixed point. The auxiliary Newton iterates
need not be restricted to a separate Banach subspace. -/
theorem support_fixed (hr : 0 ≤ ρ) (hk : 0 < κ) {f b : W d}
    (h : supported κ ω a f) (he : (scheme ω a hr hk).error f b = 0) :
    supported κ ω a b := by
  have hT := support_T ω a hr hk b
  have hP := support_P ω a hr hk b
  have hl := mul_support hk hr h hT
  have hm := mul_support hk hr hT hP
  intro k p hn
  by_contra hno
  have hz {v : W d} (hv : supported κ ω a v) : v k p = 0 :=
    Classical.byContradiction fun hy => hno (hv k p hy)
  have eq := congrArg (fun v : W d => v k p) (sub_eq_zero.mp he).symm
  apply hn
  refine eq.trans ?_
  change (f + conv hr f ((scheme ω a hr hk).T b) -
    conv hr ((scheme ω a hr hk).T b) ((scheme ω a hr hk).P b)) k p = 0
  simp only [lp.coeFn_sub,Pi.sub_apply,lp.coeFn_add,Pi.add_apply,hz h,hz hl,hz hm,
    add_zero,sub_zero]

end Cone
end KAMDrift

end
end

/- KAMDrift.Cone -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω : Frequency d} {ρ δ : ℝ} {z : Point d}
variable {a : ℕ → ℝ} {κ : ℝ} {F : MatrixData d}

namespace Cone

theorem projected (ω : Frequency d) (a : ℕ → ℝ) (hr : 0 ≤ ρ) (hk : 0 < κ) (b : W d) :
    Resonant ω a (raw ρ ((scheme ω a hr hk).P b)) := by
  intro k p hn
  simp only [scheme,raw_multiplier,mask,if_neg hn,zero_mul]

theorem symbol_cut (hk : 0 < κ) {k : Mode d} {p : Pair} (h : allowed κ ω a k p) :
    symbol (energyGap ω a k p) * cut κ ω a k p = (κ:ℂ) * (1 - mask ω a k p) := by
  rcases h with h0 | ht
  · simp [mask,h0,symbol]
  · have hn : energyGap ω a k p ≠ 0 := (hk.trans_le ht).ne'
    simp only [mask,if_neg hn,cut,if_pos ht,sub_zero,mul_one,quotient]
    exact symbol_solve hk (ht.trans (le_abs_self _)) (κ:ℂ)

theorem recover_energy (hr : 0 ≤ ρ) (hk : 0 < κ) {b : W d} (h : supported κ ω a b)
    (k : Mode d) (p : Pair) :
    symbol (energyGap ω a k p) * raw ρ ((scheme ω a hr hk).T b) k p =
      (κ : ℂ) * (raw ρ b k p - raw ρ ((scheme ω a hr hk).P b) k p) := by
  by_cases ht : b k p = 0
  · have he : raw ρ b k p = 0 := by
      simp only [raw,lp.coeFn_smul,Pi.smul_apply,ht,smul_zero]
    simp only [scheme,raw_multiplier,he,mul_zero,sub_zero]
  simp only [scheme,raw_multiplier,← mul_assoc,symbol_cut hk (h k p ht)]
  ring

theorem resolved (hr : 0 ≤ ρ) (hk : 0 < κ) {f b : W d}
    (he : (scheme ω a hr hk).error f b = 0) (hz : z ∈ strip d ρ) :
    let X := evalW hz ((scheme ω a hr hk).T b)
    let Z := evalW hz ((scheme ω a hr hk).P b)
    evalW hz b = evalW hz f + mm (evalW hz f) X - mm X Z := by
  have hu : ∀ x y : W d, evalW hz ((scheme ω a hr hk).mul x y) =
      mm (evalW hz x) (evalW hz y) := fun x y => conv_synth hr x y hz
  have hu' := congrArg (evalW hz) (sub_eq_zero.mp he).symm
  simp only [map_sub,map_add,hu] at hu'
  exact hu'

theorem reduced_balance (hr : 0 ≤ ρ) (hk : 0 < κ)
    {f b : W d} (hs : supported κ ω a f) (he : (scheme ω a hr hk).error f b = 0) (hd : 0 < δ) :
    let X := synth (raw ρ ((scheme ω a hr hk).T b))
    let N := physical κ ρ ((scheme ω a hr hk).P b)
    Covariant ω a X (rhs (physical κ ρ f) X N) (ρ-δ) := by
  let S := scheme ω a hr hk
  have hw := raw_wiener ρ (S.T b)
  refine ⟨fun _ hz => (hw.derivative hd hz).differentiableAt.differentiableWithinAt,?_⟩
  intro z hz p
  have h0 := mem_larger hz (sub_le_self _ hd.le)
  have eq := resolved hr hk he h0
  simp only [evalW_apply] at eq
  have eb := split_equation hw (raw_wiener ρ b) (raw_wiener ρ (S.P b))
    (recover_energy hr hk (support_fixed hr hk hs he)) hd hz p
  rw [eq] at eb
  refine eb.trans ?_
  simp only [rhs,physical,map_smul,smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    lp.coeFn_add,Pi.add_apply,lp.coeFn_sub,Pi.sub_apply,S]
  ring

theorem from_fixed_point (hr : 0 ≤ ρ) (hk : 0 < κ)
    {f b : W d} (hs : supported κ ω a f) (hf : ‖f‖ ≤ 1/32) (hb : ‖b‖ ≤ 4 * ‖f‖) (he : (scheme ω a hr hk).error f b = 0)
    (hd : 0 < δ) :
    Normalized ω a (physical κ ρ f) (synth (raw ρ ((scheme ω a hr hk).T b)))
      (physical κ ρ ((scheme ω a hr hk).P b)) (ρ-δ) (4*‖f‖) (κ*(4*‖f‖)) := by
  let S := scheme ω a hr hk
  have hX (z : Point d) (hz : z ∈ strip d (ρ-δ)) :
      ‖synth (raw ρ (S.T b)) z‖ ≤ 4*‖f‖ :=
    (eval_bound _ (mem_larger hz (sub_le_self _ hd.le))).trans ((S.ht b).trans hb)
  refine ⟨⟨reduced_balance hr hk hs he hd,synth_period_shift _,hX,
    fun z hz => invert_gauge ((hX z hz).trans (by linarith))⟩,
    cov_scaled (cov_zero (raw_wiener ρ (S.P b)) (projected ω a hr hk b) hd) κ,?_,?_⟩
  · intro z hz
    rw [physical,norm_smul,Complex.norm_real,Real.norm_of_nonneg hk.le]
    exact mul_le_mul_of_nonneg_left ((eval_bound _ (mem_larger hz (sub_le_self _ hd.le))).trans
      ((S.hp b).trans hb)) hk.le
  · intro z m
    simp only [physical,synth_period_shift]


end Cone

/-- Uniform reducibility on a one-sided energy support, even when the
other divisors have no uniform positive lower bound. -/
theorem forward_reduction (hr : 0 ≤ ρ) (h : Forward κ ω a F) (hk : 0 < κ)
    (hf : Wiener ρ F) (he : size ρ F ≤ κ/32) :
    ∃ X Z, ∀ δ : ℝ, 0 < δ →
      Normalized ω a (synth F) X Z (ρ-δ) (4*size ρ F/κ) (4*size ρ F) := by
  let f : W d := (κ : ℂ)⁻¹ • encode hf
  have hen : ‖f‖ = size ρ F/κ := by
    unfold f
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hk.le,norm_encode,inv_mul_eq_div]
  have hsmall : ‖f‖ ≤ 1/32 := by
    rw [hen,div_le_iff₀ hk]; linarith
  let S := Cone.scheme ω a hr hk
  obtain ⟨b,_,hb,hes⟩ := S.convergence f hsmall
  refine ⟨synth (raw ρ (S.T b)),physical κ ρ (S.P b),fun δ hd => ?_⟩
  have e := Cone.from_fixed_point hr hk (Cone.support_input h hf) hsmall hb hes hd
  have heq : physical κ ρ f = synth F := physical_encoded hk hf
  rw [heq,hen,← mul_div_assoc,show κ*(4 * size ρ F / κ) = 4 * size ρ F by field_simp] at e
  exact e

end KAMDrift

end
end

/- KAMDrift.Push -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ι : Type} {ω : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}

variable {a : ℕ → ℝ} {κ r : ℝ} {F : MatrixData d}
variable {X P G Z : Point d → HS}

variable {B : ℝ}

theorem forward_all_time (hr : 0 ≤ ρ) (h : Forward κ ω a F) (hk : 0 < κ)
    (hf : Wiener ρ F) (he : size ρ F ≤ κ/32) :
    ∃ X Z, ∀ δ : ℝ, 0 < δ →
      AllTime ω a (synth F) X Z (ρ-δ) (4*size ρ F/κ) (4*size ρ F) := by
  obtain ⟨X,Z,H⟩ := forward_reduction hr h hk hf he
  exact ⟨X,Z,fun δ hd => (H δ hd).global
    (fun _ hz => (hf.derivative hd hz).continuousAt.continuousWithinAt)
    (fun _ hz => hf.norm_synth (mem_larger hz (sub_le_self _ hd.le)))⟩

theorem Gauge_rotate (ω : Frequency d) (a : ℕ → ℝ) (X : Point d → HS) (z : Point d)
    (v : ℝ → V) :
    unperturb a (fun s => Gauge (X (path ω z s)) (v s)) =
      fun t => Gauge (moving ω a X z t) (unperturb a v t) := by
  funext t
  simp only [Gauge,unperturb,rotate_plus,moving,← rotate_mat,← rotateR_add,add_neg_cancel,rotateR_zero]

/-- Exact transformation of the dynamics. There is no source-domain
hypothesis: the interaction picture handles arbitrary Hilbert initial data. -/
theorem Change.push (H : Change ω a P X Z r B)
    (hp : ContinuousOn P (strip d r)) (hn : ContinuousOn Z (strip d r))
    (hz : z ∈ strip d r) {v : ℝ → V} (hv : IsTrajectory ω a Z z v) :
    IsTrajectory ω a P z (fun s => Gauge (X (path ω z s)) (v s)) := by
  let u := fun s => Gauge (X (path ω z s)) (v s)
  have hX := H.equation.1.continuousOn
  have hc : ContinuousOn (rhs P X Z) (strip d r) :=
    ((hp.add ((mm.continuous.comp_continuousOn hp).clm_apply hX)).sub hn).sub
      ((mm.continuous.comp_continuousOn hX).clm_apply hn)
  refine ⟨hv.1.add ((mv.continuous.comp
    (hX.comp_continuous (path_cont _ _) (path_mem hz ω))).clm_apply hv.1),?_⟩
  intro t
  apply unframe a (u := u) (v := fun s => mv (P (path ω z s)) (u s))
  change HasDerivAt (unperturb a u) (rotateR a (-t) (mv (P (path ω z t)) (u t))) t
  rw [pulled]
  unfold u
  rw [Gauge_rotate]
  have h1 := H.equation.derivative hz hc t
  rw [moving_rhs] at h1
  exact gauge_derivative (Z := fun _ : Point d => moving ω a Z z t) (z := z)
    h1 (hv.ode hn hz t)

end KAMDrift

end
end

/- KAMGeneral.TenHolLimit -/
section

/-! Local uniform limits of holomorphic smooth maps on Banach spaces. -/
noncomputable section
namespace KAMGeneral.Ten
open Filter Topology Metric
open scoped ContDiff
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set E} {x : E} {r B : ℝ} {ι : Type} [Nonempty ι] [SemilatticeSup ι]
    {f : ι → E → F} {g : E → F}

omit [CompleteSpace F] in
/-- Scalar Cauchy estimate on all unit lines, without finite dimensionality. -/
theorem hol_derivative_bound (ho : IsOpen U) (hd : DifferentiableOn ℂ g U)
    (hr : 0 < r) (hs : closedBall x r ⊆ U) (hB : 0 ≤ B) (hb : ∀ y ∈ U, ‖g y‖ ≤ B) :
    ‖fderiv ℂ g x‖ ≤ B / r := by
  have hf := (hd.differentiableAt (ho.mem_nhds (hs (mem_closedBall_self hr.le)))).hasFDerivAt
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hB hr.le) ?_
  intro v hv
  let a := fun t : ℂ => x + t • v
  have ha : HasDerivAt a v 0 := by
    simpa only [id_eq,one_smul] using!
      (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add x)
  have ha' : Differentiable ℂ a := by unfold a; fun_prop
  have hsub (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) r) : a t ∈ U := by
    apply hs
    simpa [a,mem_closedBall,dist_eq_norm,norm_smul,hv] using ht
  have hh := hd.comp ha'.differentiableOn (Set.mapsTo_preimage a U)
  rw [← (hf.comp_hasDerivAt_of_eq 0 ha (by simp [a])).deriv]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hh.diffContOnCl_ball (fun t ht => hsub t ht))
    (fun t ht => hb _ (hsub t (sphere_subset_closedBall ht)))

theorem hol_uniform_fderiv (ho : IsOpen U) (h : ∀ n, ContDiffOn ℂ ∞ (f n) U)
    (hc : TendstoUniformlyOn f g atTop U) (hr : 0 < r) (hs : ball x r ⊆ U) :
    (∀ y ∈ ball x (r/2), DifferentiableAt ℂ g y) ∧
    TendstoUniformlyOn (fun i => fderiv ℂ (f i)) (fderiv ℂ g) atTop (ball x (r/2)) := by
  let D := fun i => fderiv ℂ (f i)
  have sub : ball x (r/2) ⊆ U := (ball_subset_ball (half_le_self hr.le)).trans hs
  have hd (i : ι) := (h i).differentiableOn (by simp)
  have uc : UniformCauchySeqOn D atTop (ball x (r/2)) := by
    refine Metric.uniformCauchySeqOn_iff.mpr ?_
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hc.uniformCauchySeqOn (ε*r/4) (by positivity)
    refine ⟨N,fun i hi j hj y hy => ?_⟩
    have hm : closedBall y (r/2) ⊆ U := by
      intro z hz
      apply hs
      rw [mem_closedBall] at hz
      rw [mem_ball] at hy ⊢
      linarith [dist_triangle z y x]
    dsimp only [D]
    rw [dist_eq_norm,← fderiv_sub ((hd i).differentiableAt (ho.mem_nhds (sub hy)))
      ((hd j).differentiableAt (ho.mem_nhds (sub hy)))]
    refine (hol_derivative_bound ho ((hd i).sub (hd j)) (half_pos hr) hm
      (by positivity : 0 ≤ ε*r/4) ?_).trans_lt ?_
    · intro z hz
      rw [Pi.sub_apply,← dist_eq_norm]
      exact (hN i hi j hj z hz).le
    · rw [div_lt_iff₀ (half_pos hr)]
      linarith [mul_pos hε hr]
  let D' := fun y => limUnder atTop (fun i => D i y)
  have hv : TendstoUniformlyOn D D' atTop (ball x (r/2)) :=
    uc.tendstoUniformlyOn_of_tendsto (fun _ hy => (uc.cauchySeq hy).tendsto_limUnder)
  have hu (y : E) (hy : y ∈ ball x (r/2)) : HasFDerivAt g (D' y) y :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hv
      (fun i _ hz => ((hd i).differentiableAt (ho.mem_nhds (sub hz))).hasFDerivAt)
      (fun _ hz => hc.tendsto_at (sub hz)) hy
  exact ⟨fun y hy => (hu y hy).differentiableAt,
    hv.congr_right fun y hy => (hu y hy).fderiv.symm⟩

theorem hol_limit (ho : IsOpen U) (h : ∀ n, ContDiffOn ℂ ∞ (f n) U)
    (hc : TendstoUniformlyOn f g atTop U) : ContDiffOn ℂ ∞ g U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F U with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact hc.continuousOn (Eventually.frequently (.of_forall fun i => (h i).continuousOn))
  | succ n ih =>
    intro x hx
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x hx
    have sub : ball x (r/2) ⊆ U := (ball_subset_ball (half_le_self hr.le)).trans hs
    obtain ⟨hg,hu⟩ := hol_uniform_fderiv ho h hc hr hs
    have ha : ContDiffOn ℂ (↑(n+1:ℕ)) g (ball x (r/2)) := by
      rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
      refine ⟨fun y hy => (hg y hy).differentiableWithinAt,by simp,?_⟩
      exact ih isOpen_ball (fun i => ((h i).fderiv_of_isOpen ho (by simp)).mono sub) hu
    exact (ha.contDiffAt (ball_mem_nhds _ (half_pos hr))).contDiffWithinAt

end KAMGeneral.Ten


end
end

/- KAMDrift.GaugeProduct -/
section

/-! Ordered products of small, holomorphic Hilbert–Schmidt gauges. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {r : ℝ} {X : ℕ → Point d → HS} {B : ℕ → ℝ}

/-- The most recent coordinate change acts first. -/
def chain (X : ℕ → Point d → HS) : ℕ → Point d → V →L[ℂ] V
  | 0, _ => 1
  | m+1, z => chain X m z * (1 + mv (X m z))

theorem chain_zero (X : ℕ → Point d → HS) (z : Point d) : chain X 0 z = 1 := rfl

theorem chain_succ_apply (X : ℕ → Point d → HS) (m : ℕ) (z : Point d) (v : V) :
    chain X (m+1) z v = chain X m z (Gauge (X m z) v) := rfl

theorem chain_diff (hX : ∀ j, DifferentiableOn ℂ (X j) (strip d r)) (m : ℕ) :
    DifferentiableOn ℂ (chain X m) (strip d r) := by
  induction m with
  | zero => exact differentiableOn_const _
  | succ m ih =>
    have hd : DifferentiableOn ℂ (fun z => (1 : V →L[ℂ] V) + mv (X m z)) (strip d r) :=
      (differentiableOn_const _).add (mv.differentiable.comp_differentiableOn (hX m))
    exact ih.clm_comp hd

private theorem chain_step {m : ℕ} {z : Point d} (hb : ‖X m z‖ ≤ B m)
    (hc : ‖chain X m z‖ ≤ 2) : ‖chain X (m+1) z - chain X m z‖ ≤ 2 * B m := by
  rw [chain, mul_add, mul_one, add_sub_cancel_left]
  exact (norm_mul_le _ _).trans (mul_le_mul hc ((mv_norm_le _).trans hb)
    (norm_nonneg _) (by norm_num))

theorem chain_increments (hB : ∀ j z, z ∈ strip d r → ‖X j z‖ ≤ B j)
    (hs : Summable B) (hn : ∀ j, 0 ≤ B j) (he : ∑' j, B j ≤ 1/4)
    (m : ℕ) (z : Point d) (hz : z ∈ strip d r) :
    ‖chain X (m+1) z - chain X m z‖ ≤ 2 * B m := by
  have h1 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro v
    rw [one_apply_eq_self,one_mul]
  have bound (i : ℕ) (hi : ‖chain X i z - 1‖ ≤ 2 * ∑ j ∈ Finset.range i, B j) :
      ‖chain X i z‖ ≤ 2 := by
    have h := (hs.sum_le_tsum (Finset.range i) (fun j _ => hn j)).trans he
    linarith [norm_sub_norm_le (chain X i z) 1]
  refine chain_step (hB m z hz) (bound m ?_)
  induction m with
  | zero => simp [chain_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, add_comm _ (2 * B m)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (chain X m z) _).trans (add_le_add ?_ ih)
    exact chain_step (X := X) (B := B) (hB m z hz) (bound m ih)

private theorem sum_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {D : ℕ → Point d → E} (hd : ∀ j, DifferentiableOn ℂ (D j) (strip d r))
    (hs : Summable B) (hb : ∀ j z, z ∈ strip d r → ‖D j z‖ ≤ B j) :
    DifferentiableOn ℂ (fun z => ∑' j, D j z) (strip d r) := by
  intro z hz
  have ho := open_strip d r
  obtain ⟨a,ha,hu⟩ := Metric.isOpen_iff.mp ho z hz
  have hz' := Metric.mem_ball_self (x := z) (half_pos ha)
  have sub := (Metric.ball_subset_ball (x := z) (half_le_self ha.le)).trans hu
  have grad (j : ℕ) (x : Point d) (hx : x ∈ Metric.ball z (a/2)) :
      ‖fderiv ℂ (D j) x‖ ≤ B j / (a/2) := by
    refine KAMGeneral.Ten.hol_derivative_bound ho (hd j) (half_pos ha) ?_
      ((norm_nonneg _).trans (hb j z hz)) (hb j)
    intro w hw
    apply hu
    rw [Metric.mem_closedBall] at hw
    rw [Metric.mem_ball] at hx ⊢
    linarith [dist_triangle w x z]
  exact (hasFDerivAt_tsum_of_isPreconnected (f := D) (f' := fun j => fderiv ℂ (D j))
    (hs.div_const (a/2)) Metric.isOpen_ball (convex_ball z (a/2)).isPreconnected
    (fun j _ hx => ((hd j).differentiableAt (ho.mem_nhds (sub hx))).hasFDerivAt)
    grad hz' (Summable.of_norm_bounded hs (fun j => hb j z hz)) hz').differentiableAt.differentiableWithinAt

/-- Uniform convergence on the common strip, holomorphy, and quantitative
invertibility of the limiting change of coordinates. -/
theorem chain_limit (hX : ∀ j, DifferentiableOn ℂ (X j) (strip d r))
    (hB : ∀ j z, z ∈ strip d r → ‖X j z‖ ≤ B j)
    (hs : Summable B) (hn : ∀ j, 0 ≤ B j) (he : ∑' j, B j ≤ 1/4) :
    ∃ G : Point d → V →L[ℂ] V, TendstoUniformlyOn (chain X) G atTop (strip d r) ∧
      DifferentiableOn ℂ G (strip d r) ∧
      ∀ z ∈ strip d r, ‖G z - 1‖ ≤ 1/2 ∧
        ∃ Q : V →L[ℂ] V, ‖Q‖ ≤ 2 ∧ ∀ x, G z (Q x) = x := by
  let D := fun j z => chain X (j+1) z - chain X j z
  have hd (j : ℕ) : DifferentiableOn ℂ (D j) (strip d r) :=
    (chain_diff hX (j+1)).sub (chain_diff hX j)
  have hb (j : ℕ) (z : Point d) (hz : z ∈ strip d r) : ‖D j z‖ ≤ 2 * B j :=
    chain_increments hB hs hn he j z hz
  let G := fun z => (∑' j, D j z) + 1
  refine ⟨G, ?_, (sum_diff hd (hs.mul_left 2) hb).add (differentiableOn_const _), ?_⟩
  · have hu := tendstoUniformlyOn_tsum_nat (f := D) (hs.mul_left 2) hb
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with n h
    intro z hz
    have heq : (∑ j ∈ Finset.range n, D j z) + 1 = chain X n z := by
      unfold D
      rw [Finset.sum_range_sub (fun j => chain X j z), chain_zero, sub_add_cancel]
    unfold G
    rw [← heq, dist_add_right]
    exact h z hz
  · intro z hz
    have hG : ‖G z - 1‖ ≤ 1/2 := by
      unfold G
      rw [add_sub_cancel_right]
      refine (tsum_of_norm_bounded (hs.mul_left 2).hasSum (fun j => hb j z hz)).trans ?_
      rw [tsum_mul_left]
      linarith
    obtain ⟨Q,hq,hi⟩ := small_inverse (1-G z) (by rw [norm_sub_rev]; exact hG)
    refine ⟨hG,Q,hq,fun x => ?_⟩
    simpa only [sub_apply,one_apply_eq_self,sub_sub_cancel] using (hi x).2

end KAMDrift

end
end

/- KAMBridge.ProductBounds -/
section

/-! Dependence of the ordered limiting product on a parameter, with a
summable majorant controlling both the norm and the Lipschitz seminorm. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {r L q : ℝ} {X Y : ℕ → Point d → HS} {B : ℕ → ℝ}
variable {T U : Point d → V →L[ℂ] V}

private theorem product_close (hs : Summable B) (hn : ∀ j, 0 ≤ B j)
    (he : ∑' j, B j ≤ q/4) (hq : q ≤ 1)
    (hx : ∀ j z, z ∈ strip d r → ‖X j z‖ ≤ B j) (z : Point d) (hz : z ∈ strip d r)
    (m : ℕ) : ‖chain X m z - 1‖ ≤ q/2 := by
  have hc : ‖chain X m z - 1‖ ≤ 2 * ∑ j ∈ Finset.range m, B j := by
    induction m with
    | zero => simp [chain_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ,mul_add,add_comm _ (2 * B n)]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (chain X n z) _).trans
      exact add_le_add (chain_increments hx hs hn (by linarith) n z hz) ih
  linarith only [hc,(hs.sum_le_tsum (Finset.range m) (fun j _ => hn j)).trans he]

private theorem parameter_step {P Q : V →L[ℂ] V} {x y : HS} {b : ℝ}
    (hc : ‖P‖ ≤ 2) (hd : ‖P-Q‖ ≤ L) (hy : ‖y‖ ≤ b) (hl : ‖x-y‖ ≤ b*L) :
    ‖P * (1 + mv x) - Q * (1 + mv y)‖ ≤ ‖P-Q‖ + 4*L*b := by
  have h : P * (1 + mv x) - Q * (1 + mv y) =
      (P-Q) + (P * (mv x - mv y) + (P-Q) * mv y) := by
    rw [mul_add,mul_add,mul_one,mul_one,mul_sub,sub_mul]
    abel
  rw [h]
  apply (norm_add_le _ _).trans
  refine add_le_add le_rfl ((norm_add_le _ _).trans ?_)
  have h₁ : ‖P * (mv x - mv y)‖ ≤ 2 * (b*L) := by
    rw [← map_sub]
    exact (norm_mul_le _ _).trans (mul_le_mul hc ((mv_norm_le _).trans hl)
      (norm_nonneg _) zero_le_two)
  have h₂ : ‖(P-Q) * mv y‖ ≤ L * b :=
    (norm_mul_le _ _).trans (mul_le_mul hd ((mv_norm_le _).trans hy)
      (norm_nonneg _) ((norm_nonneg _).trans hd))
  linarith only [h₁,h₂,mul_nonneg ((norm_nonneg _).trans hd) ((norm_nonneg _).trans hy)]

/-- The same small parameter q controls closeness to identity and
Lipschitz dependence of the limiting product on its input family. -/
theorem product_bounds (hs : Summable B) (hn : ∀ j, 0 ≤ B j) (he : ∑' j, B j ≤ q/4)
    (hq : q ≤ 1) (hL : 0 ≤ L) (hx : ∀ j z, z ∈ strip d r → ‖X j z‖ ≤ B j)
    (hy : ∀ j z, z ∈ strip d r → ‖Y j z‖ ≤ B j)
    (hl : ∀ j z, z ∈ strip d r → ‖X j z - Y j z‖ ≤ B j * L)
    (ht : TendstoUniformlyOn (chain X) T atTop (strip d r))
    (hu : TendstoUniformlyOn (chain Y) U atTop (strip d r))
    (z : Point d) (hz : z ∈ strip d r) :
    ‖T z - 1‖ ≤ q/2 ∧ ‖T z - U z‖ ≤ q * L := by
  have hc := product_close hs hn he hq hx z hz
  refine ⟨le_of_tendsto ((ht.tendsto_at hz).sub_const 1).norm (Eventually.of_forall hc),?_⟩
  have h1 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro v
    rw [one_apply_eq_self,one_mul]
  have h2 (m : ℕ) : ‖chain X m z‖ ≤ 2 := by
    linarith only [norm_sub_norm_le (chain X m z) 1,h1,hc m,hq]
  have h3 (m : ℕ) : 4*L * (∑ j ∈ Finset.range m, B j) ≤ q*L := by
    have hsum := (hs.sum_le_tsum (Finset.range m) (fun j _ => hn j)).trans he
    linarith only [mul_le_mul_of_nonneg_left hsum hL]
  apply le_of_tendsto ((ht.tendsto_at hz).sub (hu.tendsto_at hz)).norm
  refine Eventually.of_forall fun m => le_trans ?_ (h3 m)
  change ‖chain X m z - chain Y m z‖ ≤ _
  induction m with
  | zero => simp [chain_zero]
  | succ m ih =>
    have hd : ‖chain X m z - chain Y m z‖ ≤ L :=
      (ih.trans (h3 m)).trans (mul_le_of_le_one_left hL hq)
    rw [chain,chain,Finset.sum_range_succ,mul_add (4*L)]
    exact (parameter_step (h2 m) hd (hy m z hz) (hl m z hz)).trans (add_le_add ih le_rfl)

end KAMDrift

end
end

/- KAMDrift.Forced -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ι : Type} {ω : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}

variable {a : ℕ → ℝ} {κ r : ℝ} {F : MatrixData d}
variable {X P G Z : Point d → HS}

variable {B : ℝ} {u v E : ℝ → V} {R : MatrixData d}

/-- Inhomogeneous equation in coordinates, without a generator-domain restriction. -/
structure Forced (ω : Frequency d) (a : ℕ → ℝ) (P : Point d → HS) (z : Point d)
    (u E : ℝ → V) : Prop where
  cont : Continuous u
  source : Continuous E
  deriv : ∀ t i, HasDerivAt (fun s => u s i)
    ((mv (P (path ω z t)) (u t) + E t) i - symbol (a i) * u t i) t

theorem Forced.ode (h : Forced ω a P z u E)
    (hp : ContinuousOn P (strip d r)) (hz : z ∈ strip d r) (t : ℝ) :
    HasDerivAt (unperturb a u)
      (mv (moving ω a P z t) (unperturb a u t) + unperturb a E t) t := by
  have hc : Continuous (fun s => mv (P (path ω z s)) (u s) + E s) :=
    ((mv.continuous.comp (hp.comp_continuous (path_cont ω z)
      (path_mem hz ω))).clm_apply h.cont).add h.source
  have he := movingFrame a hc h.deriv t
  rw [rotate_plus,pulled] at he
  exact he

theorem forced_gauge {A : ℝ → HS} {v : ℝ → V} {T C : HS} {w : V} {t : ℝ}
    (ha : HasDerivAt A (T + mm T (A t) - C - mm (A t) C) t)
    (hv : HasDerivAt v (mv C (v t) + w) t) :
    HasDerivAt (fun s => Gauge (A s) (v s)) (mv T (Gauge (A t) (v t)) + Gauge (A t) w) t := by
  let R := (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).comp (mv.restrictScalars ℝ)
  have hm := (R.hasFDerivAt.comp_hasDerivAt t ha).clm_apply hv
  have hh := hv.add hm
  change HasDerivAt (fun s => Gauge (A s) (v s))
    (mv C (v t) + w + (mv (T + mm T (A t) - C - mm (A t) C) (v t) +
      mv (A t) (mv C (v t) + w))) t at hh
  convert! hh using 1
  simp only [Gauge,map_sub,map_add,sub_apply,add_apply,mm_apply]
  abel

theorem Change.forced (H : Change ω a P X Z r B)
    (hp : ContinuousOn P (strip d r)) (hn : ContinuousOn Z (strip d r))
    (hz : z ∈ strip d r) (hv : Forced ω a Z z v E) :
    Forced ω a P z (fun s => Gauge (X (path ω z s)) (v s))
      (fun s => Gauge (X (path ω z s)) (E s)) := by
  let u := fun s => Gauge (X (path ω z s)) (v s)
  have hX := H.equation.1.continuousOn
  have hc : ContinuousOn (rhs P X Z) (strip d r) :=
    ((hp.add ((mm.continuous.comp_continuousOn hp).clm_apply hX)).sub hn).sub
      ((mm.continuous.comp_continuousOn hX).clm_apply hn)
  let e := fun s => Gauge (X (path ω z s)) (E s)
  have hc' := mv.continuous.comp (hX.comp_continuous (path_cont _ _) (path_mem hz ω))
  refine ⟨hv.cont.add (hc'.clm_apply hv.cont),hv.source.add (hc'.clm_apply hv.source),?_⟩
  intro t
  apply unframe a (u := u) (v := fun s => mv (P (path ω z s)) (u s) + e s)
  change HasDerivAt (unperturb a u) (rotateR a (-t) (mv (P (path ω z t)) (u t) + e t)) t
  rw [rotate_plus,pulled]
  change HasDerivAt (unperturb a u)
    (mv (moving ω a P z t) (unperturb a u t) + unperturb a e t) t
  unfold u e
  rw [Gauge_rotate,Gauge_rotate]
  have h1 := H.equation.derivative hz hc t
  rw [moving_rhs] at h1
  exact forced_gauge h1 (hv.ode hn hz t)

theorem Recentered.forced (h : Recentered ω a F R X r B)
    (hf : ContinuousOn (synth F) (strip d r)) (hr : ContinuousOn (synth R) (strip d r))
    (hz : z ∈ strip d r) (hv : Forced ω (retune a F) (synth R) z v E) :
    Forced ω a (synth F) z (fun s => Gauge (X (path ω z s)) (v s))
      (fun s => Gauge (X (path ω z s)) (E s)) := by
  apply h.1.forced hf (continuousOn_const.add hr) hz
  refine ⟨hv.cont,hv.source,fun t i => ?_⟩
  have he := hv.deriv t i
  have aux (x y : V) : (x+y) i = x i + y i := rfl
  simp only [aux] at he ⊢
  rw [add_sub_right_comm,h.2,← add_sub_right_comm]
  exact he

/-- Vanishing residuals and uniform convergence imply that the limit
solves the exact equation, including the unbounded diagonal part. -/
theorem forced_limit {q Eₙ : ℕ → ℝ → V} {M : ℝ}
    (hp : ContinuousOn P (strip d r)) (hb : ∀ y ∈ strip d r, ‖P y‖ ≤ M)
    (hz : z ∈ strip d r) (h : ∀ n, Forced ω a P z (q n) (Eₙ n))
    (hu : TendstoUniformly q u atTop) (he : TendstoUniformly Eₙ 0 atTop) :
    IsTrajectory ω a P z u := by
  let f := fun n => unperturb a (q n)
  let g := unperturb a u
  let D := fun t => mv (moving ω a P z t)
  have hM := (norm_nonneg _).trans (hb _ hz)
  have hv : TendstoUniformly (fun n t => D t (f n t) + unperturb a (Eₙ n) t)
      (fun t => D t (g t)) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have h0 : 0 < M+1 := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.mp hu (ε/(M+1)) (by positivity),
      Metric.tendstoUniformly_iff.mp he (ε/(M+1)) (by positivity)] with n hn hd t
    have h1 : dist (g t) (f n t) < ε/(M+1) := by
      simpa only [g,f,unperturb,rotateR_dist] using hn t
    have h2 : ‖unperturb a (Eₙ n) t‖ < ε/(M+1) := by
      simpa only [unperturb,norm_rotateR,Pi.zero_apply,dist_zero_left] using hd t
    have h3 : dist (D t (g t)) (D t (f n t)) ≤ M * (ε/(M+1)) := by
      rw [dist_eq_norm,← map_sub]
      apply (mv_bound _ _).trans
      rw [moving,norm_rotateR,← dist_eq_norm]
      exact mul_le_mul (hb _ (path_mem hz ω t)) h1.le dist_nonneg hM
    apply lt_of_le_of_lt (dist_triangle _ (D t (f n t)) _)
    rw [dist_comm (D t (f n t)),dist_eq_norm (D t (f n t) + _),add_sub_cancel_left]
    apply lt_of_lt_of_eq (add_lt_add_of_le_of_lt h3 h2)
    field_simp
  have hv' : ∀ t, Tendsto (fun n => f n t) atTop (𝓝 (g t)) := by
    intro t
    exact ((rotateR_continuous a).tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds (hu.tendsto_at t))
  refine ⟨hu.continuous (Eventually.of_forall fun n => (h n).cont).frequently,fun t => ?_⟩
  apply unframe a (u := u) (v := fun s => mv (P (path ω z s)) (u s))
  rw [pulled]
  exact hasDerivAt_of_tendstoUniformly (f := f) hv
    (Eventually.of_forall fun n => (h n).ode hp hz) hv' t


end KAMDrift

end
end

/- KAMDrift.ApproxMotion -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

/-- A free orbit for the limiting spectrum is an approximate trajectory
for a nearby perturbed problem. The defect is continuous in the Hilbert
norm even if the initial datum lies outside the domain of either generator. -/
theorem approximate_free {d : ℕ} {ω : Frequency d} {z : Point d} {r : ℝ}
    {a A : ℕ → ℝ} {P : Point d → HS} {e M : ℝ}
    (ha : ∀ i, |a i - A i| ≤ e) (hp : ContinuousOn P (strip d r))
    (hb : ∀ z ∈ strip d r, ‖P z‖ ≤ M) (hz : z ∈ strip d r) (w : V) :
    ∃ E : ℝ → V, Continuous E ∧ (∀ t, ‖E t‖ ≤ (e+M)*‖w‖) ∧
      ∀ t i, HasDerivAt (fun s => rotateR A s w i)
        ((mv (P (path ω z t)) (rotateR A t w) + E t) i -
          symbol (a i) * rotateR A t w i) t := by
  have he : 0 ≤ e := (abs_nonneg _).trans (ha 0)
  have h (i : ℕ) : ‖symbol (a i - A i) * w i‖ ≤ e * ‖w i‖ := by
    rw [norm_mul,norm_symbol]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  let y : V := ⟨fun i => symbol (a i - A i) * w i,mem_bound (x := w) he h⟩
  have hy : ‖y‖ ≤ e * ‖w‖ := norm_bound (x := w) (y := y) he h
  let T := fun t => mv (P (path ω z t)) (rotateR A t w)
  have hc : Continuous T :=
    (mv.continuous.comp (hp.comp_continuous (path_cont ω z) (path_mem hz ω))).clm_apply
      (rotateR_orbit_continuous A w)
  refine ⟨fun t => rotateR A t y - T t,(rotateR_orbit_continuous A y).sub hc,?_,?_⟩
  · intro t
    have ht : ‖T t‖ ≤ M * ‖w‖ := by
      refine (mv_bound _ _).trans ?_
      rw [norm_rotateR]
      exact mul_le_mul_of_nonneg_right (hb _ (path_mem hz ω t)) (norm_nonneg _)
    refine (norm_sub_le (rotateR A t y) (T t)).trans ?_
    rw [norm_rotateR,add_mul]
    exact add_le_add hy ht
  · intro t i
    have hid : rotateR A t y i = (symbol (a i) - symbol (A i)) * rotateR A t w i := by
      rw [rotateR_apply,rotateR_apply,show y i = symbol (a i - A i) * w i from rfl]
      simp only [symbol,Complex.ofReal_sub]
      ring
    change HasDerivAt _ ((T t + (rotateR A t y - T t)) i - _) t
    rw [show T t + (rotateR A t y - T t) = rotateR A t y from by abel,hid]
    convert! rotateR_coord A w i t using 1
    ring

end KAMDrift

end
end

/- KAMDrift.Chain -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ι : Type} {ω : Frequency d} {γ τ ρ σ δ : ℝ} {z : Point d}

variable {a : ℕ → ℝ} {κ r : ℝ} {F : MatrixData d}
variable {X P G Z : Point d → HS}

variable {p : ℕ → ℕ → ℝ} {U : ℕ → MatrixData d} {Y : ℕ → Point d → HS}
variable {B M e : ℕ → ℝ} {A : ℕ → ℝ}

/-- Adjacent equations are linked by the *same* residual, on a common strip. -/
structure Linked (ω : Frequency d) (p : ℕ → ℕ → ℝ) (U : ℕ → MatrixData d)
    (Y : ℕ → Point d → HS) (r : ℝ) (B : ℕ → ℝ) : Prop where
  regular : ∀ n, ContinuousOn (synth (U n)) (strip d r)
  step : ∀ n, Recentered ω (p n) (U n) (U (n+1)) (Y n) r (B n)
  next : ∀ n, p (n+1) = retune (p n) (U n)

theorem Linked.transport (h : Linked ω p U Y r B) (hz : z ∈ strip d r)
    (n : ℕ) {u E : ℝ → V} (hv : Forced ω (p n) (synth (U n)) z u E) :
    Forced ω (p 0) (synth (U 0)) z
      (fun t => chain Y n (path ω z t) (u t)) (fun t => chain Y n (path ω z t) (E t)) := by
  induction n generalizing u E with
  | zero => exact hv
  | succ n ih =>
    rw [h.next n] at hv
    exact ih ((h.step n).forced (h.regular n) (h.regular (n+1)) hz hv)

def limitingWave (ω : Frequency d) (A : ℕ → ℝ) (G : Point d → V →L[ℂ] V)
    (z : Point d) (w : V) (t : ℝ) := G (path ω z t) (rotateR A t w)

theorem op_wave_limit {G : Point d → V →L[ℂ] V}
    (hg : TendstoUniformlyOn (chain Y) G atTop (strip d r))
    (hz : z ∈ strip d r) (ω : Frequency d) (A : ℕ → ℝ) (w : V) :
    TendstoUniformly (fun n => limitingWave ω A (chain Y n) z w)
      (limitingWave ω A G z w) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg (ε/(‖w‖+1)) (by positivity)]
    with n hn t
  rw [limitingWave,limitingWave,dist_eq_norm,← sub_apply]
  apply lt_of_le_of_lt (ContinuousLinearMap.le_opNorm _ _)
  rw [norm_rotateR,← dist_eq_norm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    dist_nonneg) ((lt_div_iff₀ (by positivity : 0 < ‖w‖+1)).mp
      (hn _ (path_mem hz ω t)))

theorem Linked.limit (H : Linked ω p U Y r B)
    (hM : ∀ n y, y ∈ strip d r → ‖synth (U n) y‖ ≤ M n)
    (hA : ∀ n i, |p n i - A i| ≤ e n)
    (he : Tendsto e atTop (𝓝 0)) (hm : Tendsto M atTop (𝓝 0))
    {G : Point d → V →L[ℂ] V}
    (hg : TendstoUniformlyOn (chain Y) G atTop (strip d r))
    (hc : ∀ z ∈ strip d r, ‖G z - 1‖ ≤ 1/2)
    (hz : z ∈ strip d r) (w : V) :
    IsTrajectory ω (p 0) (synth (U 0)) z (limitingWave ω A G z w) := by
  choose E hE hd hder using fun n =>
    approximate_free (ω := ω) (hA n) (H.regular n) (hM n) hz w
  have hq (n : ℕ) : Forced ω (p n) (synth (U n)) z (fun t => rotateR A t w) (E n) :=
    ⟨rotateR_orbit_continuous _ _,hE n,hder n⟩
  apply forced_limit (H.regular 0) (hM 0) hz (fun n => H.transport hz n (hq n))
    (op_wave_limit hg hz ω A w)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have h0 : Tendsto (fun n => 2 * ((e n + M n) * ‖w‖)) atTop (𝓝 0) := by
    simpa using ((he.add hm).mul_const ‖w‖).const_mul 2
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hg (1/2) (by norm_num),
    h0.eventually (gt_mem_nhds hε)] with n hn hε' t
  have hy := path_mem hz ω t
  have hb : ‖chain Y n (path ω z t)‖ ≤ 2 := by
    have h1 : ‖(1 : V →L[ℂ] V)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
      intro v
      rw [one_apply_eq_self,one_mul]
    have h2 := hn _ hy
    rw [dist_comm,dist_eq_norm] at h2
    linarith [norm_le_norm_sub_add (chain Y n (path ω z t)) (G (path ω z t)),
      norm_le_norm_sub_add (G (path ω z t)) (1 : V →L[ℂ] V), hc _ hy]
  rw [Pi.zero_apply,dist_zero_left]
  exact lt_of_le_of_lt (((chain Y n _).le_opNorm _).trans
    (mul_le_mul hb (hd n t) (norm_nonneg _) zero_le_two)) hε'

/-- A periodic analytic linear conjugacy to a real diagonal, together
with a uniform all-time bound and uniqueness for arbitrary Hilbert data. -/
structure DiagonalFlow (ω : Frequency d) (a A : ℕ → ℝ) (P : Point d → HS)
    (G : Point d → V →L[ℂ] V) (r : ℝ) : Prop where
  hol : DifferentiableOn ℂ G (strip d r)
  periodic : ∀ z ∈ strip d r, ∀ m : Mode d,
    G (z + lift (fun j => 2*Real.pi*(m j : ℝ))) = G z
  close : ∀ z ∈ strip d r, ‖G z - 1‖ ≤ 1/2
  inverse : ∀ z ∈ strip d r, ∃ Q : V →L[ℂ] V, ‖Q‖ ≤ 2 ∧
    ∀ x, G z (Q x) = x ∧ Q (G z x) = x
  dynamics : ∀ z ∈ strip d r, ∀ x : V, ∃ w : V, ‖w‖ ≤ 2*‖x‖ ∧
    let u := limitingWave ω A G z w
    u 0 = x ∧ IsTrajectory ω a P z u ∧ (∀ t, ‖u t‖ ≤ 3 * ‖x‖) ∧
    ∀ v, IsTrajectory ω a P z v → v 0 = x → v = u

theorem op_close_inj {T : V →L[ℂ] V} (h : ‖T - 1‖ ≤ 1/2) : Function.Injective T := by
  intro v w he
  have hh := ((T-1).le_opNorm (v-w)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [sub_apply,map_sub,he,sub_self,one_apply_eq_self,
    zero_sub,norm_neg] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (v-w)]))


theorem Linked.reduce (H : Linked ω p U Y r B)
    (hM : ∀ n y, y ∈ strip d r → ‖synth (U n) y‖ ≤ M n)
    (hA : ∀ n i, |p n i - A i| ≤ e n)
    (he : Tendsto e atTop (𝓝 0)) (hm : Tendsto M atTop (𝓝 0))
    (hs : Summable B) (hn : ∀ j, 0 ≤ B j) (hB : ∑' j, B j ≤ 1/4) :
    ∃ G, TendstoUniformlyOn (chain Y) G atTop (strip d r) ∧
      DiagonalFlow ω (p 0) A (synth (U 0)) G r := by
  obtain ⟨G,hg,hreg,hc⟩ := chain_limit (X := Y) (r := r)
    (fun j => (H.step j).1.equation.1) (fun j => (H.step j).1.close) hs hn hB
  have hb (z) (hz : z ∈ strip d r) := (hc z hz).1
  refine ⟨G,hg,hreg,?_,hb,?_,?_⟩
  · intro z hz m
    let θ : Frequency d := fun j => 2*Real.pi*(m j : ℝ)
    have hh : z + lift θ ∈ strip d r := by
      simpa only [path,one_smul] using path_mem hz θ 1
    have hq (n : ℕ) : chain Y n (z + lift θ) = chain Y n z := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [chain,chain,ih,show Y n (z + lift θ) = Y n z from (H.step n).1.periodic z m]
    exact tendsto_nhds_unique (hg.tendsto_at hh)
      ((hg.tendsto_at hz).congr (fun n => (hq n).symm))
  · intro z hz
    obtain ⟨Q,hQ,hR⟩ := (hc z hz).2
    exact ⟨Q,hQ,fun x => ⟨hR x,op_close_inj (hb z hz) (hR (G z x))⟩⟩
  · intro z hz x
    obtain ⟨Q,hQ,hR⟩ := (hc z hz).2
    have hw := (Q.le_opNorm x).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
    have hu := H.limit hM hA he hm hg hb hz (Q x)
    have h0 : limitingWave ω A G z (Q x) 0 = x := by
      rw [limitingWave,path_zero,rotateR_zero,hR]
    refine ⟨Q x,hw,h0,hu,?_,fun v hv h => hv.unique hu (H.regular 0) (hM 0) hz
      (h.trans h0.symm)⟩
    intro t
    let f := G (path ω z t)
    let y := rotateR A t (Q x)
    have hh := ((f-1).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (hb _ (path_mem hz ω t)) (norm_nonneg _))
    rw [sub_apply,one_apply_eq_self] at hh
    have hy : ‖y‖ ≤ 2 * ‖x‖ := by rw [show y = rotateR A t (Q x) from rfl,norm_rotateR]; exact hw
    change ‖f y‖ ≤ 3*‖x‖
    linarith [norm_le_norm_sub_add (f y) y]


end KAMDrift

end
end

/- KAMBridge.Transport -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {γ τ ρ σ δ r N M K : ℝ}
variable {a b : ℕ → ℝ} {F X R G Y S : MatrixData d}

variable {q : ℝ} {Ω : Set (Frequency d)} {f : Frequency d → MatrixData d}
namespace Plan
variable (P : Plan γ τ ρ r q)


theorem factor_nonneg (j : ℕ) : 0 ≤ P.factor j :=
  (mul_pos (P.cost_pos j) (P.cap_pos j)).le

theorem factors : Summable P.factor ∧ (∑' j, P.factor j) ≤ q/4 := by
  have h := (summable_geometric_two.mul_left (1/8:ℝ)).mul_left q
  have hs := h.of_nonneg_of_le P.factor_nonneg P.bound
  refine ⟨hs,(hs.tsum_le_tsum P.bound h).trans_eq ?_⟩
  rw [tsum_mul_left,tsum_mul_left,tsum_geometric_two]
  ring

variable {P}
variable (hg : 0 < γ) (hu : γ ≤ 1) (ht : 0 < τ) (hq : q ≤ 1)
variable (H : ∀ j, P.stage Ω f j)
include hg hu ht H in
theorem near_kept (x : P.kept Ω f) (j : ℕ) : Near (retuned (P.data f) j x.val) :=
  ((updates hg hu ht H).regular j).near _ (P.kept_at x.property)

def gaugeSeq (x : P.kept Ω f) (j : ℕ) : Point d → HS :=
  bandResponse (x.property.2 j).band
    ((near_kept hg hu ht H x j).separated (gap_range hg hu j).2)
    (gap_range hg hu j).1 (P.data f j x.val)

include hg hu ht hq H in
theorem exact_link (x : P.kept Ω f) :
    Linked x.val (fun j => retuned (P.data f) j x.val)
      (fun j => P.data f j x.val) (gaugeSeq hg hu ht H x) r P.factor := by
  constructor
  · intro j y hy
    have hf := (H j).analytic _ (P.kept_at x.property)
    exact (hf.derivative (sub_pos.mpr (P.room j))
      (show y ∈ strip d (P.width j - (P.width j-r)) by rwa [sub_sub_cancel])).continuousAt.continuousWithinAt
  · intro j
    have h := stage_out hg hu ht hq (H j) ((updates hg hu ht H).regular j)
      (P.kept_at x.property)
    exact h.change (x.property.2 j) (near_kept hg hu ht H x j)
      (gap_range hg hu j).1 (gap_range hg hu j).2
  · intro j
    rw [retuned]


include hg hu ht H in
theorem gauge_lip (x y : P.kept Ω f) (j : ℕ) (z : Point d) (hz : z ∈ strip d r) :
    ‖gaugeSeq hg hu ht H x j z - gaugeSeq hg hu ht H y j z‖ ≤
      P.factor j * ‖x.val-y.val‖ := by
  have g := gap_range hg hu j
  have hx := P.kept_at (j := j) x.property
  have hy := P.kept_at (j := j) y.property
  have ha := (updates hg hu ht H).regular j
  have hf := (H j).analytic _ hx
  have he := (H j).analytic _ hy
  have h1 := (band_wiener (x.property.2 j).band
    ((ha.near _ hx).separated g.2) g.1 ht (P.loss_pos j) hf).1
  have h2 := (band_wiener (y.property.2 j).band
    ((ha.near _ hy).separated g.2) g.1 ht (P.loss_pos j) he).1
  have hz' := mem_larger hz
    (show r ≤ P.width j - P.lossAt j by rw [← P.next]; exact (P.room _).le)
  unfold gaugeSeq bandResponse
  rw [← h1.synth_sub h2 hz']
  exact ((h1.sub h2).norm_synth hz').trans
    (band_response_lip (x.property.2 j) (y.property.2 j) (ha.near _ hx) (ha.near _ hy)
      g.1 g.2 ht (P.loss_pos j) (ha.slow _ hx _ hy) hf he ((H j).bound _ hy)
      ((H j).lip _ hx _ hy) (P.budget j))

def squares (i : ℕ) := ((i:ℝ)+1)^2

variable {A : Frequency d → ℕ → ℝ}

include hg hu ht hq H in
theorem diagonal_at (hA : SpectralLimit (P.kept Ω f) τ (γ/2) (dyadicDrift γ τ)
    (retuned (P.data f)) A) (x : P.kept Ω f) :
    ∃ T, TendstoUniformlyOn (chain (gaugeSeq hg hu ht H x)) T atTop (strip d r) ∧
      DiagonalFlow x.val squares (A x.val) (synth (f x.val)) T r := by
  have hM (j y) (hy : y ∈ strip d r) :
      ‖synth (P.data f j x.val) y‖ ≤ dyadicDrift γ τ j :=
    (((H j).analytic x.val (P.kept_at x.property)).norm_synth
      (mem_larger hy (P.room j).le)).trans
        (((H j).bound x.val (P.kept_at x.property)).trans (P.fits j))
  have he : Tendsto (fun j => ∑' k, dyadicDrift γ τ (j+k)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using tendsto_sum_nat_add (dyadicDrift γ τ)
  have hc : (∑' j, P.factor j) ≤ 1/4 := P.factors.2.trans (by linarith)
  have H' := (exact_link hg hu ht hq H x).reduce hM (hA.2 _ x.property).2.2 he
    (dyadic_summable hg ht.le).tendsto_atTop_zero P.factors.1 P.factor_nonneg hc
  simp only [retuned] at H'
  exact H'



include hg hu ht hq H in
theorem diagonal_family (hA : SpectralLimit (P.kept Ω f) τ (γ/2) (dyadicDrift γ τ)
    (retuned (P.data f)) A) :
    ∃ T : P.kept Ω f → Point d → V →L[ℂ] V,
      (∀ x, DiagonalFlow x.val squares (A x.val) (synth (f x.val)) (T x) r) ∧
      ∀ x y z, z ∈ strip d r → ‖T x z - 1‖ ≤ q/2 ∧
        ‖T x z - T y z‖ ≤ q * ‖x.val - y.val‖ := by
  choose T conv flow using diagonal_at hg hu ht hq H hA
  refine ⟨T,flow,?_⟩
  intro x y z hz
  have hb (w : P.kept Ω f) (j : ℕ) :=
    ((exact_link hg hu ht hq H w).step j).1.close
  exact product_bounds P.factors.1 P.factor_nonneg P.factors.2 hq (norm_nonneg _)
    (hb x) (hb y) (gauge_lip hg hu ht H x y) (conv x) (conv y) z hz


end Plan
end KAMDrift

end
end

/- KAMUnit.Cayley -/
section

/-! Differentiation of an implicit Cayley change for an unbounded real diagonal.
The quotient equation is solved in the interaction picture, so the unbounded
generator is never multiplied as a bounded operator on Hilbert space. -/

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

/-- Differentiate the right-sided identity for the increment of a Cayley
transform. The bilinear term is evaluated at the moving left endpoint and
the inverse at the fixed right endpoint. -/
private theorem cayley_curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {mm : E →L[ℂ] E →L[ℂ] E}
    (mm_bound : ∀ x y, ‖mm x y‖ ≤ ‖x‖ * ‖y‖) {f u : ℝ → E} {g : E}
    (hf : HasDerivAt f g 0) (hu : Continuous u)
    (he : ∀ t, u t = f t + mm (u t) ((2:ℂ)⁻¹ • f t)) (hs : ‖f 0‖ ≤ 1/4) :
    HasDerivAt u (deriv u 0) 0 ∧
    deriv u 0 = g + mm (deriv u 0) ((2:ℂ)⁻¹ • f 0) + mm (u 0) ((2:ℂ)⁻¹ • g) := by
  let A : E →L[ℂ] E := mm.flip ((2:ℂ)⁻¹ • f 0)
  let B (s : ℝ) : E →L[ℂ] E := (2:ℂ)⁻¹ • mm (u s)
  have ha : ‖A‖ ≤ 1/2 := by
    refine A.opNorm_le_bound (by norm_num) fun x => ?_
    apply (mm_bound _ _).trans
    rw [norm_smul,norm_inv,Complex.norm_ofNat,mul_comm ‖x‖]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  obtain ⟨Q,_,hQ⟩ := small_inverse A ha
  have eq (s : ℝ) : u s - u 0 - A (u s - u 0) = f s - f 0 + B s (f s - f 0) := by
    have h (t : ℝ) : u t - mm (u t) ((2:ℂ)⁻¹ • f t) = f t :=
      sub_eq_iff_eq_add.mpr (he t)
    have h0 := h 0
    have hh := h s
    simp only [A, B, map_sub, ContinuousLinearMap.flip_apply, smul_apply,
      map_smul] at h0 hh ⊢
    linear_combination (norm := abel) hh - h0
  have eq' (s : ℝ) : slope u 0 s = Q (slope f 0 s + B s (slope f 0 s)) := by
    rw [slope_def_module,slope_def_module,(B s).map_smul_of_tower,← smul_add,← eq,
      Q.map_smul_of_tower,(hQ _).1]
  have hL : Continuous (fun p : ℝ × E => Q (p.2 + B p.1 p.2)) := by
    have hB : Continuous B := (continuous_const (y := (2:ℂ)⁻¹)).smul (mm.continuous.comp hu)
    exact Q.continuous.comp (continuous_snd.add ((hB.comp continuous_fst).clm_apply continuous_snd))
  have hd : HasDerivAt u (Q (g + B 0 g)) 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    rw [show slope u 0 = fun s => Q (slope f 0 s + B s (slope f 0 s)) from funext eq']
    have hid : Tendsto (fun x : ℝ => x) (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hfg : Tendsto (fun s => (s, slope f 0 s)) (𝓝[≠] (0:ℝ)) (𝓝 (0,g)) :=
      hid.prodMk_nhds (hasDerivAt_iff_tendsto_slope.mp hf)
    exact (hL.tendsto (0,g)).comp hfg
  rw [hd.deriv]
  refine ⟨hd,?_⟩
  have h := sub_eq_iff_eq_add.mp (hQ (g + B 0 g)).2
  rw [map_smul (mm (u 0)),add_right_comm g]
  exact h

private theorem rotate_half (p : Pair → ℝ) (t : ℝ) (x : HS) :
    rotateR p t ((2:ℂ)⁻¹ • x) = (2:ℂ)⁻¹ • rotateR p t x := by
  apply lp.ext
  funext i
  simp only [rotateR_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  ring

variable {d : ℕ} {ω : Frequency d} {a : ℕ → ℝ} {r : ℝ}
variable {X H G : Point d → HS}

private theorem zero_moving (ω : Frequency d) (a : ℕ → ℝ) (X : Point d → HS) (z : Point d) :
    moving ω a X z 0 = X z := by rw [moving,path_zero,neg_zero,rotateR_zero]

/-- The derivation along the angular flow, corrected by the diagonal
commutator, obeys the implicit Cayley differentiation rule. -/
theorem cayley_covariant (hX : Covariant ω a X G r) (hg : ContinuousOn G (strip d r))
    (hh : DifferentiableOn ℂ H (strip d r))
    (he : ∀ z ∈ strip d r, H z = X z + mm (H z) ((2:ℂ)⁻¹ • X z))
    (hs : ∀ z ∈ strip d r, ‖X z‖ ≤ 1/4) :
    ∃ D : Point d → HS, Covariant ω a H D r ∧ ∀ z ∈ strip d r,
      D z = G z + mm (D z) ((2:ℂ)⁻¹ • X z) + mm (H z) ((2:ℂ)⁻¹ • G z) := by
  let D (z : Point d) := deriv (moving ω a H z) 0
  have hc (z : Point d) (hz : z ∈ strip d r) :
      HasDerivAt (moving ω a H z) (D z) 0 ∧
      D z = G z + mm (D z) ((2:ℂ)⁻¹ • X z) + mm (H z) ((2:ℂ)⁻¹ • G z) := by
    have hx := hX.derivative hz hg 0
    have h0 : ‖moving ω a X z 0‖ ≤ 1/4 := by rw [zero_moving]; exact hs _ hz
    have hw (s : ℝ) : moving ω a H z s = moving ω a X z s +
        mm (moving ω a H z s) ((2:ℂ)⁻¹ • moving ω a X z s) := by
      unfold moving
      nth_rw 1 [he _ (path_mem hz ω s)]
      rw [rotate_plus,rotate_mm,rotate_half]
    simpa only [D,zero_moving] using!
      cayley_curve mm_bound hx (moving_cont hh.continuousOn hz) hw h0
  refine ⟨D, ⟨hh,?_⟩,fun z hz => (hc z hz).2⟩
  intro z hz i
  have hw : HasDerivAt (fun s => rotateR (diff a) (-s) (H (path ω z s)))
      (rotateR (diff a) (-0) (D (path ω z 0))) 0 := by
    rw [path_zero,neg_zero,rotateR_zero]
    exact (hc z hz).1
  have hi := unframe (diff a) (u := fun s => H (path ω z s))
    (v := fun s => D (path ω z s)) hw i
  have hd := (hh.differentiableAt ((open_strip d r).mem_nhds hz)).hasFDerivAt
  have hp : HasDerivAt (path ω z) (lift ω) 0 := path_deriv ω z 0
  have hd' : HasFDerivAt H (fderiv ℂ H z) (path ω z 0) := by rw [path_zero]; exact hd
  have ho := (hd'.restrictScalars ℝ).comp_hasDerivAt 0 hp
  have hv := ((atSite i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ho
  have hq := hv.unique hi
  rw [path_zero] at hq
  exact eq_sub_iff_add_eq.mp hq

end KAMDrift

end
end

/- KAMUnit.Record -/
section

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {γ τ ρ σ δ r N M K b L t : ℝ}
variable {a a' : ℕ → ℝ} {F X R G Y S : MatrixData d}

namespace Cay
variable {p c x y u v w p' c' x' y' u' v' w' : W d}

theorem gauge_period (r : ℝ) (X : MatrixData d) (z : Point d) (m : Mode d) :
    gauge r X (z + lift (fun j => 2*Real.pi*(m j : ℝ))) = gauge r X z := by
  unfold gauge
  split
  · exact synth_period_shift _ z m
  · rfl

structure Accepted (γ τ ρ σ r N K M : ℝ) (ω : Frequency d) (a : ℕ → ℝ)
    (F R : MatrixData d) : Prop where
  output : Wiener (ρ-σ) R
  bound : size (ρ-σ) R ≤ envelope σ N K M
  coarse : size (ρ-σ) R ≤ 4*M
  control : ∀ (h : UpTo γ τ N ω a) (ha : Near a) (hg : 0 < γ) (hu : γ ≤ 2),
    Correction (ρ-σ) N a F (bandInverse h.band (ha.separated hu) hg F) R
  change : ∀ (h : UpTo γ τ N ω a) (ha : Near a) (hg : 0 < γ) (hu : γ ≤ 2),
    Recentered ω a F R (gauge (ρ-σ) (bandInverse h.band (ha.separated hu) hg F)) r (4*(K*M))

theorem accept (h : UpTo γ τ N ω a) (ha : Near a) (hg : 0 < γ) (hu : γ ≤ 2)
    (ht : 0 < τ) (hn : 0 ≤ N) (hs : 0 < σ) (hr : 0 < r) (hw : r < ρ-σ)
    (hf : Wiener ρ F) (hi : Anti F) (hM : size ρ F ≤ M)
    (hk : price γ τ σ + diffPrice γ τ σ 1 1 ≤ K) (hb : K*M ≤ 1/4) :
    ∃ R, Accepted γ τ ρ σ r N K M ω a F R := by
  have hp := ha.separated hu
  have hd : 0 < ρ-σ-r := sub_pos.mpr hw
  let X := bandInverse h.band hp hg F
  have hsol : RealSolution ω (diff a) (cut N F) (synth X) r
      (price γ τ σ * size ρ F) (loss 1 (ρ-σ-r) * (price γ τ σ * size ρ F)) := by
    have ht' := solve_cut h.band hp hg hn ht hs hd hf
    rw [sub_sub_cancel] at ht'
    exact ht'
  have hm := (nonneg_size _ _).trans hM
  have hk' := price_dominated hg ht hs hk
  have hK := (price_pos hg ht hs).le.trans hk'
  have hcost := mul_le_mul hk' hM (nonneg_size _ _) hK
  have hlow := sub_le_self ρ hs.le
  have hX := band_wiener h.band hp hg ht hs hf
  have htail := (cut_remainder N hs hf).trans (mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le)
  obtain ⟨R,hR,hh⟩ := Correction.obtain (hr.le.trans hw.le) (hf.restrict hlow) hX.1
    ((size_restrict_le hf hlow).trans hM) (hX.2.trans hcost) hb htail a
  have hz (z) (h : z ∈ strip d r) := (hsol.bound z h).trans hcost
  have gs := gauge_spec (hr.le.trans hw.le) hX.1 (hX.2.trans (hcost.trans hb))
  have he (z) (hy : z ∈ strip d r) := gs.2 z (mem_larger hy hw.le)
  have hs' (z) (hy : z ∈ strip d r) := (hz z hy).trans hb
  have hb' (z) (hy : z ∈ strip d r) := gauge_bound (he z hy) (hs' z hy)
  let G := fun z => synth (cut N F) z - block (diff a) F
  have hc : Covariant ω a (synth X) G r := by
    refine ⟨hsol.hol,fun z hy i => ?_⟩
    have ho := hsol.equation z hy i
    rw [cut_block hn] at ho
    exact ho
  have hc' : ContinuousOn G (strip d r) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    intro z hy
    exact ((cut_wiener N hf).1.derivative (by linarith : 0 < ρ-r)
      (show z ∈ strip d (ρ-(ρ-r)) by rwa [sub_sub_cancel])).continuousAt.continuousWithinAt
  obtain ⟨D,hD,hde⟩ := cayley_covariant hc hc' (gs.1 r hr hw) he hs'
  refine ⟨R,hR.output,hh.trans ?_,hh.trans ?_,fun _ _ _ _ => hR,fun _ _ _ _ =>
    ⟨⟨⟨hD.1,?_⟩,gauge_period _ _,fun z hy => (hb' z hy).trans ?_,
    fun z hy => invert_gauge ((hb' z hy).trans ?_)⟩,
    fun z => retune_output ha hi.diag (synth R z)⟩⟩
  · unfold envelope
    nlinarith [mul_nonneg hK (sq_nonneg M)]
  · have h0 : Real.exp (-σ*N) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_right h0 hm,mul_le_mul_of_nonneg_left hb hm]
  · intro z hy i
    rw [hD.2 z hy i,algebra _ _ _ _ _ _ _ (hs' z hy) (he z hy) (hde z hy)
      (hR.identity (mem_larger hy hw.le))]
    rfl
  · linarith [hz z hy,norm_nonneg (synth X z)]
  · linarith [hs' z hy]

end Cay
end KAMDrift

end
end

/- KAMGeneral.ExponentialDecay -/
section

/-! Exponential decay on an open strip by interior translations
and a one-sided limit. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor UnitAddTorus Filter
open scoped Topology
variable {d : ℕ} {ρ M : ℝ} {F : Point d → ℂ}

def polarity (k : Mode d) : Frequency d :=
  fun j => if 0 ≤ (k j : ℝ) then 1 else -1

theorem mode_polarity (k : Mode d) : mode k (polarity k) = length₁ k := by
  unfold mode length₁
  refine Finset.sum_congr rfl ?_
  intro j _
  unfold polarity
  split
  · next h => rw [mul_one, abs_of_nonneg h]
  · next h => rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]

theorem move_inside {r : ℝ} (hr : 0 ≤ r) (hr' : r < ρ) (k : Mode d) :
    (-(r : ℂ) * Complex.I) • lift (polarity k) ∈ strip d ρ := by
  intro j
  simp only [Pi.smul_apply, smul_eq_mul, lift, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, Complex.neg_im, Complex.neg_re, Complex.I_re, Complex.I_im,
    mul_zero, add_zero, zero_add, mul_one]
  rw [abs_mul, abs_neg, abs_of_nonneg hr]
  unfold polarity
  split <;> simpa using hr'

theorem growth (r : ℝ) (k : Mode d) :
    plane k ((-(r : ℂ) * Complex.I) • lift (polarity k)) =
      Complex.exp ((r * length₁ k : ℝ) : ℂ) := by
  rw [plane, map_smul, phase_lift, mode_polarity, symbol, smul_eq_mul, Complex.ofReal_mul]
  congr 1
  rw [show -(r : ℂ) * Complex.I * (Complex.I * (length₁ k : ℂ)) =
    -(r : ℂ) * (Complex.I * Complex.I) * (length₁ k : ℂ) by ring,
    Complex.I_mul_I, mul_neg_one, neg_neg]

theorem Regular.exp_decay (h : Regular ρ F) (hρ : 0 < ρ)
    (hb : ∀ z ∈ strip d ρ, ‖F z‖ ≤ M) (k : Mode d) :
    ‖modes F k‖ ≤ M * Real.exp (-ρ * length₁ k) := by
  have hlim : Tendsto (fun r => Real.exp (r * length₁ k) * ‖modes F k‖)
      (𝓝[<] ρ) (𝓝 (Real.exp (ρ * length₁ k) * ‖modes F k‖)) :=
    (show Continuous (fun r => Real.exp (r * length₁ k) * ‖modes F k‖) by
      fun_prop).continuousWithinAt
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds hρ)] with r hr hr0
  have hin := move_inside (show (0:ℝ) < r from hr0).le hr k
  have he := h.shift hρ hb (polarity k) k hin
  rw [growth] at he
  have hb' := coeff_le (f := sectionAt F ((-(r:ℂ) * Complex.I) • lift (polarity k)))
    (fun x => hb _ (lift_add_mem hin (Function.surjInv (wrap_surjective d) x))) k
  rwa [he, norm_mul, Complex.norm_exp, Complex.ofReal_re] at hb'

end KAMGeneral.Band


end
end

/- KAMGeneral.Inversion -/
section

/-! The complete Fourier bridge from a bounded periodic holomorphic function
to a Wiener family, with equality on the entire original open strip. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor UnitAddTorus Filter
open scoped Topology
variable {d : ℕ} {ρ M σ : ℝ} {F : Point d → ℂ}

theorem Regular.wiener (h : Regular ρ F) (hρ : 0 < ρ)
    (hb : ∀ z ∈ strip d ρ, ‖F z‖ ≤ M) (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    Wiener (ρ-σ) (modes F) ∧ size (ρ-σ) (modes F) ≤ M * (3/σ)^d :=
  weighted_of_decay hσ hσ' ((norm_nonneg _).trans (hb 0 (zero_mem d hρ)))
    (h.exp_decay hρ hb)

/-- Every point of the open strip admits a positive margin, including d = 0. -/
theorem inside_margin {z : Point d} (hz : z ∈ strip d ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ z ∈ strip d (ρ - ε - ε) := by
  have hi : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ j, |(z j).im| < ρ - ε - ε := by
    apply eventually_all.mpr
    intro j
    have hp : (0:ℝ) < (ρ - |(z j).im|)/2 := half_pos (sub_pos.mpr (hz j))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with ε hε
    change ε < (ρ - |(z j).im|)/2 at hε
    linarith
  exact (show ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε ∧ ε ≤ 1 ∧
      z ∈ strip d (ρ - ε - ε) from by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)), hi] with ε hp hu hm
    exact ⟨hp, (show ε < 1 from hu).le, hm⟩).exists

theorem Regular.absolute (h : Regular ρ F) (hρ : 0 < ρ)
    (hb : ∀ z ∈ strip d ρ, ‖F z‖ ≤ M) {z : Point d} (hz : z ∈ strip d ρ) :
    Summable fun k => plane k z • modes F k := by
  obtain ⟨ε,he,he',hm⟩ := inside_margin hz
  exact (h.wiener hρ hb he he').1.summable (mem_larger hm (sub_le_self _ he.le))

/-- Fourier inversion on the whole open strip. No coefficient estimate,
absolute summability, or real-slice reconstruction is assumed. -/
theorem Regular.inversion (h : Regular ρ F) (hρ : 0 < ρ)
    (hb : ∀ z ∈ strip d ρ, ‖F z‖ ≤ M) :
    Set.EqOn (synth (modes F)) F (strip d ρ) := by
  have hd : DifferentiableOn ℂ (synth (modes F)) (strip d ρ) := by
    intro z hz
    obtain ⟨ε,he,he',hm⟩ := inside_margin hz
    exact ((h.wiener hρ hb he he').1.derivative he hm).differentiableAt.differentiableWithinAt
  refine polystrip_identity hd h.hol ?_
  intro θ
  let f : C(Tor d, ℂ) := ⟨sectionAt F 0, h.continuous_trace (zero_mem d hρ)⟩
  have hs : Summable (mFourierCoeff f) := by
    have hf := h.absolute hρ hb (zero_mem d hρ)
    change Summable (modes F)
    simpa only [plane, map_zero, Complex.exp_zero, one_smul] using hf
  exact (real_inversion f hs θ).trans ((h.periodic.on_trace 0 θ).trans (by rw [add_zero]))

theorem Regular.hasSum (h : Regular ρ F) (hρ : 0 < ρ)
    (hb : ∀ z ∈ strip d ρ, ‖F z‖ ≤ M) {z : Point d} (hz : z ∈ strip d ρ) :
    HasSum (fun k => plane k z • modes F k) (F z) := by
  rw [← h.inversion hρ hb hz]
  exact (h.absolute hρ hb hz).hasSum

end KAMGeneral.Band


end
end

/- KAMGeneral.Average -/
section

/-!
Integral realization of the scalar mean used in Step.graph_step.
Integrable functions form a vector subspace. Extend the integral algebraically
to meet the all-functions interface. Nothing about the extension on
nonintegrable inputs is used, and no boundedness there is asserted.
-/

namespace KAMGeneral.Average

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] (𝕜 : Type*) [RCLike 𝕜]
    (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- One normalized functional agrees with the integral on every integrable input. -/
theorem exists_integral_mean :
    ∃ μ : (Ω → 𝕜) →ₗ[𝕜] 𝕜, μ 1 = 1 ∧
      ∀ f : Ω → 𝕜, Integrable f ν → μ f = ∫ x, f x ∂ν := by
  let V : Submodule 𝕜 (Ω → 𝕜) :=
    { carrier := {f | Integrable f ν}
      zero_mem' := integrable_const (0 : 𝕜)
      add_mem' := fun {_ _} hf hg => Integrable.add hf hg
      smul_mem' := fun c _ hf => Integrable.smul c hf }
  let L : V →ₗ[𝕜] 𝕜 :=
    { toFun := fun f => ∫ x, f.val x ∂ν
      map_add' := fun f g => integral_add' (f.property : Integrable f.val ν)
        (g.property : Integrable g.val ν)
      map_smul' := fun c f => integral_smul c f.val }
  obtain ⟨μ, hμ⟩ := L.exists_extend
  have h : ∀ f : Ω → 𝕜, Integrable f ν → μ f = ∫ x, f x ∂ν :=
    fun f hf => DFunLike.congr_fun hμ (⟨f, hf⟩ : V)
  refine ⟨μ, ?_, h⟩
  change μ (fun _ => (1 : 𝕜)) = 1
  rw [h _ (integrable_const _), integral_const]
  simp

/-- In particular this includes all continuous scalar inputs on a compact
angle space equipped with a Borel probability measure. -/
theorem exists_continuous_mean [TopologicalSpace Ω] [CompactSpace Ω]
    [OpensMeasurableSpace Ω] :
    ∃ μ : (Ω → 𝕜) →ₗ[𝕜] 𝕜, μ 1 = 1 ∧
      ∀ f : Ω → 𝕜, Continuous f → μ f = ∫ x, f x ∂ν := by
  obtain ⟨μ, hμ, h⟩ := exists_integral_mean 𝕜 ν
  refine ⟨μ, hμ, fun f hf => h f ?_⟩
  exact integrableOn_univ.mp (hf.continuousOn.integrableOn_compact' isCompact_univ
    MeasurableSet.univ)

end KAMGeneral.Average

end

/- KAMGeneral.Recenter -/
section

/-!
Subtract the zero Fourier coefficient on a polystrip. On the real unit torus
this is the same centering operation used in the Hamiltonian graph step.
-/

noncomputable section

namespace KAMGeneral.Band

open KAMGeneral.Divisor UnitAddTorus MeasureTheory

variable {d : ℕ} {ρ : ℝ} {F G : Point d → ℂ}

private theorem tor_integrable {g : Tor d → ℂ} (hg : Continuous g) :
    Integrable g (torusMeasure d) :=
  integrableOn_univ.mp (hg.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)

theorem modes_sub (hF : Regular ρ F) (hG : Regular ρ G) (hρ : 0 < ρ) :
    modes (F - G) = modes F - modes G := by
  funext k
  have hi := tor_integrable ((mFourier (-k)).continuous.mul
    (hF.continuous_trace (zero_mem d hρ)))
  have hj := tor_integrable ((mFourier (-k)).continuous.mul
    (hG.continuous_trace (zero_mem d hρ)))
  simp only [modes, Pi.sub_apply, as_integral]
  simpa only [sectionAt, Pi.mul_apply, Pi.sub_apply, mul_sub] using integral_sub hi hj

theorem zero_mode_eq_average (F : Point d → ℂ) :
    modes F 0 = ∫ x, sectionAt F 0 x ∂torusMeasure d := by
  rw [modes, as_integral]
  simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_mul]

def reset (F : Point d → ℂ) : Point d → ℂ := fun z => F z - modes F 0

theorem Regular.reset_all (h : Regular ρ F) (hρ : 0 < ρ) {M : ℝ}
    (hb : ∀ z ∈ strip d ρ, ‖F z‖ ≤ M) :
    Regular ρ (reset F) ∧ modes (reset F) 0 = 0 ∧
      ∀ z ∈ strip d ρ, ‖reset F z‖ ≤ 2 * M := by
  refine ⟨⟨?_, h.hol.sub_const (modes F 0)⟩, ?_, ?_⟩
  · intro z m
    rw [reset, reset, h.periodic z m]
  · have hi := tor_integrable (h.continuous_trace (zero_mem d hρ))
    have he : sectionAt (reset F) 0 = fun x => sectionAt F 0 x - modes F 0 := rfl
    rw [zero_mode_eq_average, he, integral_sub hi (integrable_const _), integral_const,
      probReal_univ, one_smul, zero_mode_eq_average, sub_self]
  · intro z hz
    have hm : ‖modes F 0‖ ≤ M :=
      coeff_le (f := sectionAt F 0) (fun x => hb _
        (lift_add_mem (zero_mem d hρ) (Function.surjInv (wrap_surjective d) x))) 0
    rw [reset, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb z hz) hm)

/-- Centering commutes with parameter differences on a common strip. -/
theorem reset_sub (hF : Regular ρ F) (hG : Regular ρ G) (hρ : 0 < ρ) :
    reset (F - G) = reset F - reset G := by
  funext z
  simp only [reset, Pi.sub_apply, modes_sub hF hG hρ]
  abel

theorem Regular.reset_center (h : Regular ρ F) (hρ : 0 < ρ)
    (μ : (Tor d → ℂ) →ₗ[ℂ] ℂ)
    (hμ : ∀ f : Tor d → ℂ, Integrable f (torusMeasure d) → μ f = ∫ x, f x ∂torusMeasure d) :
    sectionAt (reset F) 0 = Step.center μ (sectionAt F 0) := by
  funext x
  change sectionAt F 0 x - modes F 0 = sectionAt F 0 x - μ (sectionAt F 0)
  rw [zero_mode_eq_average, hμ _ (tor_integrable (h.continuous_trace (zero_mem d hρ)))]

/-- One normalized linear functional centers every regular input in dimension d. -/
theorem exists_reset_center (d : ℕ) :
    ∃ μ : (Tor d → ℂ) →ₗ[ℂ] ℂ, μ 1 = 1 ∧
      (∀ f : Tor d → ℂ, Integrable f (torusMeasure d) → μ f = ∫ x, f x ∂torusMeasure d) ∧
      ∀ (ρ : ℝ) (F : Point d → ℂ), Regular ρ F → 0 < ρ →
        sectionAt (reset F) 0 = Step.center μ (sectionAt F 0) := by
  obtain ⟨μ, h1, hμ⟩ := Average.exists_integral_mean ℂ (torusMeasure d)
  exact ⟨μ, h1, hμ, fun _ _ h hρ => h.reset_center hρ μ hμ⟩

end KAMGeneral.Band

end
end

/- KAMGeneral.Remap -/
section

/-!
Periodic holomorphic functions after an angular correction. The displacement
bound is required only on the smaller strip. The scalar energy source uses a
bilinear dot product of component functions with no complex conjugation.
-/

namespace KAMGeneral.Band

open KAMGeneral.Divisor

def VectorPeriodic {d : ℕ} (u : Point d → Point d) : Prop :=
  ∀ z : Point d, ∀ m : Mode d, u (z + lift (fun j => 2 * Real.pi * (m j : ℝ))) = u z

/-- A periodic angle displacement of size at most δ spends δ of strip width. -/
theorem Regular.remap {d : ℕ} {ρ δ M : ℝ} {F : Point d → ℂ} {u : Point d → Point d}
    (h : Regular ρ F) (hb : ∀ z ∈ strip d ρ, ‖F z‖ ≤ M) (hp : VectorPeriodic u)
    (hu : DifferentiableOn ℂ u (strip d (ρ - δ)))
    (hs : ∀ z ∈ strip d (ρ - δ), ‖u z‖ ≤ δ) :
    Regular (ρ - δ) (fun z => F (z + u z)) ∧
      ∀ z ∈ strip d (ρ - δ), ‖F (z + u z)‖ ≤ M := by
  have hm : Set.MapsTo (fun z => z + u z) (strip d (ρ - δ)) (strip d ρ) :=
    fun z hz => strip_shift hz (hs z hz)
  refine ⟨⟨?_, h.hol.comp (differentiableOn_id.add hu) hm⟩, fun _ hz => hb _ (hm hz)⟩
  intro z m
  dsimp only
  rw [hp z m, add_right_comm]
  exact h.periodic _ m

/-- The nonlinear part of the energy before reparametrization and centering. -/
theorem energy_regular {d : ℕ} {ρ G A B : ℝ}
    {g η : Fin d → Point d → ℂ} {R : Point d → ℂ}
    (hg : ∀ j, Regular ρ (g j)) (hη : ∀ j, Regular ρ (η j)) (hR : Regular ρ R)
    (bg : ∀ j, ∀ z ∈ strip d ρ, ‖g j z‖ ≤ G)
    (bη : ∀ j, ∀ z ∈ strip d ρ, ‖η j z‖ ≤ A)
    (bR : ∀ z ∈ strip d ρ, ‖R z‖ ≤ B) :
    Regular ρ (fun z => (∑ j, g j z * η j z) + R z) ∧
      ∀ z ∈ strip d ρ, ‖(∑ j, g j z * η j z) + R z‖ ≤ d * G * A + B := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z m
    dsimp only
    rw [hR.periodic z m]
    apply congrArg (· + R z)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hg j).periodic z m, (hη j).periodic z m]
  · have hd : DifferentiableOn ℂ (fun z => ∑ j, g j z * η j z) (strip d ρ) :=
      DifferentiableOn.fun_sum (fun j _ => (hg j).hol.mul (hη j).hol)
    exact hd.add hR.hol
  · intro z hz
    refine (norm_add_le _ _).trans (add_le_add ?_ (bR z hz))
    calc
      _ ≤ ∑ j, ‖g j z * η j z‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin d, G * A := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [norm_mul]
        exact mul_le_mul (bg j z hz) (bη j z hz) (norm_nonneg _) ((norm_nonneg _).trans (bg j z hz))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

end KAMGeneral.Band

end

/- KAMGeneral.FunctionSolve -/
section

/-! A function-level cohomological solver. The right side of the differential
equation is the original input. No Fourier representation hypothesis. -/
noncomputable section
namespace KAMGeneral.Band
open KAMGeneral.Divisor
variable {d : ℕ} {ω : Frequency d} {ρ γ τ σ M : ℝ} {F : Point d → ℂ}

def inverse (ω : Frequency d) (F : Point d → ℂ) :=
  synth (coeff ω (modes F))

def costValue (d : ℕ) (γ τ σ M : ℝ) :=
  loss τ σ / γ * (M * (3/σ)^d)

structure Solves (ω : Frequency d) (F w : Point d → ℂ) (r B J : ℝ) : Prop where
  regular : Regular r w
  equation : ∀ z ∈ strip d r, fderiv ℂ w z (lift ω) = F z
  value : ∀ z ∈ strip d r, ‖w z‖ ≤ B
  deriv : ∀ z ∈ strip d r, ‖fderiv ℂ w z‖ ≤ J

theorem Regular.solve (h : Regular ρ F) (hρ : 0 < ρ)
    (hb : ∀ z ∈ strip d ρ, ‖F z‖ ≤ M) (hz : modes F 0 = 0)
    (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    Solves ω F (inverse ω F) (ρ-σ-σ-σ) (costValue d γ τ σ M)
      (loss 1 σ * costValue d γ τ σ M) := by
  have H := fun z (hmem : z ∈ strip d (ρ-σ-σ-σ)) =>
    solve_decay hω hγ hτ (h.exp_decay hρ hb) hz
      ((norm_nonneg _).trans (hb 0 (zero_mem d hρ))) hσ hσ' hmem
  refine ⟨⟨periodic_synth _, fun z hmem =>
    (H z hmem).1.differentiableWithinAt⟩, ?_,
    fun z hmem => (H z hmem).2.2.1, fun z hmem => (H z hmem).2.2.2⟩
  intro z hmem
  exact (H z hmem).2.1.trans (h.inversion hρ hb (mem_larger hmem (by linarith)))

def potential (ω : Frequency d) (F : Point d → ℂ) (z : Point d) :=
  -inverse ω F z

def actionGrad (ω : Frequency d) (F : Point d → ℂ) (j : Fin d) (z : Point d) :=
  -synth (grad (coeff ω (modes F))) z (Pi.single j 1)

theorem Regular.neg (h : Regular ρ F) : Regular ρ (-F) := by
  refine ⟨?_, h.hol.neg⟩
  intro z m
  simp only [Pi.neg_apply, h.periodic z m]

theorem Solves.neg {w : Point d → ℂ} {B J : ℝ} (H : Solves ω F w ρ B J) :
    Solves ω (-F) (-w) ρ B J := by
  refine ⟨H.regular.neg, ?_, ?_, ?_⟩
  · intro z hz
    have hd := H.regular.hol.differentiableAt ((open_strip d ρ).mem_nhds hz)
    rw [hd.hasFDerivAt.neg.fderiv, neg_apply, H.equation z hz,
      Pi.neg_apply]
  · intro z hz
    rw [Pi.neg_apply, norm_neg]
    exact H.value z hz
  · intro z hz
    have hd := H.regular.hol.differentiableAt ((open_strip d ρ).mem_nhds hz)
    rw [hd.hasFDerivAt.neg.fderiv, norm_neg]
    exact H.deriv z hz

/-- A single application of the solver supplies an analytic gradient for
the subsequent mean-twist equation. -/
theorem Regular.gradient (h : Regular ρ F) (hρ : 0 < ρ)
    (hb : ∀ z ∈ strip d ρ, ‖F z‖ ≤ M)
    (hω : Diophantine γ τ ω) (hγ : 0 < γ) (hτ : 0 < τ)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (j : Fin d) :
    Regular (ρ-σ-σ-σ-σ) (actionGrad ω F j) ∧
    ∀ z ∈ strip d (ρ-σ-σ-σ), actionGrad ω F j z =
      fderiv ℂ (potential ω F) z (Pi.single j 1) := by
  have hw : Wiener (ρ-σ-σ) (coeff ω (modes F)) :=
    (strip_coeff (ρ := ρ-σ) (f := modes F) hω hγ hτ hσ (h.wiener hρ hb hσ hσ').1).1
  refine ⟨(regular_gradient hw hσ (Pi.single j 1)).neg, ?_⟩
  intro z hz
  have hd := (hw.derivative hσ hz).neg.fderiv
  exact congrArg (fun D : Point d →L[ℂ] ℂ => D (Pi.single j 1)) hd.symm

theorem Regular.shrink {r : ℝ} (h : Regular ρ F) (hr : r ≤ ρ) : Regular r F :=
  ⟨h.periodic, h.hol.mono (fun _ hz => mem_larger hz hr)⟩

end KAMGeneral.Band


end
end

/- KAMGeneral.AngularSource -/
section

/-!
Choose the constant of the action increment by cancelling the genuine
Fourier zero mode of the angular equation. Only the averaged twist is
assumed invertible. All averages used below are integrals of continuous
functions on the real torus.
-/

noncomputable section
namespace KAMGeneral.Band

open KAMGeneral.Divisor MeasureTheory

variable {d : ℕ} {ρ : ℝ}

def angularSource (g ds : Fin d → Point d → ℂ) (S : Fin d → Fin d → Point d → ℂ)
    (c : Point d) (i : Fin d) (z : Point d) : ℂ :=
  g i z + ∑ j, S i j z * (c j + ds j z)

def averageTwist (S : Fin d → Fin d → Point d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of (fun i j => modes (S i j) 0)

variable {g ds : Fin d → Point d → ℂ} {S : Fin d → Fin d → Point d → ℂ}

theorem angular_regular (hg : ∀ i, Regular ρ (g i)) (hd : ∀ i, Regular ρ (ds i))
    (hS : ∀ i j, Regular ρ (S i j)) (c : Point d) (i : Fin d) :
    Regular ρ (angularSource g ds S c i) := by
  constructor
  · intro z m
    rw [angularSource, angularSource, (hg i).periodic z m]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      rw [(hS i j).periodic z m, (hd j).periodic z m]
  · have hsum : DifferentiableOn ℂ (fun z => ∑ j, S i j z * (c j + ds j z)) (strip d ρ) :=
      DifferentiableOn.fun_sum fun j _ =>
        (hS i j).hol.mul ((differentiableOn_const (c j)).add (hd j).hol)
    exact (hg i).hol.add hsum

theorem select_constant (hρ : 0 < ρ) (hg : ∀ i, Regular ρ (g i))
    (hd : ∀ i, Regular ρ (ds i)) (hS : ∀ i j, Regular ρ (S i j))
    (hi : IsUnit (averageTwist S).det) :
    ∃! c : Point d, ∀ i, modes (angularSource g ds S c i) 0 = 0 := by
  obtain ⟨μ, _, hμ⟩ := Average.exists_integral_mean ℂ (torusMeasure d)
  have hmean (F : Point d → ℂ) (hr : Regular ρ F) : μ (sectionAt F 0) = modes F 0 := by
    rw [zero_mode_eq_average]
    refine hμ _ (integrableOn_univ.mp ?_)
    exact (hr.continuous_trace (zero_mem d hρ)).continuousOn.integrableOn_compact'
      isCompact_univ MeasurableSet.univ
  let T : Tor d → Matrix (Fin d) (Fin d) ℂ :=
    fun x => Matrix.of (fun i j => sectionAt (S i j) 0 x)
  let G : Tor d → Point d := fun x i => sectionAt (g i) 0 x
  let D : Tor d → Point d := fun x j => sectionAt (ds j) 0 x
  have hm : Step.meanMat μ T = averageTwist S := by
    ext i j
    exact hmean (S i j) (hS i j)
  have hiff (c : Point d) :
      Step.meanVec μ (Step.source T G D c) = 0 ↔
      ∀ i, modes (angularSource g ds S c i) 0 = 0 := by
    have he (i : Fin d) : Step.meanVec μ (Step.source T G D c) i =
        modes (angularSource g ds S c i) 0 :=
      hmean _ (angular_regular hg hd hS c i)
    constructor
    · intro hc i
      rw [← he, hc, Pi.zero_apply]
    · intro hc
      exact funext fun i => (he i).trans (hc i)
  obtain ⟨c, hc, hu⟩ := Step.existsUnique_constant μ T G D (by rwa [hm])
  exact ⟨c, (hiff c).mp hc, fun y hy => hu y ((hiff y).mpr hy)⟩

end KAMGeneral.Band

end
end
