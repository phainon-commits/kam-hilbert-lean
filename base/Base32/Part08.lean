import Base32.Part07

/- KAMBlocks.Existence -/
section

/-! Global existence in the interaction picture. A uniform bound on the
operator field gives a time radius independent of both the centre and
the initial state. Agreement on overlaps then gives a solution on all
of the real line, even when the diagonal part is unbounded. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology Set
open scoped NNReal

private def Sol (f : ℝ → V → V) (u : ℝ → V) (l r : ℝ) : Prop :=
  ∀ t ∈ Ioo l r, HasDerivAt u (f t (u t)) t

private theorem short_solution {f : ℝ → V → V} {K : ℝ≥0}
    (hc : ∀ x, Continuous (fun s => f s x))
    (hl : ∀ t, LipschitzWith K (f t)) (hb : ∀ t x, ‖f t x‖ ≤ K * ‖x‖)
    (t : ℝ) (x : V) :
    ∃ u : ℝ → V, u t = x ∧ Sol f u (t-(2*(K:ℝ)+1)⁻¹) (t+(2*(K:ℝ)+1)⁻¹) := by
  let δ := (2*(K:ℝ)+1)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  let s : Icc (t-δ) (t+δ) := ⟨t,by constructor <;> linarith⟩
  let R : ℝ≥0 := ⟨‖x‖,norm_nonneg _⟩
  have he : IsPicardLindelof f s 0 (2*R) R (K*(2*R)) K := by
    refine ⟨fun y _ => (hl y).lipschitzOnWith,fun v _ => (hc v).continuousOn,?_,?_⟩
    · intro y _ v hv
      rw [NNReal.coe_mul]
      apply (hb y v).trans
      apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
      simpa only [Metric.mem_closedBall,dist_zero_right] using hv
    · simp only [s,NNReal.coe_mul,NNReal.coe_ofNat,add_sub_cancel_left,sub_sub_cancel,max_self]
      change (K:ℝ) * (2 * (R:ℝ)) * (2*(K:ℝ)+1)⁻¹ ≤ _
      rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
      nlinarith [R.coe_nonneg]
  obtain ⟨u,hx,hu⟩ := he.exists_eq_forall_mem_Icc_hasDerivWithinAt (x := x)
    (by rw [Metric.mem_closedBall,dist_zero_right]; exact le_rfl)
  refine ⟨u,hx,fun z hz => ?_⟩
  exact (hu z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)

private theorem Sol.agree {f : ℝ → V → V} {K : ℝ≥0}
    (hl : ∀ t, LipschitzWith K (f t)) {u v : ℝ → V} {a b c d s t : ℝ}
    (hu : Sol f u a b) (hv : Sol f v c d)
    (h1 : s ∈ Ioo a b) (h2 : s ∈ Ioo c d) (he : u s = v s)
    (h3 : t ∈ Ioo a b) (h4 : t ∈ Ioo c d) : u t = v t := by
  have hs : s ∈ Ioo (a ⊔ c) (b ⊓ d) := by rw [← Ioo_inter_Ioo]; exact ⟨h1,h2⟩
  have ht : t ∈ Ioo (a ⊔ c) (b ⊓ d) := by rw [← Ioo_inter_Ioo]; exact ⟨h3,h4⟩
  have sub : Ioo (a ⊔ c) (b ⊓ d) ⊆ Ioo a b ∩ Ioo c d := by rw [Ioo_inter_Ioo]
  exact ODE_solution_unique_of_mem_Ioo (v := f) (s := fun _ => univ)
    (fun z _ => (hl z).lipschitzOnWith) hs (fun z hz => ⟨hu z (sub hz).1,trivial⟩)
    (fun z hz => ⟨hv z (sub hz).2,trivial⟩) he ht

private theorem Sol.join {f : ℝ → V → V} {K : ℝ≥0}
    (hl : ∀ t, LipschitzWith K (f t)) {u v : ℝ → V} {a b c d s : ℝ}
    (hu : Sol f u a b) (hv : Sol f v c d)
    (h1 : s ∈ Ioo a b) (h2 : s ∈ Ioo c d) (he : u s = v s) :
    ∃ w : ℝ → V, EqOn w u (Ioo a b) ∧ Sol f w (min a c) (max b d) := by
  let w := fun z => if z ∈ Ioo a b then u z else v z
  have hw : EqOn w u (Ioo a b) := fun _ hz => if_pos hz
  have hw' : EqOn w v (Ioo c d) := by
    intro z hz
    by_cases h : z ∈ Ioo a b
    · exact (hw h).trans (hu.agree hl hv h1 h2 he h hz)
    · exact if_neg h
  refine ⟨w,hw,?_⟩
  intro z hz
  rw [← Ioo_union_Ioo' (h2.1.trans h1.2) (h1.1.trans h2.2)] at hz
  rcases hz with hz|hz
  · rw [hw hz]
    exact (hu z hz).congr_of_eventuallyEq (mem_of_superset (isOpen_Ioo.mem_nhds hz) fun _ hh => hw hh)
  · rw [hw' hz]
    exact (hv z hz).congr_of_eventuallyEq (mem_of_superset (isOpen_Ioo.mem_nhds hz) fun _ hh => hw' hh)

private theorem global_solution {f : ℝ → V → V} {K : ℝ≥0}
    (hc : ∀ x, Continuous (fun s => f s x))
    (hl : ∀ t, LipschitzWith K (f t)) (hb : ∀ t x, ‖f t x‖ ≤ K * ‖x‖) (x : V) :
    ∃ u : ℝ → V, u 0 = x ∧ ∀ t, HasDerivAt u (f t (u t)) t := by
  let δ := (2*(K:ℝ)+1)⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  have mid (t : ℝ) : t ∈ Ioo (t-δ) (t+δ) := by constructor <;> linarith
  let S : Set ℝ := {t | ∃ u a b, Sol f u a b ∧ u 0 = x ∧ 0 ∈ Ioo a b ∧ t ∈ Ioo a b}
  have hz : 0 ∈ S := by
    obtain ⟨u,h0,hu⟩ := short_solution hc hl hb 0 x
    exact ⟨u,_,_,hu,h0,mid 0,mid 0⟩
  have step : ∀ t ∈ S, Ioo (t-δ) (t+δ) ⊆ S := by
    rintro t ⟨u,a,b,hu,h0,hz',ht⟩ y hy
    obtain ⟨v,hv',hv⟩ := short_solution hc hl hb t (u t)
    obtain ⟨w,hw,hs⟩ := hu.join hl hv ht (mid t) hv'.symm
    refine ⟨w,_,_,hs,(hw hz').trans h0,?_,?_⟩
    · exact ⟨(min_le_left _ _).trans_lt hz'.1,hz'.2.trans_le (le_max_left _ _)⟩
    · exact ⟨(min_le_right _ _).trans_lt hy.1,hy.2.trans_le (le_max_right _ _)⟩
  have cl : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
      intro t ht
      refine mem_of_superset (isOpen_Ioo.mem_nhds (mid t)) ?_
      intro y hy hs
      exact ht (step y hs ⟨by linarith [hy.2],by linarith [hy.1]⟩)
    · exact isOpen_iff_mem_nhds.mpr fun t ht =>
        mem_of_superset (isOpen_Ioo.mem_nhds (mid t)) (step t ht)
  have hall : ∀ t : ℝ, ∃ u a b, Sol f u a b ∧ u 0 = x ∧ 0 ∈ Ioo a b ∧ t ∈ Ioo a b := by
    intro t
    change t ∈ S
    rw [cl.eq_univ ⟨0,hz⟩]
    exact mem_univ _
  choose v a b h using hall
  refine ⟨fun t => v t t,(h 0).2.1,fun t => ?_⟩
  apply ((h t).1 t (h t).2.2.2).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (h t).2.2.2] with y hy
  exact (h y).1.agree hl (h t).1 (h y).2.2.1 (h t).2.2.1
    ((h y).2.1.trans (h t).2.1.symm) (h y).2.2.2 hy

variable {d : ℕ} {P : Point d → HS} {z : Point d} {r M ρ : ℝ} {F : MatrixData d}

/-- Arbitrary bounded continuous driving admits a unique global solution on the strip. -/
theorem trajectory_strip (ω : Frequency d) (a : ℕ → ℝ)
    (hp : ContinuousOn P (strip d r)) (hb : ∀ y ∈ strip d r, ‖P y‖ ≤ M)
    (hz : z ∈ strip d r) (x : V) :
    ∃! u, IsTrajectory ω a P z u ∧ u 0 = x := by
  let L : NNReal := ⟨M,(norm_nonneg _).trans (hb _ hz)⟩
  let f := fun t v => mv (moving ω a P z t) v
  have hc (v : V) : Continuous (fun t => f t v) :=
    (mv.continuous.comp (moving_cont hp hz)).clm_apply continuous_const
  have hm (t : ℝ) (v : V) : ‖f t v‖ ≤ L * ‖v‖ := by
    apply (mv_bound _ _).trans
    rw [moving,norm_rotateR]
    exact mul_le_mul_of_nonneg_right (hb _ (path_mem hz ω t)) (norm_nonneg _)
  have hl (t : ℝ) : LipschitzWith L (f t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    unfold f
    rw [dist_eq_norm,← map_sub,dist_eq_norm]
    exact hm t _
  obtain ⟨v,h0,hv⟩ := global_solution hc hl hm x
  let u := fun t => rotateR a t (v t)
  have hu : unperturb a u = v := by
    funext t
    simp only [unperturb,u,← rotateR_add,neg_add_cancel,rotateR_zero]
  have hc' : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  have hs : IsTrajectory ω a P z u := by
    refine ⟨(rotateR_continuous a).comp (continuous_id.prodMk hc'),fun t => ?_⟩
    apply unframe a (u := u) (v := fun s => mv (P (path ω z s)) (u s))
    change HasDerivAt (unperturb a u) (rotateR a (-t) (mv (P (path ω z t)) (u t))) t
    rw [pulled,hu]
    exact hv t
  have hs0 : u 0 = x := by simp only [u,rotateR_zero,h0]
  exact ⟨u,⟨hs,hs0⟩,fun w hw => hw.1.unique hs hp hb hz (hw.2.trans hs0.symm)⟩

theorem trajectory_exists (ω : Frequency d) (a : ℕ → ℝ) (hf : Wiener ρ F) (hr : 0 < ρ)
    (θ : Frequency d) (x : V) :
    ∃ u, IsTrajectory ω a (synth F) (lift θ) u ∧ u 0 = x := by
  have h : lift θ ∈ strip d (ρ-ρ/2) := by
    intro i
    simpa [lift] using (by linarith : 0 < ρ-ρ/2)
  exact (trajectory_strip ω a
    (fun _ hy => (hf.derivative (half_pos hr) hy).continuousAt.continuousWithinAt)
    (fun _ hy => hf.norm_synth (mem_larger hy (sub_le_self _ (half_pos hr).le))) h x).exists

end KAMDrift.MatrixNF

end
end

/- KAMDouble.Pair -/
section
noncomputable section
namespace KAMDrift.Double
open KAMInfinite KAMGeneral.Divisor

def shell (i : ℕ) := i / 2
def mate (i : ℕ) := if i % 2 = 0 then i + 1 else i - 1
def sgn (i : ℕ) : ℂ := if i % 2 = 0 then 1 else -1
def twice (a : ℕ → ℝ) : ℕ → ℝ := a ∘ shell

theorem shell_even (i : ℕ) : shell (2*i) = i := by unfold shell; omega
theorem shell_odd (i : ℕ) : shell (2*i+1) = i := by unfold shell; omega
theorem mate_mate (i : ℕ) : mate (mate i) = i := by unfold mate; split_ifs <;> omega
theorem shell_mate (i : ℕ) : shell (mate i) = shell i := by unfold shell mate; split <;> omega
theorem sgn_mate (i : ℕ) : sgn (mate i) = -sgn i := by
  unfold sgn mate
  split_ifs <;> first | omega | simp
theorem sgn_sq (i : ℕ) : sgn i * sgn i = 1 := by unfold sgn; split <;> simp
theorem sgn_star (i : ℕ) : star (sgn i) = sgn i := by unfold sgn; split <;> simp

end KAMDrift.Double

end
end

/- KAMDouble.J -/
section

/-! Time reversal is an antiunitary whose square is minus the identity.
It exchanges the two states in each shell. -/
noncomputable section
namespace KAMDrift.Double
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace

private def partnerPerm : ℕ ≃ ℕ := ⟨mate,mate,mate_mate,mate_mate⟩

private theorem norm_sgn (i : ℕ) : ‖sgn i‖ = 1 := by
  unfold sgn
  split <;> simp

private theorem two_pos_real : 0 < (2 : ENNReal).toReal := by norm_num

private def partner (x : V) : V :=
  ⟨fun i => sgn i * star (x (mate i)), by
    apply memℓp_gen
    simp only [norm_mul,norm_sgn,norm_star,one_mul]
    exact partnerPerm.summable_iff.mpr ((lp.memℓp x).summable two_pos_real)⟩

private theorem partner_apply (x : V) (i : ℕ) :
    partner x i = sgn i * star (x (mate i)) := rfl

private theorem partner_sq (x : V) : partner (partner x) = -x := by
  apply lp.ext
  funext i
  rw [partner_apply,partner_apply,mate_mate,star_mul',sgn_star,sgn_mate,star_star,
    ← mul_assoc,mul_neg,sgn_sq,neg_mul,one_mul]
  rfl

private def partnerIso : V →ₗᵢ⋆[ℂ] V where
  toFun := partner
  map_add' x y := by
    apply lp.ext
    funext i
    simp only [partner_apply,lp.coeFn_add,Pi.add_apply,star_add,mul_add]
  map_smul' c x := by
    apply lp.ext
    funext i
    simp only [partner_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,star_mul,starRingEnd_apply]
    ring
  norm_map' x := by
    change ‖partner x‖ = ‖x‖
    apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) two_pos_real.ne').mp
    rw [lp.norm_rpow_eq_tsum two_pos_real,lp.norm_rpow_eq_tsum two_pos_real]
    simp only [partner_apply,norm_mul,norm_sgn,norm_star,one_mul]
    exact partnerPerm.tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal)

def J : V ≃ₗᵢ⋆[ℂ] V :=
  LinearIsometryEquiv.ofSurjective partnerIso fun x =>
    ⟨partnerIso (-x), show partner (partner (-x)) = x by rw [partner_sq,neg_neg]⟩

theorem J_apply (x : V) (i : ℕ) : J x i = sgn i * star (x (mate i)) := rfl

theorem J_sq (x : V) : J (J x) = -x := partner_sq x

theorem J_inner (x y : V) : ⟪J x,J y⟫_ℂ = ⟪y,x⟫_ℂ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum,← partnerPerm.tsum_eq (fun i => ⟪y i,x i⟫_ℂ)]
  apply tsum_congr
  intro i
  have hi (a b : ℂ) : ⟪a,b⟫_ℂ = b * star a := rfl
  change ⟪J x i,J y i⟫_ℂ = ⟪y (mate i),x (mate i)⟫_ℂ
  rw [hi,hi,J_apply,J_apply,star_mul,sgn_star,star_star]
  calc
    _ = (sgn i * sgn i) * (x (mate i) * star (y (mate i))) := by ring
    _ = _ := by rw [sgn_sq,one_mul]

theorem J_orthogonal (x : V) : ⟪x,J x⟫_ℂ = 0 := by
  have h := J_inner (J x) x
  rw [J_sq,inner_neg_left] at h
  linear_combination -h / 2

theorem J_mv {A B : HS} (h : ∀ i j, B (i,j) = sgn i * sgn j * star (A (mate i,mate j)))
    (x : V) : J (mv A x) = mv B (J x) := by
  apply lp.ext
  funext i
  rw [J_apply,mv_apply,mv_apply,← partnerPerm.tsum_eq (fun j => A (mate i,j) * x j),
    tsum_star,← tsum_mul_left]
  apply tsum_congr
  intro j
  change sgn i * star (A (mate i,mate j) * x (mate j)) = B (i,j) * J x j
  rw [h,J_apply,star_mul]
  symm
  calc
    _ = (sgn j * sgn j) * (sgn i * (star (x (mate j)) * star (A (mate i,mate j)))) := by ring
    _ = _ := by rw [sgn_sq,one_mul]

theorem plane_neg_lift {d : ℕ} (k : Mode d) (θ : Frequency d) :
    plane k (lift (-θ)) = star (plane k (lift θ)) := by
  rw [plane,plane,Complex.star_def,← Complex.exp_conj,phase_lift,phase_lift]
  simp [symbol,mode,Finset.sum_neg_distrib]

end KAMDrift.Double

end
end

/- KAMDrift.RealConvergence -/
section

/-! Exhausting the angular lattice without a finite-dimensional truncation of
the normal variables. Uniform convergence holds on the entire smaller strip. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {γ τ ρ σ δ : ℝ}
variable {p q : ι → ℝ} {F G : Data d ι} {z : Point d}

open Filter Topology

variable {N D : ℕ → ℝ} {P : ℕ → ι → ℝ} {Ω : ℕ → Frequency d} {A : ℕ → Data d ι}

theorem gaps_close (hc : ∀ n, BandGap γ τ (N n) (Ω n) (P n))
    (hp : ∀ n, Separated γ (P n)) (hn : Tendsto N atTop atTop)
    (ha : Tendsto Ω atTop (𝓝 ω)) (hb : ∀ i, Tendsto (fun n => P n i) atTop (𝓝 (p i))) :
    Gap γ τ ω p ∧ Separated γ p := by
  constructor
  · intro k hk i
    have hm : Continuous (fun w : Frequency d => mode k w) := by unfold mode; fun_prop
    have hw : Tendsto (fun n => mode k (Ω n)) atTop (𝓝 (mode k ω)) :=
      (hm.tendsto ω).comp ha
    apply ge_of_tendsto (((hw.add (hb i)).abs).mul_const (length₁ k ^ τ))
    exact (hn.eventually (eventually_ge_atTop _)).mono (fun n hn' => hc n k hk hn' i)
  · intro i hi
    exact ge_of_tendsto (hb i).abs (((hb i).eventually_ne hi).mono (fun n h => hp n i h))

theorem moving_cut_limit (hc : ∀ n, BandGap γ τ (N n) (Ω n) (P n))
    (hp : ∀ n, Separated γ (P n)) (hn : Tendsto N atTop atTop)
    (ha : Tendsto Ω atTop (𝓝 ω)) (hd : Tendsto D atTop (𝓝 0)) (hD : ∀ n, 0 ≤ D n)
    (hb : ∀ n i, |P n i - p i| ≤ D n)
    (hg : 0 < γ) (ht : 0 < τ) (hs : 0 < σ) (hδ : 0 < δ)
    (hf : ∀ n, Wiener ρ (A n)) (hF : Wiener ρ F)
    (hr : Tendsto (fun n => size ρ (A n - F)) atTop (𝓝 0)) :
    ∃ h : Gap γ τ ω p, ∃ j : Separated γ p,
      RealSolution ω p F (realResponse h j hg F) (ρ-σ-δ) (price γ τ σ * size ρ F)
        (loss 1 δ * (price γ τ σ * size ρ F)) ∧
      Tendsto (fun n => size (ρ-σ-δ) (bandInverse (hc n) (hp n) hg (A n) -
        realInverse h j hg F)) atTop (𝓝 0) ∧
      TendstoUniformlyOn (fun n => bandResponse (hc n) (hp n) hg (A n))
        (realResponse h j hg F) atTop (strip d (ρ-σ-δ)) := by
  have hb' (i : ι) : Tendsto (fun n => P n i) atTop (𝓝 (p i)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Real.dist_eq] using
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
        (fun n => abs_nonneg (P n i - p i)) (fun n => hb n i))
  obtain ⟨h,j⟩ := gaps_close hc hp hn ha hb'
  have hω : Tendsto (fun n => ‖Ω n - ω‖) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using (tendsto_iff_dist_tendsto_zero.mp ha)
  have he := Real.tendsto_exp_atBot.comp (hn.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
  have H : Tendsto (fun n => bandError γ τ σ δ (N n) ‖Ω n-ω‖ (D n)
      (size ρ (A n-F)) (size ρ F)) atTop (𝓝 0) := by
    have h₁ := (hω.const_mul (loss (2*τ+1) σ / γ^2)).add
      (hd.const_mul (price (γ^2) (2*τ) σ))
    have h₂ := ((hr.const_mul (price γ τ σ)).add (h₁.mul_const (size ρ F))).add
      (he.mul_const (price γ τ σ * size ρ F))
    simpa only [mul_zero,zero_add,zero_mul,bandError,diffPrice,Function.comp_apply] using h₂
  refine ⟨h,j,solve_real h j hg ht hs hδ hF,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H
      (fun _ => nonneg_size _ _) (fun n =>
        band_error (hc n) h (hp n) j hg ht hs hδ (hD n) (hb n) (hf n) hF)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [H.eventually_lt_const hε] with n he'
    intro z hz
    rw [dist_comm,dist_eq_norm]
    exact (band_error_synth (hc n) h (hp n) j hg ht hs hδ
      (hD n) (hb n) (hf n) hF hz).trans_lt he'

end KAMDrift

end
end

/- KAMDrift.RealSurvivors -/
section

/-! On the compact survivor set, simultaneous convergence in ω and the
complex phase. A label map φ allows arbitrary multiplicities, including
infinite resonant blocks. The angular cutoff is the only truncation. -/
noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {γ τ ρ σ δ : ℝ}
variable {p q : ι → ℝ} {F G : Data d ι} {z : Point d}

open Filter Topology MeasureTheory
open scoped ENNReal

variable {a : ℕ → Frequency d → ℕ → ℝ} {A : Frequency d → ℕ → ℝ}
variable {W : Set (Frequency d)}

def shells (φ : ι → ℕ) (a : ℕ → ℝ) := diff (a ∘ φ)

theorem shells_mask (φ : ι → ℕ) {u : ℕ → ℝ} (hu : Near u)
    (F : Data d (ι × ι)) (i j : ι) :
    block (shells φ u) F (i,j) = if φ i = φ j then F 0 (i,j) else 0 := by
  rw [block_apply]
  simp only [shells,diff,Function.comp_apply,sub_eq_zero,hu.no_collision.eq_iff]

theorem shells_separated (φ : ι → ℕ) {u : ℕ → ℝ} (hu : Near u) (hg : γ ≤ 2) :
    Separated γ (shells φ u) := fun ij h => hu.separated hg (φ ij.1,φ ij.2) h

theorem shells_gap (φ : ι → ℕ) {u : ℕ → ℝ} (h : Gap γ τ ω (diff u)) :
    Gap γ τ ω (shells φ u) := fun k hk ij => h k hk (φ ij.1,φ ij.2)

theorem shells_upto (φ : ι → ℕ) {u : ℕ → ℝ} {N g : ℝ} (h : UpTo g τ N ω u) (hg : γ ≤ g) :
    BandGap γ τ N ω (shells φ u) :=
  fun k hk hn ij => hg.trans (h k hk hn (φ ij.1) (φ ij.2))

theorem shells_diff (φ : ι → ℕ) {u v : ℕ → ℝ} {D : ℝ} (h : ∀ i, |u i - v i| ≤ D)
    (ij : ι × ι) : |shells φ u ij - shells φ v ij| ≤ 2 * D := by
  simp only [shells,diff,Function.comp_apply]
  rw [sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add (h _) (h _))

def shellBound (γ τ σ : ℝ) (m : ℕ) (B : ℝ) :=
  bandError (γ/2) τ σ σ (dyadicCut m) 0 (2 * ∑' j, dyadicDrift γ τ (m+j)) 0 B

theorem shellBound_limit (hg : 0 < γ) (τ : ℝ) (hs : 0 < σ) (B : ℝ) :
    Tendsto (fun m => shellBound γ τ σ m B) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun m => 2 * ∑' j, dyadicDrift γ τ (m+j)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm,mul_zero] using (tendsto_sum_nat_add (dyadicDrift γ τ)).const_mul 2
  have h₂ := Real.tendsto_exp_atBot.comp
    ((dyadic_schedule hg τ).cofinal.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
  have h₃ := ((h₁.const_mul (price ((γ/2)^2) (2*τ) σ)).mul_const B).add
    (h₂.mul_const (price (γ/2) τ σ * B))
  simpa only [shellBound,bandError,diffPrice,Function.comp_apply,mul_zero,zero_mul,zero_add] using h₃

def ShellFamily (γ τ ρ σ : ℝ) (G : Set (Frequency d)) (φ : ι → ℕ)
    (a : ℕ → Frequency d → ℕ → ℝ) (A : Frequency d → ℕ → ℝ)
    (F : Data d (ι × ι)) : Prop :=
  let B := price (γ/2) τ σ * size ρ F
  let L := loss 1 σ * B
  ∃ (X : ℕ → G → Point d → H (ι × ι)) (Y : G → Point d → H (ι × ι)),
    (∀ m ω, RealSolution ω.val (shells φ (a m ω.val)) (cut (dyadicCut m) F)
      (X m ω) (ρ-σ-σ) B L) ∧
    (∀ ω, RealSolution ω.val (shells φ (A ω.val)) F (Y ω) (ρ-σ-σ) B L) ∧
    (∀ m ω z, z ∈ strip d (ρ-σ-σ) →
      ‖X m ω z - Y ω z‖ ≤ shellBound γ τ σ m (size ρ F)) ∧
    TendstoUniformlyOn (fun m x => X m x.1 x.2) (fun x : G × Point d => Y x.1 x.2)
      atTop (Set.univ ×ˢ strip d (ρ-σ-σ))

theorem shells_on_survivors (hg : 0 < γ) (hu : γ ≤ 1) (ht : 0 < τ)
    (ha : ∀ m, RegularOn (prior W τ (dyadicGap γ) dyadicCut a m) (a m))
    (hA : SpectralLimit (survives W τ (dyadicGap γ) dyadicCut a) τ (γ/2) (dyadicDrift γ τ) a A)
    (φ : ι → ℕ) (hs : 0 < σ) {U : Data d (ι × ι)} (hf : Wiener ρ U) :
    ShellFamily γ τ ρ σ (survives W τ (dyadicGap γ) dyadicCut a) φ a A U := by
  let G := survives W τ (dyadicGap γ) dyadicCut a
  have hv : γ/2 ≤ 2 := by linarith
  have hv' : 0 < γ/2 := by positivity
  have hh (m : ℕ) (ω : ↥G) :
      BandGap (γ/2) τ (dyadicCut m) ω.val (shells φ (a m ω.val)) := by
    apply shells_upto φ (ω.property.2 m)
    unfold dyadicGap
    exact le_mul_of_one_le_right hv'.le (le_add_of_nonneg_right (by positivity))
  have hp (m : ℕ) (ω : ↥G) : Separated (γ/2) (shells φ (a m ω.val)) :=
    shells_separated φ ((ha m).near ω.val ⟨ω.property.1,fun n _ => ω.property.2 n⟩) hv
  have hj (ω : ↥G) : Gap (γ/2) τ ω.val (shells φ (A ω.val)) :=
    shells_gap φ (hA.2 ω.val ω.property).1
  have hq (ω : ↥G) : Separated (γ/2) (shells φ (A ω.val)) :=
    shells_separated φ (hA.1.near ω.val) hv
  let X (m : ℕ) (ω : ↥G) := bandResponse (hh m ω) (hp m ω) hv' U
  let Y (ω : ↥G) := realResponse (hj ω) (hq ω) hv' U
  have he (m : ℕ) (ω : ↥G) (z : Point d) (hz : z ∈ strip d (ρ-σ-σ)) :
      ‖X m ω z - Y ω z‖ ≤ shellBound γ τ σ m (size ρ U) := by
    have hn : 0 ≤ 2 * ∑' j, dyadicDrift γ τ (m+j) :=
      mul_nonneg zero_le_two (tsum_nonneg fun _ => (dyadic_schedule hg τ).nonneg _)
    have hl := shells_diff φ ((hA.2 ω.val ω.property).2.2 m)
    have hb := band_error_synth (hh m ω) (hj ω) (hp m ω) (hq ω) hv' ht hs hs hn hl hf hf hz
    have hz0 : size ρ (0 : Data d (ι × ι)) = 0 := by simp [size]
    rw [sub_self,norm_zero,sub_self,hz0] at hb
    exact hb
  refine ⟨X,Y,fun m ω => solve_cut (hh m ω) (hp m ω) hv' (by unfold dyadicCut; positivity)
    ht hs hs hf,fun ω => solve_real (hj ω) (hq ω) hv' ht hs hs hf,he,?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(shellBound_limit hg τ hs (size ρ U)).eventually_lt_const hε] with m hm
  intro x hx
  rw [dist_comm,dist_eq_norm]
  exact (he m x.1 x.2 hx.2).trans_lt hm

/-- One positive measure family of good labels supports the entire sequence
of band solves for all multiplicities and all Wiener right hand sides. -/
theorem positive_shells {n : ℕ} {D : ℝ} {W : Set (Frequency (n+1))}
    (hD : 0 ≤ D) (ht : (n:ℝ)+2 < τ)
    (hb : ∀ x ∈ W, ∀ j, |x j| ≤ D) (hW : IsCompact W) (hv : 0 < volume W) :
    ∃ g₀ : ℝ, 0 < g₀ ∧ g₀ ≤ 1 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ g₀ → ∀ a : ℕ → Frequency (n+1) → ℕ → ℝ,
      (∀ m, RegularOn (prior W τ (dyadicGap γ) dyadicCut a m) (a m)) →
      Tracks W τ (dyadicGap γ) dyadicCut (dyadicDrift γ τ) a →
      let G := survives W τ (dyadicGap γ) dyadicCut a
      IsCompact G ∧ 0 < volume G ∧
      volume (W \ G) ≤ ENNReal.ofReal (pairCost n D τ * γ) ∧
      ∃ A, SpectralLimit G τ (γ/2) (dyadicDrift γ τ) a A ∧
      ∀ (ι : Type) (φ : ι → ℕ) (ρ σ : ℝ), 0 < σ → 2*σ < ρ →
        ∀ F : Data (n+1) (ι × ι), Wiener ρ F → ShellFamily γ τ ρ σ G φ a A F := by
  obtain ⟨g₀,h₀,h₁,E⟩ := dyadic_exhaustion hD ht hb hW hv
  refine ⟨g₀,h₀,h₁,?_⟩
  intro γ hg hu a ha hd
  obtain ⟨hc,hp,hl,A,hA⟩ := E γ hg hu a ha hd
  refine ⟨hc,hp,hl,A,hA,?_⟩
  intro ι φ ρ σ hs _ F hf
  exact shells_on_survivors hg (hu.trans h₁) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    ha hA φ hs hf

end KAMDrift

end
end

/- KAMDouble.Type -/
section
noncomputable section
namespace KAMDrift.Double
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
variable {d : ℕ}

/-- The antiunitary swapping partners reverses the sign of the generator
at opposite phases. Anti-linearity already reverses the Fourier character. -/
def TR (F : MatrixData d) : Prop :=
  ∀ k i j, sgn i * sgn j * star (F k (mate i,mate j)) = - F k (i,j)

def stepRoot (a : ℕ → ℝ) (F : MatrixData d) (i : ℕ) := a i - (F 0 (2*i,2*i)).im

end KAMDrift.Double

end
end

/- KAMUnit.Trace -/
section

/-! Recovery of the individual matrix coefficients from real-angle values.
The Fourier integral uses Haar probability on the unit torus. -/

noncomputable section
namespace KAMDrift
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite UnitAddTorus MeasureTheory

variable {d : ℕ} {ρ : ℝ} {F : MatrixData d}

private theorem character_integral (k n : Mode d) :
    (∫ x, mFourier n x * mFourier (-k) x ∂torusMeasure d) = if k = n then 1 else 0 := by
  have he := (orthonormal_iff_ite.mp orthonormal_mFourier) k n
  simp only [ContinuousMap.inner_toLp,← mFourier_neg] at he
  exact he

/-- Scalar evaluation commutes with synthesis and recovery of a Fourier mode. -/
theorem modes_entry (hr : 0 < ρ) (hf : Wiener ρ F) (p : ℕ × ℕ) (k : Mode d) :
    modes (fun z => synth F z p) k = F k p := by
  let f (n : Mode d) (x : Tor d) := mFourier n x * mFourier (-k) x * F n p
  have hb (n : Mode d) (x : Tor d) : ‖f n x‖ = ‖F n p‖ := by
    simp only [f,norm_mul,char_norm,one_mul]
  have hi (n : Mode d) : Integrable (f n) (torusMeasure d) := by
    have hc : Continuous (f n) :=
      ((mFourier n).continuous.mul (mFourier (-k)).continuous).mul continuous_const
    exact Integrable.of_bound hc.aestronglyMeasurable ‖F n p‖ (.of_forall fun x => (hb n x).le)
  have hs : Summable (fun n => ∫ x, ‖f n x‖ ∂torusMeasure d) := by
    simp only [hb,integral_const,probReal_univ,one_smul]
    have h0 := ((hf.summable (zero_mem d hr)).hasSum.mapL (atSite p)).summable.norm
    simpa only [plane,map_zero,Complex.exp_zero,one_smul] using! h0
  unfold modes
  rw [as_integral]
  calc
    _ = ∫ x, ∑' n, f n x ∂torusMeasure d := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      let θ := Function.surjInv (wrap_surjective d) x
      have hz := (real_lift θ).mem hr
      have hc : synth F (lift θ) p = ∑' n, plane n (lift θ) * F n p :=
        ((hf.summable hz).hasSum.mapL (atSite p)).tsum_eq.symm
      unfold sectionAt
      dsimp only
      rw [add_zero,hc,← tsum_mul_left]
      apply tsum_congr
      intro n
      have he : mFourier n x = plane n (lift θ) := by
        rw [← unit_wave,show wrap θ = x from Function.surjInv_eq (wrap_surjective d) x]
      dsimp only [f]
      rw [he]
      ring
    _ = ∑' n, ∫ x, f n x ∂torusMeasure d :=
      (integral_tsum_of_summable_integral_norm hi hs).symm
    _ = _ := by
      simp only [f,integral_mul_const,character_integral,ite_mul,one_mul,zero_mul]
      simp

theorem anti_of_real (hr : 0 < ρ) (hf : Wiener ρ F)
    (h : ∀ (θ : Frequency d) (i j : ℕ),
      star (synth F (lift θ) (j,i)) = -synth F (lift θ) (i,j)) : Anti F := by
  intro k i j
  rw [← modes_entry hr hf (j,i) (-k),← modes_entry hr hf (i,j) k]
  unfold modes
  rw [as_integral,as_integral,Complex.star_def,← integral_conj,← integral_neg]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  unfold sectionAt
  dsimp only
  rw [add_zero,map_mul,← mFourier_neg,neg_neg]
  rw [← Complex.star_def,h,mul_neg]

theorem anti_iff_real (hr : 0 < ρ) (hf : Wiener ρ F) :
    Anti F ↔ ∀ (θ : Frequency d) (i j : ℕ),
      star (synth F (lift θ) (j,i)) = -synth F (lift θ) (i,j) :=
  ⟨fun ha θ => synth_anti_real hf ha θ ((real_lift θ).mem hr), anti_of_real hr hf⟩

end KAMDrift

end
end

/- KAMDouble.Reversal -/
section

/-! Physical time-reversal symmetry, both directions of Fourier recovery,
and the action on solutions for arbitrary Hilbert space data. -/
noncomputable section
namespace KAMDrift.Double
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite UnitAddTorus MeasureTheory

variable {d : ℕ} {ρ : ℝ} {F : MatrixData d} {ω θ : Frequency d}
    {a : ℕ → ℝ} {u : ℝ → V}

/-- Physical symmetry at opposite real phases, with the generator convention. -/
def Reverses (F : MatrixData d) : Prop :=
  ∀ (θ : Frequency d) (x : V),
    J (mv (synth F (lift θ)) x) = -mv (synth F (lift (-θ))) (J x)

theorem TR.real_entry (ht : TR F) (hr : 0 < ρ) (hf : Wiener ρ F)
    (θ : Frequency d) (i j : ℕ) :
    sgn i * sgn j * star (synth F (lift θ) (mate i,mate j)) =
      -synth F (lift (-θ)) (i,j) := by
  have hc (φ : Frequency d) (p : ℕ × ℕ) :
      synth F (lift φ) p = ∑' k, plane k (lift φ) * F k p :=
    ((hf.summable ((real_lift φ).mem hr)).hasSum.mapL (atSite p)).tsum_eq.symm
  rw [hc,hc,tsum_star,← tsum_mul_left,← tsum_neg]
  apply tsum_congr
  intro k
  rw [star_mul,← mul_assoc,ht k i j,plane_neg_lift]
  ring

theorem TR.reverses (ht : TR F) (hr : 0 < ρ) (hf : Wiener ρ F) : Reverses F := by
  intro θ x
  rw [← neg_apply,← map_neg]
  apply J_mv
  intro i j
  rw [lp.coeFn_neg,Pi.neg_apply,ht.real_entry hr hf]

private theorem J_single_partner (j : ℕ) :
    J (lp.single 2 (mate j) (1 : ℂ)) = lp.single 2 j (sgn j) := by
  apply lp.ext
  funext i
  rw [J_apply]
  by_cases h : i = j
  · subst i
    rw [lp.single_apply_self,lp.single_apply_self,star_one,mul_one]
  have he : mate i ≠ mate j := fun e => h (by simpa only [mate_mate] using congrArg mate e)
  rw [lp.single_apply_ne _ _ _ he,lp.single_apply_ne _ _ _ h,star_zero,mul_zero]

theorem Reverses.real_entry (h : Reverses F) (θ : Frequency d) (i j : ℕ) :
    sgn i * sgn j * star (synth F (lift θ) (mate i,mate j)) =
      -synth F (lift (-θ)) (i,j) := by
  have e := congrArg (fun v : V => v i) (h θ (lp.single 2 (mate j) (1 : ℂ)))
  dsimp only at e
  rw [J_apply,mv_single,mul_one,J_single_partner,lp.coeFn_neg,Pi.neg_apply,mv_single] at e
  calc
    _ = (sgn i * star (synth F (lift θ) (mate i,mate j))) * sgn j := by ring
    _ = -(synth F (lift (-θ)) (i,j) * (sgn j * sgn j)) := by rw [e]; ring
    _ = _ := by rw [sgn_sq,mul_one]

private theorem reversed_synth (F : MatrixData d) (θ : Frequency d) :
    synth (fun k => F (-k)) (lift θ) = synth F (lift (-θ)) := by
  unfold synth
  rw [← (Equiv.neg (Mode d)).tsum_eq (fun k => plane k (lift (-θ)) • F k)]
  apply tsum_congr
  intro k
  change plane k (lift θ) • F (-k) = plane (-k) (lift (-θ)) • F (-k)
  rw [plane_neg_lift,show star (plane (-k) (lift θ)) = plane (- -k) (lift θ)
    from (real_lift θ).plane_conj (-k),neg_neg]

theorem Reverses.tr (h : Reverses F) (hr : 0 < ρ) (hf : Wiener ρ F) : TR F := by
  have hg : Wiener ρ (fun k => F (-k)) := by
    have hh := (Equiv.neg (Mode d)).summable_iff.mpr hf
    simpa [Wiener,Function.comp_def,stripWeight,length₁] using hh
  intro k i j
  have g := modes_entry hr hg (i,j) (-k)
  rw [neg_neg] at g
  rw [← modes_entry hr hf (mate i,mate j) k,← g]
  unfold modes
  rw [as_integral,as_integral,Complex.star_def,← integral_conj,← integral_const_mul,← integral_neg]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  unfold sectionAt
  dsimp only
  rw [add_zero,reversed_synth,map_mul,← mFourier_neg,← Complex.star_def]
  rw [← mul_neg,← h.real_entry _ i j]
  ring

theorem tr_iff_reverses (hr : 0 < ρ) (hf : Wiener ρ F) : TR F ↔ Reverses F :=
  ⟨fun h => h.reverses hr hf,fun h => h.tr hr hf⟩

private theorem lift_path (ω θ : Frequency d) (t : ℝ) :
    path ω (lift θ) t = lift (θ+t • ω) := by
  funext i
  simp [path,lift,Complex.real_smul]

/-- The reversal changes time and initial phase together. -/
theorem Reverses.trajectory (h : Reverses F)
    (hu : IsTrajectory ω (twice a) (synth F) (lift θ) u) :
    IsTrajectory ω (twice a) (synth F) (lift (-θ)) (fun t => J (u (-t))) := by
  refine ⟨J.continuous.comp (hu.1.comp continuous_neg),?_⟩
  intro t i
  have hd := (hu.2 (-t) (mate i)).scomp t (hasDerivAt_neg' t)
  rw [neg_one_smul] at hd
  have hc := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hd).const_mul (sgn i)
  have he := congrArg (fun v : V => v i) (h (θ+(-t) • ω) (u (-t)))
  dsimp only at he
  rw [J_apply,lp.coeFn_neg,Pi.neg_apply,neg_add,neg_smul,neg_neg] at he
  change HasDerivAt (fun s => J (u (-s)) i)
    (sgn i * star (-(mv (synth F (path ω (lift θ) (-t))) (u (-t)) (mate i) -
    symbol (twice a (mate i)) * u (-t) (mate i)))) t at hc
  have hθ : twice a (mate i) = twice a i := by simp [twice,shell_mate]
  have hs (s : ℝ) : star (symbol s) = -symbol s := by simp [symbol]
  rw [lift_path,neg_smul,star_neg,star_sub,star_mul',hs,hθ,mul_neg,mul_sub,he] at hc
  rw [lift_path]
  convert hc using 1
  rw [J_apply]
  ring


open scoped InnerProductSpace

/-- Conservation at any amplitude and frequency, for given coordinate solutions.
The derivative is taken only after removal of the unbounded diagonal. -/
theorem real_inner_constant (hr : 0 < ρ) (hf : Wiener ρ F) (ha : Anti F)
    {v : ℝ → V} (hu : IsTrajectory ω a (synth F) (lift θ) u)
    (hv : IsTrajectory ω a (synth F) (lift θ) v) (t : ℝ) :
    ⟪u t,v t⟫_ℂ = ⟪u 0,v 0⟫_ℂ := by
  have hp : ContinuousOn (synth F) (strip d (ρ-ρ/2)) :=
    fun z hz => (hf.derivative (half_pos hr) hz).continuousAt.continuousWithinAt
  have hz : lift θ ∈ strip d (ρ-ρ/2) := (real_lift θ).mem (by linarith)
  have hi (s : ℝ) (x y : V) : ⟪rotateR a (-s) x,rotateR a (-s) y⟫_ℂ = ⟪x,y⟫_ℂ :=
    (freeUnitary a (-s)).inner_map_map x y
  let f := fun s => ⟪unperturb a u s,unperturb a v s⟫_ℂ
  have h (s : ℝ) : HasDerivAt f 0 s := by
    have hs := HasDerivAt.inner ℂ (hu.ode hp hz s) (hv.ode hp hz s)
    rw [← pulled,← pulled] at hs
    have e : ⟪unperturb a u s,rotateR a (-s) (mv (synth F (path ω (lift θ) s)) (v s))⟫_ℂ +
        ⟪rotateR a (-s) (mv (synth F (path ω (lift θ) s)) (u s)),unperturb a v s⟫_ℂ = 0 := by
      rw [unperturb,unperturb,hi,hi,lift_path]
      rw [mv_skew_inner (synth_anti_real hf ha _ ((real_lift _).mem hr)),add_neg_cancel]
    rw [e] at hs
    exact hs
  have he := is_const_of_deriv_eq_zero (f := f) (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  exact (hi t _ _).symm.trans (he.trans (hi 0 _ _))

/-- At the time-reversal fixed phase, a trajectory and its reversed partner
are orthogonal at equal times without a nonresonance assumption. -/
theorem Reverses.orthogonal_pair (h : Reverses F) (hr : 0 < ρ) (hf : Wiener ρ F)
    (ha : Anti F) (hu : IsTrajectory ω (twice a) (synth F) (lift 0) u) (t : ℝ) :
    ⟪u t,J (u (-t))⟫_ℂ = 0 := by
  have hv := h.trajectory hu
  rw [neg_zero] at hv
  exact (real_inner_constant hr hf ha hu hv t).trans (by rw [neg_zero,J_orthogonal])

end KAMDrift.Double

end
end

/- KAMBlocks.BlockFlow -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

open scoped InnerProductSpace
variable {B : HS} {H : Point d → HS}

def basisFlow (a : ℕ → ℝ) (B : HS) (w : V) (t : ℝ) := rotateR a t (orbit B w t)

theorem orbit_preserves (h : ∀ i j, star (B (j,i)) = -B (i,j)) (v w : V) (t : ℝ) :
    ⟪orbit B v t,orbit B w t⟫_ℂ = ⟪v,w⟫_ℂ := by
  let f := fun s => ⟪orbit B v s,orbit B w s⟫_ℂ
  have hv (s : ℝ) : HasDerivAt f 0 s := by
    have hd := HasDerivAt.inner ℂ (orbit_deriv B v s) (orbit_deriv B w s)
    rw [mv_skew_inner h,add_neg_cancel] at hd
    exact hd
  have he := is_const_of_deriv_eq_zero (f := f) (fun s => (hv s).differentiableAt)
    (fun s => (hv s).deriv) t 0
  simpa [f,orbit_zero] using he

theorem basis_norm (h : ∀ i j, star (B (j,i)) = -B (i,j)) (a : ℕ → ℝ) (w : V) (t : ℝ) :
    ‖basisFlow a B w t‖ = ‖w‖ := by
  rw [basisFlow,norm_rotateR,norm_eq_sqrt_re_inner (𝕜 := ℂ) (orbit B w t),
    orbit_preserves h,norm_eq_sqrt_re_inner (𝕜 := ℂ) w]

theorem stable_block (h : ∀ i j, a i ≠ a j → B (i,j) = 0) (t : ℝ) :
    rotateR (diff a) t B = B := by
  apply lp.ext
  funext ⟨i,j⟩
  rw [rotateR_apply]
  by_cases he : a i = a j
  · simp [diff,he,symbol]
  · rw [h i j he,mul_zero]

theorem basis_solution (h : ∀ i j, a i ≠ a j → B (i,j) = 0)
    (ω : Frequency d) (z : Point d) (w : V) :
    IsTrajectory ω a (fun _ => B) z (basisFlow a B w) := by
  have hc : Continuous (orbit B w) :=
    continuous_iff_continuousAt.mpr fun t => (orbit_deriv B w t).continuousAt
  refine ⟨(rotateR_continuous a).comp (continuous_id.prodMk hc),fun t => ?_⟩
  apply unframe a (u:=basisFlow a B w) (v:=fun u => mv B (basisFlow a B w u))
  have he : (fun u => rotateR a (-u) (basisFlow a B w u)) = orbit B w := by
    funext u
    rw [basisFlow,← rotateR_add,neg_add_cancel,rotateR_zero]
  rw [he,basisFlow,rotate_mat,stable_block h]
  exact orbit_deriv B w t

theorem Form.approximate (J : Form ω a F ρ s M g q B H R) (θ : Frequency d) (w : V) :
    ∃ E : ℝ → V, Forced ω a (synth F) (lift θ)
      (fun t => Gauge (H (path ω (lift θ) t)) (basisFlow a B w t)) E ∧
      ∀ t, ‖E t‖ ≤ 4*q*M*‖w‖ := by
  have hs := J.positive
  have hl := half_lt_self hs
  have hz := (real_lift θ).mem (half_pos hs)
  have hv := basis_solution J.off ω (lift θ) w
  have hc := wiener_cont J.residual hl
  let e := fun t => -(mv (synth R (path ω (lift θ) t)) (basisFlow a B w t))
  have he : Forced ω a (fun z => B + synth R z) (lift θ) (basisFlow a B w) e := by
    refine ⟨hv.1,((mv.continuous.comp (hc.comp_continuous (path_cont _ _)
      (path_mem hz ω))).clm_apply hv.1).neg,fun t i => ?_⟩
    simp only [map_add,add_apply,e,add_neg_cancel_right]
    exact hv.2 t i
  have hE := (J.conjugacy _ (half_pos hs) hl).forced (wiener_cont J.input (hl.trans_le J.width))
    (continuousOn_const.add hc) hz he
  refine ⟨_,hE,fun t => ?_⟩
  have hp : path ω (lift θ) t = lift (θ+t • ω) := by
    funext i; simp [path,lift,Complex.real_smul]
  rw [hp,J.unitary]
  unfold e
  rw [norm_neg]
  apply (mv_bound _ _).trans
  rw [basis_norm J.skew]
  exact mul_le_mul_of_nonneg_right ((J.residual.norm_synth
    (path_mem ((real_lift θ).mem hs) ω t)).trans J.small) (norm_nonneg _)

end KAMDrift.MatrixNF

end
end

/- KAMBlocks.Shadow -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

variable {B : HS} {H : Point d → HS}

def packet (ω : Frequency d) (a : ℕ → ℝ) (B : HS) (H : Point d → HS)
    (θ : Frequency d) (w : V) (t : ℝ) :=
  Gauge (H (path ω (lift θ) t)) (basisFlow a B w t)

theorem packet_initial (ω θ : Frequency d) (a : ℕ → ℝ) (B : HS)
    (H : Point d → HS) (w : V) :
    packet ω a B H θ w 0 = Gauge (H (lift θ)) w := by
  rw [packet,path_zero,basisFlow,orbit_zero,rotateR_zero]

theorem Form.shadow (J : Form ω a F ρ s M g q B H R) (θ : Frequency d) (x : V) :
    ∃ (w : V) (u : ℝ → V), Gauge (H (lift θ)) w = x ∧ ‖w‖ = ‖x‖ ∧
      IsTrajectory ω a (synth F) (lift θ) u ∧ u 0 = x ∧
      (∀ v, IsTrajectory ω a (synth F) (lift θ) v → v 0 = x → v = u) ∧
      ∀ t : ℝ, ‖u t‖ = ‖x‖ ∧
        ‖u t - packet ω a B H θ w t‖ ≤ 4*q*M*‖x‖*|t| := by
  have hr := J.positive.trans_le J.width
  have ht := half_lt_self J.positive
  have hz := (real_lift θ).mem (half_pos J.positive)
  obtain ⟨Q,hQ⟩ := (J.conjugacy _ (half_pos J.positive) ht).inverse _ hz
  let w := Q x
  have hw : Gauge (H (lift θ)) w = x := (hQ.2 x).2
  have hn : ‖w‖ = ‖x‖ := (J.unitary θ w).symm.trans (congrArg norm hw)
  obtain ⟨u,⟨hu,h0⟩,he⟩ := trajectory_strip ω a (wiener_cont J.input (ht.trans_le J.width))
    (fun _ hy => J.input.norm_synth (mem_larger hy (ht.le.trans J.width))) hz x
  obtain ⟨e,hv,hb⟩ := J.approximate θ w
  refine ⟨w,u,hw,hn,hu,h0,fun v h k => he v ⟨h,k⟩,fun t => ⟨?_,?_⟩⟩
  · rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (u t),Double.real_inner_constant hr J.input J.anti hu hu,
      h0,norm_eq_sqrt_re_inner (𝕜 := ℂ) x]
  · have hinit : packet ω a B H θ w 0 = u 0 := by rw [packet_initial,hw,h0]
    rw [norm_sub_rev,← hn]
    exact forced_stability hr J.input J.anti hu hv hinit hb t

/-- For a positive amplitude cap, the window below makes the error
smaller than η times the initial norm. -/
theorem Form.long_window (J : Form ω a F ρ s M g q B H R) (θ : Frequency d) (x : V)
    (hq : 0 < q) (hm : 0 < M) (η : ℝ) :
    ∃ (w : V) (u : ℝ → V), Gauge (H (lift θ)) w = x ∧
      IsTrajectory ω a (synth F) (lift θ) u ∧ u 0 = x ∧
      ∀ t : ℝ, |t| ≤ η / (4*q*M) → ‖u t - packet ω a B H θ w t‖ ≤ η*‖x‖ := by
  obtain ⟨w,u,hw,_,hu,h0,_,hs⟩ := J.shadow θ x
  refine ⟨w,u,hw,hu,h0,fun t ht => (hs t).2.trans ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀' (by positivity : 0 < 4*q*M)).mp ht)
    (norm_nonneg _)

end KAMDrift.MatrixNF

end
end

/- KAMBlocks.Budget -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

/-- A continuous cutoff, tested only against integral Fourier lengths. -/
def budget (τ ξ : ℝ) := (1/(32*ξ))^(1/τ) - 1

theorem budget_spec {ξ : ℝ} (hg : 0 < γ) (ht : 0 < τ) (hl : γ ≤ ξ)
    (hu : ξ ≤ 1/32) (hm : M ≤ γ^2) :
    0 ≤ budget τ ξ ∧ γ/(1+budget τ ξ)^τ = 32*γ*ξ ∧
    (γ/(1+budget τ ξ)^τ)⁻¹*M ≤ γ/(32*ξ) ∧ γ/(32*ξ) ≤ 1/32 := by
  have hx := hg.trans_le hl
  have ht1 : 1 ≤ 1/(32*ξ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h0 : 0 ≤ budget τ ξ := sub_nonneg.mpr (Real.one_le_rpow ht1 (by positivity))
  have hb : γ/(1+budget τ ξ)^τ = 32*γ*ξ := by
    rw [budget,show ∀ x : ℝ, 1+(x-1)=x from fun x => by ring,← Real.rpow_mul (by positivity),one_div_mul_cancel ht.ne',
      Real.rpow_one,div_div_eq_mul_div]
    ring
  refine ⟨h0,hb,?_,?_⟩
  · rw [hb,inv_mul_le_iff₀ (by positivity)]
    exact hm.trans_eq (by field_simp)
  · rw [div_le_iff₀ (by positivity)]
    linarith

theorem classical_band {ξ : ℝ} (h : Gap γ τ ω (diff a)) (hp : Separated γ (diff a))
    (hg : 0 < γ) (ht : 0 < τ) (hl : γ ≤ ξ) (hu : ξ ≤ 1/32) (hr : 0 < ρ)
    (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M) (hγ : M ≤ γ^2) :
    ∃ B H R, Form ω a F ρ (ρ/2) M (32*γ*ξ) (Real.exp (-(ρ/2)*budget τ ξ)) B H R ∧
      ∀ z ∈ strip d ρ, ‖H z‖ ≤ γ/(8*ξ) := by
  obtain ⟨hn,he,hs,ht'⟩ := budget_spec hg ht hl hu hγ
  obtain ⟨B,H,R,J⟩ := finite_band (KAMDrift.Gap.upto h _) hp hg ht.le hn hr hf ha hm
    (hs.trans ht')
  refine ⟨B,H,R,he ▸ J,fun z hz => ?_⟩
  apply (J.close z hz).trans
  linarith [show γ/(8*ξ) = 4*(γ/(32*ξ)) by ring]

end KAMDrift.MatrixNF

end
end

/- KAMBlocks.Sharp -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

open Cay
variable {σ : ℝ} {B : HS} {H : Point d → HS}

/-- Recover the original Diophantine price on a thinner strip, independent
of the cutoff used in the contraction. -/
theorem Transport.interior {hρ : 0 ≤ ρ} {hf : Wiener ρ F} {e : W d}
    {h : Active g ω a (fun k => length₁ k ≤ N)} (t : Transport h hρ hf M e)
    (hu : UpTo γ τ N ω a) (hp : Separated γ (diff a)) (hg : 0 < γ)
    (ht : 0 < τ) (hs : 0 < σ) (hsmall : g⁻¹*M ≤ 1/32) (hz : z ∈ strip d (ρ-σ)) :
    ‖turn h ρ e z‖ ≤ 4*price γ τ σ*M := by
  have he : generator h ρ e = bandInverse hu.band hp hg (raw ρ e) := by
    funext k
    apply lp.ext
    funext i
    rw [band_apply]
    simp only [generator,raw,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Active.inv_apply,cut]
    split <;> simp [solve,mul_div_assoc]
  have hw : Wiener ρ (generator h ρ e) := raw_wiener _ _
  have hx : size ρ (generator h ρ e) ≤ 1/4 := t.gen_size.trans (by linarith)
  have hz' := mem_larger hz (sub_le_self ρ hs.le)
  apply (gauge_bound ((gauge_spec hρ hw hx).2 z hz') ((hw.norm_synth hz').trans hx)).trans
  obtain ⟨hw',hb⟩ := band_wiener hu.band hp hg ht hs (raw_wiener ρ e)
  rw [he]
  rw [raw_size] at hb
  have h0 := ((hw'.norm_synth hz).trans hb).trans
    (mul_le_mul_of_nonneg_left t.bound (price_pos hg ht hs).le)
  linarith

theorem sharp_band (h : UpTo γ τ N ω a) (hp : Separated γ (diff a))
    (hg : 0 < γ) (ht : 0 < τ) (hn : 0 ≤ N) (hr : 0 < ρ)
    (hf : Wiener ρ F) (ha : Anti F) (hm : size ρ F ≤ M)
    (hsmall : (γ/(1+N)^τ)⁻¹*M ≤ 1/32) :
    ∃ B H R, Form ω a F ρ (ρ/2) M (γ/(1+N)^τ) (Real.exp (-(ρ/2)*N)) B H R ∧
      ∀ σ : ℝ, 0 < σ → ∀ z ∈ strip d (ρ-σ), ‖H z‖ ≤ 4*price γ τ σ*M := by
  obtain ⟨e,t⟩ := construct (active_band h hp hg ht.le hn) hr.le hf ha hm hsmall
  have hb := tail_cut d N ρ (half_pos hr)
  rw [sub_half] at hb
  obtain ⟨R,hR⟩ := t.realize hb (half_pos hr) ha hm hsmall
  exact ⟨_,_,R,hR,fun _ hs _ hz => t.interior h hp hg ht hs hsmall hz⟩

/-- Compare with the untransformed block flow starting at exactly x. -/
theorem Form.direct (J : Form ω a F ρ s M g q B H R) (θ : Frequency d) (x : V)
    {C : ℝ} (hc : ∀ z ∈ strip d s, ‖H z‖ ≤ C) :
    ∃ u, IsTrajectory ω a (synth F) (lift θ) u ∧ u 0 = x ∧
      ∀ t : ℝ, ‖u t - basisFlow a B x t‖ ≤ (2*C + 4*q*M*|t|)*‖x‖ := by
  obtain ⟨w,u,hi,hw,hu,h0,_,hh⟩ := J.shadow θ x
  have hz := (real_lift θ).mem J.positive
  have ha (z : Point d) (h : z ∈ strip d s) (v : V) :
      ‖Gauge (H z) v - v‖ ≤ C*‖v‖ := by
    rw [Gauge,add_sub_cancel_left]
    exact (mv_bound _ _).trans (mul_le_mul_of_nonneg_right (hc z h) (norm_nonneg _))
  have hinit := ha _ hz w
  rw [hi,hw,norm_sub_rev] at hinit
  refine ⟨u,hu,h0,fun t => ?_⟩
  have h1 := ha _ (path_mem hz ω t) (basisFlow a B w t)
  rw [basis_norm J.skew,hw] at h1
  have h2 : ‖basisFlow a B w t - basisFlow a B x t‖ ≤ C*‖x‖ := by
    have eq : basisFlow a B w t - basisFlow a B x t = basisFlow a B (w-x) t := by
      simp only [basisFlow,orbit,map_sub,rotateR_sub]
    rw [eq,basis_norm J.skew]
    exact hinit
  apply (norm_sub_le_norm_sub_add_norm_sub _ (packet ω a B H θ w t) _).trans
  apply (add_le_add (hh t).2 ((norm_sub_le_norm_sub_add_norm_sub _ (basisFlow a B w t) _).trans
    (add_le_add h1 h2))).trans_eq
  ring

end KAMDrift.MatrixNF

end
end

/- KAMBlocks.Sylvester -/
section

/-! Quantitative Sylvester inversion for two independent Hilbert–Schmidt
blocks. No commutation or simultaneous choice of eigenbasis is required. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Divisor KAMInfinite

variable {g δ δ' : ℝ} {A B A' B' : HS} {R S : HS →L[ℂ] HS}

def exchange (A B : HS) : HS →L[ℂ] HS := mm A - mm.flip B

theorem exchange_apply (A B X : HS) :
    exchange A B X = mm A X - mm X B := rfl

theorem exchange_bound (A B : HS) : ‖exchange A B‖ ≤ ‖A‖ + ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
  rw [exchange_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (mm_bound _ _)
    ((mm_bound _ _).trans_eq (mul_comm _ _)))

def sylvester (δ : ℝ) (A B : HS) : HS →L[ℂ] HS :=
  symbol δ • (1 : HS →L[ℂ] HS) + exchange A B

theorem sylvester_apply (δ : ℝ) (A B X : HS) :
    sylvester δ A B X = symbol δ • X + mm A X - mm X B := by
  rw [add_sub_assoc]
  rfl

theorem sylvester_change (δ δ' : ℝ) (A B A' B' : HS) :
    ‖sylvester δ A B - sylvester δ' A' B'‖ ≤ |δ-δ'| + ‖A-A'‖ + ‖B-B'‖ := by
  have he : sylvester δ A B - sylvester δ' A' B' = sylvester (δ-δ') (A-A') (B-B') := by
    apply ContinuousLinearMap.ext
    intro X
    rw [sub_apply,sylvester_apply,sylvester_apply,sylvester_apply,map_sub,sub_apply,
      map_sub (mm X),show symbol (δ-δ') = symbol δ - symbol δ' by
        simp [symbol,mul_sub],sub_smul]
    abel
  rw [he,add_assoc]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
  change ‖symbol (δ-δ') • X + exchange (A-A') (B-B') X‖ ≤ _
  rw [add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_symbol]
  exact add_le_add le_rfl (((exchange _ _).le_opNorm X).trans
    (mul_le_mul_of_nonneg_right (exchange_bound _ _) (norm_nonneg _)))

structure SylvesterInverse (g δ : ℝ) (A B : HS) (R : HS →L[ℂ] HS) : Prop where
  bound : ‖R‖ ≤ 2/g
  left : ∀ X, R (sylvester δ A B X) = X
  right : ∀ X, sylvester δ A B (R X) = X

/-- A single inverse works for every forcing, with no dependence on block sizes. -/
theorem sylvester_inverse (hg : 0 < g) (hd : g ≤ |δ|) (hs : ‖A‖+‖B‖ ≤ g/2) :
    ∃ R, SylvesterInverse g δ A B R := by
  let z := symbol δ
  have hz : g ≤ ‖z‖ := by rwa [show z = symbol δ from rfl,norm_symbol]
  have hpos := hg.trans_le hz
  have hne : z ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
  let L := -(z⁻¹ • exchange A B)
  have hL : ‖L‖ ≤ 1/2 := by
    rw [show L = -(z⁻¹ • exchange A B) from rfl,norm_neg,norm_smul,norm_inv,inv_mul_le_iff₀ hpos]
    linarith [exchange_bound A B]
  obtain ⟨Q,hQ,hI⟩ := small_inverse L hL
  have scale (X : HS) : z⁻¹ • sylvester δ A B X = X - L X := by
    change z⁻¹ • (z • X + exchange A B X) = X - -(z⁻¹ • exchange A B X)
    rw [smul_add,inv_smul_smul₀ hne,sub_neg_eq_add]
  refine ⟨z⁻¹ • Q,?_,fun X => ?_,fun X => ?_⟩
  · rw [norm_smul,norm_inv,inv_mul_le_iff₀ hpos]
    exact hQ.trans (le_trans (by rw [mul_div_cancel₀ _ hg.ne'] : 2 ≤ g*(2/g))
      (mul_le_mul_of_nonneg_right hz (by positivity)))
  · change z⁻¹ • Q (sylvester δ A B X) = X
    rw [← map_smul,scale,(hI X).1]
  · change sylvester δ A B (z⁻¹ • Q X) = X
    rw [map_smul,scale,(hI X).2]


theorem SylvesterInverse.solve (h : SylvesterInverse g δ A B R) (F : HS) :
    ∃! X : HS, symbol δ • X + mm A X - mm X B = F := by
  simp only [← sylvester_apply]
  refine ⟨R F,h.right _,fun X hX => ?_⟩
  rw [← hX,h.left]

theorem SylvesterInverse.estimate (h : SylvesterInverse g δ A B R) (F : HS) :
    ‖R F‖ ≤ 2/g * ‖F‖ :=
  (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right h.bound (norm_nonneg _))

/-- Resolvent identity in a fixed physical frame, including both moving blocks. -/
theorem SylvesterInverse.difference (h : SylvesterInverse g δ A B R)
    (h' : SylvesterInverse g δ' A' B' S) :
    ‖R-S‖ ≤ (2/g)^2 * (|δ-δ'| + ‖A-A'‖ + ‖B-B'‖) := by
  have hi : R-S = R.comp ((sylvester δ' A' B' - sylvester δ A B).comp S) := by
    apply ContinuousLinearMap.ext
    intro F
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,sub_apply,
      sub_apply,map_sub,h'.right,h.left]
  have ht := (norm_nonneg R).trans h.bound
  have hp : ‖sylvester δ' A' B' - sylvester δ A B‖ ≤ |δ-δ'| + ‖A-A'‖ + ‖B-B'‖ := by
    rw [norm_sub_rev]
    exact sylvester_change _ _ _ _ _ _
  rw [hi]
  refine (R.opNorm_comp_le _).trans ?_
  apply le_trans (mul_le_mul h.bound (((sylvester δ' A' B' - sylvester δ A B).opNorm_comp_le S).trans
    (mul_le_mul hp h'.bound (norm_nonneg _) (by positivity))) (norm_nonneg _) ht)
  exact le_of_eq (by ring)

theorem SylvesterInverse.forcing_difference (h : SylvesterInverse g δ A B R)
    (h' : SylvesterInverse g δ' A' B' S) (F G : HS) :
    ‖R F - S G‖ ≤ 2/g * ‖F-G‖ +
      (2/g)^2 * (|δ-δ'| + ‖A-A'‖ + ‖B-B'‖) * ‖G‖ := by
  rw [show R F - S G = R (F-G) + (R-S) G by rw [map_sub,sub_apply]; abel]
  exact (norm_add_le _ _).trans (add_le_add (h.estimate _)
    (((R-S).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h.difference h') (norm_nonneg _))))

end KAMDrift.MatrixNF


end
end

/- KAMBlocks.SylvesterBand -/
section

/-! The angular band consists of all nonconstant divisors through the cutoff
and every zero-mode off-block divisor. The constant diagonal is retained. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {γ τ N g α β : ℝ}
variable {a b : ι → ℝ} {A B : ι → HS}
variable {R S : Mode d → ι → ι → HS →L[ℂ] HS}

def bandFloor (γ τ N : ℝ) := γ / (max 1 N)^τ

theorem bandFloor_pos (hg : 0 < γ) (τ N : ℝ) : 0 < bandFloor γ τ N := by
  unfold bandFloor
  positivity

def activeBlock (N : ℝ) (k : Mode d) (i j : ι) : Prop :=
  length₁ k ≤ N ∧ (k ≠ 0 ∨ i ≠ j)

def offset (ω : Frequency d) (a : ι → ℝ) (k : Mode d) (i j : ι) :=
  mode k ω + (a i - a j)

theorem offset_floor (h : UpTo γ τ N ω a) (hi : Function.Injective a)
    (hp : Separated γ (diff a)) (ht : 0 ≤ τ)
    {k : Mode d} {i j : ι} (hk : activeBlock N k i j) :
    bandFloor γ τ N ≤ |offset ω a k i j| := by
  rw [bandFloor,div_le_iff₀ (by positivity)]
  by_cases hz : k = 0
  · have hij := hk.2.resolve_left (not_not.mpr hz)
    have he : γ ≤ |a i - a j| := hp (i,j) (sub_ne_zero.mpr (hi.ne hij))
    subst k
    simp only [offset,mode,Pi.zero_apply,Int.cast_zero,zero_mul,Finset.sum_const_zero,zero_add]
    exact he.trans (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow (le_max_left _ _) ht))
  exact (h k hz hk.1 i j).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (hk.1.trans (le_max_right _ _)) ht) (abs_nonneg _))

structure BandSolution (g N : ℝ) (ω : Frequency d) (a : ι → ℝ) (A : ι → HS)
    (R : Mode d → ι → ι → HS →L[ℂ] HS) : Prop where
  pos : 0 < g
  active : ∀ k i j, activeBlock N k i j →
    SylvesterInverse g (offset ω a k i j) (A i) (A j) (R k i j)
  inactive : ∀ k i j, ¬activeBlock N k i j → R k i j = 0

/-- One family of bounded inverses for all sites and all angles in the band.
A shell may itself carry an infinite-dimensional perturbation. -/
theorem moving_band (h : UpTo γ τ N ω a) (hi : Function.Injective a)
    (hp : Separated γ (diff a)) (hg : 0 < γ) (ht : 0 ≤ τ)
    (hs : ∀ i, ‖A i‖ ≤ bandFloor γ τ N / 4) :
    ∃ R, BandSolution (bandFloor γ τ N) N ω a A R := by
  classical
  have hpos := bandFloor_pos hg τ N
  have ex (k : Mode d) (i j : ι) :
      ∃ L : HS →L[ℂ] HS,
        (activeBlock N k i j →
          SylvesterInverse (bandFloor γ τ N) (offset ω a k i j) (A i) (A j) L) ∧
        (¬activeBlock N k i j → L = 0) := by
    by_cases hk : activeBlock N k i j
    · obtain ⟨L,hL⟩ := sylvester_inverse (A:=A i) (B:=A j) hpos
        (offset_floor h hi hp ht hk) (by linarith [hs i,hs j])
      exact ⟨L,fun _ => hL,fun hn => (hn hk).elim⟩
    exact ⟨0,fun he => (hk he).elim,fun _ => rfl⟩
  choose R hR using ex
  exact ⟨R,hpos,fun k i j => (hR k i j).1,fun k i j => (hR k i j).2⟩

theorem BandSolution.bound (h : BandSolution g N ω a A R) (k : Mode d) (i j : ι) :
    ‖R k i j‖ ≤ 2/g := by
  by_cases hk : activeBlock N k i j
  · exact (h.active k i j hk).bound
  rw [h.inactive k i j hk,norm_zero]
  exact div_nonneg zero_le_two h.pos.le

theorem BandSolution.equation (h : BandSolution g N ω a A R) (k : Mode d) (i j : ι)
    (F : HS) [Decidable (activeBlock N k i j)] :
    let X := R k i j F
    symbol (offset ω a k i j) • X + mm (A i) X - mm X (A j) =
      if activeBlock N k i j then F else 0 := by
  dsimp only
  rw [← sylvester_apply]
  split
  · rename_i hk
    exact (h.active k i j hk).right F
  · rename_i hk
    rw [h.inactive k i j hk,zero_apply,map_zero]

theorem BandSolution.difference (h : BandSolution g N ω a A R)
    (h' : BandSolution g N ν b B S) (hn : 0 ≤ N)
    (hp : ∀ i, |a i - b i| ≤ α) (hq : ∀ i, ‖A i - B i‖ ≤ β)
    (k : Mode d) (i j : ι) :
    ‖R k i j - S k i j‖ ≤ (2/g)^2 * (N*‖ω-ν‖ + 2*α + 2*β) := by
  by_cases hk : activeBlock N k i j
  · refine ((h.active k i j hk).difference (h'.active k i j hk)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hx := (mode_sub_le k ω ν).trans (mul_le_mul_of_nonneg_right hk.1 (norm_nonneg _))
    have he : |offset ω a k i j - offset ν b k i j| ≤ N*‖ω-ν‖ + 2*α := by
      unfold offset
      rw [abs_le]
      constructor <;> linarith [abs_le.mp hx,abs_le.mp (hp i),abs_le.mp (hp j)]
    linarith [hq i,hq j]
  rw [h.inactive k i j hk,h'.inactive k i j hk,sub_zero,norm_zero]
  have ha := (abs_nonneg _).trans (hp i)
  have hb := (norm_nonneg _).trans (hq i)
  positivity

end KAMDrift.MatrixNF


end
end

/- KAMBlocks.SylvesterSeries -/
section

/-! Matrix families on the square-summable space of all ordered block pairs.
The estimates sum over angular modes in a weighted Wiener norm. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {N g ρ α β : ℝ}
variable {a b : ι → ℝ} {A B : ι → HS}
variable {R S : Mode d → ι → ι → HS →L[ℂ] HS}

abbrev Blocks (ι : Type) := lp (fun _ : ι × ι => HS) 2
abbrev BlockSeries (d : ℕ) (ι : Type) := Mode d → Blocks ι

def blockWiener (ρ : ℝ) (F : BlockSeries d ι) := Summable fun k => stripWeight ρ k * ‖F k‖
def blockSize (ρ : ℝ) (F : BlockSeries d ι) := ∑' k, stripWeight ρ k * ‖F k‖
def blockSkew (F : BlockSeries d ι) := ∀ k i j,
    star (transHS (F (-k) (j,i))) = -F k (i,j)

variable {F G : BlockSeries d ι}

def BandSolution.response (h : BandSolution g N ω a A R) (F : BlockSeries d ι) :
    BlockSeries d ι := fun k =>
  ⟨fun p => R k p.1 p.2 (F k p),by
    apply (lp.memℓp ((2/g:ℝ) • F k)).mono'
    intro p
    change ‖R k p.1 p.2 (F k p)‖ ≤ ‖(2/g:ℝ) • F k p‖
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg zero_le_two h.pos.le)]
    exact ((R k p.1 p.2).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h.bound k _ _) (norm_nonneg _))⟩

theorem BandSolution.response_apply (h : BandSolution g N ω a A R) (F : BlockSeries d ι)
    (k : Mode d) (i j : ι) : h.response F k (i,j) = R k i j (F k (i,j)) := rfl

private theorem block_dominate {C : ℝ} (hc : 0 ≤ C) (hf : blockWiener ρ F)
    (h : ∀ k i j, ‖G k (i,j)‖ ≤ C * ‖F k (i,j)‖) :
    blockWiener ρ G ∧ blockSize ρ G ≤ C * blockSize ρ F := by
  have hp (k : Mode d) : ‖G k‖ ≤ C * ‖F k‖ := by
    rw [← Real.norm_of_nonneg hc,← norm_smul]
    apply lp.norm_mono (by norm_num)
    rintro ⟨i,j⟩
    change ‖G k (i,j)‖ ≤ ‖C • F k (i,j)‖
    rw [norm_smul,Real.norm_of_nonneg hc]
    exact h k i j
  have ht (k : Mode d) : stripWeight ρ k * ‖G k‖ ≤ C * (stripWeight ρ k * ‖F k‖) := by
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hp k) (Real.exp_pos _).le
  unfold blockWiener at hf
  have hs := (hf.mul_left C).of_nonneg_of_le (fun _ =>
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) ht
  exact ⟨hs,(hs.tsum_le_tsum ht (hf.mul_left C)).trans_eq tsum_mul_left⟩

theorem BandSolution.wiener (h : BandSolution g N ω a A R) (hf : blockWiener ρ F) :
    blockWiener ρ (h.response F) ∧
    blockSize ρ (h.response F) ≤ 2/g * blockSize ρ F := by
  apply block_dominate (div_nonneg zero_le_two h.pos.le) hf
  intro k i j
  exact ((R k i j).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h.bound k i j) (norm_nonneg _))

theorem BandSolution.wiener_difference (h : BandSolution g N ω a A R)
    (h' : BandSolution g N ν b B S) (hn : 0 ≤ N) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hp : ∀ i, |a i - b i| ≤ α) (hq : ∀ i, ‖A i - B i‖ ≤ β)
    (hf : blockWiener ρ F) :
    blockWiener ρ (h.response F - h'.response F) ∧
    blockSize ρ (h.response F - h'.response F) ≤
      (2/g)^2 * (N*‖ω-ν‖ + 2*α + 2*β) * blockSize ρ F := by
  apply block_dominate (by positivity) hf
  intro k i j
  change ‖(R k i j - S k i j) (F k (i,j))‖ ≤ _
  exact ((R k i j - S k i j).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h.difference h' hn hp hq k i j) (norm_nonneg _))

private theorem adj_sylv (δ : ℝ) (A B X : HS) (ha : star (transHS A) = -A)
    (hb : star (transHS B) = -B) :
    star (transHS (sylvester (-δ) B A X)) = sylvester δ A B (star (transHS X)) := by
  rw [sylvester_apply,sylvester_apply]
  have ht (c : ℂ) (U V W : HS) : transHS (c • U + V - W) =
      c • transHS U + transHS V - transHS W := rfl
  rw [ht,star_sub,star_add,star_smul,show star (symbol (-δ)) = symbol δ by simp [symbol],
    mm_transpose,mm_transpose,star_mm,star_mm,ha,hb,map_neg,map_neg,neg_apply]
  abel

/-- The inverse family respects conjugate transpose and mode reversal. -/
theorem BandSolution.skew (h : BandSolution g N ω a A R)
    (ha : ∀ i, star (transHS (A i)) = -A i) (hf : blockSkew F) :
    blockSkew (h.response F) := by
  intro k i j
  rw [h.response_apply,h.response_apply]
  have hm : activeBlock N (-k) j i ↔ activeBlock N k i j := by
    simp [activeBlock,length₁,eq_comm]
  by_cases hk : activeBlock N k i j
  · have he : offset ω a (-k) j i = -offset ω a k i j := by
      rw [offset,offset,show mode (-k) ω = -mode k ω by simp [mode, Finset.sum_neg_distrib]]
      ring
    have h1 := (h.active (-k) j i (hm.mpr hk)).right (F (-k) (j,i))
    rw [he] at h1
    have h2 := congrArg (fun U => star (transHS U)) h1
    dsimp only at h2
    rw [adj_sylv _ _ _ _ (ha i) (ha j),hf k i j] at h2
    calc
      _ = R k i j (-F k (i,j)) := by rw [← h2,(h.active k i j hk).left]
      _ = _ := map_neg _ _
  rw [h.inactive _ _ _ (mt hm.mp hk),h.inactive _ _ _ hk,zero_apply,zero_apply,
    show transHS 0 = 0 from rfl,star_zero,neg_zero]

end KAMDrift.MatrixNF


end
end

/- KAMBlocks.SylvesterAnalytic -/
section

/-! Matrix-valued homological equation after Fourier synthesis. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ι : Type} {ω ν : Frequency d} {N g ρ α β σ : ℝ}
variable {a b : ι → ℝ} {A B : ι → HS}
variable {R S : Mode d → ι → ι → HS →L[ℂ] HS}
variable {F G : BlockSeries d ι} {z : Point d}

open Classical in
def bandForcing (N : ℝ) (F : BlockSeries d ι) : BlockSeries d ι := fun k =>
  ⟨fun p => if activeBlock N k p.1 p.2 then F k p else 0,by
    apply (lp.memℓp (F k)).mono'
    intro p
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _⟩

theorem bandForcing_wiener (N : ℝ) (hf : Wiener ρ F) : Wiener ρ (bandForcing N F) := by
  unfold Wiener at hf ⊢
  refine hf.of_nonneg_of_le (fun k => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    fun k => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  apply lp.norm_mono (by norm_num)
  intro p
  classical
  change ‖if activeBlock N k p.1 p.2 then F k p else 0‖ ≤ ‖F k p‖
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

theorem BandSolution.balance (h : BandSolution g N ω a A R)
    (F : BlockSeries d ι) (k : Mode d) (i j : ι) :
    symbol (mode k ω) • h.response F k (i,j) +
      sylvester (a i - a j) (A i) (A j) (h.response F k (i,j)) =
        bandForcing N F k (i,j) := by
  classical
  have he := h.equation k i j (F k (i,j))
  dsimp only at he
  rw [offset,show symbol (mode k ω + (a i - a j)) =
    symbol (mode k ω) + symbol (a i - a j) by simp [symbol,mul_add],add_smul] at he
  rw [h.response_apply,sylvester_apply,← add_sub_assoc,← add_assoc,he]
  rfl

theorem BandSolution.analytic_equation (h : BandSolution g N ω a A R)
    (hf : Wiener ρ F) (hs : 0 < σ) (hz : z ∈ strip d (ρ-σ)) (i j : ι) :
    let X := synth (h.response F)
    (fderiv ℂ X z (lift ω)) (i,j) + sylvester (a i - a j) (A i) (A j) (X z (i,j)) =
      synth (bandForcing N F) z (i,j) := by
  let E : Blocks ι →L[ℂ] HS := lp.evalCLM ℂ _ _ (i,j)
  let L := E.comp (ContinuousLinearMap.apply ℂ (Blocks ι) (lift ω))
  let T := sylvester (a i - a j) (A i) (A j)
  have hu : Wiener ρ (h.response F) := (h.wiener hf).1
  have hz' := mem_larger hz (sub_le_self _ hs.le)
  have h1 := ((hu.grad_estimate hs).1.summable hz).hasSum.mapL L
  have h2 := (hu.summable hz').hasSum.mapL (T.comp E)
  have h3 := ((bandForcing_wiener N hf).summable hz').hasSum.mapL E
  dsimp only
  rw [(hu.derivative hs hz).fderiv]
  apply (h1.add h2).unique
  refine h3.congr_fun ?_
  intro k
  change ((plane k z • grad (h.response F) k) (lift ω)) (i,j) +
    T ((plane k z • h.response F k) (i,j)) = (plane k z • bandForcing N F k) (i,j)
  simp only [grad,ContinuousLinearMap.smulRight_apply,smul_apply,phase_lift,
    lp.coeFn_smul,Pi.smul_apply,map_smul,← smul_add]
  exact congrArg (fun Y => plane k z • Y) (h.balance F k i j)

structure BlockHomologicalSolution (N g ρ σ : ℝ) (ω : Frequency d) (a : ι → ℝ) (A : ι → HS)
    (F : BlockSeries d ι) (X : Point d → Blocks ι) : Prop where
  hol : DifferentiableOn ℂ X (strip d (ρ-σ))
  periodic : ∀ z (m : Mode d), X (z + lift (fun j => 2*Real.pi*(m j : ℝ))) = X z
  bound : ∀ z ∈ strip d ρ, ‖X z‖ ≤ 2/g * size ρ F
  slope : ∀ z ∈ strip d (ρ-σ), ‖fderiv ℂ X z‖ ≤ loss 1 σ * (2/g * size ρ F)
  domain : ∀ z ∈ strip d (ρ-σ), Memℓp (fun p : ι × ι =>
      sylvester (a p.1 - a p.2) (A p.1) (A p.2) (X z p)) 2
  equation : ∀ z ∈ strip d (ρ-σ), ∀ i j, (fderiv ℂ X z (lift ω)) (i,j) +
    sylvester (a i - a j) (A i) (A j) (X z (i,j)) = synth (bandForcing N F) z (i,j)

theorem BandSolution.analytic (h : BandSolution g N ω a A R)
    (hf : Wiener ρ F) (hs : 0 < σ) :
    BlockHomologicalSolution N g ρ σ ω a A F (synth (h.response F)) := by
  have hu : Wiener ρ (h.response F) := (h.wiener hf).1
  have hb : size ρ (h.response F) ≤ 2/g * size ρ F := (h.wiener hf).2
  refine ⟨fun _ hz => (hu.derivative hs hz).differentiableAt.differentiableWithinAt,
    synth_period_shift _,fun _ hz => (hu.norm_synth hz).trans hb,
    fun _ hz => (hu.derivative_bound hs hz).trans
      (mul_le_mul_of_nonneg_left hb (loss_pos zero_lt_one hs).le),
    ?_,fun _ hz => h.analytic_equation hf hs hz⟩
  intro z hz
  have he : (fun p : ι × ι =>
        sylvester (a p.1 - a p.2) (A p.1) (A p.2) (synth (h.response F) z p)) =
      ⇑(synth (bandForcing N F) z - fderiv ℂ (synth (h.response F)) z (lift ω)) := by
    funext ⟨i,j⟩
    exact eq_sub_of_add_eq' (h.analytic_equation hf hs hz i j)
  rw [he]
  exact lp.memℓp _

/-- Dimension-free matrix-block inversion on an angular band, including skew
symmetry and the operator domain of the unbounded block generator. -/
theorem moving_sylvester {γ τ : ℝ} (h : UpTo γ τ N ω a) (hi : Function.Injective a)
    (hp : Separated γ (diff a)) (hg : 0 < γ) (ht : 0 ≤ τ)
    (hs : ∀ i, ‖A i‖ ≤ bandFloor γ τ N / 4) (ha : ∀ i, star (transHS (A i)) = -A i)
    (hf : Wiener ρ F) (hsk : blockSkew F) (hw : 0 < σ) :
    ∃ X : BlockSeries d ι, Wiener ρ X ∧ blockSkew X ∧
      size ρ X ≤ 2/bandFloor γ τ N * size ρ F ∧
      BlockHomologicalSolution N (bandFloor γ τ N) ρ σ ω a A F (synth X) := by
  obtain ⟨_,hr⟩ := moving_band h hi hp hg ht hs
  exact ⟨_,(hr.wiener hf).1,hr.skew ha hsk,(hr.wiener hf).2,hr.analytic hf hw⟩


/-- Joint variation of frequencies, all shell operators and the forcing. -/
theorem BandSolution.mixed (h : BandSolution g N ω a A R) (h' : BandSolution g N ν b B S)
    (hn : 0 ≤ N) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hp : ∀ i, |a i - b i| ≤ α) (hq : ∀ i, ‖A i - B i‖ ≤ β)
    (hf : Wiener ρ F) (hj : Wiener ρ G) :
    size ρ (h.response F - h'.response G) ≤ 2/g * size ρ (F-G) +
      (2/g)^2 * (N*‖ω-ν‖ + 2*α + 2*β) * size ρ G := by
  have hx : Wiener ρ (h.response F) := (h.wiener hf).1
  have hy : Wiener ρ (h.response G) := (h.wiener hj).1
  have hz : Wiener ρ (h'.response G) := (h'.wiener hj).1
  have hxy : h.response F - h.response G = h.response (F-G) := by
    funext k
    apply lp.ext
    funext ⟨i,j⟩
    simp only [Pi.sub_apply,lp.coeFn_sub,h.response_apply,map_sub]
  have ht : size ρ (h.response F - h'.response G) ≤
      size ρ (h.response F - h.response G) + size ρ (h.response G - h'.response G) := by
    have h1 := hx.sub hy
    have h2 := hy.sub hz
    have h3 := hx.sub hz
    unfold Wiener at h1 h2 h3
    unfold size
    rw [← h1.tsum_add h2]
    apply h3.tsum_le_tsum _ (h1.add h2)
    intro k
    simp only [Pi.sub_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (Real.exp_pos _).le
  rw [hxy] at ht
  exact ht.trans (add_le_add (h.wiener (hf.sub hj)).2
    (h.wiener_difference h' hn ha hb hp hq hj).2)

end KAMDrift.MatrixNF


end
end

/- KAMBlocks.Regroup -/
section

/-! Regrouping a Hilbert–Schmidt matrix along arbitrary fibres. Empty
shells are allowed. Each rectangular block keeps its original coordinates. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ρ : ℝ} {F : MatrixData d}

def compress (φ : ℕ → ℕ) (i j : ℕ) (C : HS) : HS :=
  ⟨fun p => if φ p.1 = i ∧ φ p.2 = j then C p else 0, by
    apply (lp.memℓp C).mono'
    intro p
    split
    · exact le_rfl
    rw [norm_zero]
    exact norm_nonneg _⟩

theorem compress_apply (φ : ℕ → ℕ) (i j : ℕ) (C : HS) (l m : ℕ) :
    compress φ i j C (l,m) = if φ l = i ∧ φ m = j then C (l,m) else 0 := rfl

theorem compress_bound (φ : ℕ → ℕ) (i j : ℕ) (C : HS) :
    ‖compress φ i j C‖ ≤ ‖C‖ := by
  apply lp.norm_mono (by norm_num)
  rintro ⟨l,m⟩
  rw [compress_apply]
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

theorem compress_adjoint (φ : ℕ → ℕ) (i j : ℕ) (C : HS) :
    star (transHS (compress φ i j C)) = compress φ j i (star (transHS C)) := by
  apply lp.ext
  funext ⟨l,m⟩
  simp only [lp.star_apply,transHS_apply,compress_apply,and_comm,apply_ite star,star_zero]

theorem compress_neg (φ : ℕ → ℕ) (i j : ℕ) (C : HS) :
    compress φ i j (-C) = -compress φ i j C := by
  apply lp.ext
  funext ⟨l,m⟩
  simp only [compress_apply,lp.coeFn_neg,Pi.neg_apply]
  split <;> simp

theorem compress_sub (φ : ℕ → ℕ) (i j : ℕ) (C D : HS) :
    compress φ i j (C-D) = compress φ i j C - compress φ i j D := by
  apply lp.ext
  funext ⟨l,m⟩
  simp only [compress_apply,lp.coeFn_sub,Pi.sub_apply]
  split <;> simp

private theorem p₂_Regroup : 0 < (2 : ENNReal).toReal := by norm_num

private def charge (φ : ℕ → ℕ) (C : HS) (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ :=
  ‖compress φ p.2.1 p.2.2 C p.1‖ ^ (2 : ENNReal).toReal

private theorem charge_sum (φ : ℕ → ℕ) (C : HS) (p : ℕ × ℕ) :
    HasSum (fun q => charge φ C (p,q)) (‖C p‖ ^ (2 : ENNReal).toReal) := by
  refine (hasSum_ite_eq (φ p.1,φ p.2) (‖C p‖ ^ (2 : ENNReal).toReal)).congr_fun ?_
  rintro ⟨i,j⟩
  rcases p with ⟨l,m⟩
  change ‖compress φ i j C (l,m)‖ ^ _ = _
  rw [compress_apply]
  by_cases h : φ l = i ∧ φ m = j
  · rw [if_pos h]
    simp [h.1,h.2]
  rw [if_neg h,norm_zero,Real.zero_rpow p₂_Regroup.ne']
  split
  · rename_i he
    exact (h (by simpa only [Prod.mk.injEq] using he.symm)).elim
  rfl

private theorem charges (φ : ℕ → ℕ) (C : HS) : Summable (charge φ C) := by
  refine (summable_prod_of_nonneg (fun p => Real.rpow_nonneg (norm_nonneg _) _)).mpr ?_
  refine ⟨fun p => (charge_sum φ C p).summable,?_⟩
  exact ((lp.memℓp C).summable p₂_Regroup).congr (fun p => (charge_sum φ C p).tsum_eq.symm)

def regroup (φ : ℕ → ℕ) (C : HS) : Blocks ℕ :=
  ⟨fun p => compress φ p.1 p.2 C, by
    apply memℓp_gen
    apply (charges φ C).prod_symm.prod.congr
    intro p
    rw [lp.norm_rpow_eq_tsum p₂_Regroup]
    rfl⟩

theorem regroup_apply (φ : ℕ → ℕ) (C : HS) (i j : ℕ) :
    regroup φ C (i,j) = compress φ i j C := rfl

theorem regroup_norm (φ : ℕ → ℕ) (C : HS) : ‖regroup φ C‖ = ‖C‖ := by
  apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) p₂_Regroup.ne').mp
  rw [lp.norm_rpow_eq_tsum p₂_Regroup,lp.norm_rpow_eq_tsum p₂_Regroup]
  have h := Summable.tsum_comm (f := fun p q => charge φ C (p,q)) (charges φ C)
  refine Eq.trans ?_ (h.trans (tsum_congr fun p => (charge_sum φ C p).tsum_eq))
  apply tsum_congr
  intro p
  rw [lp.norm_rpow_eq_tsum p₂_Regroup]
  rfl

def regroupSeries (φ : ℕ → ℕ) (F : MatrixData d) : BlockSeries d ℕ :=
  fun k => regroup φ (F k)

theorem regroup_wiener (φ : ℕ → ℕ) (hf : Wiener ρ F) :
    Wiener ρ (regroupSeries φ F) := by
  simpa only [Wiener,regroupSeries,regroup_norm] using hf

theorem regroup_size (φ : ℕ → ℕ) (ρ : ℝ) (F : MatrixData d) :
    size ρ (regroupSeries φ F) = size ρ F := by
  simp only [size,regroupSeries,regroup_norm]

theorem regroup_sub (φ : ℕ → ℕ) (F G : MatrixData d) :
    regroupSeries φ (F-G) = regroupSeries φ F - regroupSeries φ G := by
  funext k
  apply lp.ext
  funext ⟨i,j⟩
  simp only [regroupSeries,Pi.sub_apply,lp.coeFn_sub,regroup_apply,compress_sub]

theorem regroup_skew (φ : ℕ → ℕ) (hf : Anti F) : blockSkew (regroupSeries φ F) := by
  intro k i j
  have he : star (transHS (F (-k))) = -F k := by
    apply lp.ext
    funext ⟨l,m⟩
    exact hf k l m
  simp only [regroupSeries,regroup_apply,compress_adjoint,he,compress_neg]

end KAMDrift.MatrixNF


end
end

/- KAMBlocks.Parameters -/
section

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open Filter Topology

variable {d : ℕ} {ω ν : Frequency d} {a a' : ℕ → ℝ} {b : Mode d → Prop}
variable {ρ s r M g q N γ τ : ℝ} {F X E R : MatrixData d} {z : Point d}

open Cay

def moveE (M V L : ℝ) : ℝ := 4*V + 32*M^2*L
def moveX (g M V L : ℝ) : ℝ := g⁻¹ * moveE M V L + L*(2*M)

variable {G : MatrixData d} {h : Active g ω a b} {h' : Active g ν a' b}
  {hρ : 0 ≤ ρ} {hf : Wiener ρ F} {hf' : Wiener ρ G} {e f : W d} {V L : ℝ}

theorem encode_dist (hf : Wiener ρ F) (hf' : Wiener ρ G) :
    ‖encode hf - encode hf'‖ = size ρ (F-G) := by
  have he : encode (hf.sub hf') = encode hf - encode hf' := by
    apply lp.ext
    funext k
    exact smul_sub (stripWeight ρ k : ℂ) (F k) (G k)
  rw [← he,norm_encode]

theorem Transport.variation (t : Transport h hρ hf M e) (u : Transport h' hρ hf' M f)
    (mask : ∀ i j, a i = a j ↔ a' i = a' j)
    (hm' : size ρ G ≤ M) (hsmall : g⁻¹*M ≤ 1/32)
    (hv : size ρ (F-G) ≤ V) (hl : ‖h.inv-h'.inv‖ ≤ L) :
    ‖e-f‖ ≤ moveE M V L ∧ ‖h.inv e-h'.inv f‖ ≤ moveX g M V L ∧
    ‖center a ρ e - center a' ρ f‖ ≤ moveE M V L ∧
    ∀ z ∈ strip d ρ, ‖turn h ρ e z - turn h' ρ f z‖ ≤ 4*moveX g M V L := by
  have hu := u.fixed
  rw [← proj_same d mask] at hu
  have he := fixed_lip hρ h.inv_norm h'.inv_norm (proj_norm d a)
    ((norm_encode hf').trans_le hm') hsmall t.bound u.bound t.fixed hu
  rw [encode_dist] at he
  have he' : ‖e-f‖ ≤ moveE M V L :=
    he.trans (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num))
      (mul_le_mul_of_nonneg_left hl (by positivity)))
  have hx : ‖h.inv e-h'.inv f‖ ≤ moveX g M V L := by
    rw [show h.inv e-h'.inv f = h.inv (e-f) + (h.inv-h'.inv) f by
      rw [map_sub,sub_apply]; abel]
    exact (norm_add_le _ _).trans (add_le_add
      ((h.inv.le_opNorm _).trans (mul_le_mul h.inv_norm he' (norm_nonneg _)
        (inv_nonneg.mpr h.pos.le)))
      (((h.inv-h'.inv).le_opNorm _).trans (mul_le_mul hl u.bound (norm_nonneg _)
        ((norm_nonneg _).trans hl))))
  have hc : center a ρ f = center a' ρ f := by
    apply lp.ext
    funext i
    simp only [center,block_apply,diff,sub_eq_zero,mask]
  refine ⟨he',hx,by rw [← hc]; exact (center_dist _ _ _ _).trans he',?_⟩
  intro z hz
  have hw : Wiener ρ (generator h ρ e) := raw_wiener _ _
  have hw' : Wiener ρ (generator h' ρ f) := raw_wiener _ _
  have h1 : size ρ (generator h ρ e) ≤ 1/4 := t.gen_size.trans (by linarith)
  have h2 : size ρ (generator h' ρ f) ≤ 1/4 := u.gen_size.trans (by linarith)
  apply (gauge_distance ((gauge_spec hρ hw h1).2 z hz) ((gauge_spec hρ hw' h2).2 z hz)
    ((hw.norm_synth hz).trans h1) ((hw'.norm_synth hz).trans h2)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change ‖evalW hz (h.inv e) - evalW hz (h'.inv f)‖ ≤ _
  rw [← map_sub]
  exact (raw_bound hz _).trans hx

end KAMDrift.MatrixNF

end
end
