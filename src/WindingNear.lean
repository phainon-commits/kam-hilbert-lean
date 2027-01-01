import Return41

/-! Quantitative rigidity of the actual normal labels. A single
Hadamard coordinate of any orbit detects a change in its frequency. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

private theorem repeat_three_cost (f : ℕ → ℝ) (hf : Summable f) :
    ∑' i : ℕ, f (i/3) = 3 * ∑' n : ℕ, f n := by
  have h : Summable (fun p : ℕ × Fin 3 => f p.1) := by
    have hc : Summable (fun p : ℕ × Fin 3 => ‖f p.1‖) := by
      refine (summable_prod_of_nonneg fun p => norm_nonneg _).mpr
        ⟨fun _ => (hasSum_fintype _).summable,?_⟩
      simpa [tsum_fintype] using hf.norm.mul_left 3
    exact hc.of_norm
  calc
    _ = ∑' p : ℕ × Fin 3, f p.1 := (Nat.divModEquiv 3).tsum_eq (fun p => f p.1)
    _ = _ := by rw [h.tsum_prod]; simp [tsum_fintype,tsum_mul_left]

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ m ε : ℝ} {f : Frequency d → ℝ}
variable {c : Chain40 Ω δ γ γ₀ h e} {hh : 0 < h}

theorem Chain40.undo_cost_bound (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h)
    (hm : 0 < m) {b : Frequency d} {x : Pair25} (hx : Shell40 m (b,x)) :
    ‖c.undo41 hh m b x - x‖ ≤ Real.sqrt m * (24*(toll40 γ γ₀ (h/2)*e)) := by
  let T := c.seq41 hh m b
  let a := toll40 γ γ₀ (h/2)*e
  let B := fun n : ℕ => |(4*m)⁻¹| * (a/(128:ℝ)^n)
  have hb : Summable B := (majorant40_sum a).mul_left _
  have hn : 0 ≤ a := by
    have h0 : 0 ≤ a/(128:ℝ)^(0:ℕ) := (c.g 0).p.nn
    simpa using h0
  have ht : T.tail 0 ≤ 3 * (|(4*m)⁻¹| * (2*a)) := by
    unfold Sequence40.tail
    simp only [zero_add]
    change ∑' i : ℕ, B (i / 3) ≤ _
    rw [repeat_three_cost B hb]
    unfold B
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (majorant40_le hn) (abs_nonneg _)) (by norm_num)
  have he := T.state_error (x:=x) (R:=m) hx.1.le 0
  rw [dist_eq_norm] at he
  apply he.trans
  calc
    _ ≤ 16 * (Real.sqrt m)^3 * (3 * (|(4*m)⁻¹| * (2*a))) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = Real.sqrt m * (24*a) := by
      rw [abs_of_pos (by positivity : 0 < (4*m)⁻¹),pow_succ,Real.sq_sqrt hm.le]
      field_simp
      ring
    
theorem Chain40.undo_displacement (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h)
    (hm : 0 < m) (hcost : toll40 γ γ₀ (h/2)*e ≤ 1/1024)
    {b : Frequency d} {x : Pair25} (hx : Shell40 m (b,x)) :
    ‖c.undo41 hh m b x - x‖ ≤ Real.sqrt m / 16 := by
  apply (c.undo_cost_bound hh hm hx).trans
  rw [show Real.sqrt m / 16 = Real.sqrt m * (1 / 16) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [hcost]) (by positivity)

theorem Chain40.undo_coordinate (c : Chain40 Ω δ γ γ₀ h e) (hh : 0 < h)
    (hm : 0 < m) (hcost : toll40 γ γ₀ (h/2)*e ≤ 1/1024)
    {b : Frequency d} {x : Pair25} (hx : Shell40 m (b,x)) :
    ‖had40 (c.undo41 hh m b x) 0 - had40 x 0‖ ≤ Real.sqrt m / 8 := by
  let y := c.undo41 hh m b x
  have hs : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ ‖had40 y - had40 x‖ := norm_le_pi_norm (had40 y - had40 x) 0
    _ = ‖had40 (y-x)‖ := by rw [had40_sub]
    _ ≤ Real.sqrt 2 * ‖y-x‖ := had40_norm _
    _ ≤ 2 * (Real.sqrt m / 16) :=
      mul_le_mul hs (c.undo_displacement hh hm hcost hx) (norm_nonneg _) (by norm_num)
    _ = _ := by ring

theorem Shell40.free_first_phase {b : Frequency d} {x : Pair25}
    (hx : Shell40 m (b,x)) (hm : 0 < m) (δ t : ℝ) :
    had40 (free41 m δ x t) 0 =
      (Circle.exp (-δ/2*t) : ℂ) • had40 x 0 := by
  have he := hx.free_hadPhase41 hm δ t 1
  rw [hadPhase_one41] at he
  rw [he,hadPhase41,had40_inv,phaseState41,rot25,Pi.one_apply,mul_one]
  rfl

/-- Time-uniform tracking on the actual reduced shell, in one coordinate. -/
theorem Return41.tracks_first_phase (H : Return41 c hh μ m ε f)
    (hcost : toll40 γ γ₀ (h/2)*e ≤ 1/1024)
    {b : Frequency d} {x : Pair25} (hx : Shell40 m (b,x)) (t : ℝ) :
    ‖had40 (c.perturbed41 hh m t (b,x)).2 0 -
      (Circle.exp (-δ/2*t) : ℂ) • had40 x 0‖ ≤ Real.sqrt m / 4 := by
  let z := c.perturbed41 hh m t (b,x)
  let y := c.undo41 hh m b x
  let w := (Circle.exp (-δ/2*t) : ℂ)
  have hm := H.original.pos
  have hy : Shell40 m (b,y) := (c.seq41 hh m b).limit_shell41 hx
  have hz : Shell40 m (z.1,z.2) := H.reduced.shell hx t
  have hu : c.undo41 hh m z.1 z.2 = free41 m δ y t :=
    c.undo41_limit hh m (angle41 Ω b t) _
  have h₁ := c.undo_coordinate hh hm hcost hx
  have h₂ := c.undo_coordinate hh hm hcost hz
  rw [hu,hy.free_first_phase hm,norm_sub_rev] at h₂
  calc
    _ ≤ ‖had40 z.2 0 - w • had40 y 0‖ + ‖w • had40 y 0 - w • had40 x 0‖ :=
      by simpa only [dist_eq_norm] using
        (dist_triangle (had40 z.2 0) (w • had40 y 0) (w • had40 x 0))
    _ ≤ Real.sqrt m / 8 + Real.sqrt m / 8 := by
      refine add_le_add h₂ ?_
      rw [← smul_sub,norm_smul,show ‖w‖ = 1 by exact Circle.norm_coe _,one_mul]
      exact h₁
    _ = _ := by ring

theorem opposite_time {δ τ : ℝ} (h : δ ≠ τ) :
    ∃ t : ℝ, (Circle.exp (-τ/2*t) : ℂ) = -(Circle.exp (-δ/2*t) : ℂ) := by
  let t := 2 * Real.pi / (δ-τ)
  have he : -τ/2*t = -δ/2*t + Real.pi := by
    dsimp only [t]
    field_simp [sub_ne_zero.mpr h]
    ring
  refine ⟨t,?_⟩
  rw [he,Circle.exp_add,Circle.coe_mul,Circle.coe_exp Real.pi,
    Complex.exp_pi_mul_I,mul_neg_one]

private theorem cannot_track_opposites {x y : Space25} {m : ℝ}
    (hm : 0 < m) (hx : ‖x‖^2 = m/2) (w : Circle)
    (h : ‖y - (w : ℂ) • x‖ ≤ Real.sqrt m / 4)
    (h' : ‖y - (-(w : ℂ)) • x‖ ≤ Real.sqrt m / 4) : False := by
  have hu := dist_triangle ((w : ℂ) • x) y ((-(w : ℂ)) • x)
  simp only [dist_eq_norm] at hu
  rw [norm_sub_rev ((w : ℂ) • x) y] at hu
  have hv := hu.trans (add_le_add h h')
  rw [neg_smul,sub_neg_eq_add,← two_smul ℝ,norm_smul,norm_smul,Circle.norm_coe,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),one_mul] at hv
  have h₁ : ‖x‖ ≤ Real.sqrt m / 4 := by linarith only [hv]
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  rw [hx,div_pow,Real.sq_sqrt hm.le] at h₂
  linarith

/-- Distinct normal labels in sufficiently small charts require distinct
positive physical masses, even if the two labels differ by a winding. -/
theorem Return41.same_mass_same_label {τ η η₀ w e' μ' : ℝ}
    {c' : Chain40 Ω τ η η₀ w e'} {hw : 0 < w}
    (H : Return41 c hh μ m ε f) (H' : Return41 c' hw μ' m ε f)
    (hcost : toll40 γ γ₀ (h/2)*e ≤ 1/1024)
    (hcost' : toll40 η η₀ (w/2)*e' ≤ 1/1024) : δ = τ := by
  by_contra hne
  obtain ⟨t,ht⟩ := opposite_time hne
  obtain ⟨x,hx⟩ := shell40_nonempty H.original.pos (0 : Frequency d)
  have he : c'.perturbed41 hw m t (0,x) = c.perturbed41 hh m t (0,x) :=
    congrFun (H.unique hx (H'.reduced.time_zero _) (H'.reduced.velocity hx)) t
  have hh' := H'.tracks_first_phase hcost' hx t
  rw [he,ht] at hh'
  exact cannot_track_opposites H.original.pos (hx.had_mass41 0) _
    (H.tracks_first_phase hcost hx t) hh'

end KAMDrift.MatrixNF

