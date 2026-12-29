import Scalar40

/-! The constant removed in the scalar equation is forced by compactness.
For a single harmonic the quadratic axial forcing of the v39 map has an
explicit nonzero constant. This obstruction applies only to removing that
forcing by a periodic scalar primitive with the frozen frequency fixed. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {S : Signal32 d} {Ω : Frequency d} {ρ γ δ : ℝ} {k : Mode d}

/-- Existence of a continuous primitive on the whole angle torus. -/
def Primitive40 (Ω : Frequency d) (f : Frequency d → ℝ) (c : ℝ) : Prop :=
  ∃ A : Ang25 d → ℝ, Continuous A ∧ ∀ b : Frequency d, ∀ t : ℝ,
    HasDerivAt (fun s : ℝ => A (base25 (b+s • Ω))) (f (b+t • Ω) - c) t

theorem Primitive40.unique {f : Frequency d → ℝ} {c e : ℝ}
    (h : Primitive40 Ω f c) (h' : Primitive40 Ω f e) : c = e := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hb⟩ := h'
  obtain ⟨U,hU⟩ := (isCompact_range (hA.sub hB)).bddAbove
  let g (s : ℝ) := A (base25 (0+s • Ω)) - B (base25 (0+s • Ω)) - s*(e-c)
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    convert! ((ha 0 t).sub (hb 0 t)).sub ((hasDerivAt_id' t).mul_const (e-c)) using 1
    ring
  by_contra he
  let t := (U - (A (base25 0) - B (base25 0)) + 1) / (e-c)
  have ht : t*(e-c) = U - (A (base25 0) - B (base25 0)) + 1 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm he))
  have hh := is_const_of_deriv_eq_zero (f := g) (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  have hu : A (base25 (0+t • Ω)) - B (base25 (0+t • Ω)) ≤ U := hU (Set.mem_range_self _)
  simp only [g,ht,zero_smul,add_zero,zero_mul,sub_zero] at hh
  linarith

theorem Signal32.Good.primitive40_iff (hS : S.Good ρ) (hr : 0 < ρ)
    (h : Free18 Ω γ 6) (hg : 0 < γ) (c : ℝ) :
    Primitive40 Ω (fun b => S.val (base25 b)) c ↔ c = S.mean40 := by
  have hT := (hS.primitive40 (half_lt_self hr) h hg).1
  have ha : Primitive40 Ω (fun b => S.val (base25 b)) S.mean40 := by
    refine ⟨_,hT.val_cont (half_pos hr),fun b t => ?_⟩
    exact (hS.primitive40_rate hr h hg (b+t • Ω)) ▸ hT.deriv (half_pos hr) Ω b t
  exact ⟨fun hc => hc.unique ha, fun hc => hc.symm ▸ ha⟩

theorem tone40_div (k : Mode d) (Ω b : Frequency d) (β δ j : ℝ) :
    ((tone37 k β).div38 Ω δ j 1).val (base25 b) =
      Real.sin (mode k b + β) / (mode k Ω + j*δ) := by
  unfold Signal32.val
  rw [tsum_eq_single 0]
  · simp only [Signal32.wave_base,tone37,Signal32.div38,divisor38,if_true,pow_one]
    ring
  · intro i hi
    simp [Signal32.wave,tone37,Signal32.div38,hi]

theorem tone40_quad (k : Mode d) (Ω b : Frequency d) (β δ j : ℝ) :
    ((tone37 k β).div38 Ω δ j 1).quad38.val (base25 b) =
      -Real.cos (mode k b + β) / (mode k Ω + j*δ) := by
  unfold Signal32.val
  rw [tsum_eq_single 0]
  · simp only [Signal32.wave_base,tone37,Signal32.quad38,Signal32.div38,divisor38,
      if_true,pow_one,← add_sub_assoc,Real.sin_sub_pi_div_two]
    ring
  · intro i hi
    simp [Signal32.wave,tone37,Signal32.quad38,Signal32.div38,hi]

theorem tone40_coeff (h : (mode k Ω)^2 - δ^2 ≠ 0) (b : Frequency d) (β : ℝ) :
    alpha39 (tone37 k β) Ω δ b =
      -mode k Ω * Real.cos (mode k b + β) / ((mode k Ω)^2 - δ^2) ∧
    beta39 (tone37 k β) Ω δ b =
      -δ * Real.sin (mode k b + β) / ((mode k Ω)^2 - δ^2) := by
  rw [alpha39,beta39,tone40_quad,tone40_quad,tone40_div,tone40_div,sq_sub_sq] at *
  obtain ⟨hp,hm⟩ := mul_ne_zero_iff.mp h
  simp only [one_mul,neg_mul,← sub_eq_add_neg]
  constructor <;> field_simp <;> ring

def axialCoeff40 (a b s δ : ℝ) := 2*δ*(b^2-a^2)-4*s*b

def harmonicDrift40 (k : Mode d) (β : ℝ) (Ω : Frequency d) (δ : ℝ) (b : Frequency d) :=
  axialCoeff40 (alpha39 (tone37 k β) Ω δ b) (beta39 (tone37 k β) Ω δ b)
    ((tone37 k β).val (base25 b)) δ

def cosineCoeff40 (w δ : ℝ) := -δ * (3*w^2-δ^2) / (w^2-δ^2)^2

theorem harmonicDrift40_eq (h : (mode k Ω)^2 - δ^2 ≠ 0) (β : ℝ) (b : Frequency d) :
    harmonicDrift40 k β Ω δ b = δ / ((mode k Ω)^2 - δ^2) +
      cosineCoeff40 (mode k Ω) δ * Real.cos (2 * (mode k b + β)) := by
  obtain ⟨ha,hb⟩ := tone40_coeff h b β
  rw [harmonicDrift40,ha,hb,tone37_base,cosineCoeff40,axialCoeff40,Real.cos_two_mul]
  field_simp
  have hh := Real.sin_sq_add_cos_sq (mode k b + β)
  linear_combination 2*δ*(2*(mode k Ω)^2-δ^2) * hh


theorem harmonicDrift40_iff (h : (mode k Ω)^2 - δ^2 ≠ 0)
    (hn : mode k Ω ≠ 0) (β c : ℝ) :
    Primitive40 Ω (harmonicDrift40 k β Ω δ) c ↔ c = δ / ((mode k Ω)^2 - δ^2) := by
  let T := tone37 (k+k) (2*β)
  let C := cosineCoeff40 (mode k Ω) δ / (2*mode k Ω)
  have ht (b : Frequency d) :
      T.val (base25 b) = Real.sin (2 * (mode k b + β)) := by
    unfold T
    rw [tone37_base]
    congr 1
    simp [mode,add_mul,Finset.sum_add_distrib]
    ring
  have hA : Primitive40 Ω (harmonicDrift40 k β Ω δ) (δ/((mode k Ω)^2-δ^2)) := by
    refine ⟨fun p => T.val p * C,
      ((tone37_good _ _ 1).val_cont zero_lt_one).mul continuous_const,fun b t => ?_⟩
    simp only [ht,harmonicDrift40_eq h]
    convert! ((((mode31_deriv k Ω b t).add_const β).const_mul 2).sin.mul_const C) using 1
    unfold C
    field_simp
    ring
  exact ⟨fun hc => hc.unique hA, fun hc => hc.symm ▸ hA⟩

theorem harmonicDrift40_obstruction (h : (mode k Ω)^2 - δ^2 ≠ 0)
    (hn : mode k Ω ≠ 0) (hd : δ ≠ 0) (β : ℝ) :
    ¬ Primitive40 Ω (harmonicDrift40 k β Ω δ) 0 := by
  rw [harmonicDrift40_iff h hn]
  exact (div_ne_zero hd h).symm

end KAMDrift.MatrixNF
