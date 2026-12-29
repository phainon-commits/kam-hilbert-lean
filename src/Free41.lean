import Field41

/-! All-time motion of the reduced constant Hamiltonian on the balanced shell. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace ComplexConjugate ContDiff

variable {d : ℕ} {μ δ E p q t : ℝ} {x : Pair25} {b : Frequency d}

def free41 (μ δ : ℝ) (x : Pair25) (s : ℝ) := axisFlow40 (-δ/(4*μ)*s) x

theorem free41_zero (μ δ : ℝ) (x : Pair25) : free41 μ δ x 0 = x := by
  rw [free41,mul_zero,axisFlow40_zero]

theorem free41_add (μ δ : ℝ) (x : Pair25) (s t : ℝ) :
    free41 μ δ x (s+t) = free41 μ δ (free41 μ δ x t) s := by
  simp only [free41,mul_add,axisFlow40_pair]

theorem Shell40.free41_mem (hz : Shell40 μ (b,x)) (δ s : ℝ) (a : Frequency d) :
    Shell40 μ (a,free41 μ δ x s) := by
  obtain ⟨hm,hd,hr,hi⟩ := hz
  dsimp only at hm hd hr hi
  simp [Shell40,free41,axisFlow40_total,axisFlow40_axis,axisFlow40_re,axisFlow40_im,
    hm,hd,hr,hi]

theorem pairing41_inj {x y : Pair25} (h : pairing21 x = pairing21 y) : x = y := by
  have hp : pairing21 (x-y) = 0 := by rw [pairing41_sub,h,sub_self]
  have hm : total37 (x-y) = 0 := by rw [← pairing37_self,hp,zero_apply]
  have hn : ‖x-y‖^2 = 0 := le_antisymm ((norm37_sq _).trans_eq hm) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

theorem Shell40.axis41_rate (hz : Shell40 μ (b,x)) :
    (-Complex.I) • axisField40 x = μ • ((2:ℝ) • swap41 x) := by
  have hm := total37_analytic.differentiable (by simp)
  have h := ((hm x).hasFDerivAt.mul (axis41_diff x)).unique (axisHamilton40 x)
  have hD : axis39 x = 0 := hz.2.1
  have hM : total37 x = μ := hz.1
  apply pairing41_inj
  rw [pairing41_smul,pairing41_smul]
  simpa only [hD,hM,zero_smul,add_zero,zero_add] using h.symm

theorem Shell40.axis41_scaled (hz : Shell40 μ (b,x)) (hm : 0 < μ) (δ : ℝ) :
    (-δ/(4*μ)) • axisField40 x = rowField41 δ 0 0 0 x := by
  have ha : axisField40 x = Complex.I • (μ • ((2:ℝ) • swap41 x)) := by
    rw [← hz.axis41_rate,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]
  have hc : (-δ/(4*μ)) * (μ*2) = (1/2:ℝ)*(-δ) := by
    field_simp [hm.ne']
    <;> ring
  rw [ha,smul_comm (-δ/(4*μ)) Complex.I]
  simp only [rowField41,zero_sub,zero_smul,add_zero,smul_smul,hc]

theorem Shell40.free41_deriv (hz : Shell40 μ (b,x)) (hm : 0 < μ) (δ s : ℝ) :
    HasDerivAt (free41 μ δ x) (rowField41 δ 0 0 0 (free41 μ δ x s)) s := by
  have hd := (axisFlow40_deriv x (-δ/(4*μ)*s)).scomp s
    ((hasDerivAt_id' s).const_mul (-δ/(4*μ)))
  rw [mul_one] at hd
  rw [← (hz.free41_mem δ s b).axis41_scaled hm]
  exact hd

end KAMDrift.MatrixNF
