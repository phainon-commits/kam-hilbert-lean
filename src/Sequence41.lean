import Limit41

/-! One majorant works for every lifted base angle. Comparing two reverse
jets uses symplecticity of their forward jets, which already obey the
exponential growth bound. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

theorem Sequence40.back_bound41 (T : Sequence40) {x : Pair25} {R : ℝ}
    (hx : total37 x ≤ R) (n : ℕ) :
    ‖fderiv ℝ (T.back n) x‖ ≤ 2*(T.growth R + 1) + 1 := by
  let U := ContinuousLinearMap.id ℝ Pair25
  have hu : ‖U‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hb := T.reverse_bound n 0 (T.back n x)
  rw [dist_eq_norm,dist_eq_norm,Sequence40.reverseJet,T.right] at hb
  have hr₀ : T.reverseJet 0 (T.back n x) = U := by
    rw [Sequence40.reverseJet,Sequence40.back,fderiv_id]
  have ht₀ : T.tangent 0 (T.back n x) = U := by
    rw [Sequence40.tangent,Sequence40.front,fderiv_id]
  rw [hr₀,ht₀] at hb
  have ha := T.tangent_bound ((T.back_mass n x).trans_le hx) n
  exact (norm_le_norm_sub_add _ U).trans (add_le_add
    (hb.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ha hu))
      (by norm_num))) hu)

namespace Chain40

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ} (c : Chain40 Ω δ γ γ₀ h e)

def seq41 (hh : 0 < h) (μ : ℝ) (b : Frequency d) : Sequence40 :=
  let r (n : ℕ) := scale40 μ (c.G n).p b
  let s (n : ℕ) := scale40 μ (c.G n).q b
  let t (n : ℕ) := scale40 μ (c.G n).t b
  let B (n : ℕ) := |(4*μ)⁻¹| * (toll40 γ γ₀ (h/2)*e/(128:ℝ)^n)
  have hB : Summable B := (majorant40_sum (toll40 γ γ₀ (h/2)*e)).mul_left _
  have ha (n : ℕ) {f : Frequency d → ℝ}
      (hf : Wiener40 (width40 h (n+1)) f (toll40 γ γ₀ (h/2)*e/(128:ℝ)^n)) :
      |scale40 μ f b| ≤ B n := by
    rw [scale40,abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.bound (hh.trans (width40_lt hh _)) b) (abs_nonneg _)
  tripleSequence40 r s t B (fun n => ha n (c.g n).p) (fun n => ha n (c.g n).q)
    (fun n => ha n (c.g n).t) hB

theorem physical_back41 (hh : 0 < h) (μ : ℝ) (b : Frequency d) :
    c.physical μ b = fun n => (c.seq41 hh μ b).back (3*n) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [physical,ih]
    funext x
    dsimp only [seq41,Function.comp_apply]
    rw [tripleSequence40_back]

theorem limit_inverse41 (hh : 0 < h) (μ : ℝ) (b : Frequency d) :
    c.limit41 μ b = (c.seq41 hh μ b).inverse := by
  funext x
  have ht := c.physical_tendsto41 hh μ b x
  rw [c.physical_back41 hh μ b] at ht
  exact tendsto_nhds_unique ht (((c.seq41 hh μ b).back_tends x).comp subseq40)

end Chain40
end KAMDrift.MatrixNF
