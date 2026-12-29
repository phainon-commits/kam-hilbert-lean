import Return40

/-! A transverse Fourier coefficient changes with the mass as well.
The correct direction is the full derivative of the initial row. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ ε : ℝ} {f : Frequency d → ℝ}

def massDir40 (δ : ℝ) (P : Row40 d) : Row40 d :=
  ⟨fun _ => 1,fun u => -δ⁻¹ * P.q u,fun _ => 0⟩

def mass40 (μ δ κ : ℝ) := μ*(1-κ/δ)

theorem Size40.massDir {P : Row40 d} (hp : Size40 (2*h) P (e/16))
    (hd : 0 < δ) (he : e ≤ 2*δ) :
    Size40 (2*h) (centered40 (massDir40 δ P)) (1/4) := by
  have hz := (wiener40_const d (2*h) 0).mono (C:=1/4) (by norm_num)
  have hb : |-δ⁻¹| * (e / 16) ≤ 1/4 := by
    rw [abs_neg,abs_inv,abs_of_pos hd,inv_mul_le_iff₀ hd]
    linarith
  exact ⟨hz.congr (by intro b; simp [centered40,massDir40,axpy40,unit40]),
    ((hp.q.scale (-δ⁻¹)).mono hb).congr (by intro b; simp [centered40,massDir40,axpy40,unit40]),
    hz.congr (by intro b; simp [centered40,massDir40,axpy40,unit40])⟩

theorem mass40_pos (hm : 0 < μ) (hd : 0 < δ) {κ : ℝ} (hk : |κ| ≤ e/4) (he : e ≤ 2*δ) :
    0 < mass40 μ δ κ :=
  mul_pos hm (sub_pos.mpr ((div_lt_one hd).mpr (by linarith [le_abs_self κ])))

theorem mass40_distance (hd : 0 < δ) (hδ : speed39 μ 0 = δ) (κ : ℝ) :
    Real.sqrt 2 * |mass40 μ δ κ - μ| = |κ| := by
  have he : Real.sqrt 2 * μ = δ := by simpa [speed39] using hδ
  have ht : Real.sqrt 2 * (mass40 μ δ κ - μ) = -κ := by
    rw [mul_sub,mass40,← mul_assoc,he]
    field_simp
    ring
  simpa only [abs_mul,abs_of_nonneg (Real.sqrt_nonneg 2),abs_neg] using congrArg abs ht

theorem mass40_model (hf : Differentiable ℝ f) (hd : 0 < δ) (hδ : speed39 μ 0 = δ) (ε κ : ℝ) :
    let P := sourceRow40 μ ε f
    Model40 (mass40 μ δ κ) δ (axpy40 P κ (massDir40 δ P)) (seedEnergy40 ε f) := by
  have he : Real.sqrt 2 * μ = δ := by simpa [speed39] using hδ
  have hg : speed39 (mass40 μ δ κ) 0 = δ-κ := by
    rw [speed39,mass40,mul_zero,sub_zero,← mul_assoc,he]
    field_simp
  have ha := seedEnergy40_model hf (mass40 μ δ κ) ε
  rw [hg] at ha
  dsimp only
  have hv : rowValue40 δ (axpy40 (sourceRow40 μ ε f) κ
      (massDir40 δ (sourceRow40 μ ε f))) =
      rowValue40 (δ-κ) (sourceRow40 (mass40 μ δ κ) ε f) := by
    funext z
    simp only [rowValue40,axpy40,massDir40,sourceRow40,val40,mass40,div_eq_mul_inv]
    ring
  unfold Model40
  rw [hv]
  exact ha

end KAMDrift.MatrixNF
