import Mass40
import Bare40
import AxisLimit40

/-! The scalar correction now labels a nearby mass shell. The input to
bare is the original reduced Hamiltonian, with no added parameter term. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ ε : ℝ} {f : Frequency d → ℝ}
open Filter Topology

structure Original40 (c : Chain40 Ω δ γ γ₀ h e) (μ m ε : ℝ) (f : Frequency d → ℝ) : Prop where
  pos : 0 < m
  chosen : m = mass40 μ δ c.correction
  distance : Real.sqrt 2 * |m-μ| ≤ 256*(1+|δ|)*(toll40 γ γ₀ (h/2)*e)^2
  init : c.P 0 = sourceRow40 μ ε f
  tilt : c.Q 0 = massDir40 δ (c.P 0)
  zero : c.ζ 0 = 0
  models : ∀ n, Model40 m δ (c.corrected n) (c.bare m (seedEnergy40 ε f) n)
  sizes : ∀ n, Size40 (width40 h n) (c.corrected n) (budget40 e n)
  jets : ∀ z : Point40 d, Shell40 m z →
    Tendsto (fun n => fderiv ℝ (c.bare m (seedEnergy40 ε f) n) z) atTop
      (𝓝 ((-δ) • fderiv ℝ (fun w : Point40 d => axis39 w.2) z))

theorem original40 (hm : 0 < μ) (hδ : speed39 μ 0 = δ) (hf : Differentiable ℝ f)
    (hp : Size40 (2*h) (sourceRow40 μ ε f) (e/16)) (hh : 0 < h)
    (hs : Safe38 Ω δ γ) (hg : 0 < γ) (h0 : Free18 Ω γ₀ 6) (hg₀ : 0 < γ₀)
    (ht : 8192*64*(1+|δ|)*toll40 γ γ₀ (h/2)^2*e ≤ 1) (heδ : e ≤ 2*δ) :
    ∃ (c : Chain40 Ω δ γ γ₀ h e) (m : ℝ), Original40 c μ m ε f := by
  have he : 0 ≤ e := by linarith [hp.p.nn]
  have hd : 0 < δ := by rw [← hδ,speed39,mul_zero,sub_zero]; positivity
  obtain ⟨c,hp₀,hq₀⟩ := hp.massChain (hp.massDir hd heδ) hh hs hg h0 hg₀ ht
  let m := mass40 μ δ c.correction
  have ha : (c.P 0).p = fun _ => 0 := by rw [hp₀]; rfl
  have hpos : 0 < m := mass40_pos hm hd (c.correction_le he) heδ
  have hH : Model40 m δ (c.corrected 0) (seedEnergy40 ε f) := by
    rw [Chain40.corrected,c.residue_zero,hp₀,hq₀]
    exact mass40_model hf hd hδ ε c.correction
  exact ⟨c,m,hpos,rfl,(mass40_distance hd hδ _).trans_le
      (c.correction_quadratic hh hg hg₀ he ht ha),hp₀,by rw [hp₀,hq₀],
    c.scalar_zero hh ha,c.bare_model hpos hh hH,c.corrected_le hh he,
    fun _ hz => c.bare_jet_limit hpos hh he hH hz⟩

theorem Wiener40.original {B : ℝ} (hf : Wiener40 (2*h) f B)
    (hm : 0 < μ) (hδ : speed39 μ 0 = δ) (hh : 0 < h)
    (hs : Safe38 Ω δ γ) (hg : 0 < γ) (h0 : Free18 Ω γ₀ 6) (hg₀ : 0 < γ₀)
    (ht : 8192*64*(1+|δ|)*toll40 γ γ₀ (h/2)^2*(16*(|4*μ*ε| * B)) ≤ 1)
    (heδ : 16*(|4*μ*ε| * B) ≤ 2*δ) :
    ∃ (c : Chain40 Ω δ γ γ₀ h (16*(|4*μ*ε| * B))) (m : ℝ), Original40 c μ m ε f := by
  apply original40 hm hδ ((hf.smooth (by positivity)).differentiable (by simp)) _ hh hs hg h0 hg₀ ht heδ
  exact (hf.sourceRow μ ε).relax le_rfl (by linarith)

theorem double40_original (hh : 0 < h) (hε : |ε| ≤ silver40_radius h) :
    ∃ (c : Chain40 silver40 (1/2) (1/24) (1/6) h (silver40_scale h * |ε|)) (m : ℝ),
      Original40 c silver40_mass m ε double40_wave := by
  have ht := silver40_small hh hε
  apply original40 silver40_mass_pos silver40_gap
    (((double40_wiener hh).smooth (by positivity)).differentiable (by simp))
    (double40_size ε hh) hh silver40_safe (by norm_num) silver40_free (by norm_num) ht
  have ht' := toll40_one (show (0:ℝ) < 1/24 by norm_num) (show (0:ℝ) < 1/6 by norm_num)
    (show 0 < h/2 by positivity)
  have he := mul_nonneg (silver40_scale_pos h).le (abs_nonneg ε)
  norm_num at ht ⊢
  refine le_trans (le_mul_of_one_le_left he ?_) ht
  nlinarith only [ht']

end KAMDrift.MatrixNF
