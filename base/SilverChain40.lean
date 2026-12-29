import Quadratic40
import Chain40

/-! A real two-angle input for the infinite recursion. The external phase
uses both coordinates and the axial gap is exactly half the first frequency. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def sourceRow40 {d : ℕ} (μ ε : ℝ) (f : Frequency d → ℝ) : Row40 d :=
  ⟨fun _ => 0,fun b => 4*μ*ε*f b,fun _ => 0⟩

theorem Wiener40.sourceRow {d : ℕ} {ρ B : ℝ} {f : Frequency d → ℝ}
    (hf : Wiener40 ρ f B) (μ ε : ℝ) :
    Size40 ρ (sourceRow40 μ ε f) (|4*μ*ε| * B) := by
  have h := hf.scale (4*μ*ε)
  have hz := (wiener40_const d ρ 0).mono (C:=|4*μ*ε| * B) (by rw [abs_zero]; exact h.nn)
  exact ⟨hz,h,hz⟩

def silver40_wave (u : Frequency 2) := Real.cos (u 0 + u 1)

def silver40_mass := Real.sqrt 2/4

theorem silver40_mass_pos : 0 < silver40_mass := by unfold silver40_mass; positivity

theorem silver40_gap : speed39 silver40_mass 0 = 1/2 := by
  unfold speed39 silver40_mass
  rw [← mul_div_assoc,← sq,Real.sq_sqrt (by norm_num)]
  ring

theorem silver40_peak (ε : ℝ) :
    (sourceRow40 silver40_mass ε silver40_wave).q 0 = Real.sqrt 2 * ε := by
  simp only [sourceRow40,silver40_wave,silver40_mass,Pi.zero_apply,add_zero,Real.cos_zero]
  ring

def silver40_scale (h : ℝ) := 16*Real.sqrt 2*Real.exp (4*h)

theorem silver40_scale_pos (h : ℝ) : 0 < silver40_scale h := by
  unfold silver40_scale
  positivity

theorem silver40_size (ε h : ℝ) :
    Size40 (2*h) (sourceRow40 silver40_mass ε silver40_wave) (silver40_scale h * |ε| / 16) := by
  have hw : Wiener40 (2*h) silver40_wave (Real.exp (4*h)) := by
    have hc := wiener40_cos (2*h) 1 0 (d:=2) ![1,1]
    refine (hc.congr ?_).mono (le_of_eq ?_)
    · intro u
      simp [mode,Fin.sum_univ_two,silver40_wave]
    · simp [stripWeight,length₁,Fin.sum_univ_two]
      ring_nf
  refine (hw.sourceRow silver40_mass ε).relax le_rfl (le_of_eq ?_)
  rw [abs_mul,abs_of_pos (mul_pos (by norm_num : (0:ℝ)<4) silver40_mass_pos)]
  unfold silver40_scale silver40_mass
  ring

def silver40_radius (h : ℝ) :=
  (8192*64*(1+|(1:ℝ)/2|) * toll40 (1/24) (1/6) (h/2)^2 * silver40_scale h)⁻¹

theorem silver40_radius_pos {h : ℝ} (hh : 0 < h) : 0 < silver40_radius h := by
  have := silver40_scale_pos h
  unfold silver40_radius toll40 loss38
  positivity

theorem silver40_small {h ε : ℝ} (hh : 0 < h) (hε : |ε| ≤ silver40_radius h) :
    8192*64*(1+|(1:ℝ)/2|) * toll40 (1/24) (1/6) (h/2)^2 * (silver40_scale h * |ε|) ≤ 1 := by
  have := silver40_scale_pos h
  unfold silver40_radius at hε
  rw [← one_div,le_div_iff₀ (by unfold toll40 loss38; positivity)] at hε
  exact le_trans (le_of_eq (by ring)) hε

theorem silver40_chain {h ε : ℝ} (hh : 0 < h) (hε : |ε| ≤ silver40_radius h) :
    ∃ c : Chain40 silver40 (1/2) (1/24) (1/6) h (silver40_scale h * |ε|),
      c.P 0 = sourceRow40 silver40_mass ε silver40_wave ∧ c.Q 0 = unit40 2 :=
  (silver40_size ε h).chain hh silver40_safe (by norm_num)
    silver40_free (by norm_num) (silver40_small hh hε)

end KAMDrift.MatrixNF
