import SilverChain40

/-! Two linearly independent mixed modes (1,1) and (1,-1) share the
same strip cost after averaging their amplitudes. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def double40_wave (u : Frequency 2) :=
  (Real.cos (u 0 + u 1) + Real.cos (u 0 - u 1))/2

theorem double40_peak (ε : ℝ) :
    (sourceRow40 silver40_mass ε double40_wave).q 0 = Real.sqrt 2 * ε := by
  simp only [sourceRow40,double40_wave,silver40_mass,Pi.zero_apply,
    add_zero,sub_zero,Real.cos_zero]
  ring

theorem double40_wiener {h : ℝ} (hh : 0 < h) :
    Wiener40 (2*h) double40_wave (Real.exp (4*h)) := by
  have hp : Wiener40 (2*h) (fun u : Frequency 2 => Real.cos (u 0 + u 1)) (Real.exp (4*h)) := by
    have hc := wiener40_cos (2*h) 1 0 (d:=2) ![1,1]
    refine (hc.congr ?_).mono (le_of_eq ?_)
    · intro u
      simp [mode,Fin.sum_univ_two]
    · simp [stripWeight,length₁,Fin.sum_univ_two]
      ring_nf
  have hm : Wiener40 (2*h) (fun u : Frequency 2 => Real.cos (u 0 - u 1)) (Real.exp (4*h)) := by
    have hc := wiener40_cos (2*h) 1 0 (d:=2) ![1,-1]
    refine (hc.congr ?_).mono (le_of_eq ?_)
    · intro u
      simp [mode,Fin.sum_univ_two,sub_eq_add_neg]
    · simp [stripWeight,length₁,Fin.sum_univ_two]
      ring_nf
  refine (((hp.add hm (by positivity)).scale (1/2)).congr ?_).mono (le_of_eq ?_)
  · intro u
    unfold double40_wave
    ring
  · rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    ring

theorem double40_size (ε : ℝ) {h : ℝ} (hh : 0 < h) :
    Size40 (2*h) (sourceRow40 silver40_mass ε double40_wave) (silver40_scale h * |ε| / 16) := by
  refine ((double40_wiener hh).sourceRow silver40_mass ε).relax le_rfl (le_of_eq ?_)
  rw [abs_mul,abs_of_pos (mul_pos (by norm_num : (0:ℝ)<4) silver40_mass_pos)]
  unfold silver40_scale silver40_mass
  ring

theorem double40_chain {h ε : ℝ} (hh : 0 < h) (hε : |ε| ≤ silver40_radius h) :
    ∃ c : Chain40 silver40 (1/2) (1/24) (1/6) h (silver40_scale h * |ε|),
      c.P 0 = sourceRow40 silver40_mass ε double40_wave ∧ c.Q 0 = unit40 2 :=
  (double40_size ε hh).chain hh silver40_safe (by norm_num)
    silver40_free (by norm_num) (silver40_small hh hε)

end KAMDrift.MatrixNF
