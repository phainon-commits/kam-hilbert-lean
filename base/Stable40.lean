import Coupled40

/-! A spectral interval hypothesis for recursive inversion.
It holds for a one-frequency lattice but fails for dense spectra. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def Stable40 {d : ℕ} (Ω : Frequency d) (δ γ e : ℝ) : Prop :=
  ∀ s : ℝ, |s-δ| ≤ 2*e → Safe38 Ω s γ


variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ e : ℝ}

theorem Stable40.separated (h : Stable40 Ω δ γ e) (hg : 0 < γ) (k : Mode d) :
    2*e < |mode k Ω-δ| := by
  by_contra! hle
  have hh := (h (mode k Ω) hle).ne hg (j:=-1) (by norm_num) k
  exact hh (by unfold divisor38; ring)

theorem Stable40.not_dense (h : Stable40 Ω δ γ e) (hg : 0 < γ) (he : 0 < e) :
    ¬Dense (Set.range (fun k : Mode d => mode k Ω)) := by
  intro hd
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := Metric.mem_closure_iff.mp (hd δ) (2*e) (by positivity)
  rw [Real.dist_eq,abs_sub_comm] at hk
  exact (h.separated hg k).not_ge hk.le

theorem Stable40.of_gap (h : ∀ k : Mode d, 3*γ + 2*e ≤ |mode k Ω - δ|) :
    Stable40 Ω δ γ e := by
  intro s hs j hj k
  have hh (l : Mode d) : 3*γ ≤ |mode l Ω - s| := by
    have ha := abs_sub_le (mode l Ω) s δ
    linarith [h l]
  refine le_trans ?_ (le_mul_of_one_le_right (abs_nonneg _)
    (one_le_pow₀ (show 1 ≤ length₁ k + 1 by linarith [length31_nonneg k])))
  rcases sq_eq_one_iff.mp hj with he | he
  · have hn : mode (-k) Ω = -mode k Ω := by
      simp [mode,neg_mul,Finset.sum_neg_distrib]
    have hl := hh (-k)
    rw [hn,show -mode k Ω - s = -(mode k Ω + s) by ring,abs_neg] at hl
    simpa [divisor38,he] using hl
  · simpa [divisor38,he,sub_eq_add_neg] using hh k

theorem stable40_one (hl : 3*γ + 2*e ≤ δ) (hu : 3*γ + 2*e ≤ 1-δ) :
    Stable40 (fun _ : Fin 1 => (1:ℝ)) δ γ e := by
  refine Stable40.of_gap (fun k => ?_)
  simp only [mode,Fin.sum_univ_one,mul_one]
  rcases (show k 0 ≤ 0 ∨ 1 ≤ k 0 by omega) with hk | hk
  · have h : (k 0 : ℝ) ≤ 0 := by exact_mod_cast hk
    exact hl.trans (le_trans (by linarith : δ ≤ -((k 0 : ℝ)-δ)) (neg_le_abs _))
  · have h : (1:ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast hk
    exact hu.trans (le_trans (by linarith : 1-δ ≤ (k 0 : ℝ)-δ) (le_abs_self _))

theorem free40_one (hg : 3*γ₀ ≤ 1) : Free18 (fun _ : Fin 1 => (1:ℝ)) γ₀ 6 := by
  intro k hk
  have hne : k 0 ≠ 0 := by
    intro he
    apply hk
    funext i
    fin_cases i
    exact he
  have ha : (1:ℝ) ≤ |(k 0 : ℝ)| := by
    have hi : (1:ℤ) ≤ |k 0| := by have := abs_pos.mpr hne; omega
    exact_mod_cast hi
  simp only [mode,length₁,Fin.sum_univ_one,mul_one]
  exact hg.trans (one_le_mul_of_one_le_of_one_le ha (Real.one_le_rpow ha (by norm_num)))

theorem stable40_interval (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ γ γ₀ e : ℝ, γ ≤ r → γ₀ ≤ r → e ≤ r →
      Stable40 (fun _ : Fin 1 => (1:ℝ)) δ γ e ∧ Free18 (fun _ : Fin 1 => (1:ℝ)) γ₀ 6 := by
  refine ⟨min δ (1-δ) / 5, by have := sub_pos.mpr hδ'; positivity, ?_⟩
  intro γ γ₀ e hg hg0 he
  have ha := min_le_left δ (1-δ)
  have hb := min_le_right δ (1-δ)
  exact ⟨stable40_one (by linarith) (by linarith),free40_one (by linarith)⟩

end KAMDrift.MatrixNF
