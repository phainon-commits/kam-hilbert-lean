import Seed40

/-! Quantitative real Fourier class with a chosen representation.
The existential bound lets repeated frequencies and either sign coexist. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def Wiener40 {d : ℕ} (ρ : ℝ) (f : Frequency d → ℝ) (B : ℝ) : Prop :=
  ∃ S : Signal32 d, S.Good ρ ∧ (∀ b, S.val (base25 b) = f b) ∧ S.cost ρ ≤ B

variable {d : ℕ} {ρ σ B C : ℝ} {f g : Frequency d → ℝ}

theorem Wiener40.nn (hf : Wiener40 ρ f B) : 0 ≤ B := by
  obtain ⟨S,_,_,hc⟩ := hf
  exact (S.cost_nonneg _).trans hc

theorem Wiener40.mono (hf : Wiener40 ρ f B) (h : B ≤ C) : Wiener40 ρ f C := by
  obtain ⟨S,hs,he,hc⟩ := hf
  exact ⟨S,hs,he,hc.trans h⟩

theorem Wiener40.narrow (hf : Wiener40 ρ f B) (h : σ ≤ ρ) : Wiener40 σ f B := by
  obtain ⟨S,hs,he,hc⟩ := hf
  exact ⟨S,hs.mono h,he,(hs.cost_mono h).trans hc⟩

theorem Wiener40.bound (hf : Wiener40 ρ f B) (hr : 0 < ρ) (b : Frequency d) : |f b| ≤ B := by
  obtain ⟨S,hs,he,hc⟩ := hf
  rw [← he]
  exact (hs.val_le hr _).trans hc

theorem Wiener40.scale (hf : Wiener40 ρ f B) (a : ℝ) :
    Wiener40 ρ (fun b => a * f b) (|a| * B) := by
  obtain ⟨S,hs,he,hc⟩ := hf
  let T : Signal32 d := ⟨S.k,fun i => a * S.u i,S.shift⟩
  refine ⟨T,?_,?_,?_⟩
  · simp only [T,Signal32.Good,Weighted31,abs_mul,mul_assoc]
    exact hs.weighted.summable.mul_left _
  · intro b
    change T.val (base25 b) = a * f b
    rw [← he]
    simp only [Signal32.val,Signal32.wave_base,T,mul_assoc,tsum_mul_left]
  · simp only [Signal32.cost,T,abs_mul,mul_assoc,tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)

theorem Wiener40.neg (hf : Wiener40 ρ f B) : Wiener40 ρ (fun b => -f b) B := by
  simpa using hf.scale (-1)

theorem wiener40_sin (ρ a t : ℝ) (k : Mode d) :
    Wiener40 ρ (fun b => a * Real.sin (mode k b + t)) (|a| * stripWeight ρ k) := by
  let T : Signal32 d := ⟨fun _ => k,fun n => if n = 0 then a else 0,fun _ => t⟩
  refine ⟨T,?_,?_,?_⟩
  · refine summable_of_ne_finset_zero (s:={(0:ℕ)}) (fun n hn => ?_)
    simp only [Finset.mem_singleton] at hn
    simp [T,hn]
  · intro b
    rw [Signal32.val,tsum_eq_single 0 (by intro i hi; simp [T,Signal32.wave_base,hi])]
    simp [T,Signal32.wave_base]
  rw [Signal32.cost,tsum_eq_single 0 (by intro i hi; simp [T,hi])]
  simp [T]

theorem wiener40_cos (ρ a t : ℝ) (k : Mode d) :
    Wiener40 ρ (fun b => a * Real.cos (mode k b + t)) (|a| * stripWeight ρ k) := by
  simpa only [← add_assoc,Real.sin_add_pi_div_two] using
    (wiener40_sin ρ a (t + Real.pi/2) k)

theorem wiener40_const (d : ℕ) (ρ a : ℝ) :
    Wiener40 ρ (fun _ : Frequency d => a) |a| := by
  simpa [mode,stripWeight,length₁] using wiener40_cos ρ a 0 (0 : Mode d)

end KAMDrift.MatrixNF
