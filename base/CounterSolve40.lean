import CounterDefs40
import Coupled40
import Budget40

/-! Fix the gap and choose the counterterm before each update. Both
linear inversions see exactly the original two sets of divisors. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {ρ σ E F γ γ₀ δ k l ζ : ℝ} {P Q G H : Row40 d} {Ω : Frequency d}

theorem Size40.axpy (hP : Size40 ρ P E) (hQ : Size40 ρ Q F) (hr : 0 < ρ) (ζ : ℝ) :
    Size40 ρ (axpy40 P ζ Q) (E + |ζ| * F) :=
  ⟨hP.p.add (hQ.p.scale ζ) hr,hP.q.add (hQ.q.scale ζ) hr,hP.t.add (hQ.t.scale ζ) hr⟩

theorem unit40_size (d : ℕ) (ρ : ℝ) : Size40 ρ (unit40 d) 1 := by
  have h1 : Wiener40 ρ (fun _ : Frequency d => (1:ℝ)) 1 := by
    simpa using wiener40_const d ρ 1
  have h0 := (wiener40_const d ρ 0).mono (by norm_num : |(0:ℝ)| ≤ 1)
  exact ⟨h1,h0,h0⟩

theorem Size40.uncenter (hQ : Size40 ρ (centered40 Q) F) (hr : 0 < ρ) :
    Size40 ρ Q (F+1) := by
  have h := hQ.axpy (unit40_size d ρ) hr 1
  have he : axpy40 (centered40 Q) 1 (unit40 d) = Q := by
    cases Q
    simp [centered40,axpy40,unit40]
  simpa only [he,abs_one,one_mul] using h

private theorem derivativeAxpy40 {f g : Frequency d → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (ζ : ℝ) (u Ω : Frequency d) :
    fderiv ℝ (fun x => f x + ζ*g x) u Ω = fderiv ℝ f u Ω + ζ*fderiv ℝ g u Ω := by
  rw [fderiv_fun_add (hf u) ((hg u).const_mul ζ),fderiv_const_mul (hg u)]
  rfl

theorem Solve40.counterCombine (hP : Solve40 Ω δ P G k) (hQ : Solve40 Ω δ (centered40 Q) H l)
    (hζ : k + ζ*(1+l) = 0) : Solve40 Ω δ (axpy40 P ζ Q) (axpy40 G ζ H) 0 := by
  refine ⟨hP.da.add (hQ.da.const_mul ζ),hP.db.add (hQ.db.const_mul ζ),
    hP.dc.add (hQ.dc.const_mul ζ),?_,?_,?_⟩
  · intro u
    dsimp only [axpy40]
    rw [derivativeAxpy40 hP.da hQ.da,hP.ha,hQ.ha]
    dsimp only [centered40,axpy40,unit40]
    ring
  · intro u
    dsimp only [axpy40]
    rw [derivativeAxpy40 hP.db hQ.db,hP.hb,hQ.hb]
    dsimp only [centered40,axpy40,unit40]
    ring
  · intro u
    dsimp only [axpy40]
    rw [derivativeAxpy40 hP.dc hQ.dc,hP.hc,hQ.hc]
    dsimp only [centered40,axpy40,unit40]
    linear_combination -hζ

theorem counterRatio40 (hk : |k| ≤ E) (hl : |l| ≤ 1/2) :
    |(-k)/(1+l)| ≤ 2*E ∧ k + ((-k)/(1+l))*(1+l) = 0 := by
  have hu : 1/2 ≤ 1+l := by linarith [(abs_le.mp hl).1]
  have hv : 0 < 1+l := by linarith
  constructor
  · rw [abs_div,abs_neg,abs_of_pos hv,div_le_iff₀ hv]
    have he := (abs_nonneg _).trans hk
    nlinarith
  · rw [div_mul_cancel₀ _ hv.ne',add_neg_cancel]

theorem Size40.counter (hP : Size40 ρ P E) (hs : 0 < σ) (ht : σ < ρ)
    (h : Safe38 Ω δ γ) (hg : 0 < γ) (h0 : Free18 Ω γ₀ 6) (hg0 : 0 < γ₀)
    (hQ : Size40 ρ (centered40 Q) (1/2)) :
    ∃ (G : Row40 d) (ζ : ℝ), |ζ| ≤ 2*E ∧ Solve40 Ω δ (axpy40 P ζ Q) G 0 ∧
      Size40 ρ (axpy40 P ζ Q) (4*E) ∧ Size40 σ G (toll40 γ γ₀ (ρ-σ) * (4*E)) := by
  obtain ⟨G,k,hG,hk,hB⟩ := hP.solve hs ht h hg h0 hg0
  obtain ⟨H,l,hH,hl,hC⟩ := hQ.solve hs ht h hg h0 hg0
  let ζ := (-k)/(1+l)
  obtain ⟨hz,he⟩ := counterRatio40 hk hl
  have hr := hs.trans ht
  refine ⟨axpy40 G ζ H,ζ,hz,hG.counterCombine hH he,
    (hP.axpy (hQ.uncenter hr) hr ζ).relax le_rfl ?_,(hB.axpy hC hs ζ).relax le_rfl ?_⟩
  · unfold ζ
    linarith
  · have hL : 0 ≤ toll40 γ γ₀ (ρ-σ) := by
      have := sub_pos.mpr ht
      unfold toll40 loss38
      positivity
    have hE := hP.p.nn
    unfold ζ
    linarith only [mul_le_mul_of_nonneg_right hz hL,mul_nonneg hL hE]

end KAMDrift.MatrixNF
