import Base41

/-! Each atom preserves the balanced shell in both time directions.
Passing to the front product supplies the reverse inclusion at the limit. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e μ : ℝ} {b : Frequency d} {x : Pair25}

theorem Shell40.atom41 (hx : Shell40 μ (b,x)) (j : Fin 3) (r : ℝ) :
    Shell40 μ (b,atom40 j r x) := by
  have twist {y : Pair25} (hy : Shell40 μ (b,y)) : Shell40 μ (b,twist39 r y) := by
    simp only [Shell40] at hy ⊢
    obtain ⟨hm,hd,hr,hi⟩ := hy
    simp [twist39_total,axis39_twist,im39_twist,re39_twist,turnD39,turnI39,hm,hd,hr,hi]
  have basis {y : Pair25} (hy : Shell40 μ (b,y)) : Shell40 μ (b,basis39 y) := by
    simp only [Shell40] at hy ⊢
    obtain ⟨hm,hd,hr,hi⟩ := hy
    simp [basis39_total,axis39_basis,(beat39_basis _).1,(beat39_basis _).2,hm,hd,hr,hi]
  fin_cases j
  · exact basis (twist (basis hx))
  · exact twist hx
  · change Shell40 μ (b,axisFlow40 r x)
    simp only [Shell40] at hx ⊢
    obtain ⟨hm,hd,hr,hi⟩ := hx
    simp [axisFlow40_total,axisFlow40_axis,axisFlow40_re,axisFlow40_im,hm,hd,hr,hi]

theorem Sequence40.limit_shell41 (T : Sequence40) (hx : Shell40 μ (b,x)) :
    Shell40 μ (b,T.limit x) := by
  have h (n : ℕ) : Shell40 μ (b,T.front n x) := by
    induction n with
    | zero => exact hx
    | succ n ih => exact ih.atom41 _ _
  have ht := (obs39_smooth.continuous.tendsto _).comp (T.tends x)
  have he (n : ℕ) : obs39 (T.front n x) = (μ,0,0,0) := by
    obtain ⟨hm,hd,hr,hi⟩ := h n
    exact Prod.ext hm (Prod.ext hd (Prod.ext hr hi))
  simp only [Function.comp_def,he] at ht
  have hfinal : obs39 (T.limit x) = (μ,0,0,0) := tendsto_nhds_unique ht tendsto_const_nhds
  simpa only [obs39,Prod.mk.injEq,Shell40] using hfinal

namespace Chain40
variable (c : Chain40 Ω δ γ γ₀ h e)

def undo41 (hh : 0 < h) (μ : ℝ) (b : Frequency d) : Pair25 → Pair25 :=
  (c.seq41 hh μ b).limit

theorem undo41_limit (hh : 0 < h) (μ : ℝ) (b : Frequency d) (x : Pair25) :
    c.undo41 hh μ b (c.limit41 μ b x) = x := by
  rw [undo41,c.limit_inverse41 hh,Sequence40.limit_inverse]

theorem limit41_undo (hh : 0 < h) (μ : ℝ) (b : Frequency d) (x : Pair25) :
    c.limit41 μ b (c.undo41 hh μ b x) = x := by
  rw [undo41,c.limit_inverse41 hh,Sequence40.inverse_limit]

theorem limit41_shell_iff (hh : 0 < h) :
    Shell40 μ (b,c.limit41 μ b x) ↔ Shell40 μ (b,x) := by
  constructor
  · intro hx
    have he := (c.seq41 hh μ b).limit_shell41 hx
    change Shell40 μ (b,c.undo41 hh μ b (c.limit41 μ b x)) at he
    rwa [c.undo41_limit] at he
  · intro hx
    obtain ⟨_,_,_,_,_,_,_,ht⟩ := c.limit41_spec hh μ b
    exact c.physical_limit_shell (ht μ).1 hx

end Chain40
end KAMDrift.MatrixNF
