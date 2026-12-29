import Budget40
import CounterDefs40

/-! Transport of the coefficient of a fixed scalar counterterm through three
successive rotations.  We retain the distance to the distinguished D axis. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {σ J T M : ℝ} {Q G : Row40 d}

def rotate40 (Q G : Row40 d) : Row40 d :=
  let mid (u : Frequency d) := Q.p u * Real.cos (G.q u) - Q.q u * Real.sin (G.q u)
  let r (u : Frequency d) := Q.p u * Real.sin (G.q u) + Q.q u * Real.cos (G.q u)
  let i (u : Frequency d) := Q.t u * Real.cos (G.p u) - mid u * Real.sin (G.p u)
  { p := fun u => mid u * Real.cos (G.p u) + Q.t u * Real.sin (G.p u)
    q := fun u => r u * Real.cos (G.t u) - i u * Real.sin (G.t u)
    t := fun u => r u * Real.sin (G.t u) + i u * Real.cos (G.t u) }

theorem Size40.rotate (hQ : Size40 σ (centered40 Q) J) (hG : Size40 σ G T)
    (hr : 0 < σ) (hj : J ≤ 1/2) (ht : T ≤ 1/2) :
    Size40 σ (centered40 (rotate40 Q G)) (J+128*T) := by
  have hn := hG.p.nn
  have hc : 2*T^2 ≤ T := by nlinarith
  have dp : Wiener40 σ (fun u => Q.p u - 1) J := by
    simpa [centered40,axpy40,unit40,sub_eq_add_neg] using hQ.p
  have q : Wiener40 σ Q.q J := by simpa [centered40,axpy40,unit40] using hQ.q
  have t : Wiener40 σ Q.t J := by simpa [centered40,axpy40,unit40] using hQ.t
  have p₂ : Wiener40 σ Q.p 2 := by
    refine ((dp.add (wiener40_const d σ 1) hr).mono ?_).congr ?_
    · rw [abs_one]
      linarith
    · intro u
      exact sub_add_cancel _ _
  have q₂ := q.mono (show J ≤ 2 by linarith)
  have t₂ := t.mono (show J ≤ 2 by linarith)
  let mid (u : Frequency d) := Q.p u * Real.cos (G.q u) - Q.q u * Real.sin (G.q u)
  let r (u : Frequency d) := Q.p u * Real.sin (G.q u) + Q.q u * Real.cos (G.q u)
  let i (u : Frequency d) := Q.t u * Real.cos (G.p u) - mid u * Real.sin (G.p u)
  have db := (hG.q.cos_sub hr ht).mono hc
  have sb := hG.q.sin hr ht
  have dm : Wiener40 σ (fun u => mid u - 1) (J+6*T) := by
    refine (((dp.add (p₂.mul db hr) hr).sub (q₂.mul sb hr) hr).mono ?_).congr ?_
    · linarith
    · intro u
      dsimp only [mid]
      ring
  have dr : Wiener40 σ r (J+6*T) := by
    refine (((q.add (p₂.mul sb hr) hr).add (q₂.mul db hr) hr).mono ?_).congr ?_
    · linarith
    · intro u
      dsimp only [r]
      ring
  have m₆ : Wiener40 σ mid 6 := by
    refine ((dm.add (wiener40_const d σ 1) hr).mono ?_).congr ?_
    · rw [abs_one]
      linarith
    · intro u
      exact sub_add_cancel _ _
  have da := (hG.p.cos_sub hr ht).mono hc
  have sa := hG.p.sin hr ht
  have di : Wiener40 σ i (J+18*T) := by
    refine (((t.add (t₂.mul da hr) hr).sub (m₆.mul sa hr) hr).mono ?_).congr ?_
    · linarith
    · intro u
      dsimp only [i]
      ring
  have dc := (hG.t.cos_sub hr ht).mono hc
  have sc := hG.t.sin hr ht
  have r₁₈ := dr.mono (show J + 6*T ≤ 18 by linarith)
  have i₁₈ := di.mono (show J + 18*T ≤ 18 by linarith)
  constructor
  · refine (((dm.add (m₆.mul da hr) hr).add (t₂.mul sa hr) hr).mono ?_).congr ?_
    · linarith
    · intro u
      dsimp only [centered40,axpy40,unit40,rotate40,mid]
      ring
  · refine (((dr.add (r₁₈.mul dc hr) hr).sub (i₁₈.mul sc hr) hr).mono ?_).congr ?_
    · linarith
    · intro u
      dsimp only [centered40,axpy40,unit40,rotate40,mid,r,i]
      ring
  · refine (((di.add (r₁₈.mul sc hr) hr).add (i₁₈.mul dc hr) hr).mono ?_).congr ?_
    · linarith
    · intro u
      dsimp only [centered40,axpy40,unit40,rotate40,mid,r,i]
      ring

end KAMDrift.MatrixNF
