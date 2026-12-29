import Orbit40
import Pull40

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {μ δ k : ℝ} {P G V : Row40 d} {Ω : Frequency d} {H : Point40 d → ℝ}

def charge40 (μ : ℝ) (G V : Row40 d) (z : Point40 d) :=
  let x := axisFlow40 (scale40 μ G.t z.1) z.2
  ratio40 μ z * (V.p z.1*axis39 z.2 + V.q z.1*(beat38 x).re +
    V.t z.1*(beat38 (twist39 (scale40 μ G.p z.1) x)).im)

private theorem phase40 (μ : ℝ) (z : Point40 d) (a : ℝ) :
    4 * ((4*μ)⁻¹*a) * total37 z.2 = ratio40 μ z * a := by
  unfold ratio40
  ring

set_option maxHeartbeats 700000 in
theorem exact40_change (μ δ : ℝ) (P G V : Row40 d) (z : Point40 d) :
    rowValue40 δ P (move40 μ G z) - charge40 μ G V z =
      read40 (orbit40 δ P G V (ratio40 μ) z) z.2 := by
  simp only [move40,tripleMap40,tripleFlow40,rowValue40,val40,charge40,axis39_step,
    re39_step,im40_step,im39_twist,axisFlow40_total,axisFlow40_axis,axisFlow40_re,
    axisFlow40_im,turnI39,turnD39,scale40,phase40,read40,orbit40]
  ring

theorem Model40.changed (hH : Model40 μ δ P H) (hμ : 0 < μ) (hP : Diff40 P)
    (hG : Diff40 G) (hV : Diff40 V) (hd : Differentiable ℝ (move40 μ G)) :
    Flat40 μ (fun z => H (move40 μ G z) - charge40 μ G V z -
      read40 (orbit40 δ P G V (fun _ => 1) z) z.2) := by
  have hl : Differentiable ℝ (ratio40 μ : Point40 d → ℝ) :=
    (obs40_diff d).1.const_mul _
  have he := flat40_read (μ:=μ) (hP.orbit hG hV hl δ)
    (hP.orbit hG hV (differentiable_const 1) δ)
    (fun z hz => by simp only [orbit40,hz.ratio hμ])
  have hr : Flat40 μ (fun z => H z - rowValue40 δ P z) := hH
  convert (hr.comp hd (fun _ hz => hz.move G)).add he using 1
  funext z
  rw [← exact40_change]
  ring

theorem Model40.pull (hH : Model40 μ δ P H) (hμ : 0 < μ) (hP : Diff40 P)
    (hg : Solve40 Ω δ P G k) :
    Model40 μ (δ-k) (update40 δ P G) (pull40 μ Ω G H) := by
  have hd : Diff40 G := ⟨hg.da,hg.db,hg.dc⟩
  have hv : Diff40 (rates40 δ k P G) :=
    ⟨hP.1.sub (differentiable_const _), hP.2.1.sub (hg.db.const_mul _),
      hP.2.2.add (hg.da.const_mul _)⟩
  have h := hH.changed hμ hP hd hv (hg.move_diff μ)
  have he (z : Point40 d) : pay40 μ Ω G z = charge40 μ G (rates40 δ k P G) z :=
    hg.pay μ z
  simpa only [Model40,pull40,he,orbit40_center] using h

theorem Model40.rotate {Q : Row40 d} (hH : Model40 μ 0 Q H) (hμ : 0 < μ) (hQ : Diff40 Q)
    (hg : Solve40 Ω δ P G k) :
    Model40 μ 0 (rotate40 Q G) (fun z => H (move40 μ G z)) := by
  have hn : Diff40 (nil40 d) :=
    ⟨differentiable_const _,differentiable_const _,differentiable_const _⟩
  have h := hH.changed hμ hQ ⟨hg.da,hg.db,hg.dc⟩ hn (hg.move_diff μ)
  have he (z : Point40 d) : charge40 μ G (nil40 d) z = 0 := by simp [charge40,nil40]
  simpa only [Model40,he,sub_zero,orbit40_rotate] using h

end KAMDrift.MatrixNF
