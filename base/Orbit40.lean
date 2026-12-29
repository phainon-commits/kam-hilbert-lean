import Flat40
import Rotate40

noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {μ δ ρ E : ℝ} {P G : Row40 d}

abbrev Col40 := ℝ × ℝ × ℝ

def orbit40 (δ : ℝ) (P G V : Row40 d) (l : Point40 d → ℝ) (z : Point40 d) : Col40 :=
  let u := z.1
  let a := l z * G.p u
  let b := l z * G.q u
  let c := l z * G.t u
  let m := (P.p u - δ)*Real.cos b - P.q u*Real.sin b
  let r := (P.p u - δ)*Real.sin b + P.q u*Real.cos b - l z*V.q u
  let t := P.t u - l z*V.t u
  let i := t*Real.cos a - m*Real.sin a
  (m*Real.cos a + t*Real.sin a - l z*V.p u,
   r*Real.cos c-i*Real.sin c, r*Real.sin c+i*Real.cos c)

def read40 (C : Col40) (x : Pair25) :=
  C.1*axis39 x + C.2.1*(beat38 x).re + C.2.2*(beat38 x).im

def Diff40 (P : Row40 d) := Differentiable ℝ P.p ∧ Differentiable ℝ P.q ∧ Differentiable ℝ P.t

theorem Size40.diff (hp : Size40 ρ P E) (hr : 0 < ρ) : Diff40 P :=
  ⟨(hp.p.smooth hr).differentiable (by simp),(hp.q.smooth hr).differentiable (by simp),
    (hp.t.smooth hr).differentiable (by simp)⟩

theorem Diff40.orbit {V : Row40 d} {l : Point40 d → ℝ}
    (hP : Diff40 P) (hG : Diff40 G) (hV : Diff40 V) (hl : Differentiable ℝ l)
    (δ : ℝ) : Differentiable ℝ (orbit40 δ P G V l) := by
  obtain ⟨ha,hb,hc⟩ := hG
  obtain ⟨hp,hq,ht⟩ := hP
  obtain ⟨hx,hy,hz⟩ := hV
  unfold orbit40
  fun_prop

theorem flat40_read {A B : Point40 d → Col40} (ha : Differentiable ℝ A)
    (hb : Differentiable ℝ B) (h : ∀ z, Shell40 μ z → A z = B z) :
    Flat40 μ (fun z => read40 (A z) z.2 - read40 (B z) z.2) := by
  obtain ⟨_,hd,hr,hi⟩ := obs40_diff d
  have h₁ := flat40_mul (μ:=μ) (ha.fst.sub hb.fst) hd
    (fun z hz => by simp [h z hz]) (fun _ hz => hz.2.1)
  have h₂ := flat40_mul (μ:=μ) (ha.snd.fst.sub hb.snd.fst) hr
    (fun z hz => by simp [h z hz]) (fun _ hz => hz.2.2.1)
  have h₃ := flat40_mul (μ:=μ) (ha.snd.snd.sub hb.snd.snd) hi
    (fun z hz => by simp [h z hz]) (fun _ hz => hz.2.2.2)
  convert (h₁.add h₂).add h₃ using 1
  funext z
  simp only [read40,Pi.sub_apply]
  ring

def rates40 (δ k : ℝ) (P G : Row40 d) : Row40 d :=
  ⟨fun u => P.p u - k,fun u => P.q u - δ*G.q u,fun u => P.t u + δ*G.p u⟩

def nil40 (d : ℕ) : Row40 d := ⟨fun _ => 0,fun _ => 0,fun _ => 0⟩

theorem orbit40_center (δ k : ℝ) (P G : Row40 d) (z : Point40 d) :
    read40 (orbit40 δ P G (rates40 δ k P G) (fun _ => 1) z) z.2 =
      rowValue40 (δ-k) (update40 δ P G) z := by
  change read40 (rowAt40 δ (P.p z.1) (P.q z.1) (P.t z.1) (G.p z.1) (G.q z.1) (G.t z.1) k 1) z.2 = _
  rw [rowAt40_center]
  rfl

theorem orbit40_rotate (Q G : Row40 d) (z : Point40 d) :
    read40 (orbit40 0 Q G (nil40 d) (fun _ => 1) z) z.2 =
      rowValue40 0 (rotate40 Q G) z := by
  simp only [orbit40,read40,rowValue40,val40,nil40,rotate40,one_mul,sub_zero]

end KAMDrift.MatrixNF
