import Seed40

/-! Scale the Hamiltonian by four. The unperturbed linear term on the
balanced Gram shell is −δD. The three perturbation coefficients multiply
D, R, I, respectively. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

structure Row40 (d : ℕ) where
  p : Frequency d → ℝ
  q : Frequency d → ℝ
  t : Frequency d → ℝ

def bump40 (δ p q b : ℝ) := (p-δ)*(Real.cos b-1) - q*Real.sin b

def nextD40 (δ p q a b : ℝ) :=
  (p-δ)*(Real.cos a-1) + bump40 δ p q b * Real.cos a - δ*a*Real.sin a

def nextR40 (δ p q b : ℝ) :=
  p*Real.sin b - δ*(Real.sin b-b) + q*(Real.cos b-1)

def nextI40 (δ p q a b : ℝ) :=
  δ*(Real.sin a-a) - p*Real.sin a - bump40 δ p q b * Real.sin a - δ*a*(Real.cos a-1)

variable {d : ℕ}
def update40 (δ : ℝ) (P G : Row40 d) : Row40 d where
  p u := nextD40 δ (P.p u) (P.q u) (G.p u) (G.q u)
  q u := nextR40 δ (P.p u) (P.q u) (G.q u) * Real.cos (G.t u) -
    nextI40 δ (P.p u) (P.q u) (G.p u) (G.q u) * Real.sin (G.t u)
  t u := nextR40 δ (P.p u) (P.q u) (G.q u) * Real.sin (G.t u) +
    nextI40 δ (P.p u) (P.q u) (G.p u) (G.q u) * Real.cos (G.t u)

def val40 (δ p q t D R I : ℝ) := (p-δ)*D + q*R + t*I

def mid40 (δ p q l b : ℝ) := (p-δ)*Real.cos (l*b) - q*Real.sin (l*b)

def colD40 (δ p q t a b k l : ℝ) :=
  mid40 δ p q l b * Real.cos (l*a) + (t-l*(t+δ*a))*Real.sin (l*a) - l*(p-k)

def colR40 (δ p q b l : ℝ) :=
  (p-δ)*Real.sin (l*b) + q*Real.cos (l*b) - l*(q-δ*b)

def colI40 (δ p q t a b l : ℝ) :=
  (t-l*(t+δ*a))*Real.cos (l*a) - mid40 δ p q l b * Real.sin (l*a)

def rowAt40 (δ p q t a b c k l : ℝ) : ℝ × ℝ × ℝ :=
  (colD40 δ p q t a b k l,
   colR40 δ p q b l * Real.cos (l*c) - colI40 δ p q t a b l * Real.sin (l*c),
   colR40 δ p q b l * Real.sin (l*c) + colI40 δ p q t a b l * Real.cos (l*c))

theorem rowAt40_center (δ k : ℝ) (P G : Row40 d) (u : Frequency d) :
    rowAt40 δ (P.p u) (P.q u) (P.t u) (G.p u) (G.q u) (G.t u) k 1 =
      ((update40 δ P G).p u - (δ-k), (update40 δ P G).q u, (update40 δ P G).t u) := by
  simp only [rowAt40,colD40,colR40,colI40,mid40,one_mul,update40,nextD40,nextR40,nextI40,bump40]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

theorem scalar40_change (δ p q t a b c k l D R I : ℝ) :
    let r := Real.cos (l*c)*R + Real.sin (l*c)*I
    let i := Real.cos (l*c)*I - Real.sin (l*c)*R
    let d' := Real.cos (l*a)*D - Real.sin (l*a)*i
    let i' := Real.cos (l*a)*i + Real.sin (l*a)*D
    let d'' := Real.cos (l*b)*d' + Real.sin (l*b)*r
    let r'' := Real.cos (l*b)*r - Real.sin (l*b)*d'
    let y := rowAt40 δ p q t a b c k l
    val40 δ p q t d'' r'' i' - l*((p-k)*D + (q-δ*b)*r + (t+δ*a)*i') =
      y.1*D + y.2.1*R + y.2.2*I := by
  dsimp only [rowAt40,val40,colD40,colR40,colI40,mid40]
  ring

end KAMDrift.MatrixNF
