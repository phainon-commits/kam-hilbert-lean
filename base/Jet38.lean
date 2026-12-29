import Cost38
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor
variable {d : ℕ} {γ ρ σ δ j g : ℝ} {ω : Frequency d}
namespace Signal32
variable {S : Signal32 d} {W : ℝ → ℂ}

theorem anti38_deriv (hS : S.Good ρ) (h : Safe38 ω δ γ) (hg : 0 < γ)
    (hj : j^2 = 1) (hr : 0 < ρ) (b : Frequency d) (t : ℝ)
    (hw : HasDerivAt W (symbol g * W t) t) (n : ℕ) :
    HasDerivAt (fun s : ℝ => (S.div38 ω δ j (n+1)).anti38 j (base25 (b+s • ω)) (W s))
      ((S.div38 ω δ j n).probe38 j (base25 (b+t • ω)) (W t) +
       j*(g-δ)*(S.div38 ω δ j (n+1)).probe38 j (base25 (b+t • ω)) (W t)) t := by
  let U := S.div38 ω δ j (n+1)
  let T := S.div38 ω δ j n
  have hu : U.Good (ρ/2) := (hS.div38 h hg hj (half_lt_self hr) _).1
  have ht : T.Good (ρ/2) := (hS.div38 h hg hj (half_lt_self hr) _).1
  have he (i : ℕ) : U.u i * (mode (U.k i) ω + j*g) = T.u i + j*(g-δ) * U.u i := by
    have hn := h.ne hg hj (S.k i)
    have hh : mode (U.k i) ω + j*g = divisor38 (S.k i) ω δ j + j*(g-δ) := by
      simp only [U,div38,divisor38]
      ring
    rw [hh]
    simp only [U,T,div38,pow_succ]
    field_simp
  let p := base25 (b+t • ω)
  have h1 := rate38_sin hu (half_pos hr) g j ω p T ht U hu _ rfl rfl rfl rfl he
  have h2 := rate38_cos hu (half_pos hr) g j ω p T ht U hu _ rfl rfl rfl rfl he
  have hw1 : HasDerivAt (fun s => (W s).re) (-g * (W t).im) t := by
    convert! (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw) using 1
    simp [symbol]
  have hw2 : HasDerivAt (fun s => (W s).im) (g * (W t).re) t := by
    convert! (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw) using 1
    simp [symbol]
  convert! ((hu.quad38.deriv (half_pos hr) ω b t).mul hw1).add
    (((hu.deriv (half_pos hr) ω b t).const_mul j).mul hw2) using 1
  change T.probe38 j p (W t) + j*(g-δ)*U.probe38 j p (W t) = _
  unfold probe38
  rw [show U.quad38.rate ω (base25 (b+t • ω)) = _ from eq_sub_of_add_eq h1,
      show U.rate ω (base25 (b+t • ω)) = _ from eq_add_of_sub_eq h2]
  unfold p
  linear_combination -g * U.quad38.val (base25 (b+t • ω)) * (W t).im * hj

/-- The n-term polynomial in the deviation of the physical gap.
The divisor depends on δ alone, never on the moving gap g. -/
def poly38 (S : Signal32 d) (ω : Frequency d) (δ j g : ℝ) (n : ℕ) (p : Ang25 d) (w : ℂ) :=
  ∑ r ∈ Finset.range n, (-j*(g-δ))^r * (S.div38 ω δ j (r+1)).anti38 j p w

def tail38 (S : Signal32 d) (ω : Frequency d) (δ j g : ℝ) (n : ℕ) (p : Ang25 d) (w : ℂ) :=
  (-j*(g-δ))^n * (S.div38 ω δ j n).probe38 j p w

theorem poly38_deriv (hS : S.Good ρ) (h : Safe38 ω δ γ) (hg : 0 < γ)
    (hj : j^2 = 1) (hr : 0 < ρ) (b : Frequency d) (t : ℝ)
    (hw : HasDerivAt W (symbol g * W t) t) (n : ℕ) :
    HasDerivAt (fun s : ℝ => S.poly38 ω δ j g n (base25 (b+s • ω)) (W s))
      (S.probe38 j (base25 (b+t • ω)) (W t) -
       S.tail38 ω δ j g n (base25 (b+t • ω)) (W t)) t := by
  induction n with
  | zero =>
    simp only [poly38,tail38,Finset.range_zero,Finset.sum_empty,pow_zero,one_mul,
      div38_zero,sub_self]
    exact hasDerivAt_const _ _
  | succ n ih =>
    simp only [poly38,Finset.sum_range_succ] at ih ⊢
    convert! ih.add ((anti38_deriv hS h hg hj hr b t hw n).const_mul ((-j*(g-δ))^n)) using 1
    simp only [tail38,pow_succ]
    ring

def pair38 (S : Signal32 d) (ω : Frequency d) (δ g : ℝ) (n : ℕ) (p : Ang25 d) (w : ℂ) :=
  (S.poly38 ω δ 1 g n p w + S.poly38 ω δ (-1) g n p w)/2

def error38 (S : Signal32 d) (ω : Frequency d) (δ g : ℝ) (n : ℕ) (p : Ang25 d) (w : ℂ) :=
  (S.tail38 ω δ 1 g n p w + S.tail38 ω δ (-1) g n p w)/2

theorem pair38_deriv (hS : S.Good ρ) (h : Safe38 ω δ γ) (hg : 0 < γ)
    (hr : 0 < ρ) (b : Frequency d) (t : ℝ)
    (hw : HasDerivAt W (symbol g * W t) t) (n : ℕ) :
    HasDerivAt (fun s : ℝ => S.pair38 ω δ g n (base25 (b+s • ω)) (W s))
      (S.val (base25 (b+t • ω)) * (W t).re -
       S.error38 ω δ g n (base25 (b+t • ω)) (W t)) t := by
  convert! ((poly38_deriv hS h hg (j:=1) (by norm_num) hr b t hw n).add
    (poly38_deriv hS h hg (j:=-1) (by norm_num) hr b t hw n)).div_const 2 using 1
  unfold probe38 error38
  ring

end Signal32
end KAMDrift.MatrixNF
