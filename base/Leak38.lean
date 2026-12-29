import Drive38

/-! At nonzero detuning one extra observable appears. The bound is sharp,
and even the instantaneous derivative cannot be a function of the original
Gram matrix for all initial data. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite
open scoped InnerProductSpace
variable {d : ℕ} {ω b : Frequency d} {a : ℕ → ℝ} {P : Point d → HS}
  {Ψ : Flows24 d} {u : ℝ → Bank21 2} {h l : ℝ}

def leak38 (h : ℝ) (x : Pair25) : ℂ :=
  let y := merge21 x
  Complex.I * (⟪y 0,det24 h (y 0)⟫_ℂ - ⟪det24 h (y 1),y 1⟫_ℂ)

theorem leak38_bound (h : ℝ) (x : Pair25) :
    ‖leak38 h x‖ ≤ 2 * |h| * total37 x := by
  let y := merge21 x
  have he : ‖y 0‖^2 + ‖y 1‖^2 = 2 * total37 x := by
    simpa only [total37,Fin.sum_univ_two,mass21] using merge21_mass x
  unfold leak38
  dsimp only
  rw [norm_mul,Complex.norm_I,one_mul]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
    (norm_inner_le_norm _ _)).trans ?_)
  rw [det24_norm,det24_norm]
  change ‖y 0‖ * (|h| * ‖y 0‖) + |h| * ‖y 1‖ * ‖y 1‖ ≤ _
  exact le_of_eq (by linear_combination |h| * he)

theorem Physical21.leak38_deriv (hu : Physical21 ω a P b (field24 h l) u)
    (hp : Continuous (fun t => P (path ω (lift b) t)))
    (ha : ∀ t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (t : ℝ) :
    HasDerivAt (fun s => beat38 (u s))
      (symbol (gap38 (u t)) * beat38 (u t) + leak38 h (u t)) t := by
  convert! hu.merge38.gram38 hp ha (continuous_cross38 _ _) t 0 1 using 1
  simp only [beat38,gap38,leak38,cross24,cross23,Pi.add_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,spin21,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,flip24_symm _ _,symbol,map_mul,Complex.conj_I,
    Complex.conj_ofReal,Complex.ofReal_sub]
  ring

def witness38 (j : Fin 2) : Pair25 :=
  split21 ![lane23 j (lp.single 2 0 1),0]

theorem witness38_data (j : Fin 2) :
    mass21 (merge21 (witness38 j)) = ![1,0] ∧ beat38 (witness38 j) = 0 := by
  rw [beat38,witness38,merge21_split21]
  constructor
  · funext k
    fin_cases k <;> simp [mass21]
  simp

theorem witness38_leak (h : ℝ) (j : Fin 2) :
    leak38 h (witness38 j) = symbol (![h,-h] j) := by
  simp only [leak38,witness38,merge21_split21,Matrix.cons_val_zero,
    Matrix.cons_val_one,det24,laneDiag23_lane,inner_smul_right,inner_self_eq_norm_sq_to_K,
    LinearIsometry.norm_map,unit18,map_zero,symbol]
  simp

theorem witness38_sharp (h : ℝ) (j : Fin 2) :
    ‖leak38 h (witness38 j)‖ = 2 * |h| * total37 (witness38 j) := by
  have he := merge21_mass (witness38 j)
  rw [(witness38_data j).1,Fin.sum_univ_two] at he
  norm_num at he
  rw [witness38_leak,norm_symbol,mul_right_comm,total37,Fin.sum_univ_two,← he]
  fin_cases j <;> simp

/-- Even asking only for the first derivative at the initial time, and
allowing an arbitrary (not necessarily continuous) function of the
external angle and the Gram matrix. -/
def GramRate38 (Φ : Time25 d) : Prop :=
  ∃ f : Ang25 d → Frequency 2 → ℂ → ℂ, ∀ p : State25 d,
    HasDerivAt (fun s => beat38 (Φ s p).2)
      (f p.1 (mass21 (merge21 p.2)) (beat38 p.2)) 0

theorem Closes38.rate {Φ : Time25 d} (H : Closes38 ω Φ) : GramRate38 Φ := by
  refine ⟨fun _ m z => symbol (root21 m 1 - root21 m 0) * z,fun p => ?_⟩
  have he := H.deriv 0 p
  rw [H.beat 0] at he
  simpa [symbol,gap38] using he

theorem Dynamics24.rate38_iff (H : Dynamics24 ω a P Ψ)
    (hc : ∀ b, Continuous (fun t => P (path ω (lift b) t)))
    (hs : ∀ b t i j, star (P (path ω (lift b) t) (j,i)) = -P (path ω (lift b) t) (i,j))
    (h l : ℝ) : GramRate38 (Ψ (h,l)) ↔ h = 0 := by
  constructor
  · rintro ⟨f,hf⟩
    have hh : Flow21 ω a P (field24 h l) (Ψ (h,l)) := H.flow (h,l)
    have he (j : Fin 2) : symbol (![h,-h] j) = f (base25 0) ![1,0] 0 := by
      have ha := (hh.solves 0 (witness38 j)).leak38_deriv (hc 0) (hs 0) 0
      have hb := ha.unique (hf (base25 0,witness38 j))
      rw [hh.zero] at hb
      simpa only [(witness38_data j).1,(witness38_data j).2,mul_zero,zero_add,
        witness38_leak] using hb
    have hd := congrArg Complex.im ((he 0).trans (he 1).symm)
    simp [symbol] at hd
    linarith
  · rintro rfl
    exact (H.closes38 hc hs l).rate

end KAMDrift.MatrixNF
