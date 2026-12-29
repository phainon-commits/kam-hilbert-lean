import Chain40

/-! Transporting the entire remaining scalar correction converts the partial
counterterm scheme into one fixed perturbation. Its corrected remainder tends
uniformly to zero as the iteration advances. -/
noncomputable section
namespace KAMDrift.MatrixNF.Chain40
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ} (c : Chain40 Ω δ γ γ₀ h e)

def correction := ∑' n, c.ζ n

def residue (n : ℕ) := c.correction - ∑ i ∈ Finset.range n, c.ζ i

def corrected (n : ℕ) := axpy40 (c.P n) (c.residue n) (c.Q n)

theorem residue_zero : c.residue 0 = c.correction := by simp [residue]

theorem residue_step (n : ℕ) : c.residue n = c.ζ n + c.residue (n+1) := by
  rw [residue,residue,Finset.sum_range_succ]
  ring

theorem summable_ζ : Summable c.ζ := by
  apply Summable.of_norm_bounded ((budget40_sum e).div_const 8)
  intro n
  rw [Real.norm_eq_abs]
  exact c.small n

theorem residue_tsum (n : ℕ) : c.residue n = ∑' j, c.ζ (j+n) := by
  rw [residue,correction,← c.summable_ζ.sum_add_tsum_nat_add n,add_sub_cancel_left]

theorem residue_le (he : 0 ≤ e) (n : ℕ) : |c.residue n| ≤ budget40 e n / 4 := by
  have hb := (budget40_sum (budget40 e n)).div_const 8
  have hz : ∀ j : ℕ, ‖c.ζ (j+n)‖ ≤ budget40 (budget40 e n) j / 8 := by
    intro j
    rw [Real.norm_eq_abs]
    refine (c.small (j+n)).trans_eq ?_
    simp only [budget40,Nat.add_comm j n,pow_add,div_div]
  have hn : Summable (fun j : ℕ => ‖c.ζ (j+n)‖) :=
    hb.of_nonneg_of_le (fun _ => norm_nonneg _) hz
  rw [c.residue_tsum,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hz hb).trans ?_)
  rw [tsum_div_const]
  linarith only [budget40_le (budget40_nn he n)]

theorem correction_le (he : 0 ≤ e) : |c.correction| ≤ e/4 := by
  simpa only [residue_zero,budget40_zero] using c.residue_le he 0

theorem corrected_le (hh : 0 < h) (he : 0 ≤ e) (n : ℕ) :
    Size40 (width40 h n) (c.corrected n) (budget40 e n) := by
  have hr := hh.trans (width40_lt hh n)
  refine ((c.p n).axpy ((c.q n).uncenter hr) hr (c.residue n)).relax le_rfl ?_
  linarith only [c.residue_le he n,budget40_nn he n]

theorem corrected_uniform (hh : 0 < h) (he : 0 ≤ e) :
    TendstoUniformly (fun n => (c.corrected n).p) (fun _ => 0) atTop ∧
    TendstoUniformly (fun n => (c.corrected n).q) (fun _ => 0) atTop ∧
    TendstoUniformly (fun n => (c.corrected n).t) (fun _ => 0) atTop := by
  have hu (f : ℕ → Frequency d → ℝ) (hf : ∀ n, Wiener40 (width40 h n) (f n) (budget40 e n)) :
      TendstoUniformly f (fun _ => 0) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(budget40_sum e).tendsto_atTop_zero.eventually (gt_mem_nhds hε)]
      with n hn
    intro u
    rw [Real.dist_eq,zero_sub,abs_neg]
    exact ((hf n).bound (hh.trans (width40_lt hh n)) u).trans_lt hn
  exact ⟨hu _ (fun n => (c.corrected_le hh he n).p),
    hu _ (fun n => (c.corrected_le hh he n).q),
    hu _ (fun n => (c.corrected_le hh he n).t)⟩

theorem corrected_tendsto (hh : 0 < h) (he : 0 ≤ e) (u : Frequency d) :
    Tendsto (fun n => (c.corrected n).p u) atTop (𝓝 0) ∧
    Tendsto (fun n => (c.corrected n).q u) atTop (𝓝 0) ∧
    Tendsto (fun n => (c.corrected n).t u) atTop (𝓝 0) := by
  obtain ⟨hp,hq,ht⟩ := c.corrected_uniform hh he
  exact ⟨hp.tendsto_at u,hq.tendsto_at u,ht.tendsto_at u⟩

end KAMDrift.MatrixNF.Chain40
