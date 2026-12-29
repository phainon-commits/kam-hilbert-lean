import Base41
import Dual41

/-! The reverse jets converge jointly on mass balls. Evaluating them at a
convergent family of finite images recovers the state derivative at the
limiting image, even while the lifted angle varies. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite Filter Topology
open scoped ContDiff

private theorem atom_joint_smooth41 (j : Fin 3) :
    ContDiff ℝ 1 (fun z : ℝ × Pair25 => atom40 j z.1 z.2) := by
  fin_cases j
  · exact (mix39_family
      (contDiff_fst : ContDiff ℝ ω (Prod.fst : ℝ × Pair25 → ℝ)) contDiff_snd).of_le (by simp)
  · exact twist39_smooth.of_le (by simp)
  · exact axisFlow40_smooth.of_le (by simp)

private theorem fibre_deriv_continuous41 {d : ℕ} {F : Point40 d → Pair25}
    (hf : ContDiff ℝ 1 F) :
    Continuous (fun z : Point40 d => fderiv ℝ (fun x => F (z.1,x)) z.2) := by
  let J := ContinuousLinearMap.inr ℝ (Frequency d) Pair25
  have he (z : Point40 d) : fderiv ℝ (fun x => F (z.1,x)) z.2 = (fderiv ℝ F z).comp J := by
    apply ContinuousLinearMap.ext
    intro v
    exact (fibre41_deriv (hf.differentiable (by simp) z) v).symm
  simp_rw [he]
  exact (hf.continuous_fderiv (by simp)).clm_comp continuous_const

private theorem tendsto_uniform_eval41 {ι X Y : Type*} [UniformSpace X] [PseudoMetricSpace Y]
    {p : Filter ι} {F : ℕ → X → Y} {f : X → Y} {S : Set X}
    {k : ι → ℕ} {g : ι → X} {x : X} (hu : TendstoUniformlyOn F f atTop S)
    (hf : ContinuousAt f x) (hk : Tendsto k p atTop) (hg : Tendsto g p (𝓝 x))
    (hS : ∀ᶠ i in p, g i ∈ S) : Tendsto (fun i => F (k i) (g i)) p (𝓝 (f x)) := by
  have hu' : TendstoUniformlyOn (fun i z => F (k i) z) f p S :=
    Metric.tendstoUniformlyOn_iff.mpr fun r hr =>
      hk.eventually (Metric.tendstoUniformlyOn_iff.mp hu r hr)
  exact hu'.tendsto_comp hf.continuousWithinAt (tendsto_nhdsWithin_iff.mpr ⟨hg,hS⟩)

namespace Chain40
variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ h e : ℝ} (c : Chain40 Ω δ γ γ₀ h e)

private theorem sequence_time_smooth41 (hh : 0 < h) (m : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (fun b : Frequency d => (c.seq41 hh m b).a n) := by
  have aux {f : Frequency d → ℝ} {B : ℝ}
      (hf : Wiener40 (width40 h (n/3+1)) f B) : ContDiff ℝ 1 (scale40 m f) :=
    ((hf.scale (4*m)⁻¹).smooth (hh.trans (width40_lt hh _))).of_le (by simp)
  change ContDiff ℝ 1 (fun b : Frequency d =>
    ![scale40 m (c.G (n/3)).q b,scale40 m (c.G (n/3)).p b,scale40 m (c.G (n/3)).t b]
      (Fin.ofNat 3 n))
  generalize Fin.ofNat 3 n = j
  fin_cases j
  · exact aux (c.g (n/3)).q
  · exact aux (c.g (n/3)).p
  · exact aux (c.g (n/3)).t

set_option maxHeartbeats 1000000 in
private theorem sequence_front_smooth41 (hh : 0 < h) (m : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (fun z : Point40 d => (c.seq41 hh m z.1).front n z.2) := by
  induction n with
  | zero => exact contDiff_snd
  | succ n ih =>
    let j := Fin.ofNat 3 n
    have hj (b : Frequency d) : (c.seq41 hh m b).j n = j := rfl
    have ht : ContDiff ℝ 1 (fun z : Point40 d => -(c.seq41 hh m z.1).a n) :=
      ((c.sequence_time_smooth41 hh m n).comp contDiff_fst).neg
    simp only [Sequence40.front, Function.comp_apply, hj]
    exact (atom_joint_smooth41 j).comp₂ ht ih

private theorem sequence_back_smooth41 (hh : 0 < h) (m : ℝ) (n : ℕ) :
    ContDiff ℝ 1 (fun z : Point40 d => (c.seq41 hh m z.1).back n z.2) := by
  induction n with
  | zero => exact contDiff_snd
  | succ n ih =>
    let j := Fin.ofNat 3 n
    have ht : ContDiff ℝ 1 (fun z : Point40 d => (c.seq41 hh m z.1).a n) :=
      (c.sequence_time_smooth41 hh m n).comp contDiff_fst
    exact ih.comp (contDiff_fst.prodMk ((atom_joint_smooth41 j).comp (ht.prodMk contDiff_snd)))

private theorem reverseJet_continuous41 (hh : 0 < h) (m : ℝ) (n : ℕ) :
    Continuous (fun z : Point40 d => (c.seq41 hh m z.1).reverseJet n z.2) := by
  exact (fibre_deriv_continuous41 (c.sequence_back_smooth41 hh m n)).comp
    (continuous_fst.prodMk (c.sequence_front_smooth41 hh m n).continuous)

theorem reverseJet_uniform41 (hh : 0 < h) (m R : ℝ) :
    TendstoUniformlyOn (fun n z => (c.seq41 hh m z.1).reverseJet n z.2)
      (fun z => (c.seq41 hh m z.1).linearInverse z.2) atTop
      {z : Point40 d | total37 z.2 ≤ R} := by
  let T := c.seq41 hh m 0
  have ht : Tendsto (fun n => 2 * (T.rate R * T.growth R * T.tail n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (T.tail_tends.const_mul (T.rate R * T.growth R)).const_mul 2
  refine Metric.tendstoUniformlyOn_iff.mpr fun r hr => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn z hz
  rw [dist_eq_norm,← (c.seq41 hh m z.1).inverse_derivative]
  exact ((c.seq41 hh m z.1).inverse_jet_error hz n).trans_lt hn

theorem linearInverse_continuous41 (hh : 0 < h) (m : ℝ) :
    Continuous (fun z : Point40 d => (c.seq41 hh m z.1).linearInverse z.2) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have ht := (c.reverseJet_uniform41 hh m (total37 z.2+1)).continuousOn
    (Eventually.of_forall (fun n => (c.reverseJet_continuous41 hh m n).continuousOn)).frequently
  exact ht.continuousAt ((total37_continuous.comp continuous_snd).tendsto z |>.eventually
    (ge_mem_nhds (show total37 z.2 < total37 z.2+1 by linarith)))

theorem front_uniform41 (hh : 0 < h) (m R : ℝ) :
    TendstoUniformlyOn (fun n z => (c.seq41 hh m z.1).front n z.2)
      (fun z => (c.seq41 hh m z.1).limit z.2) atTop {z : Point40 d | total37 z.2 ≤ R} := by
  let T := c.seq41 hh m 0
  have ht : Tendsto (fun n => 16 * (Real.sqrt R)^3 * T.tail n) atTop (𝓝 0) := by
    simpa only [mul_zero] using T.tail_tends.const_mul (16 * (Real.sqrt R)^3)
  refine Metric.tendstoUniformlyOn_iff.mpr fun r hr => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with n hn z hz
  exact ((c.seq41 hh m z.1).state_error hz n).trans_lt hn

theorem front_limit_continuous41 (hh : 0 < h) (m : ℝ) :
    Continuous (fun z : Point40 d => (c.seq41 hh m z.1).limit z.2) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have ht := (c.front_uniform41 hh m (total37 z.2+1)).continuousOn
    (Eventually.of_forall (fun n => (c.sequence_front_smooth41 hh m n).continuous.continuousOn)).frequently
  exact ht.continuousAt ((total37_continuous.comp continuous_snd).tendsto z |>.eventually
    (ge_mem_nhds (show total37 z.2 < total37 z.2+1 by linarith)))

private theorem linearInverse_at_limit41 (hh : 0 < h) (m : ℝ) (b : Frequency d) (x : Pair25) :
    (c.seq41 hh m b).linearInverse (c.limit41 m b x) = fderiv ℝ (c.limit41 m b) x := by
  rw [c.limit_inverse41 hh m b,← (c.seq41 hh m b).inverse_derivative,Sequence40.limit_inverse]

theorem limit_fibre_continuous41 (hh : 0 < h) (m : ℝ) :
    Continuous (fun z : Point40 d => fderiv ℝ (c.limit41 m z.1) z.2) := by
  have ht := (c.linearInverse_continuous41 hh m).comp
    (continuous_fst.prodMk (c.limit41_continuous hh m))
  simpa only [Function.comp_def, c.linearInverse_at_limit41 hh m] using ht

theorem physical_point_along_tendsto41 (hh : 0 < h) (m : ℝ) {a : ℝ → Frequency d}
    {x : Pair25} {s : ℝ} (ha : ContinuousAt a s) :
    Tendsto (fun p : ℕ × ℝ => (a p.2,c.physical m (a p.2) p.1 x))
      (atTop ×ˢ 𝓝 s) (𝓝 (a s,c.limit41 m (a s) x)) := by
  have hA := ha.tendsto.comp
    (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝 s) (𝓝 s))
  have hF := tendsto_uniform_eval41 (c.uniform41 hh m (total37 x))
    ((c.limit41_continuous hh m).continuousAt (x := (a s,x))) tendsto_fst
    (hA.prodMk_nhds tendsto_const_nhds)
    (Eventually.of_forall (fun (_ : ℕ × ℝ) => show total37 x ≤ total37 x from le_rfl))
  exact hA.prodMk_nhds hF

theorem physical_fibre_along_tendsto41 (hh : 0 < h) (m : ℝ) {a : ℝ → Frequency d}
    {x : Pair25} {s : ℝ} (ha : ContinuousAt a s) :
    Tendsto (fun p : ℕ × ℝ => fderiv ℝ (c.physical m (a p.2) p.1) x)
      (atTop ×ˢ 𝓝 s) (𝓝 (fderiv ℝ (c.limit41 m (a s)) x)) := by
  have hR (p : ℕ × ℝ) : total37 (c.physical m (a p.2) p.1 x) ≤ total37 x :=
    (c.physical_total m _ _ _).le
  have hk : Tendsto (fun p : ℕ × ℝ => 3*p.1) (atTop ×ˢ 𝓝 s) atTop :=
    subseq40.comp tendsto_fst
  have ht := tendsto_uniform_eval41 (c.reverseJet_uniform41 hh m (total37 x))
    ((c.linearInverse_continuous41 hh m).continuousAt (x := (a s,c.limit41 m (a s) x)))
    hk (c.physical_point_along_tendsto41 hh m (x := x) ha)
    (Eventually.of_forall hR)
  have hFinite (p : ℕ × ℝ) :
      (c.seq41 hh m (a p.2)).reverseJet (3*p.1) (c.physical m (a p.2) p.1 x) =
        fderiv ℝ (c.physical m (a p.2) p.1) x := by
    rw [c.physical_back41 hh m (a p.2),Sequence40.reverseJet,Sequence40.right]
  rw [c.linearInverse_at_limit41 hh m] at ht
  exact ht.congr hFinite

end Chain40
end KAMDrift.MatrixNF
