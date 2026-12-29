import Stable40
import Mathlib.Topology.Algebra.Order.Archimedean

/-! The stable interval excludes every rationally independent external
frequency vector of dimension at least two. This concerns the interval
hypothesis alone, not the existence of invariant tori. -/
noncomputable section
namespace KAMDrift.MatrixNF
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

variable {d : ℕ} {Ω : Frequency d} {δ γ γ₀ e : ℝ}

theorem denseModes40 (hd : 2 ≤ d) (h : ∀ k : Mode d, k ≠ 0 → mode k Ω ≠ 0) :
    Dense (Set.range (fun k : Mode d => mode k Ω)) := by
  let F : Mode d →+ ℝ :=
    { toFun := fun k => mode k Ω
      map_zero' := by simp [mode]
      map_add' := by intro k l; simp [mode,add_mul,Finset.sum_add_distrib] }
  have hi : Function.Injective F := by
    intro k l he
    by_contra hn
    apply h (k-l) (sub_ne_zero.mpr hn)
    change F (k-l) = 0
    rw [map_sub,he,sub_self]
  change Dense (F.range : Set ℝ)
  rcases F.range.dense_or_cyclic with hh | ⟨a,ha⟩
  · exact hh
  have hr (k : Mode d) : ∃ m : ℤ, m • a = F k := by
    have hh : F k ∈ F.range := ⟨k,rfl⟩
    rw [ha,← AddSubgroup.zmultiples_eq_closure] at hh
    exact hh
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let u : Mode d := fun t => if t = i then 1 else 0
  let v : Mode d := fun t => if t = j then 1 else 0
  obtain ⟨m,hm⟩ := hr u
  obtain ⟨n,hn⟩ := hr v
  have he : n • u = m • v := by
    apply hi
    rw [map_zsmul,map_zsmul,← hm,← hn,smul_comm]
  have hz : n = 0 := by simpa [u,v,hij] using congrFun he i
  have hv : v = 0 := hi (by rw [← hn,hz,zero_smul,map_zero])
  exact absurd (congrFun hv j) (by simp [v])

theorem Stable40.dim_le_one (hs : Stable40 Ω δ γ e) (hg : 0 < γ) (he : 0 < e)
    (hf : Free18 Ω γ₀ 6) (hg0 : 0 < γ₀) : d ≤ 1 := by
  by_contra! hd
  exact hs.not_dense hg he (denseModes40 hd (fun _ hk => hf.mode_ne37 hg0 hk))

end KAMDrift.MatrixNF
