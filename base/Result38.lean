import Optimal38
import Select38
import Read38
import Obstruction38
import Optimize38

/-! The old torus is used as the base point for a new signed forcing.
No invariant torus for the signed perturbation is assumed or asserted. -/
noncomputable section
namespace KAMDrift.MatrixNF.TwoAngles
open KAMGeneral.Band KAMGeneral.Divisor KAMInfinite

def Resolves38 (Ω : Frequency 2) (δ : ℝ) (U : Time25 2) (X : Graph25 2) : Prop :=
  Closes38 Ω U ∧
  ∀ (S : Signal32 2) (ρ : ℝ), S.Good ρ → 0 < ρ → ∀ n : ℕ,
    (∀ p t, HasDerivAt (fun s => generator38 S Ω δ (n+1) (U s p).1 (U s p).2)
      (source38 S (U t p).1 (U t p).2 - residual38 S Ω δ (n+1) (U t p).1 (U t p).2) t) ∧
    ∀ p q, let x := X p q;
      contrastField38 x ≠ 0 ∧
      (residual38 S Ω δ (n+1) p x = 0 ∧
        HasFDerivAt (residual38 S Ω δ (n+1) p) (0 : Pair25 →L[ℝ] ℝ) x) ∧
      HasFDerivAt (fun y => source38 S p y - residual38 S Ω δ (n+1) p y)
        (S.val p • pairing21 ((-Complex.I) • contrastField38 x)) x

def Block38 (Ω : Frequency 2) (u a : ℝ) : Prop :=
  Safe38 Ω (gap21 (same21 u)) a ∧
  ∃ ν : Frequency 2, ∀ ρ, ρ ≤ 1/2 → ∀ L : Layers32 2 ρ, Regular28 L.train levels25 Ω →
    ∀ h, Window24 h → ∀ R : Signal32 2, R.Good ρ → (∀ i, R.k i ≠ 0) → ∀ ε : ℝ,
    ∃ (U : Time25 2) (X : Graph25 2),
      Flow37 Ω (L.train.generator Ω levels25 drive23 h.1 h.2) (force37 ε R) U ∧
      Torus21 U Ω ν ρ X ∧ Closed38 h.1 h.2 U L.train.table ∧
      (∀ B : ℝ, Approx38 U B ↔ |h.1| ≤ B) ∧
      (∀ p q, Profile38 (X p q) (same21 u,h)) ∧
      (h.1 = 0 → Resolves38 Ω (gap21 (same21 u)) U X)

theorem Chosen38.block {Ω : Frequency 2} {u a : ℝ} (ha : 0 < a)
    (hu : u ∈ Set.Icc (1:ℝ) 2) (H : Chosen38 Ω u a) : Block38 Ω u a := by
  obtain ⟨hs,Ψ,ξ,γ,Z,hΨ,f,hZ⟩ := H
  refine ⟨hs,ξ + root21 (same21 u),fun ρ hle L hr h hh R hR hn ε => ?_⟩
  obtain ⟨_,_,_,hk⟩ := f.all hle hr hh
  obtain ⟨A,_,_,hU,_,_,ht,_⟩ := hk R hR hn ε
  have hx (p q) := ((hZ h hh p q).act L.train p).kick (A.phase p)
  refine ⟨_,_,hU,ht,hΨ.augmented38 L.train A h.1 h.2,
    hΨ.optimal38 L.train A h.1 h.2,hx,fun hz => ?_⟩
  have he : h = (0,h.2) := Prod.ext hz rfl
  have hc : Closes38 Ω (A.transport (L.train.family Ψ h)) := by
    rw [he]
    exact ((hΨ.drive38 _).train L.train).gauge A
  refine ⟨hc,fun S r hS hp n => ⟨hc.solve hS hp hs ha (n+1),fun p q => ?_⟩⟩
  have hm := hx p q
  have hm' := hm.gap_zero hz
  have hz' : (same21 u,h) ∈ plate24 := ⟨⟨fun _ => hu.1,fun _ => hu.2⟩,hh⟩
  exact ⟨hm.active hz',residual38_flat _ _ _ _ _ hm' hm.beat,
    cancelled38 _ _ _ _ _ hm' hm.beat⟩

theorem gram_example38 {ε : ℝ} (hp : 0 < ε) (he : ε < 99/100) :
    ∃ S, Large box S (80*pairCost 1 1 4 * maxGamma 4) ∧
    ∃ J K L a, Region21 S (1/100) J K ∧ L ⊆ K ∧ Region21 S (1/100+ε) J L ∧
      0 < a ∧ (∀ Ω ∈ S, ∃ u, (Ω,u) ∈ L) ∧
      ∀ p ∈ L, Block38 p.1 p.2 a := by
  obtain ⟨S,hS,J,K,L,a,hR,hsub,hr,ha,hg⟩ := choose38 hp he
  exact ⟨S,hS,J,K,L,a,hR,hsub,hr,ha,fun _ hw => hr.line_nonempty (by linarith) hw,
    fun p hw => (hg p hw).block ha (hr.line hw).2⟩

end KAMDrift.MatrixNF.TwoAngles
