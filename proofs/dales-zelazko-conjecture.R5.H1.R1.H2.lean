import OMAReductions.R_dales_zelazko_conjecture_R5_H1_R1
import Mathlib

namespace SandwichAvoidance

theorem simultaneous :
  ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
    (∀ a b : B, a ≠ 0 → b ≠ 0 → ∀ V : Submodule ℂ B,
      Module.Finite ℂ V → ∃ x : B, a * x * b ∉ V) →
    (∀ a b : ℕ → B, (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) →
      ∀ V : ℕ → Submodule ℂ B, (∀ i, Module.Finite ℂ (V i)) →
      Dense {x : B | ∀ i, a i * x * b i ∉ V i}) := by
  intro B _ _ _ avoid a b ha hb V hV
  let S (i : ℕ) := (V i).comap
    ((LinearMap.mulRight ℂ (b i)).comp (LinearMap.mulLeft ℂ (a i)))
  have ho : ∀ i, IsOpen ((S i : Set B)ᶜ) := by
    intro i
    let _ := hV i
    have hc : Continuous (fun x : B => a i * x * b i) := by fun_prop
    exact ((V i).closed_of_finiteDimensional.preimage hc).isOpen_compl
  have hd : ∀ i, Dense ((S i : Set B)ᶜ) := by
    intro i
    rw [← interior_eq_empty_iff_dense_compl]
    by_contra hn
    have ht := (S i).eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr hn)
    obtain ⟨x, hx⟩ := avoid (a i) (b i) (ha i) (hb i) (V i) (hV i)
    exact hx (show x ∈ S i from ht.symm ▸ Submodule.mem_top)
  exact (dense_iInter_of_isOpen ho hd).mono fun _ hx i => Set.mem_iInter.mp hx i

end SandwichAvoidance

theorem OMA.solution : OMA.R_dales_zelazko_conjecture_R5_H1_R1.H2 :=
  SandwichAvoidance.simultaneous
