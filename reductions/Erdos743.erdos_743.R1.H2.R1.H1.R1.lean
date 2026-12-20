import OMAReductions.R_Erdos743_erdos_743_R1_H2_R1
import Mathlib

/-! Removing a run of penultimate stars below a spanning path.

Shorten the spanning path and discard the star. In a packing on one fewer
vertex, attach the fresh vertex to one endpoint of the shorter path. All
other edges incident to the fresh vertex now realize the discarded star.
The smaller non-star non-path witness survives every such removal.
No assumption on the smaller graphs is needed for the lifting step. -/

namespace OMA.R_Erdos743_erdos_743_R1_H2_R1_H1_R1
open Erdos743 SimpleGraph

def H1 : Prop :=
  ∀ m : ℕ, 5 ≤ m → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∃ c : Fin m, T m = starGraph c) →
    Nonempty (T (m+1) ≃g pathGraph (m+1)) →
    IsPacking m (Set.Icc 2 m) (Function.update T m (pathGraph m)) →
    IsPacking (m+1) (Set.Icc 2 (m+1)) T

def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ T : (k : ℕ) → SimpleGraph (Fin k),
    (∀ k ∈ Set.Ico 2 n, (T k).IsTree) →
    Nonempty (T n ≃g pathGraph n) →
    (¬ ∃ c : Fin (n-1), T (n-1) = starGraph c) →
    (∃ k ∈ Set.Icc 5 (n-1), (¬ ∃ c : Fin k, T k = starGraph c) ∧ IsEmpty (T k ≃g pathGraph k)) →
    IsPacking n (Set.Icc 2 n) T

lemma strip_stars (h1 : H1) (h2 : H2) (n : ℕ) (hn : 6 ≤ n)
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (ht : ∀ k ∈ Set.Ico 2 n, (T k).IsTree)
    (hp : Nonempty (T n ≃g pathGraph n))
    (hw : ∃ k ∈ Set.Icc 5 (n-1), (¬ ∃ c : Fin k, T k = starGraph c) ∧
      IsEmpty (T k ≃g pathGraph k)) : IsPacking n (Set.Icc 2 n) T := by
  induction n generalizing T with
  | zero => omega
  | succ m ih =>
    by_cases h : ∃ c : Fin m, T m = starGraph c
    · obtain ⟨k,⟨hk,hkm⟩,hns,hnp⟩ := hw
      have hne : k ≠ m := by rintro rfl; exact hns h
      apply h1 m (by omega) T h hp
      apply ih (by omega)
      · intro i hi
        have := hi.2
        rw [Function.update_of_ne (by omega : i ≠ m)]
        exact ht i ⟨hi.1,by omega⟩
      · rw [Function.update_self]
        exact ⟨Iso.refl⟩
      · refine ⟨k,⟨hk,by omega⟩,?_⟩
        rw [Function.update_of_ne hne]
        exact ⟨hns,hnp⟩
    · exact h2 _ hn T ht hp h hw

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_R1_H2_R1.H1 := by
  intro h1 h2 n hn T ht _ hp hw
  exact strip_stars h1 h2 n hn T (fun i hi => ht i ⟨hi.1,hi.2.le⟩) hp hw

end OMA.R_Erdos743_erdos_743_R1_H2_R1_H1_R1
