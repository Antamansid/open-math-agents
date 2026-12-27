import OMAReductions.R_Erdos910_erdos_910_parts_i_R2
import Mathlib

/-! A Cantor image of a puncture suffices. For a continuous map from
the punctured set into Cantor space, consider the fibres having at
least continuum many points. If uncountably many such fibres exist,
one can be deleted while keeping a dense connected subset. -/

namespace OMA.R_Erdos910_erdos_910_parts_i_R2_H1_R2

open Set Cardinal

/-- Deletion criterion for connected spaces. It does not need
punctiformity or any separation of points of the domain by clopens. -/
def H1 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    ∀ p ∈ X, ∀ f : EuclideanSpace ℝ (Fin n) → ℕ → Bool,
      ContinuousOn f (X \ {p}) →
      ¬ {z : ℕ → Bool | continuum ≤ Cardinal.mk ↥{x ∈ X \ {p} | f x = z}}.Countable →
      ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

/-- Remaining branch: every continuous Cantor coding of every
puncture has only countably many fibres of size continuum. -/
def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsConnected X → X.Nontrivial →
    (∀ C ⊆ X, IsCompact C → IsConnected C → C.Subsingleton) →
    (∃ p ∈ X, IsTotallyDisconnected (X \ {p})) →
    (∀ p ∈ X, ∀ f : EuclideanSpace ℝ (Fin n) → ℕ → Bool,
      ContinuousOn f (X \ {p}) →
      {z : ℕ → Bool | continuum ≤ Cardinal.mk ↥{x ∈ X \ {p} | f x = z}}.Countable) →
    ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)

theorem main : H1 → H2 → OMA.R_Erdos910_erdos_910_parts_i_R2.H1 := by
  intro delete rest n X con nt small disp
  by_contra miss
  apply miss
  apply rest n X con nt small disp
  intro p hp f hf
  by_contra large
  exact miss (delete n X con nt p hp f hf large)

end OMA.R_Erdos910_erdos_910_parts_i_R2_H1_R2
