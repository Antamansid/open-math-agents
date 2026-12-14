import OMAReductions.R_dales_zelazko_conjecture_R5
import Mathlib

/-!
A finite-dimensional nonzero sandwich aBb would contain a minimal
nonzero corner yBy. Eigenvectors for its left actions yield a minimal
idempotent. Baire then gives a simultaneous genericity condition on
all countable families of nonzero pairs in the residual case.
-/
namespace OMA.R_dales_zelazko_conjecture_R5_H1_R1
open Topology Metric

def H1 : Prop :=
  ∀ (B : Type) [Ring B] [Algebra ℂ B],
    (∀ a b : B, (∀ x : B, a * x * b = 0) → a = 0 ∨ b = 0) →
    (∀ p : B, p * p = p → (∀ x : B, ∃ c : ℂ, p * x * p = c • p) → p = 0) →
    (∀ a b : B, a ≠ 0 → b ≠ 0 → ∀ V : Submodule ℂ B,
      Module.Finite ℂ V → ∃ x : B, a * x * b ∉ V)

def H2 : Prop :=
  ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
    (∀ a b : B, a ≠ 0 → b ≠ 0 → ∀ V : Submodule ℂ B,
      Module.Finite ℂ V → ∃ x : B, a * x * b ∉ V) →
    (∀ a b : ℕ → B, (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) →
      ∀ V : ℕ → Submodule ℂ B, (∀ i, Module.Finite ℂ (V i)) →
      Dense {x : B | ∀ i, a i * x * b i ∉ V i})

def H3 : Prop :=
  ∀ (B : Type) [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B],
    (∀ K : Ideal B, K.IsTwoSided → IsClosed (K : Set B) → K ≠ ⊥ → Module.Finite ℂ (B ⧸ K)) →
    Ring.jacobson B = ⊥ →
    (∀ a b : B, (∀ x : B, a * x * b = 0) → a = 0 ∨ b = 0) →
    (∃ M : Ideal B, M.IsMaximal ∧ ∀ a : B, (∀ x : B, a * x ∈ M) → a = 0) →
    (∀ a b : ℕ → B, (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) →
      ∀ V : ℕ → Submodule ℂ B, (∀ i, Module.Finite ℂ (V i)) →
      Dense {x : B | ∀ i, a i * x * b i ∉ V i}) →
    (∀ (M : Ideal B), M.IsMaximal → ∀ F : Finset B, Ideal.span (F : Set B) = M →
      ∃ ε : ℝ, 0 < ε ∧ ∀ d ∈ M, ∃ a ∈ F, ε ≤ ‖a - a * d‖) →
    (TopologicalSpace.SeparableSpace B → ∀ v : B,
      { w ∈ spectrum ℂ v |
        (¬ ∃ u : B, u * (v - algebraMap ℂ B w) = 1) ∧
        ∀ M : Ideal B, M.IsMaximal → v - algebraMap ℂ B w ∈ M →
          ∃ (C : ℝ) (b : ℕ → B), 0 < C ∧
            (∀ n, b n - 1 ∈ M) ∧ (∀ n, ‖b n‖ ≤ C) ∧
            Filter.Tendsto (fun n => ‖b n * (v - algebraMap ℂ B w)‖) Filter.atTop (nhds 0) }.Countable) →
    (∀ (v : B) (w : ℂ), w ∈ frontier (spectrum ℂ v) →
      (∀ a : B, a * (v - algebraMap ℂ B w) = 0 → a = 0) →
      ∀ (M : Ideal B), M.IsMaximal → v - algebraMap ℂ B w ∈ M →
        Submodule.topologicalClosure (Ideal.span {v - algebraMap ℂ B w}) < M) →
    (∀ M : Ideal B, M.IsMaximal → M.FG) →
    Module.Finite ℂ B

theorem main : H1 → H2 → H3 → OMA.R_dales_zelazko_conjecture_R5.H1 := by
  intro linear baire residual B _ _ _ hK rad prime prim nosoc
  exact residual B hK rad prime prim (baire B (linear B prime nosoc))

end OMA.R_dales_zelazko_conjecture_R5_H1_R1
