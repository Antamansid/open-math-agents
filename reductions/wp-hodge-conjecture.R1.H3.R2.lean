import OMAReductions.R_wp_hodge_conjecture_R1
import Mathlib

/-!
A dual period criterion for the middle-dimensional range.

H1 combines two supports by simultaneous hyperplane witnesses.
H2 is rational linear separation on chains, modulo boundaries and cycles
carried by small algebraic subsets.
H3 is the remaining Hodge input, in dual form. A rational functional
annihilating those cycles and boundaries must factor, on smooth cycles in X,
through finitely many off-diagonal periods. The final functional is merely
rational-linear, with no continuity assumption.
-/

namespace OMA.R_wp_hodge_conjecture_R1_H3_R2

open OMA.S_wp_hodge_conjecture

def H1 : Prop :=
  ∀ (n k : ℕ) (A B : Set (HSpace n)), SmallSupport n k A → SmallSupport n k B →
    SmallSupport n k (A ∪ B)

def H2 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)),
    (∀ A B : Set (HSpace n), SmallSupport n k A → SmallSupport n k B →
      SmallSupport n k (A ∪ B)) →
    ∀ c : Chain (2*k) (HSpace n),
      (∀ φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
        (∀ b : Chain (2*k+1) (HSpace n), ChainIn X b → φ (boundary (2*k) b) = 0) →
        (∀ Y ⊆ X, SmallSupport n k Y → ∀ a : Chain (2*k) (HSpace n),
          ChainIn Y a → IsCycle a → φ a = 0) → φ c = 0) →
      ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
        ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = c-a

def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 2 ≤ k → k + 2 ≤ d →
  ∀ φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b : Chain (2*k+1) (HSpace n), ChainIn X b → φ (boundary (2*k) b) = 0) →
    (∀ Y ⊆ X, SmallSupport n k Y → ∀ a : Chain (2*k) (HSpace n),
      ChainIn Y a → IsCycle a → φ a = 0) →
    ∃ r : ℕ, ∃ ω : Fin r → AmbientForm (HSpace n) (2*k),
      (∀ i, OffDiagonalTest X d k (ω i)) ∧
      ∃ L : (Fin r → ℂ) →ₗ[ℚ] ℚ, ∀ c : Chain (2*k) (HSpace n),
        ChainIn X c → IsSmoothChain c → IsCycle c →
        φ c = L (fun i => period (ω i) c)

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1.H3 := by
  intro union separate factors n d X hx k h₁ h₂ c hin hsm hcy hper
  apply separate n k X (union n k) c
  intro φ hb hs
  obtain ⟨r,ω,hω,L,hL⟩ := factors n d X hx k h₁ h₂ φ hb hs
  rw [hL c hin hsm hcy, show (fun i => period (ω i) c) = (0 : Fin r → ℂ) from
    funext (fun i => hper _ (hω i)),map_zero]

end OMA.R_wp_hodge_conjecture_R1_H3_R2
