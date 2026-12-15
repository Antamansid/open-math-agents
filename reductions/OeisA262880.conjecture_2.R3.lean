import FormalConjectures.OEIS.«262880»
import Mathlib
/-! Look for a representation with the last variable in {0,1,2,3,4}.
Local obstructions for the ternary subform can be excluded for every modulus.
The remaining conjecture rules out a specific five-term pattern of exceptions. -/
namespace OMA.R_OeisA262880_conjecture_2_R3
def H1 : Prop := ∀ b c : ℕ, ((b=3 ∧ c=4) ∨ (b=3 ∧ c=6) ∨ (b=4 ∧ c=8)) →
    ∀ n : ℕ, n < 8388608 → ∃ w x y z : ℕ, z ≤ 4 ∧ n = Nat.triangular w + 2*x^3 + b*y^3 + c*z^3

def H2 : Prop := ∀ b n m : ℕ, (b=3 ∨ b=4) → 0 < m →
    ∃ w x y : ℕ, Nat.triangular w + 2*x^3 + b*y^3 ≡ n [MOD m]

def H3 : Prop := ∀ b c : ℕ, ((b=3 ∧ c=4) ∨ (b=3 ∧ c=6) ∨ (b=4 ∧ c=8)) → ∀ n : ℕ, 8388608 ≤ n →
    let exceptional := fun t : ℕ =>
      (∀ m : ℕ, 0 < m → ∃ w x y : ℕ, Nat.triangular w + 2*x^3 + b*y^3 ≡ t [MOD m]) ∧
      ¬ ∃ w x y : ℕ, Nat.triangular w + 2*x^3 + b*y^3 = t
    ¬ ∀ z : ℕ, z ≤ 4 → exceptional (n-c*z^3)

theorem main : H1 → H2 → H3 → type_of% @OeisA262880.conjecture_2 := by
  rintro small loc tail ⟨b,c⟩ hp n
  have P : ((b=3 ∧ c=4) ∨ (b=3 ∧ c=6) ∨ (b=4 ∧ c=8)) := by
    simpa [OeisA262880.pairs2] using hp
  change ∃ w x y z : ℕ, n = Nat.triangular w + 2*x^3 + b*y^3 + c*z^3
  by_cases cut : n < 8388608
  · obtain ⟨w,x,y,z,_,e⟩ := small _ _ P _ cut
    exact ⟨w,x,y,z,e⟩
  by_contra miss
  apply tail b c P n (by omega)
  intro z hz
  have hc : c*z^3 ≤ n :=
    (Nat.mul_le_mul (by omega : c ≤ 8) (Nat.pow_le_pow_left hz 3)).trans (by omega)
  refine ⟨fun m hm => loc b _ m (by omega) hm,?_⟩
  rintro ⟨w,x,y,e⟩
  exact miss ⟨w,x,y,z,by omega⟩
end OMA.R_OeisA262880_conjecture_2_R3
