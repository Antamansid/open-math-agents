import FormalConjectures.OEIS.«219023»
import Mathlib
/-!
Both proposed primes are strictly between n and (n+1)^2, so the single
gcd of their product with n! decides both primality tests.
The bound 5807 in the first block is optimal, attained at n = 15662.
-/
namespace OMA.R_OeisA219023_conjecture_1_R2

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → (0 < OeisA219023.a n ↔
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (n^4-(n-p)^2).Coprime n.factorial)

def H2 : Prop :=
  ∀ K : ℕ, (∀ n : ℕ, 2732 < n → n ≤ 16384 →
      ∃ p : ℕ, p ≤ K ∧ p.Prime ∧ p < n ∧ (n^4-(n-p)^2).Coprime n.factorial) ↔ 5807 ≤ K

def H3 : Prop :=
  ∀ n : ℕ, 16384 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ (n^4-(n-p)^2).Coprime n.factorial

theorem main : H1 → H2 → H3 → type_of% @OeisA219023.conjecture_1 := by
  intro sieve block tail n hn
  apply (sieve n (by omega)).mpr
  by_cases hu : n ≤ 16384
  · obtain ⟨p,_,h⟩ := (block 5807).mpr le_rfl n hn hu
    exact ⟨p,h⟩
  exact tail n (by omega)

end OMA.R_OeisA219023_conjecture_1_R2
