import FormalConjectures.OEIS.«191004»
import Mathlib

/-!
A stronger sufficient tail for Sun's even refinement.

Try primes q=2t²-1 in order. With p=m+1-2t² prime and q ≤ m/2 this
automatically satisfies the required characters. A direct numerical sieve
from 10 to 200000000 found 680 even inputs without such a pair, last 2441512.
The stronger H3 is conjectural. It is not asserted equivalent to the target.

H1 asks for modular square witnesses instead on the entire finite prefix.
Its certificate uses 303 square shifts and 678 additional rows.
-/
namespace OMA.R_OeisA191004_conjecture_3_R3

def H1 : Prop :=
  ∀ m : ℕ, 8 < m → m ≤ 4000000 → Even m → m ∉ ({32,152} : Finset ℕ) →
    ∃ p q z : ℕ, p.Prime ∧ q.Prime ∧ m = p+q ∧ q ≤ m/2 ∧ q+1 = 2*(z^2 % (m+1))

def H2 : Prop :=
  ∀ m p q z : ℕ, 8 < m → Even m → p.Prime → q.Prime → m = p+q → q ≤ m/2 →
    q+1 = 2*(z^2 % (m+1)) →
    ∀ r ∈ (m+1).primeFactors, jacobiSym (((q+1)/2) : ℤ) r = 1

def H3 : Prop :=
  ∀ m : ℕ, 4000000 < m → Even m →
    ∃ t : ℕ, 2 ≤ t ∧ 4*t^2 ≤ m+2 ∧ (2*t^2-1).Prime ∧ (m+1-2*t^2).Prime

theorem main : H1 → H2 → H3 → type_of% @OeisA191004.conjecture_3 := by
  intro small convertRoot tail m hm he hn
  have pair : ∃ p q z : ℕ, p.Prime ∧ q.Prime ∧ m = p+q ∧ q ≤ m/2 ∧
      q+1 = 2*(z^2 % (m+1)) := by
    by_cases h : m ≤ 4000000
    · exact small m hm h he hn
    obtain ⟨t,ht,le,hq,hp⟩ := tail m (by omega) he
    have := Nat.pow_le_pow_left ht 2
    exact ⟨_,_,t,hp,hq,by omega,by omega,by rw [Nat.mod_eq_of_lt (by omega : t^2 < m+1)]; omega⟩
  obtain ⟨p,q,z,hp,hq,hs,hle,hz⟩ := pair
  exact ⟨p,q,hp,hq,hs,hle,convertRoot m p q z hm he hp hq hs hle hz⟩

end OMA.R_OeisA191004_conjecture_3_R3
