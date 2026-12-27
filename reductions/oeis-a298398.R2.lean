import OMAStatements.S_oeis_a298398
import Mathlib

/-! Two unconditional families for the existence problem in A298398.
-- Credit: @zhoubobby, Left to Solve Desk note 1616876 (prime and power-of-two constructions).
The remaining indices are composite with an odd prime factor. -/

namespace OMA.R_oeis_a298398_R2

lemma odd_half {b : ℕ} (hb : Odd b) (n : ℕ) :
    Odd ((b^(2*n)+1)/2) ∧ ((b^(2*n)+1)/2) ∣ b^(2*n)+1 := by
  obtain ⟨u,hu⟩ := hb.pow (n := n)
  rw [mul_comm 2 n, pow_mul,hu]
  have e : (2*u+1)^2+1 = 2*(2*(u*u+u)+1) := by ring
  rw [e,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  exact ⟨⟨_,rfl⟩, dvd_mul_left _ _⟩

lemma odd_factor {p b n : ℕ} (hb : Odd b) (hp : p.Prime)
    (div : p ∣ (b^(2*n)+1)/2) : p ≠ 2 ∧ p ∣ b^(2*n)+1 := by
  obtain ⟨⟨u,hu⟩,hd⟩ := odd_half hb n
  exact ⟨by rintro rfl; omega,div.trans hd⟩

/-- At powers of two the first possible odd base works. -/
def H1 : Prop :=
  ∀ a p : ℕ, p.Prime → p ∣ (3^(2*2^a)+1)/2 → p % (2*2^a) = 1

/-- The two candidates at every odd prime index. -/
def H2 : Prop :=
  ∀ q : ℕ, Odd q → q.Prime → ∃ b : ℕ, Odd b ∧ 1 < b ∧
    (b = 2^((q+1)/2)-1 ∨ b = 2^((q+1)/2)+1) ∧
    ∀ p : ℕ, p.Prime → p ∣ (b^(2*q)+1)/2 → p % (2*q) = 1

def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ¬ n.Prime → (∀ a : ℕ, n ≠ 2^a) →
    ∃ b : ℕ, Odd b ∧ 1 < b ∧
    ∀ p : ℕ, p.Prime → p ∣ (b^(2*n)+1)/2 → p % (2*n) = 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a298398.main := by
  intro binary primes rest n hn
  by_cases pow : ∃ a : ℕ, n = 2^a
  · obtain ⟨a,rfl⟩ := pow
    exact ⟨3,⟨1,rfl⟩,by decide,binary a⟩
  push Not at pow
  by_cases hp : n.Prime
  · obtain ⟨b,hb,gt,_,ok⟩ := primes n (hp.odd_of_ne_two (by simpa using pow 1)) hp
    exact ⟨b,hb,gt,ok⟩
  exact rest n hn hp pow

end OMA.R_oeis_a298398_R2
