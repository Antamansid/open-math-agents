import OMAReductions.R_mo_188826_R1
import Mathlib

/-!
Test the two possible base-two signs up to 200001, and impose an
independent height obstruction in the tail. Each coprime fraction
of supported numbers gives an n-th root of unity upon squaring.
Distinct reduced fractions stay distinct up to sign when 2UV < p.
-/

namespace OMA.R_mo_188826_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n k m p : ℕ, n + 1 = 2 ^ (4 * k + 1) * m → Odd m →
    (m % 5 = 0 ∨ m % 5 = 3 ∨ m % 5 = 4) → p = 2 * n * (n + 1) + 1 → p.Prime →
    (2 : ZMod p) ^ n = (-1) ^ (n / 2 + 1) * (2 * n + 1) →
    200001 < n

def H2 : Prop :=
  ∀ p n m : ℕ, p.Prime → 0 < n → p = 2*n*(n+1)+1 →
    (2 : ZMod p)^n = (-1)^(n/2+1)*(2*n+1) →
    (∀ d : ℕ, d ∣ n ∨ d ∣ m → d ^ n ≡ 1 [MOD p]) →
    ∀ (U V : ℕ), 0 < U → 0 < V → 2*U*V < p →
    ∀ A B : Finset ℕ,
    (∀ a ∈ A, 0 < a ∧ a ≤ U ∧
      ∃ t b : ℕ, a = 4^t*b ∧ ∀ q : ℕ, q.Prime → q ∣ b → q ∣ n ∨ q ∣ m) →
    (∀ a ∈ B, 0 < a ∧ a ≤ V ∧
      ∃ t b : ℕ, a = 4^t*b ∧ ∀ q : ℕ, q.Prime → q ∣ b → q ∣ n ∨ q ∣ m) →
    ((A ×ˢ B).filter (fun w => w.1.Coprime w.2)).card ≤ n

def H3 : Prop :=
  ∀ n k m p : ℕ, n + 1 = 2 ^ (4 * k + 1) * m → Odd m →
    (m % 5 = 0 ∨ m % 5 = 3 ∨ m % 5 = 4) → p = 2 * n * (n + 1) + 1 → p.Prime →
    (2 : ZMod p) ^ n = (-1) ^ (n / 2 + 1) * (2 * n + 1) →
    200001 < n →
    (∀ (U V : ℕ), 0 < U → 0 < V → 2*U*V < p →
    ∀ A B : Finset ℕ,
    (∀ a ∈ A, 0 < a ∧ a ≤ U ∧
      ∃ t b : ℕ, a = 4^t*b ∧ ∀ q : ℕ, q.Prime → q ∣ b → q ∣ n ∨ q ∣ m) →
    (∀ a ∈ B, 0 < a ∧ a ≤ V ∧
      ∃ t b : ℕ, a = 4^t*b ∧ ∀ q : ℕ, q.Prime → q ∣ b → q ∣ n ∨ q ∣ m) →
    ((A ×ˢ B).filter (fun w => w.1.Coprime w.2)).card ≤ n) →
    ∃ d : ℕ, (d ∣ n ∨ d ∣ m) ∧ ¬ (d ^ n ≡ 1 [MOD p])

theorem main : H1 → H2 → H3 → OMA.R_mo_188826_R1.H2 := by
  intro finite count tail n k m p form ho hm h hp ht
  have large := finite n k m p form ho hm h hp ht
  by_contra! roots
  obtain ⟨d,hd,hn⟩ := tail n k m p form ho hm h hp ht large
    (count p n m hp (by omega) h ht roots)
  exact hn (roots d hd)

end OMA.R_mo_188826_R1_H2_R1
