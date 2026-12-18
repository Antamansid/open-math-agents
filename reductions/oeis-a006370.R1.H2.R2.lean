import OMAReductions.R_oeis_a006370_R1

/-! First-descent filters for the class 15 modulo 32.

A smaller start m can enter the orbit of n at ANY later point. We certify
the path from m using only integer recurrences and its final divisibility.
No intermediate congruence tests are required. The path must not have
already gone below m, since the induction hypothesis only supplies one drop.

A second filter deals with long prefixes following the negative cycle
through -17. Each lap multiplies the translated variable by 2187/2048.
A sufficiently long terminal halving run then forces descent. -/

namespace OMA.R_oeis_a006370_R1_H2_R2
open OMA.S_oeis_a006370

def H1 : Prop :=
  ∀ (m y l : ℕ) (u : ℕ → ℕ), u 0 = m → u l = 2^l*y →
    (∀ i < l, u (i+1) = u i ∨ u (i+1) = 3*u i + 2^i) →
    (∀ i ≤ l, 2^i*m ≤ u i) →
    (∃ k : ℕ, collatzStep^[k] m < m) → ∃ k : ℕ, collatzStep^[k] y < m

def H2 : Prop :=
  ∀ (n t v h : ℕ), 0 < t → n+17 = 2048^t*v →
    2^h ∣ 2187^t*v-17 → 2187^t*v-17 < 2^h*n →
    collatzStep^[18*t+h] n < n

def H3 : Prop :=
  ∀ n : ℕ, n % 32 = 15 →
    (∀ (t v h : ℕ), 0 < t → n+17 = 2048^t*v →
      2^h ∣ 2187^t*v-17 → 2^h*n ≤ 2187^t*v-17) →
    (∀ m < n, m % 32 = 15 → ∀ (j l : ℕ) (u : ℕ → ℕ), u 0 = m →
      (∀ i < l, u (i+1) = u i ∨ u (i+1) = 3*u i + 2^i) →
      (∀ i ≤ l, 2^i*m ≤ u i) → u l ≠ 2^l * collatzStep^[j] n) →
    ∃ k : ℕ, collatzStep^[k] n < n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a006370_R1.H2 := by
  intro merge laps core n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro residue
    by_contra nodrop
    apply nodrop
    apply core n residue
    · intro t v h ht hv hd
      by_contra! hlt
      exact nodrop ⟨_,laps n t v h ht hv hd hlt⟩
    · intro m hm hr j l u start step high endpt
      obtain ⟨k,hk⟩ := merge m _ l u start endpt step high (ih m hm hr)
      apply nodrop
      exact ⟨k+j,by rw [Function.iterate_add_apply]; exact hk.trans hm⟩

end OMA.R_oeis_a006370_R1_H2_R2
