import OMAReductions.R_oeis_a066023_R1
import Mathlib

/-!
Seven residue classes for a prime q dividing n^7+1 but not n+1.
For the prefix through 512 either the linear modulus already forces
m ≡ -1 or a certified q rules out all interior lifts. In the tail one
may choose q, so only one successful sieve modulus per n is needed.
-/
namespace OMA.R_oeis_a066023_R1_H2_R2

def H1 : Prop := ∀ n m q : ℕ, n^7+1 ∣ m^7+1 → m < n^3 → q.Prime →
    q ∣ n^7+1 → ¬ q ∣ n+1 → ∃ i < 7, ∃ j ≤ n^3/q, m = ((q-1)*((q-1)*n)^i)%q + q*j

def H2 : Prop := ∀ n : ℕ, 1 < n → n ≤ 512 →
    (∀ a ≤ n, n+1 ∣ a^7+1 → a=n) ∨
    ∃ q : ℕ, q.Prime ∧ q ∣ n^7+1 ∧ ¬ q ∣ n+1 ∧
      ∀ i < 7, ∀ j ≤ n^3/q, let m := ((q-1)*((q-1)*n)^i)%q + q*j;
        n < m → m < n^3 → ¬ n^7+1 ∣ m^7+1

def H3 : Prop :=
  let phi := fun x : ℤ => x^6-x^5+x^4-x^3+x^2-x+1
  ∀ n : ℕ, 512 < n →
    (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ phi n → (p:ℤ)^e < 2*(n:ℤ)^4) →
    7 ∣ (n+1).totient →
    ∃ q : ℕ, q.Prime ∧ q ∣ n^7+1 ∧ ¬ q ∣ n+1 ∧
      ∀ i < 7, ∀ j ≤ n^3/q, let m := ((q-1)*((q-1)*n)^i)%q + q*j;
        n < m → m < n^3 → ¬ n+1 ∣ m+1 → ¬ n^7+1 ∣ m^7+1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a066023_R1.H2 := by
  intro lift check tail n m hn small lo hi torsion non root
  by_cases cut : n ≤ 512
  · rcases check n hn cut with linear|⟨q,hq,d,nd,ok⟩
    · have h : n+1 ∣ n^7+1 := by
        exact_mod_cast (show (n:ℤ)+1 ∣ (n:ℤ)^7+1 from
          ⟨(n:ℤ)^6-n^5+n^4-n^3+n^2-n+1,by ring⟩)
      have hd : n+1 ∣ (m%(n+1))^7+1 := by
        rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod,Nat.mod_mod,
          ← Nat.pow_mod,← Nat.add_mod]
        exact Nat.mod_eq_zero_of_dvd (h.trans root)
      have E := linear _ (Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))) hd
      apply non
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,E, Nat.mod_eq_of_lt (by omega : 1 < n+1),
        Nat.mod_self]
    obtain ⟨i,a,j,b,e⟩ := lift n m q root hi hq d nd
    subst m
    exact ok i a j b lo hi root
  obtain ⟨q,hq,d,nd,ok⟩ := tail n (by omega) small torsion
  obtain ⟨i,a,j,b,e⟩ := lift n m q root hi hq d nd
  subst m
  exact ok i a j b lo hi non root

end OMA.R_oeis_a066023_R1_H2_R2
