import OMAReductions.R_OeisA219023_conjecture_1_R2

import Mathlib

namespace PairedSieve
open Finset
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d1322ab3029b7ec1f142f865d879220837c671f2/proofs/oeis-a039986.R1.H2.lean#L194-L204 (via LTS Wiki)
theorem prime_of_coprime_factorial {n k : ℕ} (hn : 1 < n)
    (hb : n < (k + 1)^2) (hc : n.Coprime (Nat.factorial k)) : n.Prime := by
  by_contra hp
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
  have hm : n.minFac ≤ k := by nlinarith
  have hd := Nat.dvd_factorial (Nat.minFac_pos n) hm
  have hcop := hc.of_dvd (Nat.minFac_dvd n) hd
  have he : n.minFac = 1 := by simpa using hcop
  have hprime := Nat.minFac_prime (by omega : n ≠ 1)
  have := hprime.two_le
  omega
theorem factor (n p : ℕ) (hp : p < n) :
    n^4-(n-p)^2 = (n^2-n+p)*(n^2+n-p) := by
  have hn : n ≤ n^2 := by nlinarith
  have le : (n-p)^2 ≤ n^4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  zify [le,hp.le,hn,show p ≤ n^2+n by omega]
  ring
theorem exact_sieve : ∀ n : ℕ, 3 ≤ n → (0 < OeisA219023.a n ↔
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (n^4-(n-p)^2).Coprime n.factorial) := by
  intro n hn
  have hn' : 3*n ≤ n^2 := by nlinarith
  have aux (p : ℕ) (hp : p < n) :
      Nat.Prime (n^2-n+p) ∧ Nat.Prime (n^2+n-p) ↔
      (n^4-(n-p)^2).Coprime n.factorial := by
    rw [factor n p hp,Nat.coprime_mul_iff_left]
    constructor
    · exact fun ⟨hl,hr⟩ => ⟨hl.coprime_factorial_of_lt (by omega),
        hr.coprime_factorial_of_lt (by omega)⟩
    · rintro ⟨hl,hr⟩
      have := show (n+1)^2 = n^2 + 2*n + 1 by ring
      exact ⟨prime_of_coprime_factorial (by omega) (by omega) hl,
        prime_of_coprime_factorial (by omega) (by omega) hr⟩
  unfold OeisA219023.a
  constructor
  · intro hs
    by_contra h
    apply hs.ne'
    apply sum_eq_zero
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    have hl := mem_range.mp hi
    exact if_neg fun ht => h ⟨p,hp,hl,(aux p hl).mp ht⟩
  · rintro ⟨p,hp,hl,h⟩
    exact sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨p,mem_filter.mpr ⟨mem_range.mpr hl,hp⟩,by simp [(aux p hl).mpr h]⟩
end PairedSieve

theorem OMA.solution : OMA.R_OeisA219023_conjecture_1_R2.H1 := PairedSieve.exact_sieve
