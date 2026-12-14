import OMAReductions.R_oeis_a224197_R1
import Mathlib

/-!
The initial interval has explicit prime witnesses, checked separately with
Pratt certificates. For the tail, seek a single base simultaneously avoiding
the polynomial root classes at the small primes. This produces a witness
without relying on what the infimum of the empty set means.
-/

namespace OMA.R_oeis_a224197_R1_H3_R2

open OMA.S_oeis_a224197

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 20 →
    ∃ b : ℕ, p n ^ 2 < b ∧ b < p (n+1)*p (n+2) ∧ (val n b).Prime

def H2 : Prop :=
  ∀ n : ℕ, 21 ≤ n → ∃ b : ℕ, p n ^ 2 < b ∧ b < p (n+1)*p (n+2) ∧
    ∀ q : ℕ, q.Prime → q ≤ Nat.sqrt (val n b) →
      (∑ j ∈ Finset.Icc 1 n, (p j : ZMod q) ^ 2 * (b : ZMod q) ^ (n-j)) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a224197_R1.H3 := by
  intro small sieve n hn
  have hw : ∃ b : ℕ, p n ^ 2 < b ∧ b < p (n+1)*p (n+2) ∧ (val n b).Prime := by
    by_cases h : n ≤ 20
    · exact small n hn h
    obtain ⟨b,hb,hu,hq⟩ := sieve n (by omega)
    refine ⟨b,hb,hu,Nat.prime_def_le_sqrt.mpr ⟨?_,?_⟩⟩
    · have hlast : p n ^ 2 * b ^ (n-n) ≤ val n b :=
        Finset.single_le_sum (f := fun j => p j ^ 2 * b ^ (n-j)) (by intros; omega)
          (Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩)
      simp only [Nat.sub_self,pow_zero,mul_one] at hlast
      have hp : (p n).Prime := Nat.prime_nth_prime _
      exact hp.two_le.trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans hlast)
    · intro m hm hm' hd
      have hp := Nat.minFac_prime (show m ≠ 1 by omega)
      have hs := (Nat.le_of_dvd (show 0 < m by omega) (Nat.minFac_dvd m)).trans hm'
      apply hq _ hp hs
      have hv := (ZMod.natCast_eq_zero_iff (val n b) m.minFac).mpr ((Nat.minFac_dvd m).trans hd)
      simpa only [val,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using hv
  obtain ⟨b,hb,hu,hp⟩ := hw
  exact lt_of_le_of_lt (show a n ≤ b from Nat.sInf_le
    (show b ∈ {x : ℕ | p n ^ 2 < x ∧ (val n x).Prime} from ⟨hb,hp⟩)) hu

end OMA.R_oeis_a224197_R1_H3_R2
