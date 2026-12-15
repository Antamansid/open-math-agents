import OMAReductions.R_Brocard_brocard_conjecture_R2
import Mathlib

/-!
Between two prime squares fewer than four primes would force at least
4h empty windows of length h in the associated dyadic slab.
No estimate on the positions of individual gaps is needed in H3.
-/
namespace OMA.R_Brocard_brocard_conjecture_R2_H2_R2
open Finset

def H1 : Prop := ∀ p q : ℕ, 40 ≤ p → p ≤ 1021 → p.Prime → q.Prime → p < q →
    (if 179 ≤ p then 75 else 20) ≤ ((Finset.Ioo (p^2) (q^2)).filter Nat.Prime).card

def H2 : Prop := ∀ p q h : ℕ, 2*h ≤ p → p < 4*h → p+2 ≤ q →
    ((Ioo (p^2) (q^2)).filter Nat.Prime).card < 4 →
    4*h ≤ ((Ico (4*h^2) (16*h^2+7*h)).filter (fun x => ∀ r ∈ Ioc x (x+h), ¬r.Prime)).card

def H3 : Prop := ∀ k : ℕ, 8 ≤ k →
    let h : ℕ := 2^k
    ((Ico (4*h^2) (16*h^2+7*h)).filter (fun x => ∀ r ∈ Ioc x (x+h), ¬r.Prime)).card < 4*h

theorem main : H1 → H2 → H3 → OMA.R_Brocard_brocard_conjecture_R2.H2 := by
  intro small charge sparse n hn
  let p := n.nth Nat.Prime
  let q := (n+1).nth Nat.Prime
  have P : p.Prime := Nat.prime_nth_prime n
  have Q : q.Prime := Nat.prime_nth_prime (n+1)
  have f := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have l : n ≤ p := f.id_le n
  have lt : p < q := f (Nat.lt_succ_self _)
  change 4 ≤ ((Ioo (p^2) (q^2)).filter Nat.Prime).card
  by_cases cut : p ≤ 1021
  · have := small p q (by omega) cut P Q lt
    split at this <;> omega
  have sep : p+2 ≤ q := by
    have := P.eq_two_or_odd
    have := Q.eq_two_or_odd
    omega
  let k := Nat.log 2 (p/2)
  have big : 8 ≤ k := by
    have T := Nat.log_mono_right (b := 2) (show 2^8 ≤ p/2 by omega)
    rw [Nat.log_pow (by decide)] at T
    exact T
  have low : 2^k ≤ p/2 := Nat.pow_log_le_self _ (by omega)
  have high : p/2 < 2^k*2 := by
    have T := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p/2)
    rwa [pow_succ] at T
  by_contra! h
  exact (not_lt_of_ge (charge p q (2^k) (by omega) (by omega) sep h)) (sparse k big)

end OMA.R_Brocard_brocard_conjecture_R2_H2_R2
