import OMAReductions.R_oeis_a205510_R1
import Mathlib

/-!
The full-period two-residue sieve gives a benchmark. Even a crude
telescoping bound on this benchmark dominates the prime power allowance.
Only H4 concerns distribution on the much shorter original interval.
-/
namespace OMA.R_oeis_a205510_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 3 ≤ p) →
    ((range (∏ p ∈ s,p)).filter (fun m => ∀ p ∈ s,
      ¬ p ∣ 4*m+1 ∧ ¬ p ∣ 4*m+3)).card = ∏ p ∈ s, (p-2)

def H2 : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≤ 6*t^3+1) →
    (∏ p ∈ s,p) ≤ 7*t^2*(∏ p ∈ s,(p-2))

def H3 : Prop :=
  ∀ t : ℕ, 2^20 ≤ t →
    14*t^2*(2*(Nat.sqrt (8*t^6+3)+1)*(Nat.log 2 (8*t^6+3)+1)) < t^6

def H4 : Prop :=
  ∀ L : ℕ, ∃ t : ℕ, L ≤ t ∧
    let s := (Nat.primesLE (6*t^3+1)).erase 2
    let M := ∏ p ∈ s,p
    let pass := fun m : ℕ => ∀ p ∈ s, ¬ p ∣ 4*m+1 ∧ ¬ p ∣ 4*m+3
    t^6 * ((range M).filter pass).card ≤
      2*M * ((Ioc (t^6) (2*t^6)).filter pass).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a205510_R1.H1 := by
  intro period density scale compare B
  obtain ⟨t,ht,h⟩ := compare (B+2^20)
  have ht0 : 1 ≤ t := by omega
  have ht6 : t ≤ t^6 := by simpa using Nat.pow_le_pow_right ht0 (by decide : 1 ≤ 6)
  refine ⟨t^6,by omega,?_⟩
  let s := (Nat.primesLE (6*t^3+1)).erase 2
  let M := ∏ p ∈ s,p
  let R := ∏ p ∈ s,(p-2)
  let pass := fun m : ℕ => ∀ p ∈ s, ¬ p ∣ 4*m+1 ∧ ¬ p ∣ 4*m+3
  let S := (Ioc (t^6) (2*t^6)).filter pass
  have hs (p : ℕ) (hp : p ∈ s) : p.Prime ∧ 3 ≤ p ∧ p ≤ 6*t^3+1 := by
    obtain ⟨hne,hp'⟩ := mem_erase.mp hp
    obtain ⟨hu,hpr⟩ := Nat.mem_primesLE.mp hp'
    exact ⟨hpr,by have := hpr.two_le; omega,hu⟩
  have hR : 0 < R := prod_pos fun p hp => by have := (hs p hp).2.1; omega
  have hM : M ≤ 7*t^2*R := density t ht0 s hs
  have hper := period s (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
  change t^6 * ((range M).filter pass).card ≤ 2*M*S.card at h
  rw [hper] at h
  have hlt : 2*(Nat.sqrt (8*t^6+3)+1)*(Nat.log 2 (8*t^6+3)+1) < S.card := by
    have hu : t^6*R ≤ (14*t^2*S.card)*R := calc
      _ ≤ 2*M*S.card := h
      _ ≤ 2*(7*t^2*R)*S.card := by gcongr
      _ = _ := by ring
    have hl := (scale t (by omega)).trans_le (Nat.le_of_mul_le_mul_right hu hR)
    exact lt_of_mul_lt_mul_left hl (by positivity)
  have hp (x : ℕ) (hx : 2 ≤ x) (hb : x ≤ 8*t^6+3) (ho : ¬ 2 ∣ x)
      (hd : ∀ p ∈ s, ¬ p ∣ x) : Nat.Prime x := by
    by_contra hn
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hn
    have hbound : x.minFac ≤ 6*t^3+1 := by
      by_contra! hbig
      have := Nat.pow_lt_pow_left hbig (by decide : 2 ≠ 0)
      nlinarith [show 1 ≤ t^3 by exact Nat.one_le_pow _ t (by omega)]
    have hdiv := Nat.minFac_dvd x
    exact hd x.minFac (mem_erase.mpr ⟨fun h => ho (h ▸ hdiv),
      Nat.mem_primesLE.mpr ⟨hbound,Nat.minFac_prime (by omega)⟩⟩) hdiv
  refine hlt.trans_le (card_le_card ?_)
  intro m hm
  obtain ⟨hi,hp'⟩ := mem_filter.mp hm
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
  refine mem_filter.mpr ⟨hi,?_,?_⟩
  · exact (hp (4*m+1) (by omega) (by omega) (by omega) (fun p h => (hp' p h).1)).isPrimePow
  · exact (hp (4*m+3) (by omega) (by omega) (by omega) (fun p h => (hp' p h).2)).isPrimePow

end OMA.R_oeis_a205510_R1_H1_R1

