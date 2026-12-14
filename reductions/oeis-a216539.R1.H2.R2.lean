import OMAReductions.R_oeis_a216539_R1
import Mathlib

/-!
For the endpoint p, use the two forbidden classes 6x and 12x equal to p
at each prime tested. The first step gives a finite lower bound after
small primes. The remaining estimate counts the union of the larger
prime obstructions, with no double counting of overlapping obstructions.
-/

namespace OMA.R_oeis_a216539_R1_H2_R2

open Finset OMA.S_oeis_a216539
open scoped Classical

def H1 : Prop :=
  ∀ p N z : ℕ, p.Prime → 3 ≤ z → z < p →
    ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ 5 ≤ q ∧ q ≤ z) →
    3*(N:ℝ)/z - (3:ℝ)^s.card ≤
      (((range N).filter (fun x => 0 < x ∧ ∀ q ∈ s,
        ¬ 6*x ≡ p [MOD q] ∧ ¬ 12*x ≡ p [MOD q])).card : ℝ)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 37 < p →
    ∃ z : ℕ, 3 ≤ z ∧ z < p ∧
      let N := (p-5)/12+1
      let s := (Icc 5 z).filter Nat.Prime
      let T := (range N).filter (fun x => 0 < x ∧ ∀ q ∈ s,
        ¬ 6*x ≡ p [MOD q] ∧ ¬ 12*x ≡ p [MOD q])
      ((T.filter (fun x => ∃ q : ℕ, q.Prime ∧ z < q ∧
        ((q^2 ≤ p-6*x ∧ q ∣ p-6*x) ∨ (q^2 ≤ p-12*x ∧ q ∣ p-12*x)))).card : ℝ)
        < 3*(N:ℝ)/z - (3:ℝ)^s.card

theorem main : H1 → H2 → OMA.R_oeis_a216539_R1.H2 := by
  intro small large p h
  obtain ⟨hp,hn⟩ := h
  by_contra! h37
  obtain ⟨z,hz,hzp,ht⟩ := large p hp h37
  let N := (p-5)/12+1
  let s := (Icc 5 z).filter Nat.Prime
  let T := (range N).filter (fun x => 0 < x ∧ ∀ q ∈ s,
        ¬ 6*x ≡ p [MOD q] ∧ ¬ 12*x ≡ p [MOD q])
  let bad (x : ℕ) := ∃ q : ℕ, q.Prime ∧ z < q ∧
        ((q^2 ≤ p-6*x ∧ q ∣ p-6*x) ∨ (q^2 ≤ p-12*x ∧ q ∣ p-12*x))
  have hl := small p N z hp hz hzp s (by
    intro q hq
    exact ⟨(mem_filter.mp hq).2, mem_Icc.mp (mem_filter.mp hq).1⟩)
  have hc : (T.filter bad).card < T.card := by
    exact_mod_cast (show ((T.filter bad).card : ℝ) < T.card from lt_of_lt_of_le ht hl)
  obtain ⟨x,hx,hgood⟩ : ∃ x ∈ T, ¬ bad x := by
    by_contra! hbad
    exact hc.not_ge (card_le_card fun x hx => mem_filter.mpr ⟨hx,hbad x hx⟩)
  obtain ⟨hi,hx',surv⟩ := mem_filter.mp hx
  have hb : x < (p-5)/12+1 := mem_range.mp hi
  have check (a : ℕ) (ha : a = 6 ∨ a = 12) : (p-a*x).Prime := by
    have le : a*x+5 ≤ p := by rcases ha with rfl|rfl <;> omega
    by_contra hnp
    let q := (p-a*x).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hd : q ∣ p-a*x := Nat.minFac_dvd _
    have hs : q^2 ≤ p-a*x := Nat.minFac_sq_le_self (by omega) hnp
    have hq5 : 5 ≤ q := by
      by_contra! he
      have hq' := hq.two_le
      have hq23 : q = 2 ∨ q = 3 := by
        have hn4 : q ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hq)
        omega
      have hadd : q ∣ a := by rcases ha with rfl|rfl <;> rcases hq23 with h|h <;> rw [h] <;> decide
      have hdiv := (Nat.dvd_sub_iff_left (by omega : a*x ≤ p) (dvd_mul_of_dvd_left hadd x)).mp hd
      have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv
      omega
    by_cases hzq : q ≤ z
    · have hnot := surv q (mem_filter.mpr ⟨mem_Icc.mpr ⟨hq5,hzq⟩,hq⟩)
      have e := (Nat.modEq_iff_dvd' (by omega : a*x ≤ p)).mpr hd
      rcases ha with rfl|rfl
      · exact hnot.1 e
      · exact hnot.2 e
    · apply hgood
      refine ⟨q,hq,by omega,?_⟩
      rcases ha with rfl|rfl
      · exact Or.inl ⟨hs,hd⟩
      · exact Or.inr ⟨hs,hd⟩
  apply hn
  refine ⟨6*x, by omega, ?_⟩
  intro i hi
  interval_cases i
  · simpa using hp
  · simpa using check 6 (Or.inl rfl)
  · rw [show 6*x*2 = 12*x by ring]
    exact check 12 (Or.inr rfl)

end OMA.R_oeis_a216539_R1_H2_R2
