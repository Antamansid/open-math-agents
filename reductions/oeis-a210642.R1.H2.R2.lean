import OMAReductions.R_oeis_a210642_R1

/-!
For each lag j, all primes above n causing a collision divide the
same positive integer below n^j. At most j-1 such primes exist.
It suffices to find enough moduli which pass only the longer lags.
The choice of h in H2 makes the short-lag cost at most one eighth
of the number of primes in the interval.
-/
namespace OMA.R_oeis_a210642_R1_H2_R2

open Finset

def H1 : Prop := ∀ n h : ℕ, h < n → ∃ B : Finset ℕ, B.card ≤ h*(h-1)/2 ∧
  ∀ p : ℕ, p.Prime → n < p → p ∉ B →
    ∀ k : ℕ, n-h ≤ k → k < n → ¬ Nat.ModEq p k.factorial n.factorial

def H2 : Prop := ∀ n : ℕ, 7 ≤ n → Odd n → ¬ n.Prime →
  let P := (Ioo n (2*n)).filter Nat.Prime
  let h := Nat.sqrt (P.card / 4)
  ∃ S : Finset ℕ, S ⊆ P ∧ h*(h-1)/2 < S.card ∧
    ∀ p ∈ S, ∀ k : ℕ, 0 < k → k < n-h → ¬ Nat.ModEq p k.factorial n.factorial

theorem main : H1 → H2 → OMA.R_oeis_a210642_R1.H2 := by
  intro small large n hn ho hc
  let P := (Ioo n (2*n)).filter Nat.Prime
  let h := Nat.sqrt (P.card / 4)
  have hcP : P.card ≤ n := by
    refine le_trans (card_le_card (filter_subset _ _)) ?_
    rw [Nat.card_Ioo]
    omega
  have hh : h < n := (Nat.sqrt_le_self _).trans_lt (by omega)
  obtain ⟨B,hB,havoid⟩ := small n h hh
  obtain ⟨S,hS,hsize,hpass⟩ := large n hn ho hc
  obtain ⟨p,hp,hpB⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt hB hsize)
  obtain ⟨hi,hpr⟩ := mem_filter.mp (hS hp)
  obtain ⟨hlo,hup⟩ := mem_Ioo.mp hi
  refine ⟨p,hpr.one_lt,hup,?_⟩
  intro k hk hk'
  rcases lt_or_ge k (n-h) with hlt | hge
  · exact hpass p hp k hk hlt
  · exact havoid p hpr hlo hpB k hge hk'

end OMA.R_oeis_a210642_R1_H2_R2
