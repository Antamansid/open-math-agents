import OMAReductions.R_oeis_a090086_R1_H1_R1

import Mathlib

open Finset

theorem prime_budget (n : ℕ) (hn : 0 < n) : n.primeFactors.card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    _ = ∏ _p ∈ n.primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      prod_le_prod' fun _ h => (Nat.prime_of_mem_primeFactors h).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem extract : ∀ (n r k L : ℕ) (P : Finset ℕ), 0 < n → k.Coprime L →
    Nat.log 2 n + 2*r ≤ P.card →
    (∀ p ∈ P, p.Prime ∧ p ≡ 1 [MOD k]) →
    (∀ S ⊆ P, S.card = r → ∃ T ⊆ S, T.Nonempty ∧ (∏ p ∈ T, p) ≡ 1 [MOD L]) →
    ∃ U ⊆ P, 2 ≤ U.card ∧ U.card ≤ 2*r ∧ (∀ p ∈ U, ¬p ∣ n) ∧
      (∏ p ∈ U, p) ≡ 1 [MOD k*L] := by
  intro n r k L P hn hkl enough primes pick
  let Q := P \ n.primeFactors
  have room : 2*r ≤ Q.card := by
    have := card_sdiff_add_card_inter P n.primeFactors
    have := (card_le_card (inter_subset_right (s₁ := P) (s₂ := n.primeFactors))).trans
      (prime_budget n hn)
    dsimp [Q]
    omega
  obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq (show r ≤ Q.card by omega)
  have room' : r ≤ (Q \ A).card := by rw [card_sdiff_of_subset hA]; omega
  obtain ⟨B,hB,hBc⟩ := exists_subset_card_eq room'
  have sub : Q ⊆ P := sdiff_subset
  obtain ⟨T,hT,tpos,tone⟩ := pick A (hA.trans sub) hAc
  obtain ⟨V,hV,vpos,vone⟩ := pick B (hB.trans (sdiff_subset.trans sub)) hBc
  have hd : Disjoint T V := disjoint_left.mpr fun _ ht hv =>
    (mem_sdiff.mp (hB (hV hv))).2 (hT ht)
  have hU : T ∪ V ⊆ Q := union_subset (hT.trans hA) (hV.trans (hB.trans sdiff_subset))
  refine ⟨T ∪ V, hU.trans sub, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hd]
    have := card_pos.mpr tpos
    have := card_pos.mpr vpos
    omega
  · rw [card_union_of_disjoint hd]
    have := card_le_card hT
    have := card_le_card hV
    omega
  · intro p hp hpn
    exact (mem_sdiff.mp (hU hp)).2 (Nat.mem_primeFactors.mpr
      ⟨(primes p (sub (hU hp))).1,hpn,hn.ne'⟩)
  · apply (Nat.modEq_and_modEq_iff_modEq_mul hkl).mp
    constructor
    · simpa using (Nat.ModEq.prod (s := T ∪ V) (f := id) (g := fun _ => 1)
        fun p hp => (primes p (sub (hU hp))).2)
    · rw [prod_union hd]
      simpa using tone.mul vone

theorem OMA.solution : OMA.R_oeis_a090086_R1_H1_R1.H3 := extract
