import OMAReductions.R_Erdos414_erdos_414_R3_H2_R1

/-! A partially factored number can be discarded without testing its cofactor. -/
open Finset

lemma rough_bound (b L t : ℕ) (hb : 0 < b) (hL : 2 ≤ L)
    (hp : ∀ p : ℕ, p.Prime → p ∣ b → L ≤ p) (hlt : b < L^(t+1)) :
    b.divisors.card ≤ 2^t := by
  have hd : L^(∑ p ∈ b.primeFactors, b.factorization p) ≤ b := by
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hb.ne']
    rw [← Finset.prod_pow_eq_pow_sum]
    apply prod_le_prod (by intros;omega)
    intro p h
    exact Nat.pow_le_pow_left (hp _ (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)) _
  have hs : ∑ p ∈ b.primeFactors, b.factorization p ≤ t := by
    have := (Nat.pow_lt_pow_iff_right hL).mp (hd.trans_lt hlt)
    omega
  rw [Nat.card_divisors hb.ne']
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hs)
  rw [← Finset.prod_pow_eq_pow_sum]
  apply prod_le_prod (by intros;omega)
  intro p h
  exact Nat.lt_pow_self (by decide : 1 < 2)

theorem OMA.solution : OMA.R_Erdos414_erdos_414_R3_H2_R1.H2 := by
  intro a b L t _ hb hc hL hp hlt
  rw [hc.card_divisors_mul]
  exact Nat.mul_le_mul_left _ (rough_bound b L t hb hL hp hlt)
