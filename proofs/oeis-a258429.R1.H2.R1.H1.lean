import OMAReductions.R_oeis_a258429_R1_H2_R1
/-! Multiplicative bound on the number of prime factors with multiplicity.
Large primes contribute at most one to the normalized product.
The elementary square bound follows the parent reduction. -/
namespace DivisorBudget
open Finset

lemma sq_est (e : ℕ) : (e+1)^2 ≤ 4*2^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    by_cases h : e < 2
    · interval_cases e <;> decide
    rw [pow_succ 2]
    nlinarith [Nat.sub_add_cancel (by omega : 2 ≤ e),
      Nat.mul_self_le_mul_self (by omega : 2 ≤ e)]

lemma scale {p e : ℕ} (hp : 2 ≤ p) (he : e ≠ 0) : 2^e * p ≤ 2*p^e := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  rw [pow_succ,pow_succ]
  nlinarith only [Nat.mul_le_mul_right (2*p) (Nat.pow_le_pow_left hp d)]

lemma local_bound (k p e : ℕ) (hk : 0 < k) (hp : 2 ≤ p) :
    (k*e+1)^2 * 2^e * (if p ≤ 4*k then p else 1)^2 ≤
      (p^e)^2 * (if p ≤ 4*k then 4*k else 1)^2 := by
  by_cases he : e = 0
  · subst e
    split <;> simp; gcongr
  have ha : (k*e+1)^2 * 2^e * p^2 ≤ (p^e)^2 * (4*k)^2 := by
    calc
      _ ≤ (k*(e+1))^2 * 2^e * p^2 := by gcongr; nlinarith
      _ ≤ (k^2*(4*2^e)) * 2^e * p^2 := by rw [mul_pow]; gcongr; exact sq_est _
      _ = 4*k^2*(2^e*p)^2 := by ring
      _ ≤ 4*k^2*(2*p^e)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (scale hp he) 2)
      _ = _ := by ring
  split
  · exact ha
  · rename_i h
    simp only [one_pow,mul_one]
    apply (Nat.mul_le_mul_right_iff (by positivity : 0 < p^2)).mp
    exact ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 4*k ≤ p) _))

theorem budget : OMA.R_oeis_a258429_R1_H2_R1.H1 := by
  intro k b hk hb hfix y E
  let T := b.primeFactors ∪ Nat.primesLE y
  let e := b.factorization
  have hp (p : ℕ) (h : p ∈ T) : p.Prime := by
    rcases mem_union.mp h with h|h
    · exact Nat.prime_of_mem_primeFactors h
    · exact (Nat.mem_primesLE.mp h).2
  have hs : b.primeFactors ⊆ T := subset_union_left
  have hz (p : ℕ) (h : p ∈ T) (hh : p ∉ b.primeFactors) : e p = 0 := by
    exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
      hh (Nat.mem_primeFactors.mpr ⟨hp p h,hd,hb.ne'⟩)
  have he : ∑ p ∈ T, e p = E := (sum_subset hs hz).symm
  have ht : T.filter (fun p => p ≤ 4*k) = Nat.primesLE y := by
    ext p
    rw [mem_filter]
    exact ⟨fun h => Nat.mem_primesLE.mpr ⟨h.2,hp _ h.1⟩,
      fun h => ⟨mem_union_right _ h,(Nat.mem_primesLE.mp h).1⟩⟩
  have ha : (∏ p ∈ T, (k*e p+1)) = b+1 := by
    have hc := Nat.card_divisors (pow_ne_zero k hb.ne')
    rw [Nat.primeFactors_pow b hk.ne',Nat.factorization_pow] at hc
    simp only [Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id] at hc
    refine Eq.trans ?_ (hc.symm.trans hfix)
    symm
    apply prod_subset hs
    intro p h hh
    rw [show b.factorization p = 0 from hz p h hh,mul_zero,zero_add]
  have hd : (∏ p ∈ T, p^e p) = b := by
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hb.ne').symm
    symm
    apply prod_subset hs
    intro p h hh
    rw [show b.factorization p = 0 from hz p h hh,pow_zero]
  have h := prod_le_prod (s:=T) (fun _ _ => Nat.zero_le _)
    (fun p h => local_bound k p (e p) hk (hp p h).two_le)
  simp only [prod_mul_distrib,prod_pow,prod_pow_eq_pow_sum,ha,hd,he,
    prod_ite,ht,prod_const,one_pow,mul_one,Nat.primesLE_card_eq_primeCounting] at h
  rw [← mul_pow 4 k] at h
  apply (Nat.mul_le_mul_left_iff (pow_pos hb 2)).mp
  rw [← mul_assoc]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.le_succ b) 2))) h

end DivisorBudget
theorem OMA.solution : OMA.R_oeis_a258429_R1_H2_R1.H1 := DivisorBudget.budget
