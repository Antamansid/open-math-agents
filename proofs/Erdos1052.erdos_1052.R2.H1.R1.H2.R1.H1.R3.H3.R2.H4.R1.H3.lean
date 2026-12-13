import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3_H3_R2_H4_R1
import Mathlib

/-!
For any subfamily of simple odd primes the product of the odd parts of
their successors divides n. Containment in the repeated core is therefore
simultaneous whenever it holds termwise. Two occurrences of one odd part
already guarantee this containment.
-/
namespace SinkLoad
open Finset

theorem simultaneous {n c : ℕ} (hn : 0 < n) (hc : 0 < c)
    (hcore : ∀ q : ℕ, c.factorization q =
      if q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) then
        n.factorization q else 0)
    (hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    Nat.gcd c (∏ p ∈ T, ordCompl[2] (p + 1)) = (∏ p ∈ T, ordCompl[2] (p + 1)) ∧
    ∀ k : ℕ, 1 < k → 2 ≤ (S.filter (fun p => ordCompl[2] (p + 1) = k)).card → k ∣ c := by
  intro S T
  let f := fun p : ℕ => ordCompl[2] (p+1)
  have ho (p) : ¬ 2 ∣ f p := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p)
  have hsub (U : Finset ℕ) (hu : U ⊆ S) : (∏ p ∈ U, f p) ∣ n := by
    have hcop : Nat.Coprime (∏ p ∈ U, f p) 2 := Nat.Coprime.prod_left
      fun p _ => (Nat.prime_two.coprime_iff_not_dvd.mpr (ho p)).symm
    apply hcop.dvd_of_dvd_mul_left
    rw [← hbal]
    apply dvd_trans _ (prod_dvd_prod_of_subset U n.primeFactors
      (fun p => 1 + p ^ n.factorization p) (hu.trans (filter_subset _ _)))
    apply prod_dvd_prod_of_dvd
    intro p hp
    rw [(mem_filter.mp (hu hp)).2.2, pow_one, add_comm]
    exact Nat.ordCompl_dvd _ _
  have core (m : ℕ) (hd : m ∣ n) (hm : ∀ q : ℕ, q.Prime → q ∣ m →
      q ≠ 2 ∧ n.factorization q ≠ 1) : m ∣ c := by
    have hm0 : m ≠ 0 := by intro h; rw [h, zero_dvd_iff] at hd; omega
    apply (Nat.factorization_le_iff_dvd hm0 hc.ne').mp
    intro q
    by_cases hq : q.Prime
    · by_cases hqm : q ∣ m
      · have hqf := Nat.mem_primeFactors.mpr ⟨hq,hqm.trans hd,hn.ne'⟩
        rw [hcore, if_pos (mem_filter.mpr ⟨hqf,hm q hq hqm⟩)]
        exact (Nat.factorization_le_iff_dvd hm0 hn.ne').mpr hd q
      · rw [Nat.factorization_eq_zero_of_not_dvd hqm]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime m hq]
      exact Nat.zero_le _
  constructor
  · apply Nat.gcd_eq_right
    apply core _ (hsub T (filter_subset _ _))
    intro q hp hq
    have hqc : q ∣ c := by
      by_contra h
      have hh : Nat.Coprime q (∏ p ∈ T, f p) := Nat.Coprime.prod_right fun p a =>
        hp.coprime_iff_not_dvd.mpr (fun e => h (e.trans (mem_filter.mp a).2.2))
      exact hp.coprime_iff_not_dvd.mp hh hq
    have hx := hp.factorization_pos_of_dvd hc.ne' hqc
    rw [hcore] at hx
    split at hx
    · rename_i h
      exact (mem_filter.mp h).2
    · omega
  · intro k hk
    let U := S.filter fun p => f p = k
    intro hcount
    change 2 ≤ U.card at hcount
    have h1 := hsub U (filter_subset _ _)
    rw [prod_congr rfl (g := fun _ => k) (fun _ a => (mem_filter.mp a).2), prod_const] at h1
    have h2 := dvd_trans (pow_dvd_pow k hcount) h1
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < U.card by omega)
    have hodd : ¬ 2 ∣ k := by rw [← (mem_filter.mp hp).2]; exact ho p
    have hd := dvd_trans (dvd_pow_self k (by decide : 2 ≠ 0)) h2
    apply core k hd
    intro q hq hqk
    have hh := (Nat.factorization_le_iff_dvd (show k^2 ≠ 0 by positivity) hn.ne').mpr h2 q
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hh
    have hp' := hq.factorization_pos_of_dvd (by omega : k ≠ 0) hqk
    exact ⟨fun h => hodd (h ▸ hqk), by omega⟩

end SinkLoad
open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3_H3_R2_H4_R1.H3 := by
  intro n hn
  obtain ⟨hp,hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hp.ne'] at hs
  exact SinkLoad.simultaneous hp (core_odd (n := n)).pos
    (fun q => factorization_core (n := n) (q := q)) hs
