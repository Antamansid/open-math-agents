import OMAReductions.R_Erdos414_erdos_414_R3_H2_R1

/-! Explicit sixth-power majorant for the divisor function.

For each prime p maximize (e+1)^6 / p^e. The local ratios decrease
with e. All local maxima outside p < 64 are at zero. -/
namespace SixthPower
open Finset

def best (p : ℕ) : ℕ :=
  if p < 64 then
    if p = 2 then 8 else if p = 3 then 4 else if p = 5 then 3
    else if p ≤ 11 then 2 else 1
  else 0

def small := (range 64).filter Nat.Prime

theorem finite_test : ∀ p : Fin 64, p.val.Prime → ∀ e : Fin 11,
    (e.val+1)^6 * p.val^best p.val ≤ (best p.val+1)^6 * p.val^e.val := by
  decide +kernel

theorem constant_test : (∏ p ∈ small, (best p+1)^6) ≤
    139^6 * (∏ p ∈ small, p^best p) := by
  decide +kernel

theorem ratio {p e : ℕ} (hp : 2 ≤ p) (he : 10 ≤ e) :
    (e+2)^6 ≤ p*(e+1)^6 := by
  have hh : 11*(e+2) ≤ 12*(e+1) := by omega
  have h := Nat.pow_le_pow_left hh 6
  rw [mul_pow,mul_pow] at h
  apply (Nat.mul_le_mul_left_iff (by decide : 0 < 11^6)).mp
  apply h.trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (le_trans (by decide : 12^6 ≤ 11^6*2) (Nat.mul_le_mul_left _ hp))

theorem optimum (p e : ℕ) (hp : p.Prime) :
    (e+1)^6 * p^best p ≤ (best p+1)^6 * p^e := by
  by_cases hs : 64 ≤ p
  · rw [show best p = 0 by simp [best, not_lt.mpr hs]]
    simp only [zero_add,one_pow,pow_zero,one_mul,mul_one]
    have h : e+1 ≤ 2^e := Nat.lt_pow_self (by decide : 1 < 2)
    apply (Nat.pow_le_pow_left h 6).trans
    rw [← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left hs e
  induction e with
  | zero => exact finite_test ⟨p,by omega⟩ hp ⟨0,by decide⟩
  | succ e ih =>
    by_cases h : e < 10
    · exact finite_test ⟨p,by omega⟩ hp ⟨e+1,by omega⟩
    rw [pow_succ' p e, mul_left_comm ((best p+1)^6)]
    apply le_trans _ (Nat.mul_le_mul_left p ih)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (ratio hp.two_le (by omega))


theorem bound (n : ℕ) (hn : 0 < n) :
    n.divisors.card ^ 6 ≤ 139^6*n := by
  let T := small ∪ n.primeFactors
  have hp (p : ℕ) (h : p ∈ T) : p.Prime := by
    rcases mem_union.mp h with h | h
    · exact (mem_filter.mp h).2
    · exact Nat.prime_of_mem_primeFactors h
  have he (p : ℕ) (h : p ∈ T) (hs : p ∉ small) : best p = 0 := by
    have hl : ¬ p < 64 := fun hlt => hs (mem_filter.mpr ⟨mem_range.mpr hlt,hp p h⟩)
    simp [best,hl]
  have hz (p : ℕ) (_ : p ∈ T) (hh : p ∉ n.primeFactors) : n.factorization p = 0 := by
    by_contra h
    exact hh (show p ∈ n.factorization.support from Finsupp.mem_support_iff.mpr h)
  have hc : (∏ p ∈ T, (best p+1)^6) ≤ 139^6 * (∏ p ∈ T, p^best p) := by
    have hsub : small ⊆ T := subset_union_left
    have hu : (∏ p ∈ small, (best p+1)^6) = ∏ p ∈ T, (best p+1)^6 := by
      apply prod_subset hsub
      intro p h hs
      rw [he p h hs]
      decide
    have hv : (∏ p ∈ small, p^best p) = ∏ p ∈ T, p^best p := by
      apply prod_subset hsub
      intro p h hs
      rw [he p h hs,pow_zero]
    rw [← hu, ← hv]
    exact constant_test
  have hsub : n.primeFactors ⊆ T := subset_union_right
  have hc₁ : ∏ p ∈ T, (n.factorization p+1)^6 = n.divisors.card ^ 6 := by
    rw [Nat.card_divisors hn.ne',← prod_pow]
    symm
    apply prod_subset hsub
    intro p h hh
    rw [hz p h hh]
    decide
  have hc₂ : ∏ p ∈ T, p^n.factorization p = n := by
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    symm
    apply prod_subset hsub
    intro p h hh
    rw [hz p h hh,pow_zero]
  have hbound := Finset.prod_le_prod (s:=T) (fun p h => Nat.zero_le _)
    (fun p h => optimum p (n.factorization p) (hp p h))
  rw [prod_mul_distrib,prod_mul_distrib,hc₁,hc₂] at hbound
  have hnz : 0 < ∏ p ∈ T, p^best p :=
    prod_pos (fun p h => pow_pos (hp p h).pos _)
  apply (Nat.mul_le_mul_right_iff hnz).mp
  apply hbound.trans
  rw [mul_right_comm (139^6) n]
  exact Nat.mul_le_mul_right n hc
end SixthPower

theorem OMA.solution : OMA.R_Erdos414_erdos_414_R3_H2_R1.H1 := SixthPower.bound
