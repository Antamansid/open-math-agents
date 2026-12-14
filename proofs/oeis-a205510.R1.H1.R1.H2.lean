import OMAReductions.R_oeis_a205510_R1_H1_R1
import Mathlib

namespace TwinPeriod
open Finset

def cost (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-2)

lemma cost_ge {p : ℕ} (h : 3 ≤ p) : 1 ≤ cost p := by
  have hp : (3:ℚ) ≤ p := by exact_mod_cast h
  unfold cost
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma step (x : ℚ) (hx : 0 ≤ x) :
    x^2 * ((6*x+7)/(6*x+3))^3 ≤ (x+1)^2 := by
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hid : (x+1)^2*(6*x+3)^3 = x^2*(6*x+7)^3 + 144*x^3+332*x^2+216*x+27 := by ring
  rw [hid]
  have h : 0 ≤ 144*x^3+332*x^2+216*x+27 := by positivity
  linarith

lemma cube (n : ℕ) (hn : 1 ≤ n) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≤ 6*n+1) :
    (∏ p ∈ s,cost p)^3 ≤ 343*(n:ℚ)^2 := by
  have pos (p : ℕ) (hp : p ∈ s) : 0 ≤ cost p := zero_le_one.trans (cost_ge (hs p hp).2.1)
  induction n, hn using Nat.le_induction generalizing s with
  | base =>
    have hsub : s ⊆ ({3,5,7} : Finset ℕ) := by
      intro p hp
      obtain ⟨h,hlo,hhi⟩ := hs p hp
      interval_cases p <;> first | decide | norm_num at h
    have h := prod_le_prod_of_subset_of_one_le (f := cost) hsub pos
      (fun p hp _ => cost_ge (by simp at hp; omega))
    refine (pow_le_pow_left₀ (prod_nonneg pos) h 3).trans ?_
    norm_num [cost]
  | succ n hn ih =>
    let L := s.filter fun p => p ≤ 6*n+1
    let H := s.filter fun p => ¬ p ≤ 6*n+1
    have hL : ∀ p ∈ L, p.Prime ∧ 3 ≤ p ∧ p ≤ 6*n+1 := by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      exact ⟨(hs p h).1,(hs p h).2.1,h'⟩
    have hH : H ⊆ ({6*n+5,6*n+7} : Finset ℕ) := by
      intro p hp
      obtain ⟨h,h'⟩ := mem_filter.mp hp
      obtain ⟨hpr,hlo,hhi⟩ := hs p h
      have ho := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
      have h3 : ¬ 3 ∣ p := fun h =>
        (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h)
      simp only [mem_insert,mem_singleton]
      omega
    have hq : (∏ p ∈ H, cost p) ≤ (6*(n:ℚ)+7)/(6*n+3) := by
      refine (prod_le_prod_of_subset_of_one_le (f := cost) hH
        (fun p hp => pos p (mem_filter.mp hp).1)
        (fun p hp _ => cost_ge (by simp at hp; omega))).trans ?_
      rw [prod_insert (by simp),prod_singleton]
      unfold cost
      push_cast
      rw [show 6*(n:ℚ)+5-2=6*n+3 by ring, show 6*(n:ℚ)+7-2=6*n+5 by ring]
      apply le_of_eq
      field_simp
    have h0 := prod_nonneg (s := H) (f := cost) (fun p hp => pos p (mem_filter.mp hp).1)
    have hlow := ih L hL (fun p hp => pos p (mem_filter.mp hp).1)
    rw [← prod_filter_mul_prod_filter_not s (fun p => p ≤ 6*n+1), mul_pow]
    refine (mul_le_mul hlow (pow_le_pow_left₀ h0 hq 3) (by positivity) (by positivity)).trans ?_
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (step n (by positivity)) (by norm_num)

theorem density (t : ℕ) (ht : 1 ≤ t) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 3 ≤ p ∧ p ≤ 6*t^3+1) :
    (∏ p ∈ s,p) ≤ 7*t^2*(∏ p ∈ s,(p-2)) := by
  have h := cube (t^3) (Nat.one_le_pow _ _ ht) s hs
  have hsmall : (∏ p ∈ s,cost p) ≤ 7*(t:ℚ)^2 := by
    apply (show Odd 3 by decide).strictMono_pow.le_iff_le.mp
    push_cast at h
    exact h.trans (by ring_nf; exact le_rfl)
  have he : (∏ p ∈ s,cost p) = (∏ p ∈ s,(p:ℚ))/(∏ p ∈ s,((p-2:ℕ):ℚ)) := by
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (by have := (hs p hp).2.1; omega)]
    simp [cost]
  rw [he,div_le_iff₀ (by
    apply prod_pos
    intro p hp
    exact_mod_cast (show 0 < p-2 by have := (hs p hp).2.1; omega))] at hsmall
  rw [← Nat.cast_prod,← Nat.cast_prod] at hsmall
  exact_mod_cast hsmall

end TwinPeriod

theorem OMA.solution : OMA.R_oeis_a205510_R1_H1_R1.H2 := TwinPeriod.density

