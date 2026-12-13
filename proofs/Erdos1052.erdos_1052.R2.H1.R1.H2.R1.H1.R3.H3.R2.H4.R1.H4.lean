import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3_H3_R2_H4_R1
import Mathlib

/-! A finite product bound separating size from multiplicity. -/
namespace SinkLoad
open Finset

theorem finiteProduct (B : ℕ) (M : ℕ → ℕ) :
    ∃ A : ℕ, ∀ (S : Finset ℕ) (f : ℕ → ℕ) (c : ℕ),
      (∀ p ∈ S, f p ∣ c → f p ≤ B) →
      (∀ k : ℕ, 1 < k → (S.filter (fun p => f p = k)).card ≤ M k) →
      (∏ p ∈ S.filter (fun p => 1 < f p ∧ f p ∣ c), f p) ≤ A := by
  refine ⟨∏ k ∈ Icc 2 B, k ^ M k, ?_⟩
  intro S f c hB hM
  let T := S.filter (fun p => 1 < f p ∧ f p ∣ c)
  have h (p) (hp : p ∈ T) : f p ∈ Icc 2 B := by
    obtain ⟨hs,hl,hc⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hl, hB p hs hc⟩
  rw [← prod_fiberwise_of_maps_to h]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro k hk
  have h1 := (mem_Icc.mp hk).1
  have hsub : T.filter (fun p => f p = k) ⊆ S.filter (fun p => f p = k) := by
    intro p hp
    obtain ⟨ht, he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1, he⟩
  rw [prod_congr rfl (g := fun _ => k) (fun _ ha => (mem_filter.mp ha).2), prod_const]
  exact Nat.pow_le_pow_right (by omega) ((card_le_card hsub).trans (hM k h1))

/-- Exact dichotomy under simultaneous divisibility and the two-copy test.
The multiplicity bound is allowed to depend on k. -/
theorem uniform_iff {ι : Type} (S : ι → Finset ℕ) (f : ℕ → ℕ) (c : ι → ℕ)
    (hex : ∀ i,
      let T := (S i).filter (fun p => 1 < f p ∧ f p ∣ c i)
      Nat.gcd (c i) (∏ p ∈ T, f p) = (∏ p ∈ T, f p) ∧
      ∀ k : ℕ, 1 < k → 2 ≤ ((S i).filter (fun p => f p = k)).card → k ∣ c i) :
    (∃ A : ℕ, ∀ i,
      Nat.gcd (c i) (∏ p ∈ (S i).filter (fun p => 1 < f p ∧ f p ∣ c i), f p) ≤ A) ↔
    (∃ B : ℕ, ∀ i, ∀ p ∈ S i, f p ∣ c i → f p ≤ B) ∧
    (∀ k : ℕ, 1 < k → ∃ M : ℕ, ∀ i, ((S i).filter (fun p => f p = k)).card ≤ M) := by
  classical
  let T := fun i => (S i).filter (fun p => 1 < f p ∧ f p ∣ c i)
  constructor
  · rintro ⟨A,hA⟩
    have hu (i) (U) (h : U ⊆ T i) : (∏ p ∈ U, f p) ≤ A := by
      have hp : 0 < ∏ p ∈ T i, f p := prod_pos fun p a =>
        lt_trans zero_lt_one (mem_filter.mp a).2.1
      exact (Nat.le_of_dvd hp (prod_dvd_prod_of_subset _ _ _ h)).trans
        ((hex i).1.ge.trans (hA i))
    constructor
    · refine ⟨A+1, ?_⟩
      intro i p hp hd
      by_cases h : 1 < f p
      · have ht : ({p} : Finset ℕ) ⊆ T i := singleton_subset_iff.mpr (mem_filter.mpr ⟨hp,h,hd⟩)
        have hw := hu i _ ht
        rw [prod_singleton] at hw
        omega
      · omega
    · intro k hk
      refine ⟨A+1, ?_⟩
      intro i
      let U := (S i).filter (fun p => f p = k)
      change U.card ≤ A+1
      by_cases h : 2 ≤ U.card
      · have hc := (hex i).2 k hk h
        have ht : U ⊆ T i := by
          intro p hp
          obtain ⟨ha,hb⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨ha, by rw [hb]; exact ⟨hk,hc⟩⟩
        have hw := hu i _ ht
        rw [prod_congr rfl (g := fun _ => k) (fun _ a => (mem_filter.mp a).2), prod_const] at hw
        have he := (Nat.lt_two_pow_self (n := U.card)).trans_le
          (Nat.pow_le_pow_left (show 2 ≤ k from hk) U.card)
        exact he.le.trans (hw.trans (Nat.le_succ _))
      · omega
  · rintro ⟨⟨B,hB⟩,hM⟩
    choose! M hm using hM
    obtain ⟨A,hA⟩ := finiteProduct B M
    exact ⟨A, fun i => (hex i).1.le.trans (hA (S i) f (c i) (hB i) (fun k hk => hm k hk i))⟩

end SinkLoad

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R3_H3_R2_H4_R1.H4 := SinkLoad.finiteProduct
