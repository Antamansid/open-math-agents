import OMAReductions.R_Erdos979_erdos_979_R2_H2_R2
import Mathlib
/-! Identical padding of shorter prime multisets. -/
namespace PowerPetals
open Finset

theorem pad (k t n M N : ℕ) (hk : 2 ≤ k) (ht : 1 ≤ t) (htk : t ≤ k)
    (S : Finset (Multiset ℕ)) (hc : S.card = M)
    (hS : ∀ P ∈ S, P.card = t ∧ (∀ p ∈ P, Nat.Prime p) ∧ n = (P.map (· ^ k)).sum)
    (hl : ∀ P ∈ S, ∀ p ∈ P, N ≤ p) :
    ∃ m : ℕ, N ≤ m ∧ ∃ T : Finset (Multiset ℕ), T.card = M ∧
      ∀ P ∈ T, P.card = k ∧ (∀ p ∈ P, Nat.Prime p) ∧ m = (P.map (· ^ k)).sum := by
  by_cases h : M = 0
  · exact ⟨N,le_rfl,∅,h.symm,by simp⟩
  have hn : N ≤ n := by
    obtain ⟨P,hP⟩ := card_pos.mp (by omega : 0 < S.card)
    obtain ⟨h0,h1,h2⟩ := hS P hP
    obtain ⟨p,hp⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < P.card)
    have h3 : p ≤ p ^ k := by
      simpa using Nat.pow_le_pow_right (h1 p hp).pos (show 1 ≤ k by omega)
    rw [h2]
    have hmem : p^k ∈ P.map (· ^ k) := Multiset.mem_map.mpr ⟨p,hp,rfl⟩
    exact (hl P hP p hp).trans (h3.trans (Multiset.le_sum_of_mem hmem))
  let A := Multiset.replicate (k-t) (2:ℕ)
  let add : Multiset ℕ ↪ Multiset ℕ := ⟨fun P => P+A,fun _ _ => add_right_cancel⟩
  refine ⟨n + (A.map (· ^ k)).sum, by omega, S.map add, by rw [card_map,hc], ?_⟩
  intro Q hQ
  obtain ⟨P,hP,rfl⟩ := mem_map.mp hQ
  obtain ⟨h0,h1,h2⟩ := hS P hP
  change (P+A).card = k ∧ (∀ p ∈ P+A, Nat.Prime p) ∧ _ = ((P+A).map (· ^ k)).sum
  refine ⟨by rw [Multiset.card_add, h0, Multiset.card_replicate]; omega, ?_, ?_⟩
  · intro p hp
    rcases Multiset.mem_add.mp hp with hp|hp
    · exact h1 p hp
    · have he : p = 2 := Multiset.eq_of_mem_replicate hp
      exact he.symm ▸ Nat.prime_two
  · rw [Multiset.map_add, Multiset.sum_add, h2]

end PowerPetals

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R2_H2_R2.H3 := PowerPetals.pad
