import OMAReductions.R_oeis_a006512_R3
import Mathlib
/-!
We can restrict the shifted primes to squarefree upper neighbours.
The discarded terms cost at most 80 per repeated-factor neighbour, so a
bound at twice the requested precision on the squarefree core suffices.
-/
namespace OMA.R_oeis_a006512_R3_H2_R3
open Finset

def H1 : Prop := ∀ K z : ℕ, 2^(4*K+10) ≤ z →
    K*(Nat.log 2 (z+1)+1)^2 * ((Ioc 0 (z^5)).filter fun n =>
      (∀ q ∈ n.primeFactors, z < q) ∧ ¬Squarefree n).card ≤ z^5

def H2 : Prop := ∀ K Z : ℕ, 0 < K → ∃ z ≥ Z,
  let G := ((Ioc (z^5/2) (z^5)).filter fun n : ℕ =>
    3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z < q).filter Squarefree
  let m := fun n : ℕ => (n.primeFactors.filter fun q => q^2 ≤ z^5).card
  let L := (Nat.log 2 (z+1)+1)^2
  K*L*(20*(∑ n ∈ G, m n)) ≤ K*L*(19*G.card+10*(∑ n ∈ G, (m n).choose 2))+z^5

theorem main : H1 → H2 → OMA.R_oeis_a006512_R3.H2 := by
  intro err core K Z hK
  obtain ⟨z,hz,hcore⟩ := core (2*K) (max Z (2^(4*(160*K)+10))) (by omega)
  obtain ⟨hZ,hz'⟩ := max_le_iff.mp hz
  refine ⟨z,hZ,?_⟩
  let R := (Ioc (z^5/2) (z^5)).filter fun n : ℕ =>
    3 ≤ n ∧ (n-2).Prime ∧ ∀ q ∈ n.primeFactors, z < q
  let G := R.filter Squarefree
  let B := R.filter (fun n => ¬Squarefree n)
  let m := fun n : ℕ => (n.primeFactors.filter fun q => q^2 ≤ z^5).card
  let L := (Nat.log 2 (z+1)+1)^2
  have eb : 160*K*L*B.card ≤ z^5 := by
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (err (160*K) z hz')
    intro n hn
    obtain ⟨hr,hs⟩ := mem_filter.mp hn
    obtain ⟨hl,hn3,_,hq⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(mem_Ioc.mp hl).2⟩,hq,hs⟩
  have sm : ∑ n ∈ B, m n ≤ B.card * 4 := by
    rw [← smul_eq_mul]
    apply sum_le_card_nsmul
    intro n hn
    obtain ⟨hl,hn3,_,hq⟩ := mem_filter.mp (mem_filter.mp hn).1
    exact OMA.R_oeis_a006512_R3.at_most_four (by omega) (mem_Ioc.mp hl).2 hq
  have s : G ⊆ R := filter_subset ..
  have le : 19*G.card+10*(∑ n ∈ G, (m n).choose 2) ≤
      19*R.card+10*(∑ n ∈ R, (m n).choose 2) :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card s))
      (Nat.mul_le_mul_left _ (sum_le_sum_of_subset_of_nonneg s (fun _ _ _ => Nat.zero_le _)))
  have split : (∑ n ∈ G, m n) + (∑ n ∈ B, m n) = ∑ n ∈ R, m n :=
    sum_filter_add_sum_filter_not R Squarefree m
  change 2*K*L*(20*(∑ n ∈ G, m n)) ≤
    2*K*L*(19*G.card+10*(∑ n ∈ G, (m n).choose 2))+z^5 at hcore
  change K*L*(20*(∑ n ∈ R, m n)) ≤
    K*L*(19*R.card+10*(∑ n ∈ R, (m n).choose 2))+z^5
  rw [← split]
  linarith only [hcore, eb, Nat.mul_le_mul_left (40*K*L) sm, Nat.mul_le_mul_left (2*K*L) le]

end OMA.R_oeis_a006512_R3_H2_R3
