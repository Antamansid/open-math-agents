import OMAReductions.R_WolstenholmePrime_wolstenholme_prime_infinite_R1

/-! McIntosh, On the converse of Wolstenholme's theorem, Acta Arith. 71
(1995), 386, corollary (i) iff (iii). Reduce the counting problem to
inverse cubes in a short interval over the prime field. -/

namespace OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R1_H2_R1
open Finset WolstenholmePrime

def H1 : Prop :=
  ∀ p : ℕ, Nat.Prime p → 7 < p →
    (IsWolstenholmePrime p ↔ ∑ i ∈ Ioc (p/6) (p/4), ((i:ZMod p)⁻¹)^3 = 0)

def H2 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ,
    m ≤ (({p : ℕ | 7 < p ∧ p.Prime ∧
        ∑ i ∈ Ioc (p/6) (p/4), ((i:ZMod p)⁻¹)^3 = 0}) ∩ Set.Iio N).ncard

theorem main : H1 → H2 → OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R1.H2 := by
  intro h c m
  obtain ⟨N,hN⟩ := c m
  refine ⟨N,hN.trans (Set.ncard_le_ncard ?_
    ((Set.finite_Iio N).subset Set.inter_subset_right))⟩
  rintro p ⟨⟨hp,pr,e⟩,lt⟩
  exact ⟨(h p pr hp).mpr e,lt⟩

end OMA.R_WolstenholmePrime_wolstenholme_prime_infinite_R1_H2_R1
