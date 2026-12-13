import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1
import Mathlib

/-! A quantitative barrier for the high-three branch.
H1 and H2 certify forced prime squares on disjoint sides of a
fixed prime cutoff. This keeps verification of the two collections
independent. H3 concerns the remaining unbounded range only. -/
namespace OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R3
open CarmichaelTotient

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 108 ∣ n → 49 ∣ n → 1849 ∣ n → 361 ∣ n → 16129 ∣ n →
    ¬ CarmichaelTotientFor n →
    ∃ z : ℕ, z ∣ n ∧ 10^597954 < z ∧ ∀ p : ℕ, p.Prime → p∣z →
      p ≤ 13830216546575005627579853089271863590912793912822161299959099414658994105443084190562843

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 108 ∣ n → 49 ∣ n → 1849 ∣ n → 361 ∣ n → 16129 ∣ n →
    ¬ CarmichaelTotientFor n →
    ∃ z : ℕ, z ∣ n ∧ 10^718795 < z ∧ ∀ p : ℕ, p.Prime → p∣z →
      13830216546575005627579853089271863590912793912822161299959099414658994105443084190562843 < p

def H3 : Prop :=
  ∀ n : ℕ, 0 < n → 108 ∣ n → 49 ∣ n → 1849 ∣ n → 361 ∣ n → 16129 ∣ n →
    10^1316749 < n → CarmichaelTotientFor n

theorem main : H1 → H2 → H3 → OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1.H2 := by
  intro small large tail n hn a b c d e
  by_contra no
  obtain ⟨x,dx,lx,hx⟩ := small n hn a b c d e no
  obtain ⟨y,dy,ly,hy⟩ := large n hn a b c d e no
  have cop : x.Coprime y := by
    by_contra fail
    obtain ⟨p,hp,i,j⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
    exact (hy p hp j).not_ge (hx p hp i)
  apply no
  apply tail n hn a b c d e
  refine lt_of_lt_of_le ?_ (Nat.le_of_dvd hn (cop.mul_dvd_of_dvd_of_dvd dx dy))
  rw [show 1316749 = 597954 + 718795 by decide,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt lx ly

end OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R3

