import OMAReductions.R_oeis_a338119_R2
import Mathlib

/-! Cover the small range by a compressed sumset. Beyond it use the diagonal form
r²+6v²+3w² with d half a positive power of four. In the band 15n ≤ 12d² the
cone condition is automatic after choosing a sign. -/

namespace OMA.R_oeis_a338119_R2_H1_R1
open OMA.S_oeis_a338119

def H1 : Prop :=
  ∃ T : Finset ℕ, T.card ≤ 124 ∧ (∀ n ∈ T, n ≤ 10839) ∧
    ∀ n : ℕ, n ≤ 1000000 → n ∈ S → n ∈ T

/-- Reconstruction, including the unrestricted inner band. -/
def H2 : Prop :=
  ∀ (n d k v w : ℕ) (r : ℤ), 0 < k → 2*d = 4^k →
    3*(n:ℤ) = 2*(d:ℤ)^2+r^2+6*(v:ℤ)^2+3*(w:ℤ)^2 →
    (15*n ≤ 12*d^2 ∨ ((d+r)%3 = 0 ∧ 3*(v:ℤ) ≤ d+r ∧ d+r ≤ 3*(d:ℤ))) → Rep n

/-- The outstanding ternary representation problem. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000000 < n → n%8 ≠ 0 → n%8 ≠ 2 →
    ∃ (d k v w : ℕ) (r : ℤ), 0 < k ∧ 2*d = 4^k ∧
      3*(n:ℤ) = 2*(d:ℤ)^2+r^2+6*(v:ℤ)^2+3*(w:ℤ)^2 ∧
      (15*n ≤ 12*d^2 ∨ ((d+r)%3 = 0 ∧ 3*(v:ℤ) ≤ d+r ∧ d+r ≤ 3*(d:ℤ)))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a338119_R2.H1 := by
  rintro ⟨T,ht,hmax,hmem⟩ back tail
  have sub : S ⊆ (↑T : Set ℕ) := by
    intro n hn
    by_cases h : n ≤ 1000000
    · exact hmem n h hn
    obtain ⟨_,h0,h2,hbad⟩ := hn
    obtain ⟨d,k,v,w,r,hk,hd,he,hc⟩ := tail n (by omega) h0 h2
    exact (hbad (back n d k v w r hk hd he hc)).elim
  exact ⟨(Set.ncard_le_ncard sub T.finite_toSet).trans ((Set.ncard_coe_finset T).le.trans ht),
    fun n hn => hmax n (sub hn)⟩

end OMA.R_oeis_a338119_R2_H1_R1
