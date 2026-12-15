import FormalConjectures.OEIS.«115366»
import Mathlib

/-!
Numerical side of the Bateman-Horn prediction for k²+3k+1.
At p ≠ 5 the quadratic character modulo 5 is +1 on 1,4 and -1 on 2,3.
Removing the inverse L-factor from the predicted local factor leaves
1-1/(p-1)² or 1+1/(p²-1), respectively. The character sum is grouped
in full periods. H3 is the open prime-count asymptotic in this normalization.
-/
namespace OMA.R_OeisA115366_conjecture_R3
open Filter OeisA115366

def H1 : Prop :=
  ∃ P : ℝ, Tendsto (fun n : ℕ => ∏ p ∈ Finset.range (n+1),
        if p.Prime then (if p%5=1 ∨ p%5=4 then 1-1/((p:ℝ)-1)^2
          else if p=5 then 1 else 1+1/((p:ℝ)^2-1)) else 1) atTop (nhds P) ∧
    1.525 ≤ P ∧ P ≤ 1.528

def H2 : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
        (1/(5*(i:ℝ)+1) - 1/(5*(i:ℝ)+2) - 1/(5*(i:ℝ)+3) + 1/(5*(i:ℝ)+4))) atTop (nhds L) ∧
    0.43040 ≤ L ∧ L ≤ 0.43042

def H3 : Prop :=
  ∀ P L : ℝ, Tendsto (fun n : ℕ => ∏ p ∈ Finset.range (n+1),
        if p.Prime then (if p%5=1 ∨ p%5=4 then 1-1/((p:ℝ)-1)^2
          else if p=5 then 1 else 1+1/((p:ℝ)^2-1)) else 1) atTop (nhds P) →
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n,
        (1/(5*(i:ℝ)+1) - 1/(5*(i:ℝ)+2) - 1/(5*(i:ℝ)+3) + 1/(5*(i:ℝ)+4))) atTop (nhds L) → 0 < L →
    Tendsto (fun n : ℕ => (a n : ℝ) / (Nat.primeCounting' (10^n) : ℝ)) atTop (nhds (P/(2*L)))

theorem main : H1 → H2 → H3 → type_of% @OeisA115366.conjecture := by
  rintro ⟨P,hP,p₁,p₂⟩ ⟨L,hL,l₁,l₂⟩ asymp
  have pos : 0 < L := by linarith
  exact ⟨_,asymp P L hP hL pos,
    (le_div_iff₀ (by positivity)).mpr (by linarith),
    (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

end OMA.R_OeisA115366_conjecture_R3
