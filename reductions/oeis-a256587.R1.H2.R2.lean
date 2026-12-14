import OMAReductions.R_oeis_a256587_R1
import Mathlib
/-!
Raise the effective cutoff from 4096 to 2^20−1. The distinguished
term in the finite part only needs indices 0 through 21. For (2,1)
this limit is attained at 584810. The floor-to-shell implication
follows @Pixelstorm44, PR 32285. H2 retains the unbounded tail.
-/
namespace OMA.R_oeis_a256587_R1_H2_R2
open OMA.S_oeis_a256587
open OMA.R_oeis_a256587_R1 (term_mem liftOfMem toShell)

def H1 : Prop :=
  let term (i : ℕ) := (i+1)*(i+2)/4
  let equalWeights : Finset (ℕ × ℕ) := {(1,2),(1,3),(1,4),(1,5),(1,6),(1,8),(1,9),(2,1)}
  ∀ ad ∈ equalWeights, ∀ n : ℕ, n < 1048576 →
    ∃ i j k : ℕ, k < 22 ∧ n = ad.1*(term i+term j)+ad.2*term k

def H2 : Prop :=
  let term (i : ℕ) := (i+1)*(i+2)/4
  let factorTest (m : ℕ) : Prop :=
    ∀ q ∈ (16*m+10).primeFactors, q%4 = 3 → Even (padicValNat q (16*m+10))
  let shell (b m p q cap lower : ℕ) : Prop :=
    ∃ y : ℕ, let rest := 16*m+p+b*q-b*y^2
      b*y^2 ≤ 16*m+p+b*q ∧ y^2%16=q ∧ IsSquare rest ∧
        rest%16=p ∧ rest/16 ≤ cap ∧ lower ≤ y^2/16
  let equalWeights : Finset (ℕ × ℕ) := {(1,2),(1,3),(1,4),(1,5),(1,6),(1,8),(1,9),(2,1)}
  let equalScreen (a d n : ℕ) : Prop :=
    ∃ i m : ℕ, n=a*m+d*term i ∧ factorTest m
  ∀ ad ∈ equalWeights, ∀ n : ℕ, 1048576 ≤ n → ¬equalScreen ad.1 ad.2 n →
  ∃ i m p : ℕ, n=ad.1*m+ad.2*term i ∧ (p=1 ∨ p=9) ∧ shell 1 m p p m 0

theorem main : H1 → H2 → OMA.R_oeis_a256587_R1.H2 := by
  intro small tail ad had n _ noMixed
  let term (i : ℕ) := (i+1)*(i+2)/4
  by_cases hn : n < 1048576
  · obtain ⟨i,j,k,_,he⟩ := small ad had n hn
    obtain ⟨x,p,hp,hx⟩ := liftOfMem (term_mem i)
    obtain ⟨y,q,hq,hy⟩ := liftOfMem (term_mem j)
    change x^2 = 16*term i + p at hx
    change y^2 = 16*term j + q at hy
    change n = ad.1*(term i+term j)+ad.2*term k at he
    have eq : p=q := by
      by_contra hne
      apply noMixed
      refine ⟨k,term i+term j,he,Nat.eq_sq_add_sq_iff.mp ⟨x,y,by omega⟩⟩
    subst q
    exact ⟨k,term i+term j,p,he,hp,toShell (by omega) (by omega) hx hy
      (by simp) (by omega) (by omega)⟩
  · exact tail ad had n (le_of_not_gt hn) noMixed

end OMA.R_oeis_a256587_R1_H2_R2
