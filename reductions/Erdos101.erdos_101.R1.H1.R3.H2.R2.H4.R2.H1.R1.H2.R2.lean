import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1
import Mathlib

/-! Ordered extraction. A common pattern of four nonadjacent rank
blocks in the projection contains a quadratic family of transversal
lines with one fixed block marked in W. Only curve capture on such a
family is left to prove. -/
namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H2_R2
open EuclideanGeometry MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℕ, 0 < M ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ S W : Finset ℝ², M ≤ S.card → W ⊆ S → η * S.card ≤ W.card →
    (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ (t : ℝ), (∀ x ∈ S, ∀ y ∈ S, x 0+t*x 1=y 0+t*y 1 → x=y) →
      let b := fun p : ℝ² => (S.filter fun x => x 0+t*x 1 < p 0+t*p 1).card / (S.card/M+1)
      ∃ B : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ)^2 < B.card ∧
        ∃ J : Finset ℕ, J.card=4 ∧ (∀ i ∈ J, ∀ j ∈ J, i<j → i+1<j) ∧
          ∃ k ∈ J, ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (S.filter (fun p => p ∈ L)).image b = J ∧ ∃ x ∈ W, x ∈ L ∧ b x=k

def H2 : Prop :=
  ∀ M : ℕ, 0 < M → ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (t : ℝ), (∀ x ∈ S, ∀ y ∈ S, x 0+t*x 1=y 0+t*y 1 → x=y) →
      let b := fun p : ℝ² => (S.filter fun x => x 0+t*x 1 < p 0+t*p 1).card / (S.card/M+1)
      ∀ B : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ)^2 < B.card →
        ∀ J : Finset ℕ, J.card=4 → (∀ i ∈ J, ∀ j ∈ J, i<j → i+1<j) →
          ∀ k ∈ J, (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (S.filter (fun p => p ∈ L)).image b = J ∧ ∃ x ∈ W, x ∈ L ∧ b x=k) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1.H2 := by
  intro extract capture η hη _
  obtain ⟨M,hm,δ,hδ,ext⟩ := extract η hη
  obtain ⟨d,c,hc,N,res⟩ := capture M hm δ hδ
  refine ⟨d,c,hc,max M N,?_⟩
  intro S W hN hWS nc hw _ q1 q2 q3 _ _ _ _ _ deg
  dsimp only
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ A0 _ _ t ht
  obtain ⟨B,hB,J,size,sep,k,hk,e⟩ := ext S W (le_of_max_le_left hN) hWS hw deg t ht
  exact res S W (le_of_max_le_right hN) hWS nc t ht B hB J size sep k hk e

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H1_R1_H2_R2

