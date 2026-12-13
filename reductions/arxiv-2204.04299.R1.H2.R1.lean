import OMAReductions.R_arxiv_2204_04299_R1

/-! Separate nearly regular sequences. One full round-robin schedule suffices
for this case: put the larger-degree vertices in pairs of the extra round. -/
namespace OMA.R_arxiv_2204_04299_R1_H2_R1
open OMA.S_arxiv_2204_04299

def H1 : Prop := ∀ n : ℕ, Even n → 2 ≤ n → ∀ d : Fin n → ℕ, IsGraphic d →
  (∀ i j, d i ≤ d j + 1) →
  ∃ G : SimpleGraph (Fin n), IsRealization G d ∧
    ∀ k : ℕ, (∀ v, k ≤ d v) → HasDisjointOneFactors G k

def H2 : Prop := ∀ n : ℕ, Even n → ∀ d : Fin n → ℕ, IsGraphic d →
  (∃ i j, d j + 2 ≤ d i) →
  ∀ k : ℕ, 0 < k → (∀ v, k ≤ d v) → IsGraphic (fun v => d v - k) →
    ∃ G : SimpleGraph (Fin n), IsRealization G d ∧ HasDisjointOneFactors G k

theorem main : H1 → H2 → OMA.R_arxiv_2204_04299_R1.H2 := by
  intro near far n en d dg ex k pos lo sub
  by_cases spread : ∃ i j, d j + 2 ≤ d i
  · exact far n en d dg spread k pos lo sub
  obtain ⟨v,_⟩ := ex
  have two : 2 ≤ n := by have h := Nat.even_iff.mp en;have := v.isLt;omega
  obtain ⟨G,real,fac⟩ := near n en two d dg (by
    intro i j
    exact le_of_not_gt (fun h => spread ⟨i,j,h⟩))
  exact ⟨G,real,fac k lo⟩

end OMA.R_arxiv_2204_04299_R1_H2_R1

