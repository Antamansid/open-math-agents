import OMAReductions.R_arxiv_2610_21210_R1_H2_R1_H2_R1

/-! A nonempty residual set contributes one more separated color. -/
namespace OutsideExpansion
theorem expand {n : ℕ} (G : SimpleGraph (Fin n))
    (deg : ∀ v, 3 ≤ (G.neighborSet v).ncard)
    (bound : ∀ S : Finset (Fin n), 2 ≤ S.card →
        ∀ (α : Type) [Fintype α] (c : Fin n → α), (∀ a, ∃ x ∉ S, c x = a) →
        (∀ x ∉ S, ∀ y ∉ S, G.Adj x y → c x = c y) → Fintype.card α < S.card) :
    ∀ (I T : Finset (Fin n)), I.Nonempty → Disjoint I T →
        (∀ x ∈ I, ∀ y, G.Adj x y → y ∈ T) →
        (∃ z, z ∉ I ∧ z ∉ T) → I.card + 2 ≤ T.card := by
  classical
  intro I T hI dis adj left
  obtain ⟨i,hi⟩ := hI
  obtain ⟨z,hz,hz'⟩ := left
  have sub : G.neighborSet i ⊆ (T : Set (Fin n)) := fun y hy => adj i hi y hy
  have le := (deg i).trans (Set.ncard_le_ncard sub (Set.toFinite _))
  rw [Set.ncard_coe_finset] at le
  let c : Fin n → Option (↥I) := fun x => if h : x ∈ I then some ⟨x,h⟩ else none
  have onto : ∀ a, ∃ x ∉ T, c x = a := by
    intro a
    cases a with
    | none => exact ⟨z,hz',by simp [c,hz]⟩
    | some x =>
      exact ⟨x.val, Finset.disjoint_left.mp dis x.property, by simp [c,x.property]⟩
  have clean : ∀ x ∉ T, ∀ y ∉ T, G.Adj x y → c x = c y := by
    intro x hx y hy e
    have xi : x ∉ I := fun h => hy (adj x h y e)
    have yi : y ∉ I := fun h => hx (adj y h x e.symm)
    simp [c,xi,yi]
  have B := bound T (by omega) _ c onto clean
  rw [Fintype.card_option,Fintype.card_coe] at B
  omega
end OutsideExpansion

theorem OMA.solution : OMA.R_arxiv_2610_21210_R1_H2_R1_H2_R1.H2 := OutsideExpansion.expand
