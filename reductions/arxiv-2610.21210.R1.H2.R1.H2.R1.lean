import OMAReductions.R_arxiv_2610_21210_R1_H2_R1

/-!
Every partition of the complement of a separator into nonempty classes with no
edges between classes admits distinct adjacent representatives in the separator
even after forbidding any one of its vertices. For a nondominating independent
set, the vertices it misses form an extra class, costing one more representative.
-/
namespace OMA.R_arxiv_2610_21210_R1_H2_R1_H2_R1
open OMA.S_arxiv_2610_21210

private theorem deduce {n : ℕ} (G : SimpleGraph (Fin n)) (h : IsHypohamiltonian G)
    (M : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsHypohamiltonian G →
    ∀ (S : Finset (Fin n)) (v : Fin n), v ∈ S → 2 ≤ S.card →
    ∀ (α : Type) [Fintype α] (c : Fin n → α), (∀ a, ∃ x ∉ S, c x = a) →
      (∀ x ∉ S, ∀ y ∉ S, G.Adj x y → c x = c y) →
      ∃ g : α → Fin n, Function.Injective g ∧
        ∀ a, g a ∈ S ∧ g a ≠ v ∧ ∃ x ∉ S, c x = a ∧ G.Adj x (g a)) : ∀ S : Finset (Fin n), 2 ≤ S.card →
        ∀ (α : Type) [Fintype α] (c : Fin n → α), (∀ a, ∃ x ∉ S, c x = a) →
        (∀ x ∉ S, ∀ y ∉ S, G.Adj x y → c x = c y) → Fintype.card α < S.card := by
  classical
  intro S hs α _ c onto clean
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨g,inj,hit⟩ := M _ G h S v hv hs α c onto clean
  have sub : Finset.univ.image g ⊆ S.erase v := by
    intro y hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_erase.mpr ⟨(hit a).2.1,(hit a).1⟩
  have H := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Finset.card_erase_of_mem hv] at H
  omega

/-- Exit matching for every vertex deletion and every separated coloring. -/
def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsHypohamiltonian G →
    ∀ (S : Finset (Fin n)) (v : Fin n), v ∈ S → 2 ≤ S.card →
    ∀ (α : Type) [Fintype α] (c : Fin n → α), (∀ a, ∃ x ∉ S, c x = a) →
      (∀ x ∉ S, ∀ y ∉ S, G.Adj x y → c x = c y) →
      ∃ g : α → Fin n, Function.Injective g ∧
        ∀ a, g a ∈ S ∧ g a ≠ v ∧ ∃ x ∉ S, c x = a ∧ G.Adj x (g a)

/-- The extra unit of expansion for nondominating independent sets. -/
def H2 : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)), (∀ v, 3 ≤ (G.neighborSet v).ncard) →
    (∀ S : Finset (Fin n), 2 ≤ S.card →
        ∀ (α : Type) [Fintype α] (c : Fin n → α), (∀ a, ∃ x ∉ S, c x = a) →
        (∀ x ∉ S, ∀ y ∉ S, G.Adj x y → c x = c y) → Fintype.card α < S.card) →
    ∀ (I T : Finset (Fin n)), I.Nonempty → Disjoint I T →
        (∀ x ∈ I, ∀ y, G.Adj x y → y ∈ T) →
        (∃ z, z ∉ I ∧ z ∉ T) → I.card + 2 ≤ T.card

/-- Remaining noncubic candidates with both separator bounds. -/
def H3 : Prop :=
  ∀ n : ℕ, 11 ≤ n → n < 34 →
    ¬ ∃ G : SimpleGraph (Fin n), IsPlanar G ∧ IsHypohamiltonian G ∧
      (∃ v : Fin n, 4 ≤ (G.neighborSet v).ncard) ∧
      (∀ v : Fin n, 3 ≤ (G.neighborSet v).ncard) ∧
      (∀ v : Fin n, 2 * ((G.neighborSet v).ncard + 1) ≤ n - 1) ∧
      (∀ I : Finset (Fin n), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → 2 * I.card ≤ n - 1) ∧
      (∀ a b c : Fin n, (G.neighborSet b).ncard = 3 → G.Adj a b → G.Adj b c → ¬ G.Adj a c) ∧
      (∀ u w : Fin n, (G.induce {x | x ≠ u ∧ x ≠ w}).Connected) ∧
      (∀ S : Finset (Fin n), 2 ≤ S.card →
        ∀ (α : Type) [Fintype α] (c : Fin n → α), (∀ a, ∃ x ∉ S, c x = a) →
        (∀ x ∉ S, ∀ y ∉ S, G.Adj x y → c x = c y) → Fintype.card α < S.card) ∧
      (∀ (I T : Finset (Fin n)), I.Nonempty → Disjoint I T →
        (∀ x ∈ I, ∀ y, G.Adj x y → y ∈ T) →
        (∃ z, z ∉ I ∧ z ∉ T) → I.card + 2 ≤ T.card)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2610_21210_R1_H2_R1.H2 := by
  intro matching expand exclude n lo hi
  rintro ⟨G,planar,hyp,noncubic,deg,up,indep,trim,conn⟩
  have B := deduce G hyp matching
  exact exclude n lo hi ⟨G,planar,hyp,noncubic,deg,up,indep,trim,conn,B,expand G deg B⟩

end OMA.R_arxiv_2610_21210_R1_H2_R1_H2_R1
