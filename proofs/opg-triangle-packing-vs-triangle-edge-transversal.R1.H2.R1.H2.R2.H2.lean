import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1_H2_R2

/-! With at most two triangles per edge, a triangle has at most three conflicts. -/
namespace BookBound
open Finset

theorem count : ∀ (V : Type) [DecidableEq V] (A : Finset (Finset V)),
    (∀ x ∈ A, x.card = 3) →
    (∀ u v : V, u ≠ v → (A.filter (fun t => u ∈ t ∧ v ∈ t)).card ≤ 2) →
    ∀ x ∈ A, (A.filter (fun y => x ≠ y ∧ 1 < (x ∩ y).card)).card ≤ 3 := by
  intro V _ A three thin x hx
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp (three x hx)
  let L := fun u v => (A.filter fun t => u ∈ t ∧ v ∈ t).erase x
  have one (u v : V) (ne : u ≠ v) (hu : u ∈ x) (hv : v ∈ x) : (L u v).card ≤ 1 := by
    have H := card_erase_lt_of_mem (mem_filter.mpr ⟨hx,show u ∈ x ∧ v ∈ x from ⟨hu,hv⟩⟩ :
      x ∈ A.filter (fun t => u ∈ t ∧ v ∈ t))
    exact Nat.le_of_lt_succ (H.trans_le (thin u v ne))
  have sub : A.filter (fun y => x ≠ y ∧ 1 < (x ∩ y).card) ⊆ L a b ∪ L a c ∪ L b c := by
    intro y hy
    obtain ⟨ya,ne,h⟩ := mem_filter.mp hy
    obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp h
    obtain ⟨ux,uy⟩ := mem_inter.mp hu
    obtain ⟨vx,vy⟩ := mem_inter.mp hv
    have pair (i j : V) (hi : i ∈ y) (hj : j ∈ y) : y ∈ L i j :=
      mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨ya,hi,hj⟩⟩
    rw [mem_union,mem_union]
    simp only [e,mem_insert,mem_singleton] at ux vx
    rcases ux with rfl|rfl|rfl <;> rcases vx with rfl|rfl|rfl <;>
      first | contradiction | exact Or.inl (Or.inl (pair _ _ uy vy)) |
        exact Or.inl (Or.inl (pair _ _ vy uy)) | exact Or.inl (Or.inr (pair _ _ uy vy)) |
        exact Or.inl (Or.inr (pair _ _ vy uy)) | exact Or.inr (pair _ _ uy vy) |
        exact Or.inr (pair _ _ vy uy)
  have aa : a ∈ x := by simp [e]
  have bb : b ∈ x := by simp [e]
  have cc : c ∈ x := by simp [e]
  apply (card_le_card sub).trans
  have h1 := card_union_le (L a b) (L a c)
  have h2 := card_union_le (L a b ∪ L a c) (L b c)
  have := one a b ab aa bb
  have := one a c ac aa cc
  have := one b c bc bb cc
  omega
end BookBound

theorem OMA.solution : OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1_H2_R2.H2 := BookBound.count
