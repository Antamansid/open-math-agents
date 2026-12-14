import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2
import Mathlib
/-! Along a spanning path, each color outside X first appears immediately
after a vertex of X other than the terminal vertex. -/
open SimpleGraph Finset
open scoped Classical

theorem OMA.solution : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2.H2 := by
  intro V _ _ G n h3 p hp step a u h0 hend X ha hu f color
  let e := Equiv.ofBijective p hp
  let next := fun z : V =>
    if h : (e.symm z).val+1 < n then p ⟨(e.symm z).val+1,h⟩ else a
  let C := (X.erase u).image (fun z => f (next z))
  have aux (i : ℕ) (hi : i < n) (ho : p ⟨i,hi⟩ ∉ X) : f (p ⟨i,hi⟩) ∈ C := by
    induction i with
    | zero => exact (ho (h0.symm ▸ ha)).elim
    | succ i ih =>
      let j : Fin n := ⟨i,by omega⟩
      by_cases hj : p j ∈ X
      · have hne : p j ≠ u := by
          intro h
          have hlast : j = ⟨n-1,by omega⟩ := hp.1 (h.trans hend.symm)
          have := congrArg Fin.val hlast
          dsimp only [j] at this
          omega
        have he : e.symm (p j) = j := e.symm_apply_apply j
        refine mem_image.mpr ⟨p j,mem_erase.mpr ⟨hne,hj⟩,?_⟩
        simp only [next,he,j,dif_pos hi]
      · rw [← color (p j) _ hj ho (step i hi)]
        exact ih (by omega) hj
  have sub : Xᶜ.image f ⊆ C := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨⟨i,hi⟩,rfl⟩ := hp.2 z
    exact aux i hi (mem_compl.mp hz)
  exact lt_of_le_of_lt ((card_le_card sub).trans card_image_le) (card_erase_lt_of_mem hu)
