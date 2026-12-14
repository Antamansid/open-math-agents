import OMAReductions.R_erdos_167_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_erdos_167_R2_H2_R2.H1 := by
  classical
  intro V _ _ G
  let good := fun F : Finset (Sym2 V) => (G.deleteEdges (F : Set (Sym2 V))).CliqueFree 3
  have hall : good Finset.univ := by
    have eq : G.deleteEdges (↑(Finset.univ : Finset (Sym2 V)) : Set (Sym2 V)) = ⊥ := by
      ext a b
      simp
    unfold good
    rw [eq]
    exact SimpleGraph.cliqueFree_bot (by decide)
  obtain ⟨F,hF,hmin⟩ := (Finset.univ.filter good).exists_min_image Finset.card
    ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hall⟩⟩
  have hf := (Finset.mem_filter.mp hF).2
  have least (D) (hD : good D) := hmin D (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hD⟩)
  have ex (e : Sym2 V) (he : e ∈ F) :
      ∃ t, (G.deleteEdges (↑(F.erase e) : Set (Sym2 V))).IsNClique 3 t := by
    by_contra! h
    exact (Finset.card_erase_lt_of_mem he).not_ge (least _ h)
  refine ⟨F,?_,hf,least,?_⟩
  · intro e he
    obtain ⟨t,ht⟩ := ex e he
    by_contra hn
    apply hf t
    refine ⟨?_,ht.card_eq⟩
    intro a ha b hb hab
    obtain ⟨hadj,hmiss⟩ := SimpleGraph.deleteEdges_adj.mp (ht.isClique ha hb hab)
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hadj,fun hh => hmiss (Finset.mem_erase.mpr ⟨?_,hh⟩)⟩
    intro heq
    apply hn
    rw [← heq]
    exact hadj
  · choose! w hw using ex
    exact ⟨w,fun e he => ⟨SimpleGraph.IsNClique.mono (SimpleGraph.deleteEdges_le _)
      (hw e he),hw e he⟩⟩
