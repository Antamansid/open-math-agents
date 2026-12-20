import OMAReductions.R_arxiv_2502_10147_R1_H3_R1
/-! Pick a smallest reachability set within the cone of the specified start.
Adapted to a given start from the sink-component proof below.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9811475aebb6c9fd5feca5ca3515844e1ac8ab0/reductions/opg-directed-cycle-of-length-twice-the-minimum-outdegree.R3.lean#L3425-L3441 (via LTS Wiki)
open Relation Finset

theorem OMA.solution : OMA.R_arxiv_2502_10147_R1_H3_R1.H1 := by
  classical
  intro n R x
  let reach (a : Fin n) := univ.filter (ReflTransGen R a)
  have mem (a b : Fin n) : b ∈ reach a ↔ ReflTransGen R a b := by simp [reach]
  obtain ⟨t,xt,hmin⟩ := Finset.exists_min_image (reach x) (fun u => (reach u).card)
    ⟨x,(mem x x).mpr .refl⟩
  have ht := (mem x t).mp xt
  refine ⟨t,ht,?_⟩
  intro u hu
  have sub : reach u ⊆ reach t := fun v hv =>
    (mem t v).mpr (hu.trans ((mem u v).mp hv))
  have eq := Finset.eq_of_subset_of_card_le sub (hmin u ((mem x u).mpr (ht.trans hu)))
  exact (mem u t).mp (eq.symm ▸ ((mem t t).mpr .refl) : t ∈ reach u)
