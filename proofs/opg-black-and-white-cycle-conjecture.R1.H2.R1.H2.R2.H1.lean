import OMAReductions.R_opg_black_and_white_cycle_conjecture_R1_H2_R1_H2_R2
import Mathlib
open OMA.S_opg_black_and_white_cycle_conjecture
open Finset

section
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c4f4b40419604e2febe43a4b5c9c5afc776927d/reductions/opg-black-and-white-cycle-conjecture.R1.H2.R1.lean#L18-L28 (via LTS Wiki)
private lemma degIn_eq_sum {V E : Type*} [DecidableEq V]
    (src tgt : E → V) (C : Finset E) (v : V) :
    degIn src tgt C v =
      ∑ e ∈ C, ((if src e = v then 1 else 0) + (if tgt e = v then 1 else 0)) := by
  simp only [degIn, Finset.sum_add_distrib, Finset.card_filter]

private lemma degIn_disjoint_union {V E : Type*} [DecidableEq V] [DecidableEq E]
    (src tgt : E → V) {A B : Finset E} (h : Disjoint A B) (v : V) :
    degIn src tgt (A ∪ B) v = degIn src tgt A v + degIn src tgt B v := by
  simp [degIn_eq_sum, Finset.sum_union h]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c4f4b40419604e2febe43a4b5c9c5afc776927d/reductions/opg-black-and-white-cycle-conjecture.R1.H2.R1.lean#L87-L88 (via LTS Wiki)
variable {V E : Type*} [DecidableEq V] [DecidableEq E]
variable (s t : E → V)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c4f4b40419604e2febe43a4b5c9c5afc776927d/reductions/opg-black-and-white-cycle-conjecture.R1.H2.R1.lean#L103-L114 (via LTS Wiki)
private theorem degree_partition {A T : Finset E} (v : V) :
    degIn s t (A \ T) v + degIn s t (A ∩ T) v = degIn s t A v := by
  have h : Disjoint (A \ T) (A ∩ T) := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_inter.mp he').2
  rw [← degIn_disjoint_union s t h]
  congr 1
  ext e
  simp
  tauto


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c4f4b40419604e2febe43a4b5c9c5afc776927d/reductions/opg-black-and-white-cycle-conjecture.R1.H2.R1.lean#L139-L152 (via LTS Wiki)
private theorem cut_parity_erase_balanced {D : Finset E} {S : Finset V} {e : E}
    (he : s e ∈ S ↔ t e ∈ S) :
    ((D.erase e).filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card = (D.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)).card := by
  congr 1
  ext f
  by_cases h : f = e
  · subst f
    have htest : (decide (s e ∈ S) != decide (t e ∈ S)) = false := by
      by_cases hs : s e ∈ S
      · simp [hs, he.mp hs]
      · have ht : t e ∉ S := fun h => hs (he.mpr h)
        simp [hs,ht]
    simp only [Finset.mem_filter, htest, Bool.false_eq_true, and_false]
  · simp [h]

end

theorem OMA.solution : OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1_H2_R2.H1 := by
  intro V E _ _ _ _ s t P hP A B ha hc hb he hne
  let W := (A \ B) ∪ (B \ A)
  refine ⟨W,?_,?_,?_⟩
  · by_contra hn
    apply hne
    ext e
    by_cases h : e ∈ A <;> by_cases k : e ∈ B <;> simp [h,k]
    · exact hn ⟨e,mem_union_left _ (mem_sdiff.mpr ⟨h,k⟩)⟩
    · exact hn ⟨e,mem_union_right _ (mem_sdiff.mpr ⟨k,h⟩)⟩
  · intro v
    have d : Disjoint (A \ B) (B \ A) := by
      exact disjoint_left.mpr fun e h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
    unfold W
    rw [degIn_disjoint_union s t d]
    have h1 := degree_partition s t (A := A) (T := B) v
    have h2 := degree_partition s t (A := B) (T := A) v
    rw [inter_comm B A] at h2
    obtain ⟨i,hi⟩ := ha v
    obtain ⟨j,hj⟩ := hb v
    exact ⟨i+j-degIn s t (A ∩ B) v,by omega⟩
  · intro e h
    apply (hP _).mpr
    rcases mem_union.mp h with h|h
    · obtain ⟨hA,hB⟩ := mem_sdiff.mp h
      refine ⟨B,fun x hx => mem_erase.mpr ⟨fun h => hB (h ▸ hx),mem_univ _⟩,hb,?_⟩
      intro S hs
      have hh := (he S).mpr hs
      rw [cut_parity_erase_balanced s t (hh e hA)]
      exact hc S hh
    · obtain ⟨hB,hA⟩ := mem_sdiff.mp h
      refine ⟨A,fun x hx => mem_erase.mpr ⟨fun h => hA (h ▸ hx),mem_univ _⟩,ha,?_⟩
      intro S hs
      rw [cut_parity_erase_balanced s t ((he S).mp hs e hB)]
      exact hc S hs

