import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R3_H2_R2
import Mathlib

/-! Hit all remaining monochromatic sets and use a consistency potential
on the surviving edges. -/
open Finset
open scoped Classical

-- Credit: @Saschadss
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/31c15170ceedf86885d254e4f69cc46125a76990/reductions/Erdos1029.erdos_1029.R2.lean#L52-L70 (via LTS Wiki)
lemma exists_hitting_set {α : Type*} (bad : Finset (Finset α))
    (hne : ∀ S ∈ bad, S.Nonempty) :
    ∃ hit : Finset α, hit.card ≤ bad.card ∧ ∀ S ∈ bad, ∃ v ∈ hit, v ∈ S := by
  induction bad using Finset.induction_on with
  | empty =>
    exact ⟨∅, le_rfl, by simp⟩
  | @insert S bad hS ih =>
    obtain ⟨hit, hcard, hhit⟩ := ih (fun T hT => hne T (Finset.mem_insert_of_mem hT))
    obtain ⟨v, hv⟩ := hne S (Finset.mem_insert_self S bad)
    refine ⟨insert v hit, ?_, ?_⟩
    · calc
        (insert v hit).card ≤ hit.card + 1 := Finset.card_insert_le v hit
        _ ≤ bad.card + 1 := Nat.add_le_add_right hcard 1
        _ = (insert S bad).card := (Finset.card_insert_of_notMem hS).symm
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hTbad
      · exact ⟨v, Finset.mem_insert_self v hit, hv⟩
      · obtain ⟨w, hw_hit, hw_T⟩ := hhit T hTbad
        exact ⟨w, Finset.mem_insert_of_mem hw_hit, hw_T⟩

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R3_H2_R2.H3 := by
  intro m n k hn hk D hD hbad E
  let bad := ((univ : Finset (Fin m)).powersetCard k).filter (fun S =>
    ∃ c : Bool, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y = c)
  have he (S) (hs : S ∈ bad) : S.Nonempty := by
    have hc := (mem_powersetCard.mp (mem_filter.mp hs).1).2
    exact card_pos.mp (by omega)
  obtain ⟨hit,hl,hh⟩ := exists_hitting_set bad he
  let keep := (univ : Finset (Fin m)) \ hit
  have hc : n ≤ keep.card := by
    change bad.card ≤ m-n at hbad
    have h : keep.card = m-hit.card := by
      unfold keep
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
    omega
  let e : Fin n ↪ Fin m := (Fin.castLEEmb hc).trans
    ((keep.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _))
  have he' (x : Fin n) : e x ∈ keep := (keep.equivFin.symm (Fin.castLEEmb hc x)).property
  have good (S : Finset (Fin n)) (hs : S.card = k) (c : Bool)
      (hm : ∀ x ∈ S, ∀ y ∈ S, x < y → D (e x) (e y) = c) : False := by
    have hb : S.image e ∈ bad := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        (card_image_of_injective _ e.injective).trans hs⟩, c, ?_⟩
      intro i hi j hj hij
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      rcases lt_or_gt_of_ne (show x ≠ y from fun h => hij (congrArg e h)) with h|h
      · exact hm x hx y hy h
      · rw [hD]
        exact hm y hy x hx h
    obtain ⟨v,hv,hw⟩ := hh _ hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    exact (mem_sdiff.mp (he' x)).2 hv
  let A := E.filter (fun z => D (e z.1) (e z.2) = true)
  let Φ := fun R B : Finset (Fin n × Fin n) =>
    if R ⊆ A ∧ B ⊆ E \ A then (0 : ℝ) else 1
  refine ⟨Φ,by simp [Φ],?_,?_⟩
  · intro R B hr hb _ hn'
    obtain ⟨z,hz,hz'⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨union_subset hr hb,hn'⟩)
    refine ⟨z,mem_sdiff.mpr ⟨hz,hz'⟩,?_⟩
    by_cases h : R ⊆ A ∧ B ⊆ E \ A
    · by_cases ha : z ∈ A
      · apply le_trans (min_le_left _ _)
        unfold Φ
        rw [if_pos h, if_pos ⟨insert_subset ha h.1, h.2⟩]
      · apply le_trans (min_le_right _ _)
        unfold Φ
        rw [if_pos h, if_pos ⟨h.1, insert_subset (mem_sdiff.mpr ⟨hz,ha⟩) h.2⟩]
    · apply le_trans (min_le_left _ _)
      unfold Φ
      rw [if_neg h]
      split <;> norm_num
  · intro R _ S hs hm
    unfold Φ
    split
    · rename_i h
      exfalso
      rcases hm with hr|hb
      · exact good S hs true (fun i hi j hj hlt =>
          (mem_filter.mp (h.1 (hr i hi j hj hlt))).2)
      · apply good S hs false
        intro i hi j hj hlt
        have hx := mem_sdiff.mp (h.2 (hb i hi j hj hlt))
        exact Bool.eq_false_iff.mpr (fun heq => hx.2 (mem_filter.mpr ⟨hx.1,heq⟩))
    · exact le_rfl
