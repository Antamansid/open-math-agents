import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H2_R3

namespace SidonPacking

theorem repair (M : ℕ) (A : Finset (ZMod M)) :
    ∃ D : Finset (Finset (ZMod M)),
    (∀ T ∈ D, T ⊆ A ∧ ¬ IsSidon (T : Set (ZMod M))) ∧
    (D : Set (Finset (ZMod M))).PairwiseDisjoint id ∧
    ∃ B : Finset (ZMod M), B ⊆ A ∧ IsSidon (B : Set (ZMod M)) ∧
      A.card ≤ B.card + 4 * D.card := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : IsSidon (A : Set (ZMod M))
    · exact ⟨∅,by simp,by simp,A,Finset.Subset.refl _,h,by simp⟩
    unfold IsSidon at h
    push Not at h
    obtain ⟨a,ha,b,hb,c,hc,d,hd,e,hne⟩ := h
    let T : Finset (ZMod M) := {a,b,c,d}
    have ht : T ⊆ A := by
      intro x hx
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have bad : ¬ IsSidon (T : Set (ZMod M)) := by
      intro hs
      have hh := hs a (by simp [T]) b (by simp [T]) c (by simp [T]) d (by simp [T]) e
      tauto
    have hlt : A \ T ⊂ A := by
      refine ⟨Finset.sdiff_subset, fun h => ?_⟩
      exact (Finset.mem_sdiff.mp (h ha)).2 (by simp [T])
    obtain ⟨D,hD,hdis,B,hB,hSid,hcount⟩ := ih _ hlt
    have hsep (U) (hu : U ∈ D) : Disjoint T U := by
      exact Finset.disjoint_left.mpr fun _ ht hu' => (Finset.mem_sdiff.mp ((hD U hu).1 hu')).2 ht
    have hn : T ∉ D := by
      intro hh
      exact Finset.disjoint_left.mp (hsep T hh) (show a ∈ T by simp [T]) (by simp [T])
    refine ⟨insert T D, ?_, ?_, B, hB.trans hlt.1, hSid, ?_⟩
    · intro U hU
      rcases Finset.mem_insert.mp hU with rfl | hu
      · exact ⟨ht,bad⟩
      · exact ⟨(hD _ hu).1.trans hlt.1,(hD _ hu).2⟩
    · intro U hU V hV hne
      rcases Finset.mem_insert.mp hU with rfl | hU <;>
        rcases Finset.mem_insert.mp hV with rfl | hV
      · exact (hne rfl).elim
      · exact hsep _ hV
      · exact (hsep _ hU).symm
      · exact hdis hU hV hne
    · rw [Finset.card_insert_of_notMem hn]
      have ht4 : T.card ≤ 4 := by
        have h1 := Finset.card_insert_le a ({b,c,d} : Finset (ZMod M))
        have h2 := Finset.card_insert_le b ({c,d} : Finset (ZMod M))
        have h3 := Finset.card_insert_le c ({d} : Finset (ZMod M))
        rw [Finset.card_singleton] at h3
        dsimp [T]
        omega
      rw [Finset.card_sdiff_of_subset ht] at hcount
      omega

end SidonPacking

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R3.H1 := SidonPacking.repair
