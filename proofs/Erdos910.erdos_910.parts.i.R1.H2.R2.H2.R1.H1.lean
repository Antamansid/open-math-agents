import OMAReductions.R_Erdos910_erdos_910_parts_i_R1_H2_R2_H2_R1

/-! The component of p outside B cannot accumulate on the whole
of B without creating too many intermediate connected sets. -/

open Set Cardinal
open scoped Cardinal
open OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos910_erdos_910_parts_i_R1_H2_R2_H2_R1.H1 := by
  intro A inst Y hs p hp B hb hbc hbn hpB
  let W := connectedComponentIn (Y \ B) p
  have hw : W ⊆ Y \ B := connectedComponentIn_subset _ _
  have hpw : p ∈ W := mem_connectedComponentIn ⟨hp, hpB⟩
  have hcw : IsConnected W := ⟨⟨p, hpw⟩, isPreconnected_connectedComponentIn⟩
  have hd : Disjoint B W := disjoint_left.mpr fun _ h h' => (hw h').2 h
  have hnot : ¬ B ⊆ closure W := by
    intro hi
    have hn : W.Nontrivial := by
      by_contra ht
      rw [(Set.not_nontrivial_iff.mp ht).isClosed.closure_eq] at hi
      obtain ⟨b, h⟩ := hbc.nonempty
      exact disjoint_left.mp hd h (hi h)
    have hmany := many_connected_of_disjoint_closure
      (show W ⊆ Y from fun _ h => (hw h).1) hb hcw hn hbc hbn hi hd
    exact (Cardinal.cantor 𝔠).not_ge (hmany.trans hs)
  obtain ⟨b, h, h'⟩ := Set.not_subset.mp hnot
  refine ⟨(closure W)ᶜ, isClosed_closure.isOpen_compl, ⟨b, h', h⟩, ?_⟩
  rintro C hc hcc hpc ⟨x, hxc, hxu⟩
  by_contra hempty
  have sub : C ⊆ Y \ B := fun y hy => ⟨hc hy, fun hby => hempty ⟨y, hy, hby⟩⟩
  exact hxu (subset_closure (hcc.isPreconnected.subset_connectedComponentIn hpc sub hxc))
