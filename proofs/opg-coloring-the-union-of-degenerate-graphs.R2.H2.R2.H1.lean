import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R2_H2_R2

/-! A partial kernel suffices for the fifth colour. -/
namespace ArcPalette
open Finset SimpleGraph

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d1fb64e0f33717b3a820a0d688469188adb78b8f/reductions/opg-the-borodin-kostochka-conjecture.R1.H2.R1.lean#L24-L78 (via LTS Wiki)
-- Adapted to colour a specified subset.
lemma subset_colour (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 1 ≤ k)
    (B : Finset V) (hdeg : ∀ S : Finset V, S ⊆ B → S.Nonempty → ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ k - 1) :
    ∃ c : V → Fin k, ∀ u ∈ B, ∀ w ∈ B, G.Adj u w → c u ≠ c w := by
  classical
  have hS : ∀ (n : ℕ) (S : Finset V), S.card = n → S ⊆ B →
      ∃ c : V → Fin k, ∀ u ∈ S, ∀ w ∈ S, G.Adj u w → c u ≠ c w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hcard hsub
      by_cases hemp : S = ∅
      · subst hemp
        exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨v₀, hv₀, hv₀_deg⟩ := hdeg S hsub hSne
        let S' : Finset V := S.erase v₀
        have hlt_n : S'.card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hv₀
        obtain ⟨c, hc⟩ := ih S'.card hlt_n S' rfl ((Finset.erase_subset _ _).trans hsub)
        let used : Finset (Fin k) := (S'.filter (G.Adj v₀)).image c
        have hsub_filt : S'.filter (G.Adj v₀) ⊆ S.filter (G.Adj v₀) :=
          Finset.filter_subset_filter _ (Finset.erase_subset v₀ S)
        have hused_lt : used.card < (Finset.univ : Finset (Fin k)).card := by
          have h1 : used.card ≤ (S'.filter (G.Adj v₀)).card := Finset.card_image_le
          have h2 : (S'.filter (G.Adj v₀)).card ≤ (S.filter (G.Adj v₀)).card :=
            Finset.card_le_card hsub_filt
          rw [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨col, _, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
        refine ⟨fun x => if x = v₀ then col else c x, ?_⟩
        intro u hu w hw huw
        dsimp only
        have hne : u ≠ w := G.ne_of_adj huw
        by_cases huv₀ : u = v₀
        · subst u
          have hwv₀ : w ≠ v₀ := hne.symm
          rw [if_pos rfl, if_neg hwv₀]
          intro heq
          apply hcol_not
          refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨?_, huw⟩, heq.symm⟩
          exact Finset.mem_erase.mpr ⟨hwv₀, hw⟩
        · by_cases hwv₀ : w = v₀
          · subst w
            rw [if_neg huv₀, if_pos rfl]
            intro heq
            apply hcol_not
            refine Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨?_, huw.symm⟩, heq⟩
            exact Finset.mem_erase.mpr ⟨huv₀, hu⟩
          · rw [if_neg huv₀, if_neg hwv₀]
            exact hc u (Finset.mem_erase.mpr ⟨huv₀, hu⟩) w (Finset.mem_erase.mpr ⟨hwv₀, hw⟩) huw
  exact hS B.card B rfl (Finset.Subset.refl B)

theorem partial_kernel : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (out : V → Finset V) (r : V → ℕ),
    (∀ v w, G.Adj v w → w ∈ out v ∨ v ∈ out w) →
    (∀ v, (out v).card ≤ 3) →
    (∀ v, ((out v).filter fun w => r v ≤ r w).card ≤ 1) →
    ∀ I : Finset V, (∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w) →
    (∀ v, v ∉ I → (out v).card = 3 → ∃ w ∈ out v, w ∈ I) →
    G.Colorable 5 := by
  intro V _ _ G _ out r cover cap rank I hind hit
  let B := Finset.univ \ I
  have peel (S : Finset V) (hs : S ⊆ B) (hn : S.Nonempty) :
      ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ 4-1 := by
    let a (v : V) := (S.filter fun w => w ∈ out v).card
    let b (v : V) := (S.filter fun w => v ∈ out w).card
    have ha (v) (hv : v ∈ S) : a v ≤ 2 := by
      have hinc : (S.filter fun w => w ∈ out v) ⊆ out v := fun _ h => (mem_filter.mp h).2
      have hb := cap v
      by_cases h : (out v).card = 3
      · obtain ⟨w,hw,hi⟩ := hit v (mem_sdiff.mp (hs hv)).2 h
        have hlt : (S.filter fun w => w ∈ out v) ⊂ out v := by
          refine ⟨hinc, fun hh => ?_⟩
          exact (mem_sdiff.mp (hs (mem_filter.mp (hh hw)).1)).2 hi
        exact Nat.le_of_lt_succ (lt_of_lt_of_eq (card_lt_card hlt) h)
      · exact le_trans (card_le_card hinc) (by omega)
    obtain ⟨x,hx,hmin⟩ := exists_min_image S r hn
    have hx1 : a x ≤ 1 := by
      apply le_trans _ (rank x)
      apply card_le_card
      intro y hy
      obtain ⟨hu,hv⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hv,hmin y hu⟩
    have hsum : ∑ v ∈ S, a v < S.card*2 := by
      have he := Finset.sum_lt_sum (g:=fun _ => 2) ha ⟨x,hx,by omega⟩
      simpa using he
    have eq : ∑ v ∈ S, b v = ∑ v ∈ S, a v := by
      simp only [a,b,card_filter]
      rw [sum_comm]
    have htot : ∑ v ∈ S, (S.filter (G.Adj v)).card ≤ ∑ v ∈ S, (a v + b v) := by
      apply sum_le_sum
      intro v _
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro w hw
      obtain ⟨hu,he⟩ := mem_filter.mp hw
      exact mem_union.mpr ((cover v w he).imp (fun h => mem_filter.mpr ⟨hu,h⟩)
        (fun h => mem_filter.mpr ⟨hu,h⟩))
    rw [sum_add_distrib,eq] at htot
    by_contra! h
    have hl : ∑ _v ∈ S, 4 ≤ ∑ v ∈ S, (S.filter (G.Adj v)).card :=
      sum_le_sum (fun v hv => by have := h v hv;omega)
    simp only [sum_const,smul_eq_mul] at hl
    omega
  obtain ⟨c,hc⟩ := subset_colour V G 4 (by decide) B peel
  let f (v : V) : Fin 5 := if v ∈ I then Fin.last 4 else (c v).castSucc
  refine ⟨Coloring.mk f ?_⟩
  intro u v huv
  by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
  · exact (hind u hu v hv huv).elim
  · simpa only [f,if_pos hu,if_neg hv] using (Fin.castSucc_ne_last (c v)).symm
  · simpa only [f,if_neg hu,if_pos hv] using Fin.castSucc_ne_last (c u)
  · have hh := hc u (by simp [B,hu]) v (by simp [B,hv]) huv
    exact fun h => hh (Fin.castSucc_injective 4 (by simpa only [f,if_neg hu,if_neg hv] using h))

end ArcPalette

theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R2_H2_R2.H1 := ArcPalette.partial_kernel
