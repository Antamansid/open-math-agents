import OMAReductions.R_Green69_green_69_R1_H2_R2
import Mathlib

/-! Induced cut expansion for pairs on lines containing a third point. -/
namespace RichPairCuts
open Finset
open scoped Classical
noncomputable section

abbrev Pt := ℝ × ℝ

def rel (U : Finset Pt) (x y : Pt) :=
  x ≠ y ∧ ∃ z ∈ U, z ≠ x ∧ z ≠ y ∧ z ∈ line[ℝ,x,y]

def edges (U X Y : Finset Pt) := (X ×ˢ Y).filter (fun p => rel U p.1 p.2)

lemma symm {U : Finset Pt} {x y : Pt} (h : rel U x y) : rel U y x := by
  obtain ⟨hne,z,hz,hx,hy,hl⟩ := h
  exact ⟨hne.symm,z,hz,hy,hx,by
    rw [affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ x y)
      (left_mem_affineSpan_pair ℝ x y) hne.symm]
    exact hl⟩

lemma swap_le (U X Y : Finset Pt) : (edges U Y X).card ≤ (edges U X Y).card := by
  apply card_le_card_of_injOn Prod.swap _ Prod.swap_injective.injOn
  rintro ⟨x,y⟩ h
  obtain ⟨ha,hb⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp ha).2,(mem_product.mp ha).1⟩,symm hb⟩

lemma lost {U X Y : Finset Pt} (hu : U = X ∪ Y) :
    (edges U X X).card ≤ (edges X X X).card + (edges U X Y).card := by
  let L := edges U X X \ edges X X X
  have data (p : Pt × Pt) (hp : p ∈ L) :
      p.1 ∈ X ∧ p.2 ∈ X ∧ p.1 ≠ p.2 ∧ ¬ rel X p.1 p.2 ∧
      ∃ z ∈ Y, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ,p.1,p.2] := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    obtain ⟨hxy,hne,z,hz,hx,hy,hl⟩ := mem_filter.mp ha
    obtain ⟨hx',hy'⟩ := mem_product.mp hxy
    have hn : ¬ rel X p.1 p.2 := fun h => hb (mem_filter.mpr ⟨hxy,h⟩)
    refine ⟨hx',hy',hne,hn,z,?_,hx,hy,hl⟩
    rw [hu] at hz
    exact (mem_union.mp hz).resolve_left (fun h => hn ⟨hne,z,h,hx,hy,hl⟩)
  have ex (p) (hp : p ∈ L) := (data p hp).2.2.2.2
  choose! z hz using ex
  have ha (p) (hp : p ∈ L) : line[ℝ,p.1,z p] = line[ℝ,p.1,p.2] :=
    affineSpan_pair_eq_of_right_mem_of_ne (hz p hp).2.2.2 (hz p hp).2.1
  have hL : L.card ≤ (edges U X Y).card := by
    apply card_le_card_of_injOn (fun p => (p.1,z p))
    · intro p hp
      obtain ⟨hx,hy,hne,_⟩ := data p hp
      obtain ⟨h1,h2,h3,_⟩ := hz p hp
      have hy' : p.2 ∈ U := by rw [hu]; exact mem_union_left _ hy
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,h1⟩,h2.symm,p.2,hy',hne.symm,h3.symm,
        by rw [ha p hp]; exact right_mem_affineSpan_pair _ _ _⟩
    · intro p hp q hq he
      obtain ⟨hx,hz'⟩ := Prod.mk.inj he
      apply Prod.ext hx
      by_contra hn
      obtain ⟨_,_,hne,hb,_⟩ := data p hp
      obtain ⟨_,hy,he',_⟩ := data q hq
      apply hb
      refine ⟨hne,q.2,hy,hx.symm ▸ he'.symm,Ne.symm hn,?_⟩
      rw [← ha p hp,hx,hz',ha q hq]
      exact right_mem_affineSpan_pair _ _ _
  have sub : edges U X X ⊆ edges X X X ∪ L := by
    intro p hp
    by_cases h : p ∈ edges X X X
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hL _))

lemma split_bound {U X Y : Finset Pt} (h : U = X ∪ Y) :
    (edges U U U).card ≤ (edges X X X).card + (edges Y Y Y).card +
      4 * (edges U X Y).card := by
  have sub : edges U U U ⊆
      (edges U X X ∪ edges U Y Y) ∪ (edges U X Y ∪ edges U Y X) := by
    intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨a,b⟩ := mem_product.mp hm
    rw [h] at a b
    simp only [mem_union,edges,mem_filter,mem_product]
    rcases mem_union.mp a with a|a <;> rcases mem_union.mp b with b|b <;> tauto
  have hh := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have hx := lost h
  have hy := lost (show U = Y ∪ X by rw [h,union_comm])
  have hs := swap_le U X Y
  omega

theorem tradeoff (δ η : ℝ) (hd : 0 < η) (A : Finset Pt)
    (h : δ * (A.card : ℝ)^2 ≤ (edges A A A).card) :
    ∃ U ⊆ A, (δ-2*η) * A.card ≤ U.card ∧
      ∀ B ⊆ U, η * (B.card : ℝ) * ((U \ B).card : ℝ) ≤
        (edges U B (U \ B)).card := by
  let score := fun S : Finset Pt => ((edges S S S).card : ℝ) - 2*η * (S.card : ℝ)^2
  let avg := fun S : Finset Pt => score S / S.card
  have law (S) : score S = avg S * S.card := by
    by_cases h0 : S.card = 0
    · have hS := card_eq_zero.mp h0
      subst S
      simp [score,edges]
    · exact (div_mul_cancel₀ _ (show (S.card:ℝ) ≠ 0 by exact_mod_cast h0)).symm
  obtain ⟨U,hu,hmax⟩ := A.powerset.exists_max_image avg
    ⟨A,mem_powerset.mpr (Subset.refl _)⟩
  have ha := hmax A (mem_powerset.mpr (Subset.refl _))
  have hs : ((edges U U U).card : ℝ) ≤ (U.card : ℝ)^2 := by
    exact_mod_cast (show (edges U U U).card ≤ U.card ^ 2 by
      unfold edges
      apply le_trans (card_filter_le _ _)
      rw [card_product, sq])
  refine ⟨U,mem_powerset.mp hu,?_,?_⟩
  · have h1 : (δ-2*η) * A.card ≤ avg A := by
      by_cases h0 : A.card = 0
      · simp [avg,h0]
      · have hp : (0:ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero h0
        apply (le_div_iff₀ hp).mpr
        unfold score
        nlinarith only [h]
    have h2 : avg U ≤ U.card := by
      by_cases h0 : U.card = 0
      · simp [avg,h0]
      · have hp : (0:ℝ) < U.card := by exact_mod_cast Nat.pos_of_ne_zero h0
        apply (div_le_iff₀ hp).mpr
        unfold score
        nlinarith only [hs,mul_nonneg hd.le (sq_nonneg (U.card : ℝ))]
    exact h1.trans (ha.trans h2)
  · intro X hx
    let Y := U \ X
    have hu' := mem_powerset.mp hu
    have h1 := hmax X (mem_powerset.mpr (hx.trans hu'))
    have h2 := hmax Y (mem_powerset.mpr ((sdiff_subset : Y ⊆ U).trans hu'))
    have he : U = X ∪ Y := (union_sdiff_of_subset hx).symm
    have hc : (U.card : ℝ) = (Y.card : ℝ) + X.card := by
      exact_mod_cast (card_sdiff_add_card_eq_card hx).symm
    have hs' : ((edges U U U).card : ℝ) ≤
        (edges X X X).card + (edges Y Y Y).card + 4 * (edges U X Y).card := by
      exact_mod_cast split_bound he
    have hsum : score X + score Y ≤ score U := by
      rw [law X, law Y, law U, hc, mul_add, add_comm (avg U * _)]
      exact add_le_add (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg X.card))
        (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg Y.card))
    unfold score at hsum
    rw [hc] at hsum
    change η * (X.card : ℝ) * Y.card ≤ (edges U X Y).card
    nlinarith only [hsum,hs']

theorem extract (δ : ℝ) (hd : 0 < δ) (A : Finset Pt)
    (h : δ * (A.card : ℝ)^2 ≤ (edges A A A).card) :
    ∃ U ⊆ A, (δ/2) * A.card ≤ U.card ∧
      ∀ B ⊆ U, (δ/4) * (B.card : ℝ) * ((U \ B).card : ℝ) ≤
        (edges U B (U \ B)).card := by
  simpa only [show δ-2*(δ/4) = δ/2 by ring] using tradeoff δ (δ/4) (by positivity) A h

end
end RichPairCuts

theorem OMA.solution : OMA.R_Green69_green_69_R1_H2_R2.H1 := by
  classical
  intro δ hd A ha
  have he : Green69.numPairsWithThird A = (RichPairCuts.edges A A A).card := by
    unfold Green69.numPairsWithThird RichPairCuts.edges
    congr 2
  rw [he] at ha
  obtain ⟨U,hu,hc,h⟩ := RichPairCuts.extract δ hd A ha
  refine ⟨U,hu,hc,?_⟩
  intro B hb
  exact (h B hb).trans (Nat.cast_le.mpr (Finset.card_le_card (fun p hp => Finset.mem_filter.mpr (Finset.mem_filter.mp hp))))
