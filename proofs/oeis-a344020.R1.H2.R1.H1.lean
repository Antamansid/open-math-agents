import OMAReductions.R_oeis_a344020_R1_H2_R1
import Mathlib
/-!
A sufficient condition for fourth powers of subset products to cover
all nonzero fourth powers. At each step choose two unused indices.
The proportion missed by the new subset products is at most the square
of the previous proportion. The two indices need not be distinct.
-/

namespace FourthCover
open Finset
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

noncomputable def group4 (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  Finset.univ.filter fun z => z ≠ 0 ∧ ∃ x : ZMod p, x^4=z

noncomputable def missing (f : ℕ → ZMod p) (E : Finset ℕ) :=
  group4 p \ E.powerset.image (fun s => (∏ i ∈ s, f i)^4)

lemma one_mem : (1 : ZMod p) ∈ group4 p :=
  mem_filter.mpr ⟨mem_univ _,one_ne_zero,1,one_pow _⟩

lemma quotient {x y : ZMod p} (hx : x ∈ group4 p) (hy : y ≠ 0) :
    x / y^4 ∈ group4 p := by
  obtain ⟨_,hx',a,rfl⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _,div_ne_zero hx' (pow_ne_zero _ hy),a/y,div_pow _ _ _⟩

lemma average (C : Finset (ZMod p)) :
    ∃ z ∈ group4 p, ((C ×ˢ C).filter fun t => t.1 / t.2 = z).card ≤ C.card^2 / (group4 p).card := by
  let G := group4 p
  let q := fun t : ZMod p × ZMod p => t.1/t.2
  let count := fun z => ((C ×ˢ C).filter fun t => q t = z).card
  have pos : 0 < G.card := card_pos.mpr ⟨1,one_mem⟩
  have hh : ∑ z ∈ G, count z ≤ C.card^2 := by
    unfold count
    rw [sum_card_fiberwise_eq_card_filter, sq,← card_product]
    exact card_filter_le _ _
  by_contra! h
  have h1 : ∀ z ∈ G, C.card^2/G.card + 1 ≤ count z := h
  have h2 := (sum_le_sum h1).trans hh
  rw [sum_const,smul_eq_mul,mul_comm] at h2
  have := (Nat.le_div_iff_mul_le pos).mpr h2
  omega

lemma stillMissing (f : ℕ → ZMod p) (E E' : Finset ℕ) (h : E ⊆ E')
    (i : ℕ) (hi : i ∉ E) (hi' : i ∈ E') (hf : f i ≠ 0)
    {x : ZMod p} (hx : x ∈ missing f E') :
    x / (f i)^4 ∈ missing f E := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨quotient hx hf,?_⟩
  intro he
  obtain ⟨s,hs,hh⟩ := mem_image.mp he
  have hs' := mem_powerset.mp hs
  apply hn
  refine mem_image.mpr ⟨insert i s,mem_powerset.mpr (insert_subset hi' (hs'.trans h)),?_⟩
  rw [prod_insert (fun h => hi (hs' h)),mul_pow,hh,mul_div_cancel₀ _ (pow_ne_zero _ hf)]

lemma grow (f : ℕ → ZMod p) (E : Finset ℕ) (i j : ℕ)
    (hi : i ∉ E) (hj : j ∉ E) (hfi : f i ≠ 0) (hfj : f j ≠ 0) :
    let C := missing f E
    (missing f (insert i (insert j E))).card ≤
      ((C ×ˢ C).filter fun t => t.1/t.2 = (f j / f i)^4).card := by
  intro C
  let E' := insert i (insert j E)
  have he : E ⊆ E' := by intro x hx; simp [E',hx]
  apply card_le_card_of_injOn (fun x => (x/f i^4,x/f j^4))
  · intro x hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨stillMissing f E E' he i hi (by simp [E']) hfi hx,
      stillMissing f E E' he j hj (by simp [E']) hfj hx⟩,?_⟩
    have hn : x ≠ 0 := (mem_filter.mp (mem_sdiff.mp hx).1).2.1
    change x / f i^4 / (x / f j^4) = _
    rw [div_pow]
    field_simp
  · intro x hx y hy he
    have hh : x/f i^4=y/f i^4 := congrArg Prod.fst he
    have hh' := congrArg (· * f i^4) hh
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hfi),div_mul_cancel₀ _ (pow_ne_zero _ hfi)] at hh'
    exact hh'


theorem complete : ∀ (p : ℕ) [Fact p.Prime] (f : ℕ → ZMod p) (I : Finset ℕ),
    let G := Finset.univ.filter fun z : ZMod p => z ≠ 0 ∧ ∃ x : ZMod p, x^4=z
    (∃ k : ℕ, (fun c : ℕ => c^2/G.card)^[k] (G.card-1) = 0 ∧
        ∀ E ⊆ I, E.card < 2*k → ∀ z ∈ G, ∃ i ∈ I \ E, ∃ j ∈ I \ E,
          f i ≠ 0 ∧ f j ≠ 0 ∧ (f j / f i)^4 = z) →
    ∀ z ∈ G, ∃ S ⊆ I, (∏ i ∈ S, f i)^4 = z := by
  intro p hp f I G h
  obtain ⟨k,hk,hcover⟩ := h
  let shrink := fun c : ℕ => c^2 / G.card
  have step : ∀ l ≤ k, ∃ E ⊆ I, E.card ≤ 2*l ∧
      (missing f E).card ≤ shrink^[l] (G.card-1) := by
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨∅,empty_subset _,by simp,?_⟩
      have h : missing f ∅ ⊆ G.erase 1 := by
        intro z hz
        obtain ⟨h0,h1⟩ := mem_sdiff.mp hz
        refine mem_erase.mpr ⟨?_,h0⟩
        intro he
        subst z
        exact h1 (mem_image.mpr ⟨∅,by simp,by simp⟩)
      simpa only [card_erase_of_mem (show (1:ZMod p) ∈ G from one_mem),
        Function.iterate_zero_apply] using card_le_card h
    | succ l ih =>
      intro hl
      obtain ⟨E,hE,hc,hmiss⟩ := ih (by omega)
      obtain ⟨z,hz,hbound⟩ := average (missing f E)
      obtain ⟨i,hi,j,hj,hfi,hfj,hz'⟩ := hcover E hE (by omega) z hz
      obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
      refine ⟨insert i (insert j E),insert_subset hi (insert_subset hj hE),?_,?_⟩
      · have := card_insert_le i (insert j E)
        have := card_insert_le j E
        omega
      · rw [Function.iterate_succ_apply']
        apply (grow f E i j hi' hj' hfi hfj).trans
        rw [← hz'] at hbound
        exact hbound.trans (Nat.div_le_div_right (Nat.pow_le_pow_left hmiss _))
  obtain ⟨E,hE,_,hh⟩ := step k le_rfl
  change shrink^[k] (G.card-1)=0 at hk
  rw [hk] at hh
  have hem : missing f E = ∅ := card_eq_zero.mp (by omega)
  intro z hz
  have hh : z ∈ E.powerset.image (fun s => (∏ i ∈ s, f i)^4) := by
    by_contra hn
    have hu : z ∈ missing f E := mem_sdiff.mpr ⟨hz,hn⟩
    rw [hem] at hu
    exact notMem_empty _ hu
  obtain ⟨s,hs,he⟩ := mem_image.mp hh
  exact ⟨s,(mem_powerset.mp hs).trans hE,he⟩

end FourthCover

theorem OMA.solution : OMA.R_oeis_a344020_R1_H2_R1.H1 := FourthCover.complete
