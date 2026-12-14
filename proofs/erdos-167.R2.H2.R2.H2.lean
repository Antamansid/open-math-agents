import OMAReductions.R_erdos_167_R2_H2_R2
import Mathlib

namespace WitnessConflict
open Finset

variable {ι : Type} [DecidableEq ι] (R : ι → ι → Prop) [DecidableRel R]

def closed (S : Finset ι) (x : ι) := S.filter (R x)

theorem caro (refl : ∀ i, R i i) (symm : ∀ i j, R i j → R j i) (S : Finset ι) :
    ∃ U ⊆ S, (∀ a ∈ U, ∀ b ∈ U, a ≠ b → ¬ R a b) ∧
      (∑ e ∈ S, (1:ℚ)/(closed R S e).card) ≤ (U.card : ℚ) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · subst S
      exact ⟨∅,by simp⟩
    obtain ⟨x,hx,hmin⟩ := S.exists_min_image (fun x => (closed R S x).card) h
    let D := closed R S x
    have hd : D ⊆ S := filter_subset _ _
    have hxd : x ∈ D := mem_filter.mpr ⟨hx,refl x⟩
    have hne : 0 < (D.card : ℚ) := by exact_mod_cast card_pos.mpr ⟨x,hxd⟩
    obtain ⟨U,hu,hfree,hub⟩ := ih (S \ D) (sdiff_ssubset hd ⟨x,hxd⟩)
    have hsep (b : ι) (hb : b ∈ U) : ¬ R x b := by
      obtain ⟨hbs,hbd⟩ := mem_sdiff.mp (hu hb)
      exact fun he => hbd (mem_filter.mpr ⟨hbs,he⟩)
    have hxu : x ∉ U := fun hi => hsep _ hi (refl _)
    refine ⟨insert x U,insert_subset hx (hu.trans sdiff_subset),?_,?_⟩
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | hau <;> rcases mem_insert.mp hb with rfl | hbu
      · contradiction
      · exact hsep _ hbu
      · exact fun h => hsep _ hau (symm _ _ h)
      · exact hfree _ hau _ hbu hab
    · rw [← sum_sdiff hd,card_insert_of_notMem hxu,Nat.cast_add,Nat.cast_one]
      apply add_le_add
      · refine le_trans (sum_le_sum ?_) hub
        intro y hy
        have hcy : y ∈ closed R (S \ D) y := mem_filter.mpr ⟨hy,refl _⟩
        have hle : closed R (S \ D) y ⊆ closed R S y :=
          filter_subset_filter _ sdiff_subset
        exact one_div_le_one_div_of_le
          (by exact_mod_cast card_pos.mpr ⟨y,hcy⟩) (by exact_mod_cast card_le_card hle)
      · calc
          _ ≤ ∑ _ ∈ D, (1:ℚ)/D.card := by
            apply sum_le_sum
            intro y hy
            exact one_div_le_one_div_of_le hne (by exact_mod_cast hmin y (hd hy))
          _ = 1 := by rw [sum_const,nsmul_eq_mul]; exact mul_one_div_cancel hne.ne'

end WitnessConflict

namespace WitnessConflict
open Finset

theorem alternative {ι V : Type} [DecidableEq ι] [DecidableEq V]
    (F : Finset ι) (w : ι → Finset V) (hw : ∀ i ∈ F, (w i).card = 3) :
    (∃ U ⊆ F, F.card ≤ 2*U.card ∧
      ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (w a ∩ w b).card ≤ 1) ∨
      ((∀ b : ι → Bool, ∃ e ∈ F, ∃ f ∈ F, e ≠ f ∧ b e = b f ∧
          2 ≤ (w e ∩ w f).card) ∧
        (2 : ℚ) * (∑ e ∈ F, (1 : ℚ) /
          (F.filter (fun f => 2 ≤ (w e ∩ w f).card)).card) < F.card) := by
  classical
  by_cases h : ∃ U ⊆ F, F.card ≤ 2*U.card ∧
      ∀ a ∈ U, ∀ b ∈ U, a ≠ b → (w a ∩ w b).card ≤ 1
  · exact Or.inl h
  right
  constructor
  · intro b
    by_contra! hbad
    have hh := card_filter_add_card_filter_not (s := F) (fun x => b x = true)
    by_cases hlarge : F.card ≤ 2*(F.filter (fun x => b x = true)).card
    · refine h ⟨_,filter_subset _ _,hlarge,?_⟩
      intro i hi j hj hij
      obtain ⟨hi,hbi⟩ := mem_filter.mp hi
      obtain ⟨hj,hbj⟩ := mem_filter.mp hj
      exact Nat.le_of_lt_succ (hbad i hi j hj hij (hbi.trans hbj.symm))
    · refine h ⟨F.filter (fun x => ¬ b x = true),filter_subset _ _,by omega,?_⟩
      intro i hi j hj hij
      obtain ⟨hi,hbi⟩ := mem_filter.mp hi
      obtain ⟨hj,hbj⟩ := mem_filter.mp hj
      have he : b i = b j := by cases h1 : b i <;> cases h2 : b j <;> simp_all
      exact Nat.le_of_lt_succ (hbad i hi j hj hij he)
  · let R := fun i j => i = j ∨ 2 ≤ (w i ∩ w j).card
    have hr (i j) (hij : R i j) : R j i := by
      unfold R at *
      rw [inter_comm,eq_comm]
      exact hij
    obtain ⟨U,hu,hfree,hub⟩ := caro R (fun i => Or.inl rfl) hr F
    have hlt : 2*U.card < F.card := by
      by_contra! hge
      refine h ⟨U,hu,hge,?_⟩
      intro i hi j hj hij
      exact Nat.le_of_lt_succ (lt_of_not_ge (fun hh => hfree i hi j hj hij (Or.inr hh)))
    have eq (i) (hi : i ∈ F) : closed R F i =
        F.filter (fun j => 2 ≤ (w i ∩ w j).card) := by
      apply filter_congr
      intro j _
      refine ⟨?_,Or.inr⟩
      rintro (rfl | h)
      · simp [hw _ hi]
      · exact h
    have hb : (∑ e ∈ F, (1 : ℚ) /
          (F.filter (fun f => 2 ≤ (w e ∩ w f).card)).card) ≤ U.card := by
      refine le_trans (le_of_eq ?_) hub
      apply sum_congr rfl
      intro i hi
      rw [eq i hi]
    have hlt' : 2*(U.card : ℚ) < F.card := by exact_mod_cast hlt
    linarith

end WitnessConflict

open OMA.S_erdos_167
open Finset

theorem OMA.solution : OMA.R_erdos_167_R2_H2_R2.H2 := by
  intro V _ G F w hw
  rcases WitnessConflict.alternative F w (fun e he => (hw e he).card_eq) with
    ⟨U,hu,hcard,hfree⟩ | hbad
  · left
    have hinj : Set.InjOn w (U : Set (Sym2 V)) := by
      intro i hi j hj he
      by_contra hne
      have hb := hfree i hi j hj hne
      rw [he,inter_self,(hw j (hu hj)).card_eq] at hb
      omega
    refine ⟨U.image w,⟨?_,?_⟩,by rwa [card_image_iff.mpr hinj]⟩
    · intro t ht
      obtain ⟨e,he,rfl⟩ := mem_image.mp ht
      exact hw _ (hu he)
    · intro t ht u hu' hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu'
      exact hfree _ hi _ hj (fun h => hne (congrArg w h))
  · exact Or.inr hbad
