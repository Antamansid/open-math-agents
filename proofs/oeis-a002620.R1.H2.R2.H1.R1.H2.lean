import OMAReductions.R_oeis_a002620_R1_H2_R2_H1_R1

import Mathlib

/-! Disjoint families of short windows inside right halves between consecutive squares. -/
namespace ShortDeficits
open Finset
theorem charge : ∀ (w : ℕ → ℝ), (∀ i, 0 ≤ w i) → ∀ h : ℕ, 0 < h →
    ∀ A ⊆ Ico (2*h) (4*h), (∀ m ∈ A, (∑ i ∈ Ioo (m*m+m) ((m+1)*(m+1)), w i) = 0) →
    (A.card:ℝ) * (h:ℝ)^7 ≤
      ∑ x ∈ Ico (4*h^2) (16*h^2), (max 0 ((h:ℝ) - ∑ i ∈ Ioc x (x+h), w i))^6 := by
  intro w pos h hp A sub empty
  let B := A ×ˢ range h
  let f := fun t : ℕ × ℕ => t.1*t.1+t.1+t.2
  let F := fun x : ℕ => (max 0 ((h:ℝ) - ∑ i ∈ Ioc x (x+h), w i))^6
  have bounds {m j : ℕ} (H : (m,j) ∈ B) : 2*h ≤ m ∧ m < 4*h ∧ j < h := by
    obtain ⟨a,b⟩ := mem_product.mp H
    exact ⟨(mem_Ico.mp (sub a)).1,(mem_Ico.mp (sub a)).2,mem_range.mp b⟩
  have inj : Set.InjOn f ↑B := by
    have order (m j n i : ℕ) (u : (m,j) ∈ B) (v : m < n) :
        f (m,j) < f (n,i) := by
      obtain ⟨a,b,c⟩ := bounds u
      change m*m+m+j < n*n+n+i
      nlinarith [Nat.mul_le_mul v v]
    rintro ⟨m,j⟩ u ⟨n,i⟩ v eq
    rcases lt_trichotomy m n with l|rfl|r
    · exact ((order _ _ _ i u l).ne eq).elim
    · simp [f] at eq
      rw [eq]
    exact ((order _ _ _ j v r).ne eq.symm).elim
  have inside : B.image f ⊆ Ico (4*h^2) (16*h^2) := by
    intro x hx
    obtain ⟨⟨m,j⟩,mem,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v,z⟩ := bounds mem
    change m*m+m+j ∈ Ico _ _
    rw [mem_Ico]
    constructor
    · nlinarith [Nat.mul_le_mul u u]
    nlinarith [Nat.mul_le_mul v v]
  have cost (x) (hx : x ∈ B.image f) : F x = (h:ℝ)^6 := by
    obtain ⟨⟨m,j⟩,mem,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v,z⟩ := bounds mem
    have incl : Ioc (f (m,j)) (f (m,j)+h) ⊆ Ioo (m*m+m) ((m+1)*(m+1)) := by
      intro i hi
      obtain ⟨a,b⟩ := mem_Ioc.mp hi
      simp only [f] at a b
      exact mem_Ioo.mpr ⟨by omega,by nlinarith⟩
    have e := empty m (mem_product.mp mem).1
    have zero := le_antisymm ((sum_le_sum_of_subset_of_nonneg (f := w) incl
      (fun i _ _ => pos i)).trans e.le) (sum_nonneg fun i _ => pos i)
    simp [F,zero]
  have H := sum_le_sum_of_subset_of_nonneg (f := F) inside
    (fun i _ _ => by unfold F; positivity)
  rw [sum_congr rfl cost,sum_const,card_image_iff.mpr inj,nsmul_eq_mul] at H
  unfold B at H
  rw [card_product,card_range,Nat.cast_mul] at H
  refine le_trans (le_of_eq ?_) H
  ring

end ShortDeficits

theorem OMA.solution : OMA.R_oeis_a002620_R1_H2_R2_H1_R1.H2 := ShortDeficits.charge
