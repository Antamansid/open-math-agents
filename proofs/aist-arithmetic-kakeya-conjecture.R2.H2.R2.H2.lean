import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R2_H2_R2

import Mathlib

open scoped BigOperators Classical
open OMA.S_aist_arithmetic_kakeya_conjecture
open Finset
namespace PencilLoss
variable {n : ℕ}

noncomputable def mass (w x : Fin n → ℝ) (a : Fin n) :=
  ∑ b : Fin n, if x b = x a then w b else 0

theorem self_le (w x : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (a : Fin n) :
    w a ≤ mass w x a := by
  unfold mass
  rw [← sum_filter]
  exact single_le_sum (fun b _ => hw b) (by simp)

theorem byPoint (w d : Fin n → ℝ) :
    entropy w d = -∑ a, w a * Real.log (mass w d a) := by
  unfold entropy
  congr 1
  apply sum_image'
  intro a _
  rw [sum_mul]
  apply sum_congr rfl
  intro b hb
  simp only [mass,(mem_filter.mp hb).2,← sum_filter]

theorem budget (w d : Fin n → ℝ) :
    (∑ a, w a / mass w d a) ≤ ((univ.image d).card:ℝ) := by
  have maps : ∀ i ∈ (univ : Finset (Fin n)), d i ∈ univ.image d :=
    fun i hi => mem_image_of_mem d hi
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _z ∈ univ.image d, (1:ℝ) := by
      apply sum_le_sum
      intro z _
      let D := ∑ b ∈ univ.filter (fun b => d b = z), w b
      calc
        _ = (∑ a ∈ univ.filter (fun a => d a = z), w a) / D := by
          rw [sum_div]
          apply sum_congr rfl
          intro a ha
          simp only [mass,(mem_filter.mp ha).2,← sum_filter,D]
        _ ≤ 1 := by
          change D / D ≤ 1
          by_cases h : D = 0
          · simp [h]
          · rw [div_self h]
    _ = _ := by simp

theorem tangent (w d x : Fin n → ℝ) (hw : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (C : ℝ) (hc : 0 < C) (h : (∑ a, (w a / mass w d a) * mass w x a) ≤ C) :
    entropy w d - Real.log C ≤ entropy w x := by
  have aux (a : Fin n) :
      w a * Real.log (mass w x a) ≤ w a * Real.log (mass w d a) + w a * Real.log C +
        (w a / mass w d a) * mass w x a / C - w a := by
    rcases (hw a).eq_or_lt with hz | hp
    · simp [← hz]
    have hd := hp.trans_le (self_le w d hw a)
    have hx := hp.trans_le (self_le w x hw a)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx (mul_pos hd hc))
    rw [Real.log_div hx.ne' (mul_pos hd hc).ne',Real.log_mul hd.ne' hc.ne'] at hlog
    have e : (w a / mass w d a) * mass w x a / C =
        w a * (mass w x a / (mass w d a*C)) := by ring
    rw [e]
    linarith [mul_le_mul_of_nonneg_left hlog hp.le]
  have hs := sum_le_sum (s := univ) (fun a _ => aux a)
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← sum_mul,hm,← sum_div] at hs
  rw [byPoint,byPoint]
  linarith [(div_le_one hc).mpr h]
theorem projection : ∀ (n k : ℕ), 0 < k → ∀ (w d : Fin n → ℝ) (P : Fin k → Fin n → ℝ),
    (∀ a, 0 ≤ w a) → (∑ a, w a) = 1 →
    (∀ a : Fin n,
      (∑ i : Fin k, ∑ b : Fin n, if P i b = P i a then w b else 0) ≤
      1 + ((k:ℝ)-1) * ∑ b : Fin n, if d b = d a then w b else 0) →
    ∃ i : Fin k, entropy w d -
      Real.log (((k:ℝ)-1 + (univ.image d).card)/k) ≤ entropy w (P i) := by
  intro n k hk w d P hw hm h
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have pos : (0:ℝ) < (univ.image d).card := by
    have hex : ∃ a : Fin n, w a ≠ 0 := by
      by_contra! hz
      simp [hz] at hm
    obtain ⟨a,_⟩ := hex
    exact_mod_cast (card_pos.mpr (show (univ.image d).Nonempty from
      ⟨d a,mem_image_of_mem d (mem_univ a)⟩))
  let C := ((k:ℝ)-1+(univ.image d).card)/k
  have hc : 0 < C := div_pos (by linarith) hk'
  let A := fun i => ∑ a, (w a / mass w d a) * mass w (P i) a
  have point (a : Fin n) : (∑ i, (w a / mass w d a)*mass w (P i) a) ≤
      w a / mass w d a + ((k:ℝ)-1)*w a := by
    rw [← mul_sum]
    rcases (hw a).eq_or_lt with hz | hp
    · simp [← hz]
    have hd := hp.trans_le (self_le w d hw a)
    have h' : (∑ i, mass w (P i) a) ≤ 1 + ((k:ℝ)-1)*mass w d a := h a
    apply (mul_le_mul_of_nonneg_left h' (div_pos hp hd).le).trans
    rw [mul_add,mul_one,mul_left_comm _ ((k:ℝ)-1),div_mul_cancel₀ _ hd.ne']
  have total : ∑ i, A i ≤ ∑ _ : Fin k, C := by
    dsimp only [A]
    rw [sum_comm]
    apply (sum_le_sum (fun a _ => point a)).trans
    rw [sum_add_distrib,← mul_sum,hm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [C]
    rw [mul_div_cancel₀ _ hk'.ne']
    linarith [budget w d]
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le (show (univ : Finset (Fin k)).Nonempty from
    ⟨⟨0,hk⟩,mem_univ _⟩) total
  exact ⟨i,tangent w d (P i) hw hm C hc hi⟩

end PencilLoss

theorem OMA.solution : OMA.R_aist_arithmetic_kakeya_conjecture_R2_H2_R2.H2 := PencilLoss.projection
