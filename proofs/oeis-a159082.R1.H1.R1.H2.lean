import OMAReductions.R_oeis_a159082_R1_H1_R1
import Mathlib

namespace SquareTail
open Finset

lemma liftRoot {p x y c : ℕ} (hp : p.Prime)
    (hx : p^2 ∣ x^2+c) (hy : p^2 ∣ y^2+c) :
    x ≡ y [MOD p^2] ∨ p ∣ x+y := by
  by_cases hd : p ∣ x+y
  · exact Or.inr hd
  left
  have he : x^2 ≡ y^2 [MOD p^2] := Nat.ModEq.add_right_cancel' c
    ((Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm)
  apply Nat.ModEq.cancel_left_of_coprime (hmc := (hp.coprime_iff_not_dvd.mpr hd).pow_left 2)
  rw [show (x+y)*x = x^2+x*y by ring, show (x+y)*y = y^2+x*y by ring]
  exact he.add_right _

lemma sameRoot {p x y z c : ℕ} (hp : p.Prime) (hb : ¬ p ∣ 2*c)
    (hx : p^2 ∣ x^2+c) (hy : p^2 ∣ y^2+c) (hz : p^2 ∣ z^2+c)
    (h : decide (x ≡ z [MOD p]) = decide (y ≡ z [MOD p])) :
    x ≡ y [MOD p^2] := by
  have hd : p ∣ p^2 := dvd_pow_self _ (by decide)
  have he : x ≡ y [MOD p] := by
    by_cases h1 : x ≡ z [MOD p]
    · have h2 : y ≡ z [MOD p] := of_decide_eq_true (h.symm.trans (decide_eq_true h1))
      exact h1.trans h2.symm
    have h2 : ¬ y ≡ z [MOD p] := by
      intro h3
      exact h1 (of_decide_eq_true (h.trans (decide_eq_true h3)))
    have h3 := (liftRoot hp hx hz).resolve_left (fun h => h1 (h.of_dvd hd))
    have h4 := (liftRoot hp hy hz).resolve_left (fun h => h2 (h.of_dvd hd))
    exact Nat.ModEq.add_right_cancel' z
      ((Nat.modEq_zero_iff_dvd.mpr h3).trans (Nat.modEq_zero_iff_dvd.mpr h4).symm)
  apply (liftRoot hp hx hy).resolve_right
  intro hxy
  have h2x := Nat.modEq_zero_iff_dvd.mp
    ((he.add_left x).trans (Nat.modEq_zero_iff_dvd.mpr hxy))
  rw [← two_mul] at h2x
  rcases hp.dvd_mul.mp h2x with h2|hpx
  · exact hb (dvd_mul_of_dvd_left h2 c)
  have hpc := (Nat.dvd_add_right (dvd_pow hpx (by decide : 2 ≠ 0))).mp (hd.trans hx)
  exact hb (dvd_mul_of_dvd_right hpc 2)

lemma rootCount (a m c N p : ℕ) (hp : p.Prime) (hb : ¬ p ∣ 2*c) (hm : ¬ p ∣ m)
    (S : Finset ℕ) (hS : ∀ i ∈ S, N ≤ i ∧ i < 2*N ∧ p^2 ∣ (a+m*i)^2+c) :
    S.card ≤ 2*(N/p^2+1) := by
  rcases S.eq_empty_or_nonempty with h|⟨j,hj⟩
  · simp [h]
  let f (i : ℕ) := (decide (a+m*i ≡ a+m*j [MOD p]),(i-N)/p^2)
  have hcard : S.card ≤ ((univ : Finset Bool) ×ˢ range (N/p^2+1)).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have := (hS i hi).2.1
      exact mem_product.mpr ⟨mem_univ _,mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i-N ≤ N)))⟩
    · intro x hx y hy he
      have hxy := sameRoot hp hb (hS x hx).2.2 (hS y hy).2.2 (hS j hj).2.2
        (congrArg Prod.fst he)
      have hmod := Nat.ModEq.cancel_left_of_coprime
        ((hp.coprime_iff_not_dvd.mpr hm).pow_left 2) (Nat.ModEq.add_left_cancel' a hxy)
      have hlo := (hS x hx).1
      have hlo' := (hS y hy).1
      have hmod' : (x-N)%p^2=(y-N)%p^2 := by
        apply Nat.ModEq.add_left_cancel' N
        rwa [Nat.add_sub_of_le hlo,Nat.add_sub_of_le hlo']
      have hd : (x-N)/p^2=(y-N)/p^2 := congrArg Prod.snd he
      have h := Nat.div_add_mod (x-N) (p^2)
      rw [hd,hmod',Nat.div_add_mod] at h
      omega
  simpa using hcard

theorem mediumAP (a m c N t U : ℕ) (hc : 0 < c) (ht : 0 < t) (htc : 2*c ≤ t)
    (S : Finset ℕ) (hS : ∀ i ∈ S, N ≤ i ∧ i < 2*N ∧
      ∃ p : ℕ, p.Prime ∧ t < p ∧ p < U ∧ ¬ p ∣ m ∧ p^2 ∣ (a+m*i)^2+c) :
    S.card*t ≤ 2*N+2*U*t := by
  by_cases htu : t ≤ U
  · let A (j : ℕ) := S.filter fun i =>
      (j+1).Prime ∧ ¬ j+1 ∣ m ∧ (j+1)^2 ∣ (a+m*i)^2+c
    have hs : S ⊆ (Ico t U).biUnion A := by
      intro i hi
      obtain ⟨_,_,p,hp,hpt,hpu,hpm,hd⟩ := hS i hi
      refine mem_biUnion.mpr ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨hi,?_⟩⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      exact ⟨hp,hpm,hd⟩
    have hcard := (card_le_card hs).trans card_biUnion_le
    have hA (j : ℕ) (hj : j ∈ Ico t U) : (A j).card ≤ 2*(N/(j+1)^2+1) := by
      rcases (A j).eq_empty_or_nonempty with h|⟨i,hi⟩
      · simp [h]
      have hlt := (mem_Ico.mp hj).1
      obtain ⟨_,hp,hm,_⟩ := mem_filter.mp hi
      refine rootCount a m c N _ hp (fun h => ?_) hm (A j) ?_
      · have := Nat.le_of_dvd (by omega : 0 < 2*c) h
        omega
      intro k hk
      obtain ⟨hs,_,_,hd⟩ := mem_filter.mp hk
      exact ⟨(hS k hs).1,(hS k hs).2.1,hd⟩
    let F (i : ℕ) := (2:ℚ)*N/i
    have hQ (j : ℕ) (hj : j ∈ Ico t U) :
        ((A j).card:ℚ) ≤ F j - F (j+1) + 2 := by
      have hj' := ht.trans_le (mem_Ico.mp hj).1
      have hjQ : 0 < (j:ℚ) := by positivity
      have h1 : ((A j).card:ℚ) ≤ 2*((N/(j+1)^2:ℕ):ℚ)+2 := by
        exact_mod_cast (show (A j).card ≤ 2*(N/(j+1)^2)+2 by have := hA j hj; omega)
      have h2 : ((N/(j+1)^2:ℕ):ℚ)*((j:ℚ)+1)^2 ≤ N := by
        exact_mod_cast Nat.div_mul_le_self N ((j+1)^2)
      refine h1.trans ?_
      unfold F
      push_cast
      field_simp
      nlinarith [show 0 ≤ ((N/(j+1)^2:ℕ):ℚ)*(j+1) by positivity]
    have htot : (S.card:ℚ) ≤ F t + 2*U := by
      calc
        _ ≤ ∑ j ∈ Ico t U, ((A j).card:ℚ) := by exact_mod_cast hcard
        _ ≤ ∑ j ∈ Ico t U, (F j - F (j+1) + 2) := sum_le_sum hQ
        _ = -(F U - F t)+((U-t:ℕ):ℚ)*2 := by
          simp only [sum_add_distrib,← neg_sub (F (_+1)) (F _),sum_neg_distrib,
            sum_Ico_sub F htu,sum_const,nsmul_eq_mul,Nat.card_Ico]
        _ ≤ _ := by
          have hpos : 0 ≤ F U := by unfold F; positivity
          rw [Nat.cast_sub htu]
          linarith
    have hlast : (S.card:ℚ)*t ≤ 2*N+2*U*t := by
      have h := mul_le_mul_of_nonneg_right htot (by positivity : 0 ≤ (t:ℚ))
      unfold F at h
      rw [add_mul,div_mul_cancel₀ _ (by positivity)] at h
      exact h
    exact_mod_cast hlast
  · have hs : S = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨_,_,p,_,h,h',_⟩ := hS i hi
      omega
    simp [hs]

theorem medium (c N t U : ℕ) (hc : 0 < c) (ht : 0 < t) (htc : 2*c ≤ t)
    (S : Finset ℕ) (hS : ∀ k ∈ S, N ≤ k ∧ k < 2*N ∧
      ∃ p : ℕ, p.Prime ∧ t < p ∧ p < U ∧ p^2 ∣ k^2+c) :
    S.card*t ≤ 2*N+2*U*t := by
  apply mediumAP 0 1 c N t U hc ht htc S
  intro i hi
  obtain ⟨hl,hu,p,hp,hpt,hpu,hd⟩ := hS i hi
  exact ⟨hl,hu,p,hp,hpt,hpu,hp.not_dvd_one,by simpa using hd⟩

end SquareTail

theorem OMA.solution : OMA.R_oeis_a159082_R1_H1_R1.H2 := SquareTail.medium

