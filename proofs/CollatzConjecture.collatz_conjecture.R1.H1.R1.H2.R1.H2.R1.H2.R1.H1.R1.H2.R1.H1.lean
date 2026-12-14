import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-! A telescoping bound for distinct odd arguments of the Collatz step. -/

namespace DistinctOdds
open Finset

def correction (x : ℕ) : ℚ := (3*(x:ℚ)+1)/(3*(x:ℚ))

theorem local_bound {n x : ℕ} (hn : 2 ≤ n) (hx : n ≤ x) :
    correction x ^ 6 ≤ ((n:ℚ)+1)/(n-1) := by
  have hn' : (1:ℚ) < n := by exact_mod_cast hn
  have hx' : (n:ℚ) ≤ x := by exact_mod_cast hx
  have hx0 : (0:ℚ) < x := by linarith
  have hsub : (0:ℚ) < n-1 := by linarith
  have hx1 : (0:ℚ) < x-1 := by linarith
  apply le_trans (b := ((x:ℚ)+1)/(x-1))
  · unfold correction
    field_simp
    ring_nf
    linarith [show (0:ℚ) ≤ (x:ℚ)^5 by positivity,show (0:ℚ) ≤ (x:ℚ)^4 by positivity,
      show (0:ℚ) ≤ (x:ℚ)^3 by positivity,show (0:ℚ) ≤ (x:ℚ)^2 by positivity]
  · field_simp
    linarith

theorem telescope (S : Finset ℕ) (n : ℕ) (hn : 2 ≤ n)
    (hs : ∀ x ∈ S, n ≤ x ∧ x%2 = 1) :
    (∏ x ∈ S, correction x)^6 ≤ ((n:ℚ)-1 + 2*S.card)/(n-1) := by
  have hsub : (0:ℚ) < n-1 := by
    have : (1:ℚ) < n := by exact_mod_cast hn
    linarith
  induction S using Finset.strongInductionOn generalizing n
  · rename_i S ih
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp [ne_of_gt hsub]
    let m := S.min' hne
    have hm : m ∈ S := S.min'_mem hne
    obtain ⟨hl,ho⟩ := hs m hm
    have rest : ∀ x ∈ S.erase m, n+2 ≤ x ∧ x%2 = 1 := by
      intro x hx
      obtain ⟨hxm,hxS⟩ := mem_erase.mp hx
      have hh : m ≤ x := S.min'_le x hxS
      have := hs x hxS
      omega
    have hi := ih _ (erase_ssubset hm) (n+2) (by omega) rest (by push_cast; linarith)
    have he := card_erase_add_one hm
    rw [← mul_prod_erase S correction hm,mul_pow,← he]
    apply (mul_le_mul (local_bound hn hl) hi (by positivity) (by positivity)).trans
    have hp : (0:ℚ) < (n:ℚ)+1 := by positivity
    push_cast
    rw [show (n:ℚ)+2-1 = (n:ℚ)+1 by ring]
    field_simp
    linarith


open CollatzConjecture

def times (n t r : ℕ) := (range t).filter fun i => collatzStep^[i] n % 2 = r

theorem formula (n t : ℕ) (h : ∀ i ≤ t, 0 < collatzStep^[i] n) :
    (2:ℚ)^(times n t 0).card * collatzStep^[t] n =
      3^(times n t 1).card * n * ∏ i ∈ times n t 1, correction (collatzStep^[i] n) := by
  induction t with
  | zero => simp [times]
  | succ t ih =>
    specialize ih fun i hi => h i (by omega)
    have ht := h t (by omega)
    have hpos : (0:ℚ) < collatzStep^[t] n := by exact_mod_cast ht
    have h0 : t ∉ times n t 0 := by simp [times]
    have h1 : t ∉ times n t 1 := by simp [times]
    have step (r : ℕ) : times n (t+1) r =
        if collatzStep^[t] n % 2 = r then insert t (times n t r) else times n t r := by
      simp only [times,range_add_one,filter_insert]
    rw [step 0,step 1,Function.iterate_succ_apply']
    by_cases he : collatzStep^[t] n % 2 = 0
    · have hnot : collatzStep^[t] n % 2 ≠ 1 := by omega
      have hh : (2:ℚ)*collatzStep (collatzStep^[t] n) = collatzStep^[t] n := by
        exact_mod_cast (show 2*collatzStep (collatzStep^[t] n) = collatzStep^[t] n by
          rw [collatzStep,if_pos (Nat.even_iff.mpr he)];omega)
      rw [if_pos he,if_neg hnot,card_insert_of_notMem h0,pow_succ,mul_assoc,hh,ih]
    · have ho : collatzStep^[t] n % 2 = 1 := by omega
      have hh : (collatzStep (collatzStep^[t] n):ℚ) = 3*collatzStep^[t] n+1 := by
        rw [collatzStep,if_neg (mt Nat.even_iff.mp he)]
        push_cast
        rfl
      rw [if_neg he,if_pos ho,card_insert_of_notMem h1,pow_succ,prod_insert h1,hh]
      unfold correction at *
      field_simp
      linear_combination ih


theorem budget (n t : ℕ) (hn : 2 ≤ n)
    (h : ∀ i ≤ t, n ≤ collatzStep^[i] n)
    (hi : Set.InjOn (fun i => collatzStep^[i] n) (Set.Iio t)) :
    (n-1)*(2^(times n t 0).card)^6 ≤
      (n-1+2*(times n t 1).card)*(3^(times n t 1).card)^6 := by
  let f (i : ℕ) := collatzStep^[i] n
  let O := times n t 1
  let E := times n t 0
  have hf : Set.InjOn f (↑O : Set ℕ) :=
    hi.mono (fun _ hx => mem_range.mp (mem_filter.mp hx).1)
  have hc : ∀ x ∈ O.image f, n ≤ x ∧ x%2 = 1 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hr,ho⟩ := mem_filter.mp hi
    exact ⟨h i (mem_range.mp hr).le,ho⟩
  have hp := telescope _ _ hn hc
  rw [card_image_of_injOn hf,prod_image hf] at hp
  have hd : (0:ℚ) < n-1 := by
    have : (1:ℚ) < n := by exact_mod_cast hn
    linarith
  rw [le_div_iff₀ hd] at hp
  have hpos : (0:ℚ) < n := by linarith
  have hu : (2:ℚ)^E.card ≤ 3^O.card * ∏ i ∈ O, correction (f i) := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      _ ≤ (2:ℚ)^E.card * collatzStep^[t] n :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast h t le_rfl) (by positivity)
      _ = _ := by
        rw [show (2:ℚ)^E.card * collatzStep^[t] n = _ from
          formula n t (fun i hi => by have := h i hi; omega)]
        unfold O f
        ring
  have hh := pow_le_pow_left₀ (by positivity) hu 6
  rw [mul_pow] at hh
  have ht : ((n:ℚ)-1)*(2^E.card)^6 ≤ ((n:ℚ)-1+2*O.card)*(3^O.card)^6 := by
    linarith [mul_le_mul_of_nonneg_left hh hd.le,
      mul_le_mul_of_nonneg_left hp (show (0:ℚ) ≤ (3^O.card)^6 by positivity)]
  have he : (n:ℚ)-1 = ((n-1:ℕ):ℚ) := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [he] at ht
  exact_mod_cast ht

end DistinctOdds

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := DistinctOdds.budget
