import OMAReductions.R_OeisA262446_conjecture_2_R2

import Mathlib

open Finset OeisA262446

theorem readDigit {ι : Type} (S : Finset ι) (f : ι → ℕ) (B t : ℕ)
    (hB : S.card < B) (ht : 0 < t) :
    (∑ i ∈ S, B^(f i)) / B^t % B = ∑ i ∈ S, if f i = t then 1 else 0 := by
  have hb : 0 < B := by omega
  let low := fun i => if f i < t then B^(f i) else 0
  let mid := fun i => if f i = t then 1 else 0
  let high := fun i => if t < f i then B^(f i - (t+1)) else 0
  have total : (∑ i ∈ S, B^(f i)) =
      (∑ i ∈ S, low i) + B^t * ((∑ i ∈ S, mid i) + B * ∑ i ∈ S, high i) := by
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy (f i) t with lt | eq | gt
    · simp [low, mid, high, lt, lt.ne, lt.not_gt]
    · simp [low, mid, high, eq]
    · simp only [low, mid, high, if_neg gt.not_gt, if_neg gt.ne', if_pos gt, zero_add]
      rw [← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_of_le gt]
  have hlow : ∑ i ∈ S, low i < B^t := by
    calc
      _ ≤ S.card • B^(t-1) := by
        apply sum_le_card_nsmul
        intro i _
        dsimp [low]
        split
        · exact Nat.pow_le_pow_right hb (by omega)
        · exact Nat.zero_le _
      _ < B * B^(t-1) := Nat.mul_lt_mul_of_pos_right hB (by positivity)
      _ = B^t := by rw [← pow_succ', Nat.sub_add_cancel ht]
  have hmid : ∑ i ∈ S, mid i < B := by
    simp only [mid, sum_boole, Nat.cast_id]
    exact lt_of_le_of_lt (card_filter_le _ _) hB
  rw [total, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmid]
theorem bmono : Monotone b := by
  intro i j h
  exact Nat.monotone_primeCounting (Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))) 1)

theorem bpos (i : ℕ) (hi : 1 ≤ i) : 0 < b i :=
  lt_of_lt_of_le (show 0 < b 1 by decide +kernel) (bmono hi)

def upperPair (n i j : ℕ) : ℕ := if i < j ∧ b i + b j = b n then 1 else 0

theorem upper_sum (n N : ℕ) (hn : n ≤ N) :
    (∑ i ∈ Icc 1 N, ∑ j ∈ Icc 1 N, upperPair n i j) = a n := by
  let f := fun i => ∑ j ∈ Icc 1 N, upperPair n i j
  have cut : ∑ i ∈ Ico 1 n, f i = ∑ i ∈ Icc 1 N, f i := by
    apply sum_subset
    · intro i hi
      simp only [mem_Icc, mem_Ico] at *
      omega
    · intro i hi hx
      simp only [mem_Icc, mem_Ico] at hi hx
      apply sum_eq_zero
      intro j hj
      have := bpos j (mem_Icc.mp hj).1
      have := bmono (show n ≤ i by omega)
      exact if_neg (by omega)
  refine cut.symm.trans ?_
  unfold a
  apply sum_congr rfl
  intro i hi
  rw [card_filter]
  have cut' : ∑ j ∈ Ico (i+1) n, upperPair n i j = f i := by
    apply sum_subset
    · intro j hj
      simp only [mem_Icc, mem_Ico] at hj ⊢
      omega
    · intro j hj hx
      rw [mem_Ico] at hx
      apply if_neg
      rintro ⟨hl, he⟩
      have := bpos i (mem_Ico.mp hi).1
      have := bmono (show n ≤ j by omega)
      omega
  rw [← cut']
  apply sum_congr rfl
  intro j hj
  simp [upperPair, show i < j from (mem_Ico.mp hj).1, eq_comm]
theorem squareCounts : ∀ n N : ℕ, 3 < n → n ≤ N →
    let B := (N+1)^2
    let X := ∑ i ∈ Icc 1 N, B^(b i)
    X^2 / B^(b n) % B = 2 * a n + ((Icc 1 N).filter (fun i => 2 * b i = b n)).card := by
  intro n N hn hN B X
  let S := Icc 1 N
  let f := fun p : ℕ × ℕ => b p.1 + b p.2
  have sq : X^2 = ∑ p ∈ S ×ˢ S, B^(f p) := by
    change (∑ i ∈ S, B^(b i))^2 = _
    rw [sq, sum_product, sum_mul]
    simp only [mul_sum, f, pow_add]
  have lt : (S ×ˢ S).card < B := by
    simp [S, B, card_product]
    nlinarith
  rw [sq, readDigit _ f B _ lt (bpos n (by omega)), sum_product]
  have splitPair (i j : ℕ) :
      (if f (i,j) = b n then 1 else 0) = upperPair n i j + upperPair n j i +
        (if i = j then (if 2 * b i = b n then 1 else 0) else 0) := by
    simp only [f, upperPair]
    split_ifs <;> first | rfl | (subst_vars; omega)
  simp only [splitPair, sum_add_distrib]
  have he : (∑ i ∈ S, ∑ j ∈ S, if i = j then (if 2 * b i = b n then 1 else 0) else 0) =
      ((Icc 1 N).filter (fun i => 2 * b i = b n)).card := by
    rw [card_filter]
    apply sum_congr rfl
    intro i hi
    exact sum_ite_eq_of_mem S i (fun _ => if 2 * b i = b n then 1 else 0) hi
  rw [he, sum_comm (s := S) (t := S) (f := fun i j => upperPair n j i)]
  rw [two_mul, ← upper_sum n N hN]

theorem OMA.solution : OMA.R_OeisA262446_conjecture_2_R2.H2 := squareCounts
