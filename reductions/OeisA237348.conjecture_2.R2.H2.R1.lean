import OMAReductions.R_OeisA237348_conjecture_2_R2
import Mathlib

/-! Count incidence by a convolution on ranks. The weight of m is the
number of successful ranks in [p_m,p_(m+1)). The constants for the
ten tails need not agree. The finite prefix has sharp constant three. -/
namespace OMA.R_OeisA237348_conjecture_2_R2_H2_R1
open Finset


private theorem count_le (j k : ℕ) (hk : 0 < k) :
    k ≤ Nat.primeCounting j ↔ (Nat.nth Nat.Prime (k-1)) ≤ j := by
  change k ≤ Nat.count Nat.Prime (j+1) ↔ _
  constructor
  · intro h
    exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count (by omega : k-1 < Nat.count Nat.Prime (j+1)))
  intro h
  have low := Nat.count_monotone Nat.Prime (Nat.succ_le_succ h)
  rw [Nat.count_succ Nat.Prime ((Nat.nth Nat.Prime (k-1))), if_pos (show ((Nat.nth Nat.Prime (k-1))).Prime from Nat.prime_nth_prime _),
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at low
  change (k-1)+1 ≤ Nat.count Nat.Prime (j+1) at low
  omega

private theorem fiber (j k : ℕ) (hk : 0 < k) :
    Nat.primeCounting j = k ↔ j ∈ Ico ((Nat.nth Nat.Prime (k-1))) ((Nat.nth Nat.Prime ((k+1)-1))) := by
  rw [mem_Ico,← count_le _ _ hk,← not_le,← count_le _ _ (by omega)]
  omega

private theorem fibre_sum (d n : ℕ) :
    ((Ico 2 ((Nat.nth Nat.Prime (n-1)))).filter fun j =>
     let m := Nat.primeCounting j
     0 < m ∧ m < n ∧ ((Nat.nth Nat.Prime ((n-m)-1))+2*d).Prime ∧ ((Nat.nth Nat.Prime (j-1))+2*d).Prime).card =
      ∑ m ∈ Ico 1 n, (if ((Nat.nth Nat.Prime ((n-m)-1))+2*d).Prime then 1 else (0 : ℕ)) * ∑ j ∈ Ico ((Nat.nth Nat.Prime (m-1))) ((Nat.nth Nat.Prime ((m+1)-1))), (if ((Nat.nth Nat.Prime (j-1))+2*d).Prime then 1 else (0 : ℕ)) := by
  let S := (Ico 2 ((Nat.nth Nat.Prime (n-1)))).filter fun j =>
     let m := Nat.primeCounting j
     0 < m ∧ m < n ∧ ((Nat.nth Nat.Prime ((n-m)-1))+2*d).Prime ∧ ((Nat.nth Nat.Prime (j-1))+2*d).Prime
  have maps : Set.MapsTo Nat.primeCounting ↑S ↑(Ico 1 n) := by
    intro j h
    have hh := (mem_filter.mp h).2
    exact mem_Ico.mpr ⟨hh.1,hh.2.1⟩
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro m hm
  obtain ⟨pos,lt⟩ := mem_Ico.mp hm
  have eq : S.filter (fun j => Nat.primeCounting j=m) =
      (Ico ((Nat.nth Nat.Prime (m-1))) ((Nat.nth Nat.Prime ((m+1)-1)))).filter fun j =>
        ((Nat.nth Nat.Prime ((n-m)-1))+2*d).Prime ∧ ((Nat.nth Nat.Prime (j-1))+2*d).Prime := by
    ext j
    simp only [mem_filter,← fiber j m pos]
    by_cases hj : Nat.primeCounting j=m
    · have lo := (count_le j 1 (by decide)).mp (by omega)
      have hi := not_le.mp (mt (count_le j n (by omega)).mpr (by omega))
      have e : (Nat.nth Nat.Prime (1-1)) = 2 := Nat.nth_prime_zero_eq_two
      rw [e] at lo
      simp only [S,mem_filter,mem_Ico,lo,hi,hj,lt,(show 0 < m by omega),true_and,and_true]
    · simp [hj]
  rw [eq,card_filter,mul_sum]
  apply sum_congr rfl
  intro j hj

  by_cases a : ((Nat.nth Nat.Prime ((n-m)-1))+2*d).Prime <;> simp [a]

def H1 : Prop :=
  ∀ (d : Fin 10) (n : ℕ), (![2,11,4,15,31,4,2,77,4,7] : Fin 10 → ℕ) d < n → n ≤ 490 →
    let P := fun i : ℕ => Nat.nth Nat.Prime (i-1)
    let f := fun i : ℕ => if (P i+2*(d.val+1)).Prime then 1 else (0 : ℕ)
    (∑ i ∈ Ico 1 n, f i) ≤ 3 * ∑ m ∈ Ico 1 n,
      f (n-m) * ∑ j ∈ Ico (P m) (P (m+1)), f j

def H2 : Prop :=
  ∀ d : Fin 10, ∃ K : ℕ, ∀ n : ℕ, 490 < n →
    let P := fun i : ℕ => Nat.nth Nat.Prime (i-1)
    let f := fun i : ℕ => if (P i+2*(d.val+1)).Prime then 1 else (0 : ℕ)
    (∑ i ∈ Ico 1 n, f i) ≤ K * ∑ m ∈ Ico 1 n,
      f (n-m) * ∑ j ∈ Ico (P m) (P (m+1)), f j

theorem main : H1 → H2 → OMA.R_OeisA237348_conjecture_2_R2.H2 := by
  intro small tail
  choose K hK using tail
  refine ⟨3+∑ d, K d,?_⟩
  intro d n lt
  let P := fun i : ℕ => Nat.nth Nat.Prime (i-1)
  let f := fun i : ℕ => if (P i+2*(d.val+1)).Prime then 1 else (0 : ℕ)
  let T := ∑ m ∈ Ico 1 n, f (n-m) * ∑ j ∈ Ico (P m) (P (m+1)), f j
  change ((Ico 1 n).filter (fun i => (P i+2*(d.val+1)).Prime)).card ≤
    (3+∑ d, K d) * ((Ico 2 (P n)).filter fun j =>
     let m := Nat.primeCounting j
     0 < m ∧ m < n ∧ (P (n-m)+2*(d.val+1)).Prime ∧ (P j+2*(d.val+1)).Prime).card
  rw [card_filter,fibre_sum (d.val+1) n]
  change (∑ i ∈ Ico 1 n, f i) ≤ (3+∑ d, K d)*T
  by_cases le : n ≤ 490
  · exact le_trans (small d n lt le) (Nat.mul_le_mul_right T (by omega))
  have b : K d ≤ ∑ j, K j := single_le_sum (f := K) (fun _ _ => Nat.zero_le _) (mem_univ d)
  exact le_trans (hK d n (by omega)) (Nat.mul_le_mul_right T (by omega))

end OMA.R_OeisA237348_conjecture_2_R2_H2_R1

