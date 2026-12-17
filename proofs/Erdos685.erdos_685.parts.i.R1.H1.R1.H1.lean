import OMAReductions.R_Erdos685_erdos_685_parts_i_R1_H1_R1
import Mathlib

/-! The error in replacing the binomial count by one short sum of omega. -/
open Filter Erdos685
open scoped ArithmeticFunction.omega

namespace BinomialDiscrepancy
open Finset

lemma interval_prod {n k : ℕ} (h : k ≤ n) :
    (∏ x ∈ Ioc (n-k) n, x) = n.choose k * k.factorial := by
  have he (m : ℕ) : (∏ x ∈ Ioc 0 m, x) = m.factorial := by
    rw [show Ioc 0 m = Ico 1 (m+1) by ext; simp; omega,prod_Ico_id_eq_factorial]
  have hw := prod_Ioc_consecutive (fun x => x) (Nat.zero_le (n-k)) (Nat.sub_le n k)
  rw [he,he] at hw
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n-k))
  rw [hw,mul_comm (n-k).factorial,Nat.choose_mul_factorial_mul_factorial h]

def copies (n k p : ℕ) := ((Ioc (n-k) n).filter (p ∣ ·)).card

lemma copies_eq (n k p : ℕ) : copies n k p + (n-k)/p = n/p := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div,← Nat.Ioc_filter_dvd_card_eq_div]
  unfold copies
  have he : (Ioc 0 n).filter (p ∣ ·) =
      (Ioc (n-k) n).filter (p ∣ ·) ∪ (Ioc 0 (n-k)).filter (p ∣ ·) := by
    ext x; simp only [mem_union,mem_filter,mem_Ioc]; omega
  rw [he,card_union_of_disjoint]
  simp only [disjoint_left,mem_filter,mem_Ioc]
  intros
  omega

lemma accurate {n k p : ℕ} (h : k ≤ n) (hp : 0 < p) :
    |(copies n k p : ℝ) - (k:ℝ)/p| < 1 := by
  have he : p * copies n k p + n % p = k + (n-k)%p := by
    have := congrArg (p * ·) (copies_eq n k p)
    rw [mul_add] at this
    have := Nat.div_add_mod n p
    have := Nat.div_add_mod (n-k) p
    omega
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have he' : (p:ℝ)*copies n k p + ↑(n%p) = k + (↑((n-k)%p) : ℝ) := by exact_mod_cast he
  have a : (↑(n%p):ℝ) < p := by exact_mod_cast Nat.mod_lt n hp
  have b : (↑((n-k)%p):ℝ) < p := by exact_mod_cast Nat.mod_lt (n-k) hp
  rw [abs_lt]
  constructor
  · have ht : (k:ℝ)/p < (copies n k p:ℝ)+1 := by
      rw [div_lt_iff₀ hp']
      linarith [Nat.cast_nonneg (α:=ℝ) ((n-k)%p)]
    linarith
  · rw [sub_lt_comm,lt_div_iff₀ hp']
    linarith [Nat.cast_nonneg (α:=ℝ) (n%p)]

lemma one {n k p : ℕ} (h : k ≤ n) (hp : p.Prime) (hk : k < p) :
    (if p ∣ n.choose k then (1:ℝ) else 0) = copies n k p := by
  have hpos : 0 < copies n k p ↔ p ∣ n.choose k := by
    unfold copies
    rw [card_pos]
    have hn : ¬ p ∣ k.factorial := fun he => hk.not_ge (hp.dvd_factorial.mp he)
    have hh := hp.dvd_mul (m := n.choose k) (n := k.factorial)
    rw [or_iff_left hn,← interval_prod h,hp.prime.dvd_finsetProd_iff] at hh
    rw [← hh]
    simp [Finset.Nonempty]
  have hlt : (copies n k p : ℝ) < 2 := by
    have hh := (abs_lt.mp (accurate h hp.pos)).2
    have he : (k:ℝ)/p < 1 := (div_lt_one (by exact_mod_cast hp.pos : (0:ℝ)<p)).mpr
      (by exact_mod_cast hk)
    linarith
  have hd : copies n k p < 2 := by exact_mod_cast hlt
  split
  · rw [show copies n k p = 1 by omega];simp
  · rw [show copies n k p = 0 by omega];simp

lemma repr {x n : ℕ} (hx : x ≠ 0) (hs : x.primeFactors ⊆ n.primesLE) :
    (ω x : ℝ) = ∑ p ∈ n.primesLE, if p ∣ x then (1:ℝ) else 0 := by
  have he : n.primesLE.filter (· ∣ x) = x.primeFactors := by
    ext p
    rw [mem_filter]
    constructor
    · exact fun h => Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp h.1).2,h.2,hx⟩
    · exact fun h => ⟨hs h,(Nat.mem_primeFactors.mp h).2.1⟩
  rw [← sum_filter,he]
  have hh : x.primeFactors.card = ω x := by
    simp only [Nat.primeFactors, List.card_toFinset, ArithmeticFunction.cardDistinctFactors_apply]
  simp [hh]

lemma short {n k : ℕ} :
    (∑ m ∈ Ioc (n-k) n, (ω m : ℝ)) = ∑ p ∈ n.primesLE, (copies n k p : ℝ) := by
  calc
    _ = ∑ m ∈ Ioc (n-k) n, ∑ p ∈ n.primesLE, if p ∣ m then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro m hm
      obtain ⟨hml,hmn⟩ := mem_Ioc.mp hm
      apply repr (by omega)
      intro p hp
      obtain ⟨h1,h2,h3⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) h2).trans hmn,h1⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter]
      simp [copies]

lemma reciprocal {n k : ℕ} (h : k < n) :
    (k:ℝ)*primeRecipSum 0 n - (k:ℝ)*primeRecipSum k n =
      ∑ p ∈ n.primesLE, if p ≤ k then (k:ℝ)/p else 0 := by
  have he : (Ioo 0 n).filter Nat.Prime = k.primesLE ∪ (Ioo k n).filter Nat.Prime := by
    ext p
    simp only [mem_union,Nat.mem_primesLE,mem_filter,mem_Ioo]
    by_cases hp : p.Prime
    · have := hp.pos
      simp only [hp,and_true]
      omega
    · simp [hp]
  have hd : Disjoint k.primesLE ((Ioo k n).filter Nat.Prime) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge (Nat.mem_primesLE.mp hp).1) (mem_Ioo.mp (mem_filter.mp hq).1).1
  have hf : n.primesLE.filter (· ≤ k) = k.primesLE := by
    ext p; simp only [mem_filter,Nat.mem_primesLE]; by_cases hh : p.Prime <;> simp [hh] <;> omega
  unfold primeRecipSum
  rw [he,sum_union hd,mul_add,add_sub_cancel_right,← sum_filter,hf,mul_sum]
  simp [div_eq_mul_inv]

theorem transfer : ∀ n k : ℕ, k < n →
    |(ω (n.choose k) : ℝ) - (k:ℝ) * primeRecipSum k n -
      ((∑ m ∈ Finset.Ioc (n-k) n, (ω m : ℝ)) - (k:ℝ) * primeRecipSum 0 n)| ≤
        2 * Nat.primeCounting k := by
  intro n k h
  have hc : (n.choose k).primeFactors ⊆ n.primesLE := by
    intro p hp
    obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
    apply Nat.mem_primesLE.mpr
    refine ⟨h1.dvd_factorial.mp ?_,h1⟩
    rw [← Nat.choose_mul_factorial_mul_factorial h.le]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _
  rw [repr (Nat.choose_ne_zero h.le) hc,short]
  rw [show ∀ x y z w : ℝ, x-y-(z-w)=x-z+(w-y) by intros;ring,reciprocal h,
    ← sum_sub_distrib,← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hs : n.primesLE.filter (· ≤ k) = k.primesLE := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE]
    by_cases hh : p.Prime <;> simp [hh] <;> omega
  have hh : (∑ p ∈ n.primesLE, if p ≤ k then (2:ℝ) else 0) = 2*Nat.primeCounting k := by
    rw [← sum_filter,hs,sum_const,Nat.primesLE_card_eq_primeCounting]
    simp [mul_comm]
  rw [← hh]
  apply sum_le_sum
  intro p hp
  have hprime := (Nat.mem_primesLE.mp hp).2
  by_cases hk : p ≤ k
  · rw [if_pos hk,if_pos hk]
    have ht := abs_lt.mp (accurate h.le hprime.pos)
    rw [abs_le]
    split <;> constructor <;> linarith
  · rw [if_neg hk, if_neg hk,one h.le hprime (by omega)]
    simp

end BinomialDiscrepancy

theorem OMA.solution : OMA.R_Erdos685_erdos_685_parts_i_R1_H1_R1.H1 := BinomialDiscrepancy.transfer
