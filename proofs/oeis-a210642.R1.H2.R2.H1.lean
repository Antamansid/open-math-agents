import OMAReductions.R_oeis_a210642_R1_H2_R2

namespace ShortLag
open Finset

lemma gap_gt {n i : ℕ} (hi : i+1 < n) :
    1 < n.descFactorial (i+1) := by
  rw [Nat.descFactorial_succ]
  exact lt_of_lt_of_le (by omega : 1 < n-i)
    (Nat.le_mul_of_pos_right _ (Nat.descFactorial_pos.mpr (by omega)))

def bad (n i : ℕ) :=
  ((n.descFactorial (i+1)-1).primeFactors.filter fun p => n < p)

lemma hit {n i p : ℕ} (hi : i+1 < n) (hp : p.Prime) (hnp : n < p)
    (he : Nat.ModEq p (n-(i+1)).factorial n.factorial) : p ∈ bad n i := by
  have hc : Nat.ModEq p 1 (n.descFactorial (i+1)) := by
    apply Nat.ModEq.cancel_left_of_coprime (hp.coprime_factorial_of_lt
      (show n-(i+1) < p by omega))
    rw [mul_one, Nat.factorial_mul_descFactorial hi.le]
    exact he
  have hd := gap_gt hi
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨hp,(Nat.modEq_iff_dvd' hd.le).mp hc,by omega⟩,hnp⟩

lemma one_count {n i : ℕ} (hi : i+1 < n) : (bad n i).card ≤ i := by
  let d := n.descFactorial (i+1)-1
  have hd : 0 < d := Nat.sub_pos_of_lt (gap_gt hi)
  have hn : 1 ≤ n := by omega
  by_contra! h
  have hm : d < n^(i+1) := by
    have := Nat.descFactorial_le_pow n (i+1)
    unfold d at *
    omega
  apply (not_le_of_gt hm)
  calc
    _ ≤ n^(bad n i).card := Nat.pow_le_pow_right hn h
    _ = ∏ _p ∈ bad n i, n := (prod_const _).symm
    _ ≤ ∏ p ∈ bad n i, p := prod_le_prod' fun p hp => (mem_filter.mp hp).2.le
    _ ≤ ∏ p ∈ d.primeFactors, p :=
      prod_le_prod_of_subset_of_one_le' (filter_subset _ _) fun p hp _ =>
        (Nat.mem_primeFactors.mp hp).1.one_lt.le
    _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd _)

def forbidden (n h : ℕ) := (range h).biUnion (bad n)

lemma short_count {n h : ℕ} (hh : h < n) :
    (forbidden n h).card ≤ h*(h-1)/2 := by
  rw [← sum_range_id]
  exact card_biUnion_le.trans (sum_le_sum fun i hi =>
    one_count (by have := mem_range.mp hi; omega))

lemma clean {n h p : ℕ} (hh : h < n) (hp : p.Prime) (hnp : n < p)
    (hc : p ∉ forbidden n h) (k : ℕ) (hk : n-h ≤ k) (hkn : k < n) :
    ¬ Nat.ModEq p k.factorial n.factorial := by
  intro he
  let i := n-k-1
  have hs : i < h := by unfold i; omega
  have hi : i+1 < n := by unfold i; omega
  apply hc
  refine mem_biUnion.mpr ⟨i,mem_range.mpr hs,hit hi hp hnp ?_⟩
  rwa [show n-(i+1) = k by unfold i;omega]

theorem exclude : OMA.R_oeis_a210642_R1_H2_R2.H1 := by
  intro n h hh
  exact ⟨forbidden n h,short_count hh,fun _ hp hnp hc => clean hh hp hnp hc⟩

end ShortLag

theorem OMA.solution : OMA.R_oeis_a210642_R1_H2_R2.H1 := ShortLag.exclude
