import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41_H4_R1

/-! Decompose the successor product for a unitary perfect number. -/
namespace UnitaryBoundary
open OMA.R_Erdos1052_erdos_1052_R2 Finset

theorem balance : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41_H4_R1.H2 := by
  intro n hn ha S R
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have hn' := hn.2.ne'
  have h2 : 2 ∈ n.primeFactors := by
    by_contra ht
    have := Finsupp.notMem_support_iff.mp
      (show 2 ∉ n.factorization.support from by simpa using ht)
    omega
  have hR : R ⊆ n.primeFactors := filter_subset _ _
  have hpart : (n.primeFactors.erase 2) \ R = S := by
    ext x
    simp only [R,S,mem_sdiff,mem_erase,mem_filter]
    tauto
  have hsub : R ⊆ n.primeFactors.erase 2 := by
    intro x hx
    obtain ⟨hp,hq,_⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨hq,hp⟩
  have hs : (∏ p ∈ S, (1+p)) = ∏ p ∈ S, f p := by
    apply prod_congr rfl
    intro p hp
    simp [f,(mem_filter.mp hp).2.2]
  have h0 := prod_sdiff (f:=f) hsub
  rw [hpart] at h0
  have hh := (sum_udiv_of_isUnitaryPerfect hn).2
  rw [sum_udiv_eq_prod hn'] at hh
  have ht : (∏ p ∈ R, p ^ n.factorization p) ∣ n := by
    exact (prod_dvd_prod_of_subset R _ (fun p => p ^ n.factorization p) hR).trans
      (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hn').symm)
  rw [hs,mul_comm _ (∏ p ∈ S, f p),← mul_assoc]
  change _ ∣ ((∏ p ∈ S, f p) * ∏ p ∈ R, f p) * f 2
  rw [h0,prod_erase_mul _ f h2]
  exact (show (∏ p ∈ R, p ^ n.factorization p) ∣ 2*n from dvd_mul_of_dvd_right ht 2).trans
    (dvd_of_eq hh.symm)

end UnitaryBoundary

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1_H3_R41_H4_R1.H2 :=
  UnitaryBoundary.balance
