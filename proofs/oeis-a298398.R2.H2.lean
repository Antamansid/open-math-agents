import OMAReductions.R_oeis_a298398_R2
import Mathlib

/-! The two candidate construction for odd prime indices of A298398.
-- Credit: @zhoubobby, Left to Solve Desk note 1616876 (Aurifeuillean construction).
A prime failing the q-congruence must divide first b²+1, then 2²+1
by the same cancellation lemma. Choose the sign to exclude 5. -/

namespace OddPrimeIndex

private lemma cancel {q p b : ℕ} (hq : q.Prime) (ho : Odd q)
    (hp : p.Prime) (bad : ¬ q ∣ p-1) (div : p ∣ b^(2*q)+1) : p ∣ b^2+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let y := -((b:ZMod p)^2)
  have hy : y^q = 1 := by
    have e : (b:ZMod p)^(2*q) = -1 := by
      apply eq_neg_iff_add_eq_zero.mpr
      simpa using (ZMod.natCast_eq_zero_iff _ p).mpr div
    unfold y
    rw [ho.neg_pow,← pow_mul,e,neg_neg]
  have nz : y ≠ 0 := by
    intro z
    rw [z,zero_pow hq.ne_zero] at hy
    exact zero_ne_one hy
  have one : y = 1 := by
    apply orderOf_eq_one_iff.mp
    rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hy) with h|h
    · exact h
    · exact (bad (h ▸ ZMod.orderOf_dvd_card_sub_one nz)).elim
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  have e : (b:ZMod p)^2 = -1 := neg_eq_iff_eq_neg.mp one
  simpa using eq_neg_iff_add_eq_zero.mp e

private lemma candidates (q : ℕ) (hq : q.Prime) (ho : Odd q) :
    let k := (q+1)/2
    let u := 2^k
    ∃ b : ℕ, Odd b ∧ 1 < b ∧ (b = u-1 ∨ b = u+1) ∧
      ¬ 5 ∣ b^2+1 ∧ b^2+1 ∣ 4*(2^(2*q)+1) := by
  intro k u
  have k2 : 2 ≤ k := by obtain ⟨z,hz⟩ := ho; unfold k; have := hq.two_le; omega
  have big : 4 ≤ u := Nat.pow_le_pow_right (by decide : 0 < 2) k2
  have even : 2 ∣ u := dvd_pow_self 2 (by omega : k ≠ 0)
  have pair : ((u-1)^2+1)*((u+1)^2+1) = 4*(2^(2*q)+1) := by
    calc
      _ = u^4+4 := by
        obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 1 ≤ u by omega)
        rw [hv, Nat.add_sub_cancel_left]
        ring
      _ = 4*(2^(2*q)+1) := by
        unfold u
        rw [← pow_mul, show k*4 = 2*q+2 by obtain ⟨z,hz⟩ := ho; unfold k; omega, pow_add]
        ring
  by_cases left : 5 ∣ (u-1)^2+1
  · have right : ¬ 5 ∣ (u+1)^2+1 := by
      intro h
      have diff : (u+1)^2+1 = (u-1)^2+1 + 4*u := by
        obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 1 ≤ u by omega)
        rw [hv, Nat.add_sub_cancel_left]
        ring
      rw [diff] at h
      have h5 : Nat.Prime 5 := by decide
      have hu5 := (h5.dvd_mul.mp ((Nat.dvd_add_right left).mp h)).resolve_left (by decide)
      exact (by decide : ¬ 5 ∣ 2) (h5.dvd_of_dvd_pow hu5)
    exact ⟨u+1,⟨u/2,by omega⟩,by omega,Or.inr rfl,right,pair ▸ dvd_mul_left _ _⟩
  · exact ⟨u-1,⟨u/2-1,by omega⟩,by omega,Or.inl rfl,left,pair ▸ dvd_mul_right _ _⟩

end OddPrimeIndex

theorem OMA.solution : OMA.R_oeis_a298398_R2.H2 := by
  intro q ho hq
  obtain ⟨b,hb,gt,sign,good,prod⟩ := OddPrimeIndex.candidates q hq ho
  refine ⟨b,hb,gt,sign,?_⟩
  intro p hp div
  obtain ⟨neq,h⟩ := OMA.R_oeis_a298398_R2.odd_factor (n := q) hb hp div
  have pd : q ∣ p-1 := by
    by_contra bad
    have d := OddPrimeIndex.cancel hq ho hp bad h
    have four : ¬ p ∣ 4 := by
      intro h4
      have d2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 from h4)
      exact neq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d2)
    have t := (hp.dvd_mul.mp (d.trans prod)).resolve_left four
    have d5 : p ∣ 5 := OddPrimeIndex.cancel hq ho hp bad t
    have ep : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp d5
    exact good (ep ▸ d)
  have cop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨z,hz⟩ := ho; omega)
  have pOdd := hp.odd_of_ne_two neq
  have both := cop.mul_dvd_of_dvd_of_dvd (show 2 ∣ p-1 by obtain ⟨w,hw⟩ := pOdd; omega) pd
  exact Nat.mod_eq_of_modEq ((Nat.modEq_iff_dvd' hp.one_le).mpr both).symm
    (by have := hq.two_le; omega)
