import OMAReductions.R_oeis_a258429_R1_H2_R1
/-! Read the total prime multiplicity modulo k from the fixed point. -/
open Finset

lemma linear_term (s : Finset ℕ) (e : ℕ → ℕ) (k : ℕ) :
    (∏ p ∈ s, (k*e p+1)) ≡ k * (∑ p ∈ s, e p)+1 [MOD k*k] := by
  induction s using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha]
    apply (ih.mul_left _).trans
    have hz : (k*k)*(e a*(∑ p ∈ s, e p)) ≡ 0 [MOD k*k] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    convert hz.add_right (k * (e a + ∑ p ∈ s, e p) + 1) using 1 <;> ring

theorem OMA.solution : OMA.R_oeis_a258429_R1_H2_R1.H3 := by
  intro k b hk hb hd he
  have hc := Nat.card_divisors (pow_ne_zero k hb.ne')
  rw [Nat.primeFactors_pow b hk.ne', Nat.factorization_pow] at hc
  simp only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id] at hc
  have h := linear_term b.primeFactors b.factorization k
  rw [← hc,he] at h
  have hr := Nat.ModEq.add_right_cancel' 1 h
  apply Nat.ModEq.mul_left_cancel' hk.ne'
  rw [Nat.mul_div_cancel' hd]
  exact hr
