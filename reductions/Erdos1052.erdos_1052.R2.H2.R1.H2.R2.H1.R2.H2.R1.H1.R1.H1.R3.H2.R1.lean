import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R3

/-! Eliminate both cubic and quartic three-parts with just one cubic obstruction.
The prime 41 forced by the quartic seed supplies the missing ratio exactly:
82 * 42 = 3 * 28 * 41. This does not require the a priori exponent cutoffs
of the classification in Mason Hargrave, https://zenodo.org/records/24734755.
Support and prime forcing lemmas credited below. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R3_H2_R1

open scoped BigOperators

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3e7353c96c243c100bdb7fbd604d9a5f96717d5/reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.lean#L271-L280 (via LTS Wiki)
private theorem S_clean {a q e : ℕ} {S : Finset ℕ} (ha : 1 ≤ a) (he : 1 ≤ e)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * q ^ e) :
    ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q := by
  intro p hp
  obtain ⟨hpp, hpnd⟩ := hS p hp
  refine ⟨hpp, ?_, ?_⟩
  · rintro rfl
    exact hpnd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  · rintro rfl
    exact hpnd (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3e7353c96c243c100bdb7fbd604d9a5f96717d5/reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.lean#L307-L324 (via LTS Wiki)
private theorem mem_S_of_dvd_lhs {a q e r : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hd : r ∣ (2 ^ a + 1) * (1 + q ^ e) * ∏ p ∈ S, (1 + p)) : r ∈ S := by
  rw [hbal] at hd
  have hcop2 : Nat.Coprime r (2 * 2 ^ a) :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr hr2).mul_right
      (((Nat.coprime_primes hr Nat.prime_two).mpr hr2).pow_right a)
  have hcopq : Nat.Coprime r (q ^ e) :=
    ((Nat.coprime_primes hr hq).mpr hrq).pow_right e
  have hcop : Nat.Coprime r (2 * (2 ^ a * q ^ e)) := by
    rw [show 2 * (2 ^ a * q ^ e) = (2 * 2 ^ a) * q ^ e by ring]
    exact hcop2.mul_right hcopq
  have hdS : r ∣ ∏ p ∈ S, p := hcop.dvd_of_dvd_mul_left hd
  obtain ⟨p, hpS, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hdS
  rwa [(Nat.prime_dvd_prime_iff_eq hr (hS p hpS).1).mp hrp]

def H1 : Prop :=
  ∀ (a : ℕ) (S : Finset ℕ), 5 ≤ a → Odd a →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
    (2 ^ a + 1) * (1 + 3 ^ 3) * (∏ p ∈ S, (1 + p)) ≠
      2 * (2 ^ a * 3 ^ 3) * ∏ p ∈ S, p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3e7353c96c243c100bdb7fbd604d9a5f96717d5/reductions/Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H1.R2.H2.R1.H1.R1.H1.R3.lean#L49-L63 (via LTS Wiki)
def H2 : Prop :=
  ∀ e : ℕ, 5 ≤ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ r ∈ S, 3 ∣ r + 1 → ∀ (T : Finset ℕ) (f : ℕ → ℕ),
        T ⊆ S.filter (fun p => p < r ∧ p ∣ r + 1) →
        Set.InjOn f (↑T : Set ℕ) →
        (∀ p ∈ T, f p ∈ S ∧ (∃ k : ℕ, f p + 1 = 2 ^ k) ∧
          Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1) (f p) p) →
        T.card ≤ M2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R3.H2 := by
  intro cubic rest e he hs
  by_cases large : 5 ≤ e
  · exact rest e large hs
  refine ⟨0, ?_⟩
  intro a S
  dsimp only
  intro ha ho _ _ hS hb
  have clean := S_clean (by omega : 1 ≤ a) (by omega : 1 ≤ e) hS
  have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2.u_eq_mul_of_prime_pow
    (by omega : 1 ≤ a) Nat.prime_three (by decide) (by omega : 1 ≤ e)
  dsimp only at hu
  rw [hu] at hb
  exfalso
  rcases (by omega : e = 3 ∨ e = 4) with rfl | rfl
  · exact cubic a S ha ho clean hb
  have hm : 41 ∈ S := mem_S_of_dvd_lhs Nat.prime_three clean hb
    (by decide) (by decide) (by decide)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide) _) _)
  apply cubic a (S.erase 41) ha ho (fun p hp => clean p (Finset.mem_of_mem_erase hp))
  rw [← Finset.mul_prod_erase S (fun p => 1 + p) hm,
      ← Finset.mul_prod_erase S (fun p => p) hm] at hb
  linarith only [hb]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R3_H2_R1
