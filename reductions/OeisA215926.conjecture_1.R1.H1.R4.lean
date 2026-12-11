import OMAReductions.R_OeisA215926_conjecture_1_R1
import Mathlib

/-!
Prime divisors of the divisor sum of a hypothetical perfect fourth or sixth
power must make 2 a corresponding power residue. This excludes whole classes
of prime-power exponents, including ones allowed by the quadratic test.
-/

namespace AlmostPerfectPowers

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private theorem sigma_component_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors) :
    σ 1 (p ^ n.factorization p) ∣ σ 1 n := by
  rw [IsMultiplicative.multiplicative_factorization (σ 1) isMultiplicative_sigma hn]
  unfold Finsupp.prod
  exact dvd_prod_of_mem (fun q => σ 1 (q ^ n.factorization q)) (by simpa using hp)

private theorem power_residue (b d q t : ℕ) (hq : q.Prime)
    (ht : t ∣ d) (htq : t ∣ q - 1)
    (h : 1 + σ 1 (b ^ d) = 2 * b ^ d) (hdiv : q ∣ σ 1 (b ^ d)) :
    2 ^ ((q - 1) / t) ≡ 1 [MOD q] := by
  have : Fact q.Prime := ⟨hq⟩
  let z : ZMod q := b
  have hs : (↑(σ 1 (b ^ d)) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have he : (2 : ZMod q) * z ^ d = 1 := by
    have hc := congrArg (fun x : ℕ => (x : ZMod q)) h
    simpa only [Nat.cast_add, Nat.cast_one, hs, add_zero, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_pow, z] using hc.symm
  have hnz : z ≠ 0 := by
    intro hz
    by_cases hd : d = 0
    · have hnot : ¬ q ∣ 1 := hq.not_dvd_one
      apply hnot
      simpa [hd] using hdiv
    · rw [hz, zero_pow hd, mul_zero] at he
      exact zero_ne_one he
  have hferm := ZMod.pow_card_sub_one_eq_one hnz
  let k := (q - 1) / t
  have hmultiple : q - 1 ∣ d * k := by
    obtain ⟨a, ha⟩ := ht
    refine ⟨a, ?_⟩
    rw [ha, Nat.mul_right_comm, Nat.mul_div_cancel' htq]
  obtain ⟨j, hj⟩ := hmultiple
  have hpow : (z ^ d) ^ k = 1 := by
    rw [← pow_mul, hj, pow_mul, hferm, one_pow]
  have htwo : (2 : ZMod q) ^ k = 1 := by
    have h := congrArg (fun a : ZMod q => a ^ k) he
    simpa only [mul_pow, hpow, mul_one, one_pow] using h
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using htwo

private theorem component_excluded {b d p q t : ℕ} (hb : b ≠ 0) (hq : q.Prime)
    (ht : t ∣ d) (htq : t ∣ q - 1)
    (h : 1 + σ 1 (b ^ d) = 2 * b ^ d) (hp : p ∈ (b ^ d).primeFactors)
    (hd : q ∣ σ 1 (p ^ (b ^ d).factorization p))
    (hbad : ¬ 2 ^ ((q - 1) / t) ≡ 1 [MOD q]) : False :=
  hbad (power_residue b d q t hq ht htq h (hd.trans (sigma_component_dvd (pow_ne_zero _ hb) hp)))

private theorem geom_sum_dvd_length (p r n : ℕ) (h : r ∣ n) :
    (∑ i ∈ range r, p ^ i) ∣ ∑ i ∈ range n, p ^ i := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add]
    simp_rw [pow_add]
    rw [← mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

private theorem component_length_block {b d p q t r : ℕ} (hb : b ≠ 0) (hp : p.Prime)
    (hq : q.Prime) (ht : t ∣ d) (htq : t ∣ q - 1) (h : 1 + σ 1 (b ^ d) = 2 * b ^ d)
    (hpd : p ∣ b ^ d) (hqg : q ∣ ∑ i ∈ range r, p ^ i)
    (hbad : ¬ 2 ^ ((q - 1) / t) ≡ 1 [MOD q]) :
    ¬ r ∣ (b ^ d).factorization p + 1 := by
  intro hr
  apply component_excluded hb hq ht htq h
    (Nat.mem_primeFactors.mpr ⟨hp, hpd, pow_ne_zero _ hb⟩) _ hbad
  rw [sigma_one_apply_prime_pow hp]
  exact hqg.trans (geom_sum_dvd_length p r _ hr)

private theorem sigma_odd_power (p : ℕ) (hp : Odd p) (e : ℕ) :
    (∑ i ∈ range e, p ^ i) % 2 = e % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.odd_iff.mp (show Odd (p ^ e) from hp.pow)]
    omega

-- The parity-to-square argument also appears in @chinwas's merged R1.
private theorem square_of_odd_almost_perfect {n : ℕ} (hn : Odd n) (h : 1 + σ 1 n = 2 * n) :
    IsSquare n := by
  have hn0 := hn.pos.ne'
  have hs : Odd (σ 1 n) := ⟨n - 1, by omega⟩
  have hev : ∀ p ∈ n.primeFactors, Even (n.factorization p) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpodd := hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hodd : Odd (σ 1 (p ^ n.factorization p)) := hs.of_dvd_nat (sigma_component_dvd hn0 hp)
    rw [sigma_one_apply_prime_pow hpp, Nat.odd_iff, sigma_odd_power p hpodd] at hodd
    rw [Nat.even_iff]
    omega
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← prod_mul_distrib]
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
  apply prod_congr rfl
  intro p hp
  rw [← pow_add]
  congr 1
  obtain ⟨r, hr⟩ := hev p hp
  omega

private theorem q2801_bad_quartic : ¬ 2 ^ ((2801 - 1) / 4) ≡ 1 [MOD 2801] := by
  have hbase : 2 ^ 100 ≡ 1652 [MOD 2801] := by norm_num [Nat.ModEq]
  have h : 2 ^ ((2801 - 1) / 4) ≡ 1652 ^ 7 [MOD 2801] := by
    rw [show (2801 - 1) / 4 = 100 * 7 by decide, pow_mul]
    exact hbase.pow 7
  have hn : ¬ 1652 ^ 7 ≡ 1 [MOD 2801] := by norm_num [Nat.ModEq]
  exact fun he => hn (h.symm.trans he)

private theorem quartic_components {b : ℕ} (hb : b ≠ 0) (h : 1 + σ 1 (b ^ 4) = 2 * b ^ 4) :
    (5 ∣ b ^ 4 → ¬ 17 ∣ (b ^ 4).factorization 5 + 1) ∧
    (7 ∣ b ^ 4 → ¬ 5 ∣ (b ^ 4).factorization 7 + 1) ∧
    (29 ∣ b ^ 4 → ¬ 13 ∣ (b ^ 4).factorization 29 + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    exact component_length_block (q := 409) (t := 4) hb (by norm_num) (by norm_num)
      (by decide) (by decide) h hp (by decide) (by norm_num [Nat.ModEq])
  · intro hp
    exact component_length_block (q := 2801) (t := 4) hb (by norm_num) (by norm_num)
      (by decide) (by decide) h hp (by decide) q2801_bad_quartic
  · intro hp
    exact component_length_block (q := 521) (t := 4) hb (by norm_num) (by norm_num)
      (by decide) (by decide) h hp (by decide) (by norm_num [Nat.ModEq])

private theorem sextic_components {b : ℕ} (hb : b ≠ 0) (h : 1 + σ 1 (b ^ 6) = 2 * b ^ 6) :
    (7 ∣ b ^ 6 → ¬ 61 ∣ (b ^ 6).factorization 7 + 1) ∧
    (29 ∣ b ^ 6 → ¬ 7 ∣ (b ^ 6).factorization 29 + 1) := by
  refine ⟨?_, ?_⟩
  · intro hp
    apply component_length_block (q := 367) (t := 6) hb (by norm_num) (by norm_num)
      (by decide) (by decide) h hp _ (by norm_num [Nat.ModEq])
    rw [Nat.geomSum_eq (by decide : 2 ≤ 7)]
    norm_num
  · intro hp
    exact component_length_block (q := 7) (t := 6) hb (by norm_num) (by norm_num)
      (by decide) (by decide) h hp (by decide) (by norm_num [Nat.ModEq])

end AlmostPerfectPowers

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R4

open AlmostPerfectPowers
open scoped ArithmeticFunction.sigma

/-- Odd squares outside both higher-power families. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → IsSquare n →
  (¬ ∃ b : ℕ, n = b ^ 4) → (¬ ∃ b : ℕ, n = b ^ 6) → 1 + σ 1 n ≠ 2 * n

/-- Fourth powers with the surviving exponents at bases 5, 7 and 29. -/
def H2 : Prop := ∀ b : ℕ, 1 < b → Odd (b ^ 4) →
  (5 ∣ b ^ 4 → ¬ 17 ∣ (b ^ 4).factorization 5 + 1) →
  (7 ∣ b ^ 4 → ¬ 5 ∣ (b ^ 4).factorization 7 + 1) →
  (29 ∣ b ^ 4 → ¬ 13 ∣ (b ^ 4).factorization 29 + 1) →
  1 + σ 1 (b ^ 4) ≠ 2 * b ^ 4

/-- Sixth powers with the surviving exponents at bases 7 and 29. -/
def H3 : Prop := ∀ b : ℕ, 1 < b → Odd (b ^ 6) →
  (7 ∣ b ^ 6 → ¬ 61 ∣ (b ^ 6).factorization 7 + 1) →
  (29 ∣ b ^ 6 → ¬ 7 ∣ (b ^ 6).factorization 29 + 1) →
  1 + σ 1 (b ^ 6) ≠ 2 * b ^ 6

theorem main : H1 → H2 → H3 → OMA.R_OeisA215926_conjecture_1_R1.H1 := by
  intro h1 h2 h3 n hn h
  by_contra hn1
  have hn2 : 1 < n := by have := hn.pos; omega
  by_cases h4 : ∃ b : ℕ, n = b ^ 4
  · obtain ⟨b, rfl⟩ := h4
    have hb : 1 < b := by
      by_contra! hle
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> norm_num at hn2
    exact h2 b hb hn (quartic_components hb.ne_zero h).1
      (quartic_components hb.ne_zero h).2.1 (quartic_components hb.ne_zero h).2.2 h
  · by_cases h6 : ∃ b : ℕ, n = b ^ 6
    · obtain ⟨b, rfl⟩ := h6
      have hb : 1 < b := by
        by_contra! hle
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> norm_num at hn2
      exact h3 b hb hn (sextic_components hb.ne_zero h).1 (sextic_components hb.ne_zero h).2 h
    · exact h1 n hn2 hn (square_of_odd_almost_perfect hn h) h4 h6 h

end OMA.R_OeisA215926_conjecture_1_R1_H1_R4
