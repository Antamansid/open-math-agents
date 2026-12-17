import OMAReductions.R_OeisA232616_conjecture_2_R2_H1_R2

/-! Local divisibility for powers in a quadratic order. At a ramified
prime the imaginary coefficient gains a factor of p unconditionally.
Otherwise the final vanishing modulo p propagates back to the base
of the prime-power part of the exponent by Frobenius. -/

namespace SunSquareCoefficient

open Zsqrtd
variable {d : ℤ}

/-- The first two coefficients, with integral error terms. -/
theorem leading (z : ℤ√d) (k : ℕ) :
    ∃ a b : ℤ, (z^k).re = z.re^k + d*z.im^2*a ∧
      (z^k).im = z.im * ((k:ℤ)*z.re^(k-1) + d*z.im^2*b) := by
  induction k with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨a, b, hr, hi⟩ := ih
    rw [pow_succ, re_mul, im_mul, hr, hi]
    refine ⟨a*z.re + (k:ℤ)*z.re^(k-1) + d*z.im^2*b, a+b*z.re, ?_, ?_⟩
    · rw [pow_succ]; ring
    · cases k with
      | zero => simp; ring
      | succ k => simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]; ring

theorem gain (z : ℤ√d) (p : ℕ) (h : (p:ℤ) ∣ d ∨ (p:ℤ) ∣ z.im) :
    (p:ℤ) * z.im ∣ (z^p).im := by
  obtain ⟨_, b, _, hi⟩ := leading z p
  rw [hi, mul_comm (p:ℤ) z.im]
  apply mul_dvd_mul_left
  apply dvd_add (dvd_mul_right _ _)
  apply dvd_mul_of_dvd_left
  rcases h with h | h
  · exact dvd_mul_of_dvd_left h _
  · exact dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) _

theorem ramified (z : ℤ√d) (p k : ℕ) (h : (p:ℤ) ∣ d) :
    (p:ℤ)^k ∣ (z^(p^k)).im := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (p:ℤ), pow_succ p, pow_mul]
    exact dvd_trans (mul_dvd_mul_left _ ih) (gain (z^(p^k)) p (.inl h))

/-- Outside the ramified primes, a p-th power can have vanishing
imaginary part modulo p only if the base already does. -/
theorem descend (z : ℤ√d) {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (hd : ¬ (p:ℤ) ∣ d) (hi : (p:ℤ) ∣ (z^p).im) : (p:ℤ) ∣ z.im := by
  let a : ℤ√d := (z.re : ℤ)
  let b : ℤ√d := ⟨0, z.im⟩
  have he : z = a + b := by ext <;> simp [a, b]
  have ha : (a^p).im = 0 := by
    dsimp [a]
    rw [← Int.cast_pow, im_intCast]
  have hb : b^2 = ((d*z.im*z.im : ℤ) : ℤ√d) := by
    ext <;> simp [pow_two, b]
  have hab : (p:ℤ) ∣ (b^p).im := by
    conv at hi => rhs; arg 1; lhs; rw [he]
    rw [add_pow_prime_eq hp, im_add, im_add, ha, zero_add] at hi
    apply (dvd_add_left ?_).mp hi
    rw [mul_assoc, mul_assoc, im_mul, re_natCast, im_natCast, zero_mul, add_zero]
    exact dvd_mul_right _ _
  obtain ⟨k, hk⟩ := ho
  have he' : b^p = b^(2*k+1) := by rw [hk]
  rw [he', pow_succ, pow_mul, hb, ← Int.cast_pow, im_smul] at hab
  have pp := Nat.prime_iff_prime_int.mp hp
  rcases pp.dvd_or_dvd hab with h | h
  · rcases pp.dvd_or_dvd (pp.dvd_of_dvd_pow h) with h' | h'
    · exact (pp.dvd_or_dvd h').resolve_left hd
    · exact h'
  · exact h

theorem gain_many (z : ℤ√d) {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (k : ℕ) (h : (p:ℤ) ∣ d ∨ (p:ℤ) ∣ (z^(p^k)).im) :
    (p:ℤ)^k ∣ (z^(p^k)).im := by
  by_cases hd : (p:ℤ) ∣ d
  · exact ramified z p k hd
  replace h := h.resolve_left hd
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ p, pow_mul] at h
    have hu := descend (z^(p^k)) hp ho hd h
    rw [pow_succ' (p:ℤ), pow_succ p, pow_mul]
    exact dvd_trans (mul_dvd_mul_left _ (ih hu)) (gain (z^(p^k)) p (.inr hu))

theorem lift_all (z : ℤ√d) {n : ℕ} (ho : ¬2 ∣ n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → (p:ℤ) ∣ d ∨ (p:ℤ) ∣ (z^n).im) :
    (n:ℤ) ∣ (z^n).im := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  by_cases hk : k = 0
  · simp [hk]
  have hpn := dvd_trans (dvd_pow_self p hk) hpk
  have hp2 := hp.odd_of_ne_two (by rintro rfl; contradiction)
  have hc := h p hp hpn
  rw [← Int.natCast_dvd, Nat.cast_pow]
  obtain ⟨r, hr⟩ := hpk
  rw [mul_comm] at hr
  rw [hr, pow_mul] at hc ⊢
  exact gain_many (z^r) hp hp2 k hc

/-- An arithmetic consequence of principalizing the ideal behind
y + s√(-D). The coefficient c may include any cleared denominators. -/
theorem obstruction {D s n y k c : ℕ} (hn : n = D*s^2) (hs : 0 < s) (ho : ¬ 2 ∣ n)
    (hy : n.Coprime y) (hc : n.Coprime c)
    (z : ℤ√(-(D:ℤ)))
    (he : (z^n).im = (c:ℤ) * ((⟨y, s⟩ : ℤ√(-(D:ℤ)))^k).im) :
    D*s ∣ k := by
  obtain ⟨_, b, _, hi⟩ := leading (⟨y, s⟩ : ℤ√(-(D:ℤ))) k
  rw [hi] at he
  change (z^n).im = (c:ℤ) * (s * ((k:ℤ)*y^(k-1) + -(D:ℤ)*s^2*b)) at he
  have hdiv : (n:ℤ) ∣ (z^n).im := by
    apply lift_all z ho
    intro p hp hpn
    rw [hn] at hpn
    rcases hp.dvd_mul.mp hpn with h | h
    · exact Or.inl (dvd_neg.mpr (Int.natCast_dvd_natCast.mpr h))
    · rw [he]
      exact Or.inr (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (hp.dvd_of_dvd_pow h)) _) _)
  have main : n ∣ s * k * (c*y^(k-1)) := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    obtain ⟨a, ha⟩ := hdiv
    refine ⟨a + c*s*b, ?_⟩
    rw [he] at ha
    rw [hn, Nat.cast_mul, Nat.cast_pow] at ha ⊢
    linear_combination ha
  have h := (hc.mul_right (hy.pow_right (k-1))).dvd_of_dvd_mul_right main
  rw [hn, pow_two, ← mul_assoc, mul_comm s k] at h
  exact Nat.dvd_of_mul_dvd_mul_right hs h

end SunSquareCoefficient

theorem OMA.solution : OMA.R_OeisA232616_conjecture_2_R2_H1_R2.H2 := by
  intro D s n y k c hn hs ho hy hc u he
  exact SunSquareCoefficient.obstruction hn hs ho hy hc u he
