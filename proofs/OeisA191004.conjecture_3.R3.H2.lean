import OMAReductions.R_OeisA191004_conjecture_3_R3

import Mathlib

theorem character : ∀ m p q z : ℕ, 8 < m → Even m → p.Prime → q.Prime → m = p+q → q ≤ m/2 →
    q+1 = 2*(z^2 % (m+1)) →
    ∀ r ∈ (m+1).primeFactors, jacobiSym (((q+1)/2) : ℤ) r = 1 := by
  intro m p q z hm he hp hq hs le hz r hr
  have eq : (((q:ℤ)+1)/2) = ((z^2 % (m+1) : ℕ) : ℤ) := by omega
  have hdiv := Nat.dvd_of_mem_primeFactors hr
  have hmod : (z^2 % (m+1) : ℕ) ≡ z^2 [MOD r] :=
    Nat.ModEq.of_dvd hdiv (by simp [Nat.ModEq])
  have hi := Int.natCast_modEq_iff.mpr hmod
  rw [Nat.cast_pow] at hi
  rw [eq,jacobiSym.mod_left' hi]
  apply jacobiSym.sq_one'
  rw [Int.gcd_natCast_natCast]
  have prime := Nat.prime_of_mem_primeFactors hr
  suffices ¬r ∣ z from (prime.coprime_iff_not_dvd.mpr this).symm.gcd_eq_one
  intro hd
  have hd' : r ∣ z^2 := hd.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))
  have hz' : r ∣ z^2%(m+1) := (hmod.dvd_iff (dvd_refl _)).mpr hd'
  have hq' : r ∣ q+1 := by rw [hz]; exact dvd_mul_of_dvd_right hz' _
  have ht := Nat.dvd_sub hdiv hq'
  rw [show m+1-(q+1) = p by omega] at ht
  have heq := (Nat.prime_dvd_prime_iff_eq prime hp).mp ht
  have pos : 0 < z^2%(m+1) := by omega
  have := Nat.le_of_dvd pos hz'
  have := hp.two_le
  omega

theorem OMA.solution : OMA.R_OeisA191004_conjecture_3_R3.H2 := character
