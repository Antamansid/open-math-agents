import OMAReductions.R_oeis_a202996_R1_H2_R1

/-! Exact quadratic covering identity. -/
namespace TwinCover
open Finset

lemma range_test (p m : ℕ) (h1 : p < m) (h2 : m < p^2) (hp : 4 ≤ p) :
    m.Prime ↔ ∀ r ∈ p.primesBelow, ¬ r ∣ m := by
  constructor
  · intro hm r hr h
    obtain ⟨hl,pr⟩ := Nat.mem_primesBelow.mp hr
    have := (Nat.prime_dvd_prime_iff_eq pr hm).mp h
    omega
  · intro h
    by_contra hn
    have le := Nat.minFac_sq_le_self (by omega : 0 < m) hn
    have lt : m.minFac < p := by
      by_contra! hge
      have := Nat.pow_le_pow_left hge 2
      omega
    exact h _ (Nat.mem_primesBelow.mpr ⟨lt,Nat.minFac_prime (by omega)⟩) (Nat.minFac_dvd m)

lemma local_test {q p r : ℕ} (hq : q < p) :
    (q^2 ≡ p^2-1 [MOD r] ∨ q^2 ≡ p^2+1 [MOD r]) ↔
      r ∣ p^2 - q^2 - 1 ∨ r ∣ p^2 - q^2 + 1 := by
  have hh : q^2 < p^2 := Nat.pow_lt_pow_left hq (by decide)
  rw [Nat.modEq_iff_dvd' (show q^2 ≤ p^2-1 by omega),
    Nat.modEq_iff_dvd' (show q^2 ≤ p^2+1 by omega),
    show p^2-1-q^2 = p^2-q^2-1 by omega,
    show p^2+1-q^2 = p^2-q^2+1 by omega]

theorem cover : OMA.R_oeis_a202996_R1_H2_R1.H1 := by
  intro p hp
  dsimp only
  ext q
  rw [mem_filter, mem_sdiff]
  by_cases h : q ∈ p.primesBelow
  · obtain ⟨hlt,hq⟩ := Nat.mem_primesBelow.mp h
    have low := Nat.pow_le_pow_left hq.two_le 2
    have ha : p < p^2 - q^2 - 1 := by
      have hb : (p+q)*1 ≤ (p+q)*(p-q) :=
        Nat.mul_le_mul_left _ (by omega)
      have hd : (p+q)*(p-q) = p^2-q^2 := by
        rw [Nat.mul_sub,add_mul,add_mul,mul_comm q p,sq,sq]; omega
      have := hq.two_le
      omega
    rw [range_test p _ ha (by omega) hp,
        range_test p (p^2-q^2+1) (by omega) (by omega) hp]
    simp only [mem_biUnion, mem_filter, h, true_and, local_test hlt]
    grind
  · simp [h]

end TwinCover

theorem OMA.solution : OMA.R_oeis_a202996_R1_H2_R1.H1 := TwinCover.cover
