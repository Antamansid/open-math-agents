import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2
import Mathlib

/-!
Repeated factors in A067720. Write q=up+1 and k+1=q(b+2).
The lift to modulus p² forces b²+2qb+2=v p². Near the upper
limit on p the only possibilities for v are one and two, and
the totient condition descends to the cofactor after removing p².
-/

namespace OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R2

/-- Arithmetic lifting independent of the totient equation. -/
def H1 : Prop :=
  ∀ k p q : ℕ, p.Prime → p%4 = 1 → q.Prime → p ∣ q-1 →
    q ∣ k+1 → p^2 ∣ k^2+1 →
    ∃ u b v : ℕ, 2 ≤ u ∧ 0 < b ∧ 0 < v ∧ q = u*p+1 ∧ k+1 = q*(b+2) ∧
      b^2 + 2*q*b + 2 = v*p^2 ∧
      (v%4 = 1 ∨ v%4 = 2) ∧
      4*v*p^4 < k^2 + 8*k*p^2 ∧
      (k ≤ 2*p^2 → b+2 < p ∧ u < p ∧ (v = 1 ∨ v = 2))

/-- The two small coefficients in the lifted equation, with the
repeated prime factored out of both totients. -/
def H2 : Prop :=
  ∀ k p q u b v L : ℕ, p.Prime → p%4 = 1 → q.Prime →
    2 ≤ u → u < p → 0 < b → b+2 < p → (v = 1 ∨ v = 2) →
    q = u*p+1 → k+1 = q*(b+2) → (b+q)^2 + 2 = q^2 + v*p^2 →
    4*v*p^4 < k^2 + 8*k*p^2 →
    k^2+1 = p^2*L → ¬ p ∣ L →
    (p-1)*L.totient = k*u*(b+2).totient → False

/-- Larger k. Search via the lifted quadratic in b instead of a
divisibility test on k, keeping the totient equation. -/
def H3 : Prop :=
  ∀ p q u b v : ℕ, p.Prime → p%4 = 1 → q.Prime →
    2 ≤ u → 0 < b → 0 < v → q = u*p+1 →
    (v%4 = 1 ∨ v%4 = 2) → (b+q)^2 + 2 = q^2 + v*p^2 →
    let k := q*(b+2)-1
    2*p^2 < k → 4*v*p^4 < k^2 + 8*k*p^2 →
    2 ≤ (k+1).primeFactors.card → 2 ≤ (k^2+1).primeFactors.card →
    (k^2+1).totient = k*(k+1).totient → False

lemma peel {p q k u b L : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hu : 2 ≤ u) (hup : u < p) (hbp : b+2 < p)
    (hqu : q = u*p+1) (hk : k+1 = q*(b+2))
    (hN : k^2+1 = p^2*L) (he : (k^2+1).totient = k*(k+1).totient) :
    ¬ p ∣ L ∧ (p-1)*L.totient = k*u*(b+2).totient := by
  have hpq : p < q := by nlinarith
  have hco := hq.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega : 0 < b+2) (hbp.trans hpq))
  have hk0 : ¬ p ∣ k := by
    intro hd
    have hs : p ∣ k^2+1 := by rw [hN,sq,mul_assoc]; exact dvd_mul_right ..
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow hd (by decide : 2 ≠ 0))).mp hs)
  rw [hN,hk,Nat.totient_mul hco,Nat.totient_prime hq,hqu,Nat.add_sub_cancel] at he
  have hpeel : ¬p ∣ L := by
    intro hd
    rw [sq,mul_assoc, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_right ..),
      Nat.totient_mul_of_prime_of_dvd hp hd] at he
    have hc : p * L.totient = k*u*(b+2).totient := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [he]
      ring
    have hv : p ∣ k*u*(b+2).totient := ⟨_,hc.symm⟩
    rw [hp.dvd_mul,hp.dvd_mul] at hv
    have h1 := Nat.not_dvd_of_pos_of_lt (by omega : 0 < u) hup
    have h2 := Nat.not_dvd_of_pos_of_lt (Nat.totient_pos.mpr (by omega : 0 < b+2))
      ((Nat.totient_le _).trans_lt hbp)
    tauto
  refine ⟨hpeel, Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
  rw [Nat.totient_mul ((hp.coprime_iff_not_dvd.mpr hpeel).pow_left 2),
    Nat.totient_prime_pow hp (by decide : 0 < 2), show 2-1=1 by rfl, pow_one] at he
  rw [← mul_assoc p, he]
  ring

theorem main : H1 → H2 → H3 → OMA.R_OeisA67720_prime_add_one_of_a_R2.H3 := by
  intro h1 h2 h3 k p _ he _ hm hn hp hp4 hsq _ _ hex _
  obtain ⟨q,hq,hqk,hpq⟩ := hex
  obtain ⟨u,b,v,hu,hb,hv,hqu,hk,hl,hv4,hbound,hs⟩ := h1 k p q hp hp4 hq hpq hqk hsq
  have hnorm : (b+q)^2+2 = q^2+v*p^2 := by rw [← hl]; ring
  by_cases h : k ≤ 2*p^2
  · obtain ⟨hbp,hup,hv12⟩ := hs h
    obtain ⟨L,hL⟩ := hsq
    have ht := peel hp hq hu hup hbp hqu hk hL he
    exact h2 k p q u b v L hp hp4 hq hu hup hb hbp hv12 hqu hk hnorm hbound hL ht.1 ht.2
  · have hh := h3 p q u b v hp hp4 hq hu hb hv hqu hv4 hnorm
    dsimp only at hh
    rw [← hk,Nat.add_sub_cancel] at hh
    exact hh (lt_of_not_ge h) hbound hm hn he

end OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R2
