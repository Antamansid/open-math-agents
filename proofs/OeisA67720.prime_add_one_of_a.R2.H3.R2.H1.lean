import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2_H3_R2

/-! A lift modulo p squared and a size bound for repeated prime factors. -/

namespace SecondDigit

open OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R2

lemma lift_div {k p q b u : ℕ} (hp : p.Prime) (hq : q = u*p+1)
    (hk : k+1 = q*(b+2)) (h : p^2 ∣ k^2+1) :
    p^2 ∣ b^2 + 2*q*b + 2 := by
  have hc : p.Coprime (1 + 2*u*p) := by
    apply hp.coprime_iff_not_dvd.mpr
    rw [Nat.dvd_add_left (dvd_mul_left p (2*u))]
    exact hp.not_dvd_one
  have he : k^2+1 = (1+2*u*p)*(b^2+2*q*b+2) + p^2*(u^2*(b^2+4)) := by
    have hh : k = u*p*(b+2)+b+1 := by rw [hq] at hk; nlinarith
    rw [hh,hq]
    ring
  rw [he, Nat.dvd_add_left (dvd_mul_right ..)] at h
  exact (hc.pow_left 2).dvd_of_dvd_mul_left h

lemma size_bound {k p q b v : ℕ} (hq : 2*p < q)
    (hk : k+1 = q*(b+2)) (he : b^2+2*q*b+2 = v*p^2)
    (hp : 5 ≤ p) : 4*v*p^4 < k^2+8*k*p^2 := by
  have h1 : 2*p*b < k := by nlinarith [Nat.mul_le_mul_right b hq.le]
  have h2 : 2*q*b+2 < 2*k := by nlinarith
  have h3 := Nat.mul_le_mul_right (4*p^2) h2.le
  have h4 := congrArg (fun x : ℕ => x*(4*p^2)) he
  have h5 : (2*p*b)^2 < k^2 := by rw [sq,sq]; exact Nat.mul_lt_mul_of_lt_of_lt h1 h1
  nlinarith only [h3,h4,h5]

lemma mod_four {p q b v : ℕ} (hp : p%4=1) (hq : q%2=1)
    (he : b^2+2*q*b+2 = v*p^2) : v%4 = 1 ∨ v%4 = 2 := by
  have hu : 2*q % 4 = 2 := by omega
  have ht := congrArg (fun x : ℕ => x%4) he
  change (b^2+2*q*b+2)%4 = v*p^2%4 at ht
  rw [Nat.add_mod, Nat.add_mod (b^2), Nat.pow_mod b, Nat.mul_mod (2*q) b, hu,
    Nat.mul_mod v, Nat.pow_mod p, hp] at ht
  have : b%4 = 0 ∨ b%4 = 1 ∨ b%4 = 2 ∨ b%4 = 3 := by omega
  rcases this with h|h|h|h <;> norm_num [h] at ht <;> omega

theorem arithmetic : H1 := by
  intro k p q hp hp4 hq hd hdiv hsq
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  obtain ⟨u,hu⟩ := hd
  have hq2 := hq.two_le
  have hqu : q = u*p+1 := by rw [mul_comm] at hu; omega
  have hu1 : 1 ≤ u := by
    by_contra! h
    have : u=0 := by omega
    simp [this] at hqu
    omega
  have hqp : p < q := by nlinarith
  have hodd : q%2=1 := by obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega); omega
  have hu2 : 2 ≤ u := by
    by_contra! h
    rw [show u=1 by omega,one_mul] at hqu
    omega
  have hbig : 2*p < q := by nlinarith
  obtain ⟨m,hm⟩ := hdiv
  have hm3 : 3 ≤ m := by
    have hd' : p ∣ k^2+1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
    by_contra! h
    interval_cases m
    · simp at hm
    · rw [mul_one,hqu] at hm
      have hpk : p ∣ k := ⟨u,by rw [mul_comm];omega⟩
      exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow hpk (by decide : 2 ≠ 0))).mp hd')
    · have hkk : k = 2*u*p+1 := by rw [hqu] at hm; nlinarith
      have he : k^2+1 = p*(4*u^2*p+4*u)+2 := by rw [hkk]; ring
      rw [he,Nat.dvd_add_right (dvd_mul_right ..)] at hd'
      exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hd'
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ m)
  rw [add_comm] at hb
  rw [hb] at hm
  obtain ⟨v,hv⟩ := lift_div hp hqu hm hsq
  rw [mul_comm (p^2)] at hv
  have hvp : 0 < v := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at hv; omega)
  have hv4 := mod_four hp4 hodd hv
  refine ⟨u,b,v,hu2,by omega,hvp,hqu,hm,hv,hv4,size_bound hbig hm hv hp5,?_⟩
  intro hsmall
  have hb' : b+2 < p := by
    by_contra! h
    have := Nat.mul_le_mul hbig.le h
    nlinarith
  have hu' : u < p := by
    by_contra! h
    have hl : p^2 < q := by nlinarith
    have := Nat.mul_le_mul hl.le (show 3 ≤ b+2 by omega)
    nlinarith
  have hv' : v < 5 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right (p^2) h]
  exact ⟨hb',hu',by omega⟩

end SecondDigit

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R2.H1 := SecondDigit.arithmetic
