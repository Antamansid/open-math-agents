import OMAReductions.R_oeis_a248036_R1

/-! Raise one prime exponent e to 3e+2, or reverse that move.
For e = 0 the prime-square construction is due to Magicalliuning (see
the parent step discussion). The changed exponent permits the prime
to divide the input, in particular at the even prime. A separate
Dirichlet argument handles all invertible residue classes. -/
namespace OMA.R_oeis_a248036_R1_H2_R1
open ArithmeticFunction

def H1 : Prop := ∀ p e c : ℕ, Nat.Prime p → ¬ p ∣ c →
  let b := p^e*c
  let x := p^(e+1)
  let m := b*x^2
  (m+b ∣ sigma 1 m ^ 2 + sigma 1 b ^ 2 ↔ b ∣ sigma 1 b ^ 2 * ((x+1)^2+1))

def H2 : Prop := ∀ n : ℕ, 900 < n →
  (∀ a : ℕ, Nat.Coprime a n → ¬ n ∣ sigma 1 n ^ 2 * ((a+1)^2+1)) →
  (∀ p e c : ℕ, Nat.Prime p → ¬ p ∣ c →
    let b := p^e*c
    let x := p^(e+1)
    n = b ∨ n = b*x^2 → ¬ b ∣ sigma 1 b ^ 2 * ((x+1)^2+1)) →
  ∃ m : ℕ, 0 < m ∧ m+n ∣ sigma 1 m ^ 2 + sigma 1 n ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a248036_R1.H2 := by
  intro link residual n hn
  have pos : 0 < n := by omega
  by_cases root : ∃ a : ℕ, Nat.Coprime a n ∧ n ∣ sigma 1 n ^ 2 * ((a+1)^2+1)
  · obtain ⟨a,ha,da⟩ := root
    obtain ⟨p,hp,prime,cong⟩ := Nat.forall_exists_prime_gt_and_modEq n pos.ne' ha
    have d := ((((cong.add_right 1).pow 2).add_right 1).mul_left (sigma 1 n ^ 2)).dvd_iff (dvd_refl n)
    have h := link p 0 n prime (Nat.not_dvd_of_pos_of_lt pos hp)
    simp only [pow_zero,one_mul,zero_add,pow_one] at h
    have pp := prime.pos
    exact ⟨n*p^2,by positivity,h.mpr (d.mpr da)⟩
  by_cases incident : ∃ p e c : ℕ, Nat.Prime p ∧ ¬ p ∣ c ∧
      (n = p^e*c ∨ n = p^e*c*(p^(e+1))^2) ∧
      p^e*c ∣ sigma 1 (p^e*c) ^ 2 * ((p^(e+1)+1)^2+1)
  · obtain ⟨p,e,c,hp,hc,h,d⟩ := incident
    have eq := (link p e c hp hc).mpr d
    have pc : 0 < c := Nat.pos_of_ne_zero (fun z => hc (z.symm ▸ dvd_zero p))
    have pp := hp.pos
    rcases h with rfl|rfl
    · exact ⟨p^e*c*(p^(e+1))^2,by positivity,eq⟩
    · refine ⟨p^e*c,by positivity,?_⟩
      rw [add_comm,add_comm (sigma 1 _ ^ 2)]
      exact eq
  apply residual n hn
  · exact fun a h d => root ⟨a,h,d⟩
  · exact fun p e c hp hc h d => incident ⟨p,e,c,hp,hc,h,d⟩

end OMA.R_oeis_a248036_R1_H2_R1

