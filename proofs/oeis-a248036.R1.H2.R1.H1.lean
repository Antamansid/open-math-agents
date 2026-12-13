import OMAReductions.R_oeis_a248036_R1_H2_R1

namespace ExponentChange

open ArithmeticFunction Finset

theorem triple (p k : ℕ) :
    (∑ i ∈ range (k+(k+k)), p^i) =
    (∑ i ∈ range k, p^i) * ((p^k)^2 + p^k + 1) := by
  rw [sum_range_add,sum_range_add (fun i => p^(k+i))]
  simp only [pow_add,← mul_sum]
  ring

theorem ratio (p e c : ℕ) (hp : Nat.Prime p) (hc : ¬ p ∣ c) :
    sigma 1 (p^e*c*(p^(e+1))^2) = sigma 1 (p^e*c) *
      ((p^(e+1))^2 + p^(e+1) + 1) := by
  have cop := hp.coprime_iff_not_dvd.mpr hc
  rw [show p^e*c*(p^(e+1))^2 = p^(3*e+2)*c by
    rw [← pow_mul,mul_right_comm,← pow_add]; congr 2; ring]
  rw [isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left (3*e+2)),
    isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left e),
    sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hp,
    show 3*e+2+1=e+1+(e+1+(e+1)) by omega,triple]
  ring

theorem criterion (p e c : ℕ) (hp : Nat.Prime p) (hc : ¬ p ∣ c) :
    let b := p^e*c
    let x := p^(e+1)
    let m := b*x^2
    m+b ∣ sigma 1 m ^ 2 + sigma 1 b ^ 2 ↔ b ∣ sigma 1 b ^ 2 * ((x+1)^2+1) := by
  intro b x m
  have r : sigma 1 m = sigma 1 b * (x^2+x+1) := ratio p e c hp hc
  rw [r,show m+b=(x^2+1)*b by unfold m; ring,
    show (sigma 1 b * (x^2+x+1))^2 + sigma 1 b ^ 2 =
      (x^2+1)*(sigma 1 b ^ 2*((x+1)^2+1)) by ring]
  exact Nat.mul_dvd_mul_iff_left (by positivity)

end ExponentChange

theorem OMA.solution : OMA.R_oeis_a248036_R1_H2_R1.H1 := by
  exact ExponentChange.criterion

