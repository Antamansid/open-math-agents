import OMAReductions.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R2
import Mathlib
/-!
A cubic spacing sieve for prime powers in A376337.
Totient identities and the squarefree companion argument are adapted
from @TheBeems, reduction oeis-a376337.R1.H2.R1.H2.R1.H2.R1.
-/
namespace CubicSieve
open Finset

open OMA.S_oeis_a376337

private theorem totient_relations {p a : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (ha : 4 ≤ a) (haEven : Even a) (hTerm : IsTerm (p^a)) :
    let m := (p^a+1)/2
    Odd m ∧ 2*m = p^a+1 ∧ 2*m.totient = (p-1)*p^(a-1)+2 ∧
      2*m+1 = 2*m.totient+p^(a-1) := by
  let m := (p^a+1)/2
  obtain ⟨j, hj⟩ := haEven
  have hpMod : p ≡ 3 [MOD 4] := hp4
  have hpSq : p^2 ≡ 1 [MOD 4] := (hpMod.pow 2).trans (by decide : 3^2 ≡ 1 [MOD 4])
  have hMod : p^a ≡ 1 [MOD 4] := by
    rw [show a = 2*j by omega, pow_mul]
    simpa only [one_pow] using hpSq.pow j
  have hRem : p^a % 4 = 1 := hMod
  have hm : 2*m = p^a+1 := by dsimp [m]; omega
  have hmOdd : Odd m := ⟨m/2, by dsimp [m]; omega⟩
  have hNat : (p^a).totient+2 = 2*(p^a+1).totient := by
    have hQ : (Nat.totient (p^a) : ℚ)+2 = 2*(Nat.totient (p^a+1) : ℚ) := by
      linear_combination 2 * hTerm.2
    exact_mod_cast hQ
  rw [← hm, Nat.totient_two_mul_of_odd hmOdd, Nat.totient_prime_pow hp (by omega : 0 < a)] at hNat
  have hPhi : 2*m.totient = (p-1)*p^(a-1)+2 := by
    simpa only [mul_comm (p^(a-1)) (p-1)] using hNat.symm
  have hPow : p^a = p*p^(a-1) := by
    calc
      _ = p^(a-1+1) := by rw [show a-1+1 = a by omega]
      _ = _ := by rw [pow_succ, mul_comm]
  have hSplit : (p-1)*p^(a-1)+p^(a-1) = p*p^(a-1) := by
    calc
      _ = (p-1+1)*p^(a-1) := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [Nat.sub_add_cancel hp.one_le]
  have hGap : 2*m+1 = 2*m.totient+p^(a-1) := by omega
  exact ⟨hmOdd, hm, hPhi, hGap⟩

private theorem coprime_odd_companion {p P m : ℕ} (hP : 0 < P) (hOdd : Odd m)
    (hPlus : p+1 ∣ P+1) (hm : 2*m = p*P+1) (hGap : 2*m+1 = 2*m.totient+P) :
    m.Coprime m.totient := by
  let g := m.gcd m.totient
  have hgM : g ∣ m := Nat.gcd_dvd_left _ _
  have hgPhi : g ∣ m.totient := Nat.gcd_dvd_right _ _
  have hgMinus : g ∣ P-1 := by
    have h := Nat.dvd_sub (dvd_mul_of_dvd_right hgM 2) (dvd_mul_of_dvd_right hgPhi 2)
    rwa [show 2*m-2*m.totient = P-1 by omega] at h
  have hgPp : g ∣ p+1 := by
    have hgBig : g ∣ p*P+1 := hm ▸ dvd_mul_of_dvd_right hgM 2
    have h := Nat.dvd_sub hgBig (dvd_mul_of_dvd_right hgMinus p)
    have he : p*(P-1)+p = p*P := calc
      _ = p*(P-1)+p*1 := by rw [Nat.mul_one]
      _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel hP]
    rwa [show p*P+1-p*(P-1) = p+1 by omega] at h
  have hgTwo : g ∣ 2 := by
    have h := Nat.dvd_sub (hgPp.trans hPlus) hgMinus
    rwa [show P+1-(P-1) = 2 by omega] at h
  change g = 1
  rcases (Nat.dvd_prime Nat.prime_two).mp hgTwo with he | h2
  · exact he
  · exact (hOdd.not_two_dvd_nat (h2 ▸ hgM)).elim

private theorem squarefree_of_coprime_totient {m : ℕ} (hc : m.Coprime m.totient) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hq2
  have hqD : q ∣ m := (dvd_mul_left q q).trans hq2
  have hqMul : q ∣ (q^2).totient := by
    rw [Nat.totient_prime_pow hq (by decide : 0 < 2), show 2-1 = 1 by decide, pow_one]
    exact dvd_mul_right q (q-1)
  have hqPhi := hqMul.trans (Nat.totient_dvd_of_dvd (show q^2 ∣ m by simpa only [pow_two] using hq2))
  have hone := Nat.dvd_gcd hqD hqPhi
  rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hone
  exact hq.not_dvd_one hone


lemma sixteen {q x : ℕ} (hq : q.Prime) (ho : q ≠ 2) (h : q ∣ x^8+1) : 16 ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have he : (x:ZMod q)^8 + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (x^8+1) q).mpr h
  have hx : (x:ZMod q) ≠ 0 := by intro e; simp [e] at he
  have hn : (x:ZMod q)^8 ≠ 1 := by
    intro e
    rw [e] at he
    have hh : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by norm_num; simpa [one_add_one_eq_two] using he)
    exact ho (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two |>.mp hh)
  have he' : (x:ZMod q)^16 = 1 := by
    rw [show (16:ℕ) = 8*2 by decide,pow_mul,show (x:ZMod q)^8 = -1 by linear_combination he]
    norm_num
  have hord : orderOf (x:ZMod q) = 16 := orderOf_eq_prime_pow (p:=2) (n:=3) hn he'
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hx

theorem data (p u : ℕ) (hp : p.Prime) (hp8 : p%8=3) (hp11 : 11 ≤ p)
    (hu : 0 < u) (ht : IsTerm (p^(8*u))) :
    ∃ S : Finset ℕ, (∀ q ∈ S, 2 ≤ q) ∧
      2*(∏ q ∈ S, q) = p^(8*u)+1 ∧
      2*p*(∏ q ∈ S, (q-1)) = 2*(p-1)*(∏ q ∈ S,q)+p+1 ∧
      2^(4*S.card+1) ∣ (p-1)*p^(8*u-1)+2 := by
  let m := (p^(8*u)+1)/2
  let P := p^(8*u-1)
  have hp4 : p%4=3 := by
    have h : (p%8)%4=3 := by rw [hp8]
    simpa only [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 8)] using h
  have ha : 0 < 8*u := by omega
  have hEven : Even (8*u) := ⟨4*u, by omega⟩
  obtain ⟨ho,hm,hPhi,hGap⟩ := totient_relations hp hp4 (by omega : 4 ≤ 8*u) hEven ht
  change 2*m = p^(8*u)+1 at hm
  have hPrev : Odd (8*u-1) := ⟨4*u-1, by omega⟩
  have hPlus : p+1 ∣ P+1 := by
    simpa only [P, one_pow] using hPrev.nat_add_dvd_pow_add_pow p 1
  have hPow : p^(8*u) = p*P := by
    dsimp only [P]
    conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
    rw [mul_comm]
  have hProd : 2*m = p*P+1 := hm.trans (congrArg (·+1) hPow)
  have hC := coprime_odd_companion (show 0 < P by positivity) ho hPlus hProd hGap
  have hs := squarefree_of_coprime_totient hC

  have hm0 : 0 < m := by omega
  have hF : (∏ q ∈ m.primeFactors, (q-1)) = m.totient := by
    have := Nat.totient_mul_prod_primeFactors m
    rw [Nat.prod_primeFactors_of_squarefree hs,mul_comm m.totient] at this
    exact (Nat.eq_of_mul_eq_mul_left hm0 this).symm
  refine ⟨m.primeFactors,fun _ h => (Nat.prime_of_mem_primeFactors h).two_le,
    by rw [Nat.prod_primeFactors_of_squarefree hs]; exact hm,?_,?_⟩
  · rw [Nat.prod_primeFactors_of_squarefree hs,hF]
    have h1 : p-1+1=p := by omega
    change 2*m+1 = 2*m.totient+P at hGap
    change 2*p*m.totient=2*(p-1)*m+p+1
    linarith only [hProd,congrArg (fun z => 2*z*m) h1,congrArg (fun z => p*z) hGap]
  · have hh : (∏ _q ∈ m.primeFactors, (16:ℕ)) ∣ ∏ q ∈ m.primeFactors, (q-1) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro q hq
      have hd := Nat.dvd_of_mem_primeFactors hq
      apply sixteen (x:=p^u) (Nat.prime_of_mem_primeFactors hq)
      · intro he; subst q; exact ho.not_two_dvd_nat hd
      rw [← pow_mul,mul_comm u]
      exact hd.trans (by rw [← hm]; exact dvd_mul_left _ _)
    rw [prod_const,hF] at hh
    change 2*m.totient = (p-1)*p^(8*u-1)+2 at hPhi
    rw [← hPhi,pow_succ',pow_mul]
    exact Nat.mul_dvd_mul_left _ hh

end CubicSieve

theorem OMA.solution : OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R2.H1 := CubicSieve.data
