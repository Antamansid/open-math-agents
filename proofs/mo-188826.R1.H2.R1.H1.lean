import OMAReductions.R_mo_188826_R1_H2_R1
import Mathlib

namespace FractionCheck

def testRange (i : ℕ) : Bool :=
  (List.range 2500).all fun j =>
    let n := 4*(2500*i+j+1)+1
    decide (((((1:ℕ) <<< n) + (2*n+1)) % (2*n*(n+1)+1)) ≠ 0)

set_option maxRecDepth 7000 in
theorem c0 : testRange 0 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c1 : testRange 1 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c2 : testRange 2 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c3 : testRange 3 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c4 : testRange 4 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c5 : testRange 5 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c6 : testRange 6 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c7 : testRange 7 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c8 : testRange 8 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c9 : testRange 9 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c10 : testRange 10 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c11 : testRange 11 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c12 : testRange 12 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c13 : testRange 13 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c14 : testRange 14 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c15 : testRange 15 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c16 : testRange 16 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c17 : testRange 17 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c18 : testRange 18 = true := by decide +kernel

set_option maxRecDepth 7000 in
theorem c19 : testRange 19 = true := by decide +kernel

theorem all_checked (i : Fin 20) : testRange i = true := by
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19

def plusTest (n : ℕ) :=
  decide (((1:ℕ) <<< n) % (2*n*(n+1)+1) ≠ 2*n+1 ∨ n = 2047 ∨ n = 32767)

def plusRange (i : ℕ) :=
  (List.range 1250).all (fun j => plusTest (32*(1250*i+j+1)-1))

set_option maxRecDepth 5000 in
theorem b0 : plusRange 0 = true := by decide +kernel

set_option maxRecDepth 5000 in
theorem b1 : plusRange 1 = true := by decide +kernel

set_option maxRecDepth 5000 in
theorem b2 : plusRange 2 = true := by decide +kernel

set_option maxRecDepth 5000 in
theorem b3 : plusRange 3 = true := by decide +kernel

set_option maxRecDepth 5000 in
theorem b4 : plusRange 4 = true := by decide +kernel

theorem plus_checked (i : Fin 5) : plusRange i = true := by
  fin_cases i
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4

theorem large (n k m p : ℕ) (hd : n+1 = 2^(4*k+1)*m) (ho : Odd m)
    (hr : m%5 = 0 ∨ m%5 = 3 ∨ m%5 = 4) (hp : p = 2*n*(n+1)+1) (pp : p.Prime)
    (ht : (2 : ZMod p)^n = (-1)^(n/2+1)*(2*n+1)) : 200001 < n := by
  have h2 : 2 ≤ 2^(4*k+1) := Nat.le_self_pow (by omega) _
  have hm : 1 < m := by rw [Nat.odd_iff] at ho;omega
  have h1 : 1 < n := by nlinarith
  by_contra! hle
  by_cases hk : k = 0
  · have hn : n%4 = 1 := by
      subst k
      norm_num at hd
      rw [Nat.odd_iff] at ho
      omega
    have ho' : Odd (n/2+1) := Nat.odd_iff.mpr (by omega)
    rw [ho'.neg_one_pow,neg_one_mul] at ht
    have hz : p ∣ 2^n+(2*n+1) := by
      apply (ZMod.natCast_eq_zero_iff ..).mp
      push_cast
      rw [ht,neg_add_cancel]
    rw [hp] at hz
    let q := (n-1)/4-1
    have hq : q < 50000 := by unfold q;omega
    have hc := all_checked ⟨q/2500,by omega⟩
    rw [testRange,List.all_eq_true] at hc
    have he := hc (q%2500) (List.mem_range.mpr (by omega))
    change decide (((((1:ℕ) <<< (4*(2500*(q/2500)+q%2500+1)+1)) +
      (2*(4*(2500*(q/2500)+q%2500+1)+1)+1)) %
      (2*(4*(2500*(q/2500)+q%2500+1)+1)*(4*(2500*(q/2500)+q%2500+1)+1+1)+1)) ≠ 0) = true at he
    rw [show 4*(2500*(q/2500)+q%2500+1)+1 = n by unfold q; omega, Nat.shiftLeft_eq,
      one_mul,decide_eq_true_eq] at he
    exact he (Nat.mod_eq_zero_of_dvd hz)
  have hd32 : 32 ∣ n+1 := by
    rw [hd]
    exact dvd_mul_of_dvd_left (show 32 ∣ 2^(4*k+1) from
      pow_dvd_pow 2 (show 5 ≤ 4*k+1 by omega)) _
  have he : Even (n/2+1) := Nat.even_iff.mpr (by omega)
  rw [he.neg_one_pow,one_mul] at ht
  have hz : 2^n ≡ 2*n+1 [MOD p] := (ZMod.natCast_eq_natCast_iff ..).mp (by push_cast;exact ht)
  have heq : 2^n%p = 2*n+1 := Eq.trans hz (Nat.mod_eq_of_lt (by nlinarith))
  let q := (n+1)/32-1
  have hq : q < 6250 := by unfold q;omega
  have hc := plus_checked ⟨q/1250,by omega⟩
  rw [plusRange,List.all_eq_true] at hc
  have hw := hc (q%1250) (List.mem_range.mpr (by omega))
  change plusTest (32*(1250*(q/1250)+q%1250+1)-1) = true at hw
  rw [show 32*(1250*(q/1250)+q%1250+1)-1 = n by unfold q;omega,plusTest,
    Nat.shiftLeft_eq,one_mul,← hp,heq,decide_eq_true_eq] at hw
  rcases hw with h | rfl | rfl
  · exact h rfl
  · subst p
    exact (Nat.not_prime_iff_exists_dvd_lt (by decide : 2 ≤ 2*2047*(2047+1)+1)).mpr ⟨277,by decide,by decide,by decide⟩ pp
  · subst p
    exact (Nat.not_prime_iff_exists_dvd_lt (by decide : 2 ≤ 2*32767*(32767+1)+1)).mpr ⟨5581,by decide,by decide,by decide⟩ pp

end FractionCheck

theorem OMA.solution : OMA.R_mo_188826_R1_H2_R1.H1 := FractionCheck.large
