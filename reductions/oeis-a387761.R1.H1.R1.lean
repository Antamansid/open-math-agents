import OMAReductions.R_oeis_a387761_R1
import Mathlib

/-! A pair of modular tests for the 6t+1 branch.

Write N = 64·3^k = 3x^6 and m = N/18. The two tests involve the
same power v = 3^m. A prime lower neighbor gives x²v³ = 1 modulo N−1.
For the upper neighbor we use the cubic character of 2. Because k is
invertible modulo 18 this forces v itself to be 1 modulo N+1.
Neither remaining orbit condition refers to primality of a neighbor. -/

namespace OMA.R_oeis_a387761_R1_H1_R1

private theorem lower (x m N : ℕ) (hx : N = 3*x^6) (hm : N = 18*m)
    (hN : 1 < N) (hp : (N-1).Prime) :
    (x : ZMod (N-1))^2 * ((3 : ZMod (N-1))^m)^3 = 1 := by
  let _ : Fact (N-1).Prime := ⟨hp⟩
  have hn : (N : ZMod (N-1)) = 1 := by
    have e := ZMod.natCast_self (N-1)
    rw [Nat.cast_sub hN.le, Nat.cast_one] at e
    exact sub_eq_zero.mp e
  have hbase : (3 : ZMod (N-1)) * (x : ZMod (N-1))^6 = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (congrArg (fun z : ℕ => (z : ZMod (N-1))) hx.symm).trans hn
  have hpow : (x : ZMod (N-1))^N = (x : ZMod (N-1))^2 := by
    conv_lhs => arg 2; rw [show N = N-1+1 by omega]
    rw [pow_succ, ZMod.pow_card, pow_two]
  have e := congrArg (fun z : ZMod (N-1) => z^(m*3)) hbase
  rw [mul_pow, ← pow_mul, show 6*(m*3) = N by omega, hpow, one_pow] at e
  rw [← pow_mul, mul_comm]
  exact e

private theorem upper (t m N : ℕ) (hn : N = 64*3^(6*t+1)) (hm : N = 18*m)
    (he : Even m) (hN : 3 < N) (hq : (N+1).Prime)
    (hc : (2 : ZMod (N+1))^(6*m) = 1) :
    (3 : ZMod (N+1))^m = 1 := by
  let _ : Fact (N+1).Prime := ⟨hq⟩
  have hn1 : (N : ZMod (N+1)) = -1 := by
    have e := ZMod.natCast_self (N+1)
    rw [Nat.cast_add, Nat.cast_one] at e
    exact eq_neg_of_add_eq_zero_left e
  have hbase : (64 : ZMod (N+1)) * (3 : ZMod (N+1))^(6*t+1) = -1 := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (congrArg (fun z : ℕ => (z : ZMod (N+1))) hn.symm).trans hn1
  have h64 : (64 : ZMod (N+1))^m = 1 := by
    rw [pow_mul] at hc
    norm_num at hc
    exact hc
  let v := (3 : ZMod (N+1))^m
  have e : v^(6*t+1) = 1 := by
    have e := congrArg (fun z : ZMod (N+1) => z^m) hbase
    rw [mul_pow, h64, one_mul, he.neg_one_pow, ← pow_mul, Nat.mul_comm (6*t+1), pow_mul] at e
    exact e
  have f : v^18 = 1 := by
    have h3 : (3 : ZMod (N+1)) ≠ 0 := by
      have hd : ¬ N+1 ∣ 3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      exact_mod_cast mt (ZMod.natCast_eq_zero_iff 3 (N+1)).mp hd
    dsimp only [v]
    rw [← pow_mul, Nat.mul_comm, ← hm]
    simpa only [Nat.add_sub_cancel] using ZMod.pow_card_sub_one_eq_one h3
  have g : v^((6*t+1)*(12*t+1)) = 1 := by rw [pow_mul, e, one_pow]
  rw [show (6*t+1)*(12*t+1) = 18*(4*t^2+t)+1 by ring, pow_succ, pow_mul,
    f, one_pow, one_mul] at g
  exact g

/-- The x = 1 case of the cubic residue criterion for primes of the form
x² + 27y². See Cox, Primes of the Form x² + ny², section 4. -/
def H1 : Prop :=
  ∀ y : ℕ, (27*y^2+1).Prime → (2 : ZMod (27*y^2+1))^(9*y^2) = 1

/-- Separation of the two modular orbits after the preliminary filters. -/
def H2 : Prop :=
  ∀ t : ℕ, let k := 6*t+1
    let x := 2*3^t
    let N := 3*x^6
    let m := N/18
    226 < k → k % 5 ≠ 3 → k % 11 ≠ 2 → k % 10 ≠ 9 → k % 22 ≠ 21 → k % 8 ≠ 1 →
    (x : ZMod (N-1))^2 * ((3 : ZMod (N-1))^m)^3 = 1 →
    (3 : ZMod (N+1))^m ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a387761_R1.H1 := by
  intro cubic sep t
  dsimp only
  intro hk h5 h11 h10 h22 h8 hp hq
  let x := 2*3^t
  let N := 3*x^6
  let m := N/18
  let y := 8*3^(3*t-1)
  have hn : N = 64*3^(6*t+1) := by
    dsimp only [N, x]
    rw [mul_pow, ← pow_mul, Nat.mul_comm t 6, pow_succ]
    ring
  have hy : N = 27*y^2 := by
    dsimp only [y]
    rw [hn, mul_pow, ← pow_mul, show 6*t+1 = (3*t-1)*2+3 by omega, pow_add]
    ring
  have hm0 : N = 36*(48*3^((3*t-1)*2)) := by
    rw [hy]
    dsimp only [y]
    rw [mul_pow, ← pow_mul]
    ring
  have hm : N = 18*m := by unfold m; omega
  have he : Even m := ⟨48*3^((3*t-1)*2), by omega⟩
  have hN : 3 < N := by
    have h := Nat.one_le_pow (6*t+1) 3 (by decide)
    omega
  have hc : (2 : ZMod (N+1))^(6*m) = 1 := by
    rw [show 6*m = 9*y^2 by omega, hy]
    exact cubic y (hy ▸ (show (N+1).Prime from hq))
  exact sep t hk h5 h11 h10 h22 h8 (lower x m N rfl hm (by omega) hp)
    (upper t m N hn hm he hN hq hc)

end OMA.R_oeis_a387761_R1_H1_R1
