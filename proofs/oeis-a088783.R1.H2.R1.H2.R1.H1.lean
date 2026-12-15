import OMAReductions.R_oeis_a088783_R1_H2_R1_H2_R1

import Mathlib

/-! Binary modular power certificates for the base 185 progression. -/
namespace Base185
def jump (x m : ℕ) :=
  let y := x^5 % m
  let z := y^6 % m
  (z^6*y) % m

def iter (m : ℕ) : ℕ → ℕ
  | 0 => 1024 % m
  | k+1 => jump (iter m k) m

theorem jump_spec (x m : ℕ) : jump x m ≡ x^185 [MOD m] := by
  have A := Nat.mod_modEq (x^5) m
  have B := (Nat.mod_modEq _ m).trans (A.pow 6)
  have C := (B.pow 6).mul A
  rw [← pow_mul,← pow_mul,← pow_add] at C
  exact (Nat.mod_modEq _ _).trans C

theorem iter_spec (m k : ℕ) : iter m k ≡ 2^(10*185^k) [MOD m] := by
  induction k with
  | zero => exact Nat.mod_modEq _ _
  | succ k ih =>
    rw [iter,pow_succ,← mul_assoc,pow_mul 2 _ 185]
    exact (jump_spec _ m).trans (ih.pow 185)

def witness (k : ℕ) :=
  let m := 10*185^k+1
  iter m k != 1

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem passed : (List.range 86).all (fun i => witness (3*i+1)) = true := by decide +kernel

theorem prefixRange (k : ℕ) (hk : 1 ≤ k) (hu : k ≤ 256) (hr : k%3 = 1) :
    ¬ Nat.Prime (10*185^k+1) := by
  intro hp
  let m := 10*185^k+1
  have H := List.all_eq_true.mp passed (k/3) (List.mem_range.mpr (by omega))
  rw [show 3*(k/3)+1 = k by omega] at H
  change (iter m k != 1) = true at H
  have hm : 2 < m := by
    have := Nat.pow_pos (by decide : 0 < 185) (n := k)
    unfold m
    omega
  have cop : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd hp).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) hm) |>.symm
  have F := Nat.ModEq.pow_totient cop
  rw [Nat.totient_prime hp,show m-1=10*185^k by unfold m; omega] at F
  have h := (iter_spec m k).trans F
  have hlt : iter m k < m := by
    cases k <;> rw [iter] <;> exact Nat.mod_lt _ (by omega)
  change iter m k % m = 1 % m at h
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : 1 < m)] at h
  exact (bne_iff_ne.mp H) h
end Base185

theorem OMA.solution : OMA.R_oeis_a088783_R1_H2_R1_H2_R1.H1 := Base185.prefixRange
