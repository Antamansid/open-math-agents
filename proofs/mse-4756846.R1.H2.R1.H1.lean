import OMAReductions.R_mse_4756846_R1_H2_R1
import Mathlib
/-! A Lucas certificate at Fibonacci index three and exponent 83.
The modular exponentiation verifier and list-of-factors lemma are from
@menelikbaye-digitalmethod in reductions/mse-4756846.R1.lean.
Source https://github.com/lefttosolve2/open-math-agents/pull/17491 -/
namespace Fib83
-- Repeated squaring follows the A078680 Proth certificate verifier.
private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem cert_5827849 : Nat.Prime 5827849 := by
  refine prime_from_factors 5827849 7 [2, 2, 2, 3, 13, 18679]
    (by decide) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem cert_103048026019 : Nat.Prime 103048026019 := by
  refine prime_from_factors 103048026019 7 [2, 3, 7, 421, 5827849]
    (by decide) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_5827849
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem cert_153193256440365781 : Nat.Prime 153193256440365781 := by
  refine prime_from_factors 153193256440365781 6 [2, 2, 3, 3, 3, 5, 2753, 103048026019]
    (by decide) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_103048026019
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem cert_51472934163962902417 : Nat.Prime 51472934163962902417 := by
  refine prime_from_factors 51472934163962902417 5 [2, 2, 2, 2, 3, 7, 153193256440365781]
    (by decide) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_153193256440365781
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem cert_4976097734002491093429106199183 : Nat.Prime 4976097734002491093429106199183 := by
  refine prime_from_factors 4976097734002491093429106199183 5 [2, 7, 19, 14887, 24413, 51472934163962902417]
    (by decide) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_51472934163962902417
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem cert_798167678837469920188160718521149336927 : Nat.Prime 798167678837469920188160718521149336927 := by
  refine prime_from_factors 798167678837469920188160718521149336927 3 [2, 3, 3, 83, 101, 1063, 4976097734002491093429106199183]
    (by decide) (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact cert_4976097734002491093429106199183
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem success : ((Nat.fib 3 ^ 83 + Nat.fib 4 ^ 83) / (Nat.fib 3 + Nat.fib 4)).Prime := by
  change ((2 ^ 83 + 3 ^ 83) / 5).Prime
  exact cert_798167678837469920188160718521149336927

theorem failedBase : ¬ ((2 ^ 83 + 1) / 3).Prime := by
  intro hp
  have hd : 499 ∣ (2 ^ 83 + 1) / 3 := by decide
  rcases hp.eq_one_or_self_of_dvd 499 hd with h|h <;> revert h <;> decide

end Fib83

theorem OMA.solution : OMA.R_mse_4756846_R1_H2_R1.H1 := Fib83.success

