import OMAReductions.R_oeis_a006370_R1_H2_R2
import Mathlib
open OMA.S_oeis_a006370
open OMA.R_oeis_a006370_R1

/-! The 18 ordinary steps following the negative cycle based at -17. -/
namespace SeventeenOrbit

def Above (n a k : ℕ) : Prop :=
  collatzStep^[k] n = a ∧ ∀ i ≤ k, n ≤ collatzStep^[i] n

theorem extend {n a b k : ℕ} (h : Above n a k) (s : collatzStep a = b) (le : n ≤ b) :
    Above n b (k+1) := by
  have e : collatzStep^[k+1] n = b := by rw [Function.iterate_succ_apply',h.1,s]
  refine ⟨e,fun i hi => ?_⟩
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · rwa [e]
  · exact h.2 i (by omega)

theorem join {n a b k l : ℕ} (h : Above n a k) (g : Above a b l) : Above n b (k+l) := by
  constructor
  · rw [add_comm,Function.iterate_add_apply,h.1,g.1]
  intro i hi
  by_cases small : i ≤ k
  · exact h.2 i small
  have lo : n ≤ a := by rw [← h.1];exact h.2 k le_rfl
  rw [show i = (i-k)+k by omega,Function.iterate_add_apply,h.1]
  exact lo.trans (g.2 _ (by omega))

set_option maxHeartbeats 1250000 in
theorem lap (v : ℕ) (hv : 0 < v) : Above (2048*v-17) (2187*v-17) 18 := by
  have h0 : Above (2048*v-17) (2048*v-17) 0 :=
    ⟨rfl,fun i hi => by
      obtain rfl : i = 0 := by omega
      exact le_rfl⟩
  have h1 := extend h0 (st (2048*v-17) (6144*v-50) (by omega)) (by omega)
  have h2 := extend h1 (st (6144*v-50) (3072*v-25) (by omega)) (by omega)
  have h3 := extend h2 (st (3072*v-25) (9216*v-74) (by omega)) (by omega)
  have h4 := extend h3 (st (9216*v-74) (4608*v-37) (by omega)) (by omega)
  have h5 := extend h4 (st (4608*v-37) (13824*v-110) (by omega)) (by omega)
  have h6 := extend h5 (st (13824*v-110) (6912*v-55) (by omega)) (by omega)
  have h7 := extend h6 (st (6912*v-55) (20736*v-164) (by omega)) (by omega)
  have h8 := extend h7 (st (20736*v-164) (10368*v-82) (by omega)) (by omega)
  have h9 := extend h8 (st (10368*v-82) (5184*v-41) (by omega)) (by omega)
  have h10 := extend h9 (st (5184*v-41) (15552*v-122) (by omega)) (by omega)
  have h11 := extend h10 (st (15552*v-122) (7776*v-61) (by omega)) (by omega)
  have h12 := extend h11 (st (7776*v-61) (23328*v-182) (by omega)) (by omega)
  have h13 := extend h12 (st (23328*v-182) (11664*v-91) (by omega)) (by omega)
  have h14 := extend h13 (st (11664*v-91) (34992*v-272) (by omega)) (by omega)
  have h15 := extend h14 (st (34992*v-272) (17496*v-136) (by omega)) (by omega)
  have h16 := extend h15 (st (17496*v-136) (8748*v-68) (by omega)) (by omega)
  have h17 := extend h16 (st (8748*v-68) (4374*v-34) (by omega)) (by omega)
  have h18 := extend h17 (st (4374*v-34) (2187*v-17) (by omega)) (by omega)
  exact h18

theorem laps (t v : ℕ) (hv : 0 < v) :
    Above (2048^t*v-17) (2187^t*v-17) (18*t) := by
  induction t generalizing v with
  | zero =>
    simp [Above]
    omega
  | succ t ih =>
    have first := lap (2048^t*v) (by positivity)
    have rest := ih (2187*v) (by positivity)
    rw [show 2048^t*(2187*v) = 2187*(2048^t*v) by ring] at rest
    rw [show 2048^(t+1)*v = 2048*(2048^t*v) by ring,
      show 2187^(t+1)*v = 2187^t*(2187*v) by ring, show 18*(t+1) = 18+18*t by ring]
    exact join first rest

theorem halve (h u : ℕ) : collatzStep^[h] (2^h*u) = u := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ',mul_assoc,Function.iterate_succ_apply,st (2*(2^h*u)) (2^h*u) (by omega)]
    exact ih

theorem terminal (n t v h : ℕ) (_ht : 0 < t) (hn : n+17 = 2048^t*v)
    (div : 2^h ∣ 2187^t*v-17) (lt : 2187^t*v-17 < 2^h*n) :
    collatzStep^[18*t+h] n < n := by
  have hv : 0 < v := by
    by_contra! h
    obtain rfl : v = 0 := by omega
    simp at hn
  have e := (laps t v hv).1
  rw [← hn,Nat.add_sub_cancel] at e
  obtain ⟨u,hu⟩ := div
  rw [hu] at lt
  rw [add_comm, Function.iterate_add_apply,e,hu,halve]
  exact Nat.lt_of_mul_lt_mul_left lt

end SeventeenOrbit

theorem OMA.solution : OMA.R_oeis_a006370_R1_H2_R2.H2 := SeventeenOrbit.terminal
