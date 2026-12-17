import OMAReductions.R_oeis_a240170_R1

/-! A certified finite chain for cousin primes, then a sufficient
ternary-interval statement. Consecutive starts need not be known:
a single intervening witness bounds the next one. -/

namespace OMA.R_oeis_a240170_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, 3 ≤ x → x < 3^336 →
    ∃ z, x < z ∧ z+4 ≤ 10*x ∧ Nat.Prime z ∧ Nat.Prime (z+4)

def H2 : Prop :=
  ∀ j : ℕ, 337 ≤ j →
    ∃ z, 3^j ≤ z ∧ z+4 ≤ 3^(j+1) ∧ Nat.Prime z ∧ Nat.Prime (z+4)

theorem main : H1 → H2 → OMA.R_oeis_a240170_R1.H2 := by
  intro small large x y hx hx4 _ _ hxy gap
  have hx3 : 3 ≤ x := by
    have := hx.two_le
    by_contra! h
    rw [show x=2 by omega] at hx4
    exact (by decide : ¬ Nat.Prime (2+4)) hx4
  suffices hh : ∃ z, x < z ∧ z+4 ≤ 10*x ∧ Nat.Prime z ∧ Nat.Prime (z+4) by
    obtain ⟨z,hz,hb,hp⟩ := hh
    by_contra! he
    exact gap z hz (by omega) hp
  by_cases hs : x < 3^336
  · exact small x hx3 hs
  have hl : 336 ≤ Nat.log 3 x :=
    Nat.le_log_of_pow_le (by decide) (by omega)
  obtain ⟨z,hz,hb,hp⟩ := large (Nat.log 3 x+1) (by omega)
  refine ⟨z,(Nat.lt_pow_succ_log_self (by decide : 1 < 3) x).trans_le hz,?_,hp⟩
  have he := Nat.pow_log_le_self 3 (by omega : x≠0)
  rw [pow_succ,pow_succ] at hb
  omega

end OMA.R_oeis_a240170_R1_H2_R1
