import OMAReductions.R_oeis_a242802_R1
import Mathlib

/-!
A finite cover by shifted prime masks works through one million.
The tail will require unbounded shifts, since at multiples of K factorial
above 2K no admissible shift at most K works.
-/

namespace OMA.R_oeis_a242802_R1_H2_R2

open OMA.S_oeis_a242802

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 1000000 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ n-p ≤ 1000 ∧ InA242754 (n-p)

def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ InA242754 (n-p)

theorem main : H1 → H2 → OMA.R_oeis_a242802_R1.H2 := by
  intro small tail n hn
  by_cases h : n ≤ 1000000
  · obtain ⟨p,hp,lt,_,hk⟩ := small n hn h
    exact ⟨p,hp,lt,hk⟩
  exact tail n (by omega)

end OMA.R_oeis_a242802_R1_H2_R2
