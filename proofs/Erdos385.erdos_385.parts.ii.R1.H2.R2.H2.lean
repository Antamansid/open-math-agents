import OMAReductions.R_Erdos385_erdos_385_parts_ii_R1_H2_R2
import Mathlib

/-! A semiprime certificate for a whole cell of a square shell. -/

theorem OMA.solution : OMA.R_Erdos385_erdos_385_parts_ii_R1_H2_R2.H2 := by
  intro n T u t a b hT hl hr ha hb hab hs hg hh
  have hsmall : a*b < n := by omega
  have hlarge : n+T < a*b+a := by
    rw [add_mul] at hh
    omega
  have hgt : 1 < a*b :=
    lt_of_lt_of_le (by decide : 1 < 2*2) (Nat.mul_le_mul ha.two_le hb.two_le)
  refine ⟨n+T-a*b,by omega,by omega,?_,?_⟩
  · rw [Nat.sub_sub_self (by omega : a*b ≤ n+T)]
    exact Nat.not_prime_mul ha.ne_one hb.ne_one
  · intro r hr' hi hd
    rw [Nat.sub_sub_self (by omega : a*b ≤ n+T)] at hd
    rcases hr'.dvd_mul.mp hd with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hr' ha).mp h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hr' hb).mp h
      omega
