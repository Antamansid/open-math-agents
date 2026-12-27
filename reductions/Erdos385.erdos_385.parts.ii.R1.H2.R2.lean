import OMAReductions.R_Erdos385_erdos_385_parts_ii_R1
import Mathlib

/-! Three short intervals for balanced semiprimes per square shell.

Put u = floor(sqrt n)+1. The deficit u²-n belongs to one of the
three cells of length 2u/3 beginning at zero. For cell t seek just
one product a*b of primes whose deficit u²-a*b lies between
2(t+1)u/3 and 2(t+1)u/3 + u/8, with the smaller factor at least
23u/24. That product serves the entire cell, with margin at least
u/6. The three product estimates are a sufficient prime distribution
input. They do not refer to the endpoint, its factorization or the
screening alternative. -/

namespace OMA.R_Erdos385_erdos_385_parts_ii_R1_H2_R2
open Filter

def H1 : Prop :=
  ∀ᶠ u : ℕ in atTop, ∀ t : ℕ, t < 3 →
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a ≤ b ∧ 23*u ≤ 24*a ∧
      24*(a*b)+(16*t+16)*u ≤ 24*u^2 ∧ 24*u^2 ≤ 24*(a*b)+(16*t+19)*u

def H2 : Prop :=
  ∀ n T u t a b : ℕ, 6*T < u →
    16*t*u+24*n ≤ 24*u^2 → 24*u^2 < (16*t+16)*u+24*n →
    a.Prime → b.Prime → a ≤ b → 23*u ≤ 24*a →
    24*(a*b)+(16*t+16)*u ≤ 24*u^2 → 24*u^2 ≤ 24*(a*b)+(16*t+19)*u →
    ∃ i : ℕ, T < i ∧ i+1 < n+T ∧ ¬ (n+T-i).Prime ∧
      ∀ r : ℕ, r.Prime → r ≤ i → ¬ r ∣ n+T-i

lemma shell (n : ℕ) :
    let u := n.sqrt + 1
    ∃ t : ℕ, t < 3 ∧ 16*t*u+24*n ≤ 24*u^2 ∧ 24*u^2 < (16*t+16)*u+24*n := by
  intro u
  have hh : n < u^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
  have hl : u^2 < n+2*u := by
    dsimp [u]
    nlinarith [Nat.sqrt_le n]
  by_cases h : 24*u^2 < 16*u + 24*n
  · exact ⟨0,by decide,by norm_num; omega,by simpa using h⟩
  by_cases h' : 24*u^2 < 32*u + 24*n
  · exact ⟨1,by decide,by norm_num; omega,by norm_num; omega⟩
  · exact ⟨2,by decide,by norm_num; omega,by norm_num; omega⟩

theorem main : H1 → H2 → OMA.R_Erdos385_erdos_385_parts_ii_R1.H2 := by
  intro h1 h2 T
  obtain ⟨B,hB⟩ := eventually_atTop.1 h1
  filter_upwards [eventually_ge_atTop ((B+6*T)^2)] with n hn
  intro _ _ _ _ _ _ _ _
  have hu : B+6*T ≤ n.sqrt := Nat.le_sqrt.mpr (by rw [← sq]; exact hn)
  obtain ⟨t,ht,hl,hr⟩ := shell n
  obtain ⟨a,b,ha,hb,hab,hs,hg,hh⟩ := hB (n.sqrt+1) (by omega) t ht
  exact h2 n T _ t a b (by omega) hl hr ha hb hab hs hg hh

end OMA.R_Erdos385_erdos_385_parts_ii_R1_H2_R2
