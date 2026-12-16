import OMAReductions.R_oeis_a228431_R1_H2_R1
import Mathlib
/-!
Use a common quadratic shift for the two branches. The constant 54
works through t=10000 and 53 already fails at t=157, j=0.
The proposed short search for larger arguments is stronger and open.
-/
namespace OMA.R_oeis_a228431_R1_H2_R1_H1_R1

def H1 : Prop := ∀ t j : ℕ, 153 ≤ t → t ≤ 10000 → j ≤ 1 →
    ∃ k : ℕ, 0 < k ∧ k^2 ≤ 54*t ∧ Nat.Prime (10*t^2 + (13+4*j)*t + 4+3*j + (5*k^2+k)/2)

def H2 : Prop :=
  ∀ t j : ℕ, 10000 < t → j ≤ 1 →
    ∃ k : ℕ, 0 < k ∧ k^2 ≤ 54*t ∧ Nat.Prime (10*t^2 + (13+4*j)*t + 4+3*j + (5*k^2+k)/2)

theorem main : H1 → H2 → OMA.R_oeis_a228431_R1_H2_R1.H1 := by
  intro small tail n hn hr
  let t := n/5
  let j := n%5-3
  have ht : 153 ≤ t := by unfold t;omega
  have hj : j ≤ 1 := by unfold j;omega
  have eq : n = 5*t+3+j := by unfold t j;omega
  have claim : ∃ k : ℕ, 0 < k ∧ k^2 ≤ 54*t ∧
      Nat.Prime (10*t^2 + (13+4*j)*t + 4+3*j + (5*k^2+k)/2) :=
    if h : t ≤ 10000 then small t j ht h hj else tail t j (by omega) hj
  obtain ⟨k,_,b,pr⟩ := claim
  have lt : k < t := by
    by_contra! h
    nlinarith
  refine ⟨k,lt,?_⟩
  change Nat.Prime (((4*n+1)^2+(10*k+1)^2-10)/40)
  have parity : 2 ∣ 5*k^2+k := by
    obtain ⟨d,hd⟩ := (Nat.even_mul_succ_self k).two_dvd
    exact ⟨2*k^2+d,by linear_combination hd⟩
  obtain ⟨u,hu⟩ := parity
  have e : (4*n+1)^2 + (10*k+1)^2 =
      40*(10*t^2+(13+4*j)*t+4+3*j+u)+10 := by
    rw [eq]
    interval_cases j <;> linear_combination 20*hu
  rw [e]
  rwa [show (40*(10*t^2+(13+4*j)*t+4+3*j+u)+10-10)/40 =
    10*t^2+(13+4*j)*t+4+3*j+(5*k^2+k)/2 by omega]

end OMA.R_oeis_a228431_R1_H2_R1_H1_R1
