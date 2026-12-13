import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R2
import Mathlib

/-! Oriented quartic descent for the two odd negative-sign classes.
A rational point gives n=d*e and u^4=e^2 v^4+d w^2. The swap
(u,v,w) -> (u^2+e v^2,w,2(u^2+e v^2)uv) exchanges d and e,
so we can put the factor congruent to 5 or 7 first. The equivalence
in H1 makes the restricted search lossless. The finite certificates
in H2 also work for nonsquarefree n. -/
namespace OMA.R_CongruentNumber_Tunnell_odd_converse_R2_H1_R2

def H1 : Prop :=
  ∀ n : ℕ, (n%8=5 ∨ n%8=7) →
    ((∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) ↔
    ∃ d e u v w : ℕ, n=d*e ∧ (d%8=5 ∨ d%8=7) ∧
      0 < u ∧ 0 < v ∧ 0 < w ∧ u^4 = e^2*v^4 + d*w^2)

def H2 : Prop :=
  ∀ n : ℕ, n < 1000 → (n%8=5 ∨ n%8=7) →
    ∃ d e u v w : ℕ, n=d*e ∧ (d%8=5 ∨ d%8=7) ∧
      0 < u ∧ 0 < v ∧ 0 < w ∧ u^4 = e^2*v^4 + d*w^2

def H3 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → Squarefree n → n%8=5 →
    ∃ d e u v w : ℕ, n=d*e ∧ (d%8=5 ∨ d%8=7) ∧
      0 < u ∧ 0 < v ∧ 0 < w ∧ u^4 = e^2*v^4 + d*w^2

def H4 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → Squarefree n → n%8=7 →
    ∃ d e u v w : ℕ, n=d*e ∧ (d%8=5 ∨ d%8=7) ∧
      0 < u ∧ 0 < v ∧ 0 < w ∧ u^4 = e^2*v^4 + d*w^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_CongruentNumber_Tunnell_odd_converse_R2.H1 := by
  intro descent table five seven n sq cl
  apply (descent n cl).mpr
  rcases lt_or_ge n 1000 with h|h
  · exact table n h cl
  exact cl.elim (five n h sq) (seven n h sq)

end OMA.R_CongruentNumber_Tunnell_odd_converse_R2_H1_R2

