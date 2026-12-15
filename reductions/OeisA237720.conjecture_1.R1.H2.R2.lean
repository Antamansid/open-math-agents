import OMAReductions.R_OeisA237720_conjecture_1_R1
import Mathlib

/-!
Two backward prime steps, at x = floor(sqrt(n-2)) and y = n-q².
The choice 21/34 works because 21·55 < 34². The finite estimate handles
the smaller scales. The uniform tail requires an explicit onset, unlike
an eventual short-interval prime theorem.
-/
namespace OMA.R_OeisA237720_conjecture_1_R1_H2_R2

def H1 : Prop := ∀ x : ℕ, 2 ≤ x → x < 1048576 →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x-p)^34 ≤ x^21 ∧ x-p ≤ 113 ∧
      (63 ≤ x → 4*x ≤ 5*p ∧ 59 ≤ p)

def H2 : Prop := ∀ n x p q : ℕ, 4000 < n → x^2 ≤ n-2 → n-2 < (x+1)^2 →
    q ≤ x → (x-q)^34 ≤ x^21 →
    (x < 1000 → 4*x ≤ 5*q ∧ 59 ≤ q ∧ (n-q^2)-p ≤ 113) →
    p ≤ n-q^2 → ((n-q^2)-p)^34 ≤ (n-q^2)^21 →
    p ≤ (n+1)/2 ∧ Nat.sqrt (n-p) = q

def H3 : Prop := ∀ x : ℕ, 1048576 ≤ x →
    ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x-p)^34 ≤ x^21

theorem main : H1 → H2 → H3 → OMA.R_OeisA237720_conjecture_1_R1.H2 := by
  intro localGap transfer globalGap n big
  have gap (z : ℕ) (hz : 2 ≤ z) :
      ∃ p : ℕ, p.Prime ∧ p ≤ z ∧ (z-p)^34 ≤ z^21 ∧
        (z < 1048576 → z-p ≤ 113 ∧ (63 ≤ z → 4*z ≤ 5*p ∧ 59 ≤ p)) := by
    by_cases small : z < 1048576
    · obtain ⟨p,hp,a,b,d,e⟩ := localGap z hz small
      exact ⟨p,hp,a,b,fun _ => ⟨d,e⟩⟩
    obtain ⟨p,hp,a,b⟩ := globalGap z (by omega)
    exact ⟨p,hp,a,b,fun h => (small h).elim⟩
  let x := Nat.sqrt (n-2)
  have lo : x^2 ≤ n-2 := Nat.le_sqrt'.mp le_rfl
  have hi : n-2 < (x+1)^2 := by rw [sq];exact Nat.sqrt_lt.mp (Nat.lt_succ_self _)
  have bot : 63 ≤ x := Nat.le_sqrt'.mpr (by omega)
  obtain ⟨q,hq,a,b,c⟩ := gap x (by omega)
  have Q : q^2 ≤ n-2 := (Nat.pow_le_pow_left a 2).trans lo
  obtain ⟨p,hp,d,e,f⟩ := gap (n-q^2) (by omega)
  have mid : x < 1000 → 4*x ≤ 5*q ∧ 59 ≤ q ∧ (n-q^2)-p ≤ 113 := by
    intro low
    have H := Nat.pow_le_pow_left (by omega : x+1 ≤ 1000) 2
    exact ⟨(c (by omega)).2 bot |>.1,(c (by omega)).2 bot |>.2,(f (by omega)).1⟩
  obtain ⟨le,eq⟩ := transfer n x p q big lo hi a b mid d e
  unfold OeisA237720.a
  have P : (Nat.sqrt (n-p)).Prime := eq.symm ▸ hq
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨p,Finset.mem_Icc.mpr ⟨hp.one_le,le⟩,by simp [hp,P]⟩

end OMA.R_OeisA237720_conjecture_1_R1_H2_R2
