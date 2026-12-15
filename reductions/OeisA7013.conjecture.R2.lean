import FormalConjectures.OEIS.«7013»
import Mathlib
/-!
Both signs of a generalized repunit detect prime exponents. Thus it suffices
to find a prime quotient for arbitrarily late exponents, allowing the two bases
and the sign to vary with the stage. Conversely the original conjecture gives
such quotients with A=2, B=1 and the minus sign at every stage.
-/
namespace OMA.R_OeisA7013_conjecture_R2
open OeisA7013

private theorem size (n : ℕ) : 2 ≤ a n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [a]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ih
    omega

private theorem parity (n : ℕ) (hn : 0 < n) : Odd (a n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [a,Nat.odd_iff]
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (size n)
    have h : 2 ∣ 2^a n := dvd_pow_self _ (by have := size n;omega)
    omega

private theorem descend {i j : ℕ} (h : i ≤ j) (p : (a j).Prime) : (a i).Prime := by
  induction j, h using Nat.le_induction with
  | base => exact p
  | succ j _ ih =>
    apply ih
    exact Nat.Prime.of_mersenne (show Nat.Prime (mersenne (a j)) from p)

def H1 : Prop :=
  ∀ A B e : ℕ, 0 < B → B < A → 1 < e →
    Nat.Prime ((A^e-B^e)/(A-B)) → e.Prime

def H2 : Prop :=
  ∀ A B e : ℕ, 0 < B → B < A → 1 < e → Odd e →
    Nat.Prime ((A^e+B^e)/(A+B)) → e.Prime

def H3 : Prop :=
  ∀ L : ℕ, ∃ n A B : ℕ, L ≤ n ∧ 0 < B ∧ B < A ∧
    (Nat.Prime ((A^(a n)-B^(a n))/(A-B)) ∨ Nat.Prime ((A^(a n)+B^(a n))/(A+B)))

theorem main : H1 → H2 → H3 → type_of% @OeisA7013.conjecture := by
  intro minus plus supply i
  obtain ⟨n,A,B,hi,hb,ha,h⟩ := supply (i+1)
  apply descend (show i ≤ n by omega)
  exact h.elim (minus A B _ hb ha (size n)) (plus A B _ hb ha (size n) (parity n (by omega)))

end OMA.R_OeisA7013_conjecture_R2
