import OMAReductions.R_oeis_a249669_R1
import Mathlib

/-!
For a first failure in the open tail put p = pr n, q = pr (n+1).
The gap must exceed p log p / n. For every earlier pair a,b with
(i+1)q ≥ np, its relative gap (b-a)/b is strictly smaller than (q-p)/p.
This uses (1+u) log(1+u) ≤ -log(1-u) for u between zero and one.
The remaining comparison in H3 uses integer powers only.
-/
namespace OMA.R_oeis_a249669_R1_H2_R2
open OMA.S_oeis_a249669

def H1 : Prop :=
  ∀ n p q : ℕ, 0 < n → 0 < p → p < q →
    ¬ q ≤ ⌊(p:ℝ)^(1+1/(n:ℝ))⌋₊ →
    p^(n+1) < q^n ∧ (p:ℝ)*Real.log p < n*((q:ℝ)-p)

def H2 : Prop :=
  ∀ i n a b p q : ℕ, 0 < i → 0 < n → 0 < a → a < b → b ≤ p → p < q →
    n*p ≤ (i+1)*q →
    b ≤ ⌊(a:ℝ)^(1+1/(i:ℝ))⌋₊ →
    ¬ q ≤ ⌊(p:ℝ)^(1+1/(n:ℝ))⌋₊ →
    (b-a)*p < (q-p)*b

def H3 : Prop :=
  ∀ n : ℕ, 3000 < n →
    (pr n:ℝ)*Real.log (pr n) < n*((pr (n+1):ℝ)-pr n) →
    (∀ i : ℕ, 3000 < i → i < n → n*pr n ≤ (i+1)*pr (n+1) →
      (pr (i+1)-pr i)*pr n < (pr (n+1)-pr n)*pr (i+1)) →
    pr (n+1)^n ≤ pr n^(n+1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a249669_R1.H2 := by
  intro size transfer core
  have pos (i : ℕ) : 0 < pr i := (Nat.prime_nth_prime _).pos
  have inc (i : ℕ) (hi : 0 < i) : pr i < pr (i+1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (show i-1 < i+1-1 by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_contra h
    obtain ⟨hp,hs⟩ := size n _ _ (by omega) (pos n) (inc n (by omega)) h
    apply (not_le_of_gt hp)
    apply core n hn hs
    intro i hi hin hw
    have hbp : pr (i+1) ≤ pr n := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (show i+1-1 ≤ n-1 by omega)
    exact transfer i n _ _ _ _ (by omega) (by omega) (pos i) (inc i (by omega))
      hbp (inc n (by omega)) hw (ih i hin hi) h

end OMA.R_oeis_a249669_R1_H2_R2
