import FormalConjectures.OEIS.«214560»
import Mathlib

/-! Split the missing digits at half length. Each remaining test
has at most floor(r/2) variable bit positions, where r is the
zero budget beyond the two forced zeros. For a fixed position set,
the high test has one square root and the low test has at most two
odd roots in the stated interval. Uses: #1037041 and #1809620. -/
namespace OMA.R_OeisA214560_conjecture_R3
open OeisA214560 Finset

-- Credit: @julianibarz, following @BetAdmin237.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/OeisA214560.conjecture.R2.lean#L99-L106 (via LTS Wiki)
private theorem zeros_mul_two_pow (v t : ℕ) (ht : 0 < t) :
    OeisA214560.a (2 ^ v * t) = OeisA214560.a t + 2 * v := by
  have hp : 2 ^ v * t ≠ 0 := by positivity
  have hs : (2 ^ v * t) ^ 2 = 2 ^ (2 * v) * t ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm v 2]
  unfold OeisA214560.a
  rw [if_neg hp, if_neg ht.ne', hs, Nat.digits_base_pow_mul (by norm_num) (by positivity)]
  simp [Nat.add_comm]

def H1 : Prop :=
  ∀ k r n : ℕ, 2 ≤ k → 2^k ≤ n → n < 2^(k+1) → Odd n → a n ≤ r+2 →
    (∃ (L : ℕ) (U : Finset ℕ), L ∈ Icc (2*k+1) (2*k+2) ∧
      U ⊆ Ico (k+1) (L-1) ∧ U.card ≤ r/2 ∧
      n = Nat.sqrt (2^L - ∑ e ∈ U, 2^e)) ∨
    (∃ V : Finset ℕ, V ⊆ Ico 3 (k+1) ∧ V.card ≤ r/2 ∧
      2^(k+1) ∣ n^2+7+∑ e ∈ V, 2^e)

def H2 : Prop :=
  ∀ r : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ L ∈ Icc (2*k+1) (2*k+2),
    ∀ U : Finset ℕ, U ⊆ Ico (k+1) (L-1) → U.card ≤ r/2 →
    let n := Nat.sqrt (2^L - ∑ e ∈ U, 2^e)
    Odd n → r+2 < a n

def H3 : Prop :=
  ∀ r : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ V : Finset ℕ,
    V ⊆ Ico 3 (k+1) → V.card ≤ r/2 →
    ∀ n : ℕ, 2^k ≤ n → n < 2^(k+1) → Odd n →
      (2^(k+1) ∣ n^2+7+∑ e ∈ V, 2^e) → r+2 < a n

theorem main : H1 → H2 → H3 → type_of% @OeisA214560.conjecture := by
  intro cover high low r
  obtain ⟨A,upper⟩ := high r
  obtain ⟨B,lower⟩ := low r
  let K := max 2 (max A B)
  refine ⟨2^r * 2^K,?_⟩
  intro m hm
  obtain ⟨v,n,odd,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
  rw [zeros_mul_two_pow v n odd.pos]
  by_contra! h
  have large : 2^K < n := by
    by_contra! small
    exact (not_le_of_gt hm) (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
      (by omega : v ≤ r)) small)
  let k := Nat.log 2 n
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) large.le
  have l : 2^k ≤ n := Nat.pow_log_le_self _ odd.pos.ne'
  have u : n < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  unfold K at hk
  rcases cover k r n (by omega) l u odd (by omega) with
    ⟨L,U,hL,sub,sz,eq⟩|⟨V,sub,sz,dv⟩
  · have g := upper k (by omega) L hL U sub sz
    dsimp only at g
    rw [← eq] at g
    exact (not_lt_of_ge (by omega : a n ≤ r+2)) (g odd)
  · have g := lower k (by omega) V sub sz n l u odd dv
    omega

end OMA.R_OeisA214560_conjecture_R3

