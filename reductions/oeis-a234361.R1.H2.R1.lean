import OMAReductions.R_oeis_a234361_R1
import Mathlib
/-! An order-six criterion and a finite covering by totient fibers. -/
namespace OMA.R_oeis_a234361_R1_H2_R1
def H1 : Prop := ∀ a b : ℕ, 0 < a → 0 < b → ((2^a*3^b+1).Prime ↔ ∃ w : ℕ, let N := 2^a*3^b+1
    let y := w^(2^(a-1)*3^(b-1)) % N
    y^6%N = 1 ∧ y^3%N ≠ 1 ∧ y^2%N ≠ 1)

def H2 : Prop := ∀ n : ℕ, 7 < n → n ≤ 8192 → ∃ k a b w : ℕ, 0 < k ∧ k < n ∧ Nat.totient k = 2*a ∧
    Nat.totient (n-k) = 4*b ∧ 0 < a ∧ 0 < b ∧
    let N := 2^a*3^b+1
    let y := w^(2^(a-1)*3^(b-1)) % N
    y^6%N = 1 ∧ y^3%N ≠ 1 ∧ y^2%N ≠ 1

def H3 : Prop := ∀ n : ℕ, 8192 < n → ∃ k a b w : ℕ, 0 < k ∧ k < n ∧ Nat.totient k = 2*a ∧
    Nat.totient (n-k) = 4*b ∧ 0 < a ∧ 0 < b ∧
    let N := 2^a*3^b+1
    let y := w^(2^(a-1)*3^(b-1)) % N
    y^6%N = 1 ∧ y^3%N ≠ 1 ∧ y^2%N ≠ 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a234361_R1.H2 := by
  intro lucas small large n hn _
  obtain ⟨k,a,b,w,hk,lt,fa,fb,pa,pb,test⟩ :=
    (le_or_gt n 8192).elim (small n hn) (large n)
  exact ⟨k,a,b,hk,lt,fa,fb,(lucas a b pa pb).mpr ⟨w,test⟩⟩

end OMA.R_oeis_a234361_R1_H2_R1
