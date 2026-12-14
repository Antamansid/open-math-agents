import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
Sharpen the Graham weight method of @sanchan and @adammcarter in the
single repeated-prime branch. The first step forces three more simple
prime factors even without a primality assumption on half the binary
valuation. Only the second step still asks for a uniform bound.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop :=
  ∀ m e : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    20 ≤ m → m % 4 = 2 → 6 ≤ e → e % 4 = 2 → 13 ∉ P →
    (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p →
    43 ∈ P ∧ 127 ∈ P ∧ 241 ∈ P

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    (padicValNat 2 n / 2).Prime → 151 ≤ padicValNat 2 n / 2 →
    padicValNat 2 n / 2 % 8 = 3 →
    43 ∣ n → 127 ∣ n → 241 ∣ n →
    (n.primeFactors.filter fun p => 11 < p ∧ n.factorization p = 1).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1.H2 := by
  rintro hforce ⟨B,hB⟩
  refine ⟨B,?_⟩
  intro n hn hu h6 he hm h20 h28 h7 h13 hk hp hs h8
  obtain ⟨h11n, hsimp⟩ := simple_of_unique_repeated hn.2.ne' hu
  have h11f : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, h11n, hn.2.ne'⟩
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  obtain ⟨hP,E⟩ := kernel_balance_one hn h11f (by decide) hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hd (p : ℕ) (h : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1)).2.1
  obtain ⟨ha,hb,hc⟩ := hforce _ _ P hP (by omega : 20 ≤ padicValNat 2 n)
    hm h6 he (fun h => h13 (hd 13 h)) E
  exact hB n hn hu h6 he hm h20 h28 h7 h13 hk hp hs h8 (hd _ ha) (hd _ hb) (hd _ hc)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2

