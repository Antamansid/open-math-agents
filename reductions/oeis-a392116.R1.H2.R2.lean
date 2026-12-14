import OMAReductions.R_oeis_a392116_R1
import Mathlib

/-!
H1 forces every interior offset to have a large prime-power divisor.
H2 supplies arbitrarily large prime starts and ends separately in the
same progression, together with the local admissibility condition.
H3 is a sufficient stronger hypothesis, a special case of the linear
prime-tuples conjecture for two forms in one residue class.
-/
namespace OMA.R_oeis_a392116_R1_H2_R2

def H1 : Prop :=
  ∀ g B L : ℕ, Even g → 0 < g → 0 < L →
    ∃ a M : ℕ, 0 < M ∧ a.Coprime M ∧ (a+g).Coprime M ∧
      (∀ r : ℕ, r.Prime → r ≤ B → r ∣ M) ∧
      ∀ i : ℕ, 0 < i → i < g →
        ∃ r : ℕ, r.Prime ∧ B < r ∧ r^L ∣ M ∧ r^L ∣ a+i

def H2 : Prop :=
  ∀ g a M : ℕ, Even g → 0 < M → a.Coprime M → (a+g).Coprime M →
    (∀ L : ℕ, ∃ p > L, p ≡ a [MOD M] ∧ p.Prime) ∧
    (∀ L : ℕ, ∃ p > L, p ≡ a [MOD M] ∧ (p+g).Prime) ∧
    (∀ r : ℕ, r.Prime → ∃ p : ℕ, p ≡ a [MOD M] ∧ ¬ r ∣ p*(p+g))

def H3 : Prop :=
  ∀ k : ℕ, 0 < k →
    let g := 10*k+4
    ∀ a M : ℕ, 0 < M →
    (∀ r : ℕ, r.Prime → r ≤ g → r ∣ M) →
    ((∀ L : ℕ, ∃ p > L, p ≡ a [MOD M] ∧ p.Prime) ∧
    (∀ L : ℕ, ∃ p > L, p ≡ a [MOD M] ∧ (p+g).Prime) ∧
    (∀ r : ℕ, r.Prime → ∃ p : ℕ, p ≡ a [MOD M] ∧ ¬ r ∣ p*(p+g))) →
    ∃ p > M+5, p ≡ a [MOD M] ∧ p.Prime ∧ (p+g).Prime

theorem main : H1 → H2 → H3 → OMA.R_oeis_a392116_R1.H2 := by
  intro wheel localTest twins k hk
  let g := 10*k+4
  have he : Even g := ⟨5*k+2,by dsimp [g]; omega⟩
  have hg : 0 < g := by dsimp [g]; omega
  obtain ⟨a,M,hm,ha,hb,hsmall,hinterior⟩ := wheel g g 1 he hg (by decide)
  obtain ⟨p,hp,hpm,hpr,hend⟩ := twins k hk a M hm hsmall (localTest _ _ _ he hm ha hb)
  refine ⟨p,by omega,hpr,by rw [add_assoc]; exact hend,?_⟩
  intro q hq hq'
  have hlt : q-p < g := by dsimp [g]; omega
  obtain ⟨r,hr,_,hM,hdiv⟩ := hinterior (q-p) (by omega) hlt
  rw [pow_one] at hM hdiv
  have hd := ((hpm.add_right (q-p)).dvd_iff hM).mpr hdiv
  rw [Nat.add_sub_of_le hq.le] at hd
  have := Nat.le_of_dvd hm hM
  exact Nat.not_prime_of_dvd_of_lt hd hr.two_le (by omega)

end OMA.R_oeis_a392116_R1_H2_R2
