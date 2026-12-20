import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2
import Mathlib

/-! A local peak threshold for escaping orbits.

Compare the smallest entry of a window with the value 24727 steps later
or 25781 steps earlier. The two opposite approximations to log 2 / log 3
force some value at least the minimum to the power 2.99992 when the
whole window stays above a billion. In particular a disjoint collection
of B+1 windows with peaks strictly below B^2.99992 forces repetition.
The windows need not cover a prefix and the gaps are unrestricted.
This makes the remaining question one of upper bounds on local peaks. -/

namespace OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R3
open JugglerConjecture Filter

def H1 : Prop :=
  ∀ n B : ℕ, 1000000000 ≤ B →
    (∀ i : ℕ, i < 50508 → B ≤ jugglerStep^[i] n) →
    ∃ i : ℕ, i < 50508 ∧ B^37499 ≤ (jugglerStep^[i] n)^12500

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (B : ℕ) (s : Fin (B+1) → ℕ), 1000000000 ≤ B ∧
    (∀ i j, i < j → s i + 50508 ≤ s j) ∧
    ∀ i, ∀ k : ℕ, k < 50508 → (jugglerStep^[s i + k] n)^12500 < B^37499

lemma injective_of_escape {f : ℕ → ℕ} {n : ℕ}
    (ht : Tendsto (fun k : ℕ => f^[k] n) atTop atTop) :
    Function.Injective (fun k : ℕ => f^[k] n) := by
  have separate (i j : ℕ) (hij : i < j) : f^[i] n ≠ f^[j] n := by
    intro he
    have hp : Function.IsPeriodicPt f (j-i) (f^[i] n) := by
      change f^[j-i] (f^[i] n) = _
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel hij.le,he]
    obtain ⟨K,hK⟩ := eventually_atTop.1 (tendsto_atTop.1 ht (f^[i] n + 1))
    have hh := hK ((j-i)*K+i) ((Nat.le_mul_of_pos_left K (by omega : 0 < j-i)).trans
      (Nat.le_add_right _ _))
    change _ ≤ f^[(j-i)*K+i] n at hh
    rw [Function.iterate_add_apply,(hp.mul_const K).eq] at hh
    omega
  intro i j he
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (separate i j h he)
  · exact h
  · exact False.elim (separate j i h he.symm)

theorem main : H1 → H2 → OMA.R_JugglerConjecture_juggler_conjecture_R2.H1 := by
  intro hpeak hwin n hn ht
  obtain ⟨B,s,hB,hsep,hcap⟩ := hwin n hn
  have hlow (i : Fin (B+1)) : ∃ k : ℕ, k < 50508 ∧ jugglerStep^[s i+k] n < B := by
    by_contra! h
    obtain ⟨k,hk,hb⟩ := hpeak (jugglerStep^[s i] n) B hB (by
      intro k hk
      rw [← Function.iterate_add_apply,add_comm]
      exact h k hk)
    rw [← Function.iterate_add_apply,add_comm k] at hb
    exact (hcap i k hk).not_ge hb
  choose k hk hl using hlow
  let v (i : Fin (B+1)) : Fin B := ⟨jugglerStep^[s i+k i] n,hl i⟩
  have hinc : StrictMono (fun i => s i+k i) := by
    intro i j hij
    have := hsep i j hij
    have := hk i
    dsimp
    omega
  have hinj : Function.Injective v := fun i j h =>
    hinc.injective (injective_of_escape ht (congrArg Fin.val h))
  have := Fintype.card_le_of_injective v hinj
  simp at this

end OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R3
