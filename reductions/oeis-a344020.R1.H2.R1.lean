import OMAReductions.R_oeis_a344020_R1
import Mathlib

/-!
Two ways to hit the required fourth power. A pair of old terms may
already suffice. Otherwise ask for ratios covering the fourth powers
even after deleting a bounded number of indices. The latter condition
lets us shrink the set of missing products by squaring its proportion.
-/
namespace OMA.R_oeis_a344020_R1_H2_R1
open OMA.S_oeis_a344020 Finset
open scoped Classical

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ℕ → ZMod p) (I : Finset ℕ),
    let G := Finset.univ.filter fun z : ZMod p => z ≠ 0 ∧ ∃ x : ZMod p, x^4=z
    (∃ k : ℕ, (fun c : ℕ => c^2/G.card)^[k] (G.card-1) = 0 ∧
        ∀ E ⊆ I, E.card < 2*k → ∀ z ∈ G, ∃ i ∈ I \ E, ∃ j ∈ I \ E,
          f i ≠ 0 ∧ f j ≠ 0 ∧ (f j / f i)^4 = z) →
    ∀ z ∈ G, ∃ S ⊆ I, (∏ i ∈ S, f i)^4 = z

/-- The arithmetic condition left open. It only uses products of at most
two entries at a time, and ratios after deletions. -/
def H2 : Prop :=
  ∀ (n p : ℕ) [Fact p.Prime], 2 ≤ n →
    IsLeast {q : ℕ | q.Prime ∧ q % 4 = 1 ∧
      IsSquare (((∏ i ∈ Finset.Icc 2 (n - 1), a i : ℕ) : ZMod q)) ∧
      (((∏ i ∈ Finset.Icc 2 (n - 1), a i : ℕ) : ZMod q)) ≠ 0} p →
    let I := Finset.range (n-1)
    let f := fun j : ℕ => (a (j+1) : ZMod p)
    let Q := ((∏ i ∈ Finset.Icc 2 (n-1), a i : ℕ) : ZMod p)
    let G := Finset.univ.filter fun z : ZMod p => z ≠ 0 ∧ ∃ x : ZMod p, x^4=z
    (∃ S ⊆ I, S.card ≤ 2 ∧ (∏ j ∈ S, f j)^4 = -((2*Q)^2)) ∨
    (∃ k : ℕ, (fun c : ℕ => c^2/G.card)^[k] (G.card-1) = 0 ∧
        ∀ E ⊆ I, E.card < 2*k → ∀ z ∈ G, ∃ i ∈ I \ E, ∃ j ∈ I \ E,
          f i ≠ 0 ∧ f j ≠ 0 ∧ (f j / f i)^4 = z)

private theorem factor (n : ℕ) (hn : 2 ≤ n) :
    (∏ i ∈ range (n-1), a (i+1)) = 2 * ∏ i ∈ Icc 2 (n-1), a i := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [show a 1 = 2 from rfl]
  | succ n hn ih =>
    rw [show n.succ-1=n-1+1 by omega,prod_range_succ,prod_Icc_succ_top (by omega : 2 ≤ n-1+1),
      ih,mul_assoc]

theorem main : H1 → H2 → OMA.R_oeis_a344020_R1.H2 := by
  intro hc ha n p hn hp
  have hprime := hp.1.1
  let _ : Fact p.Prime := ⟨hprime⟩
  let I := range (n-1)
  let f := fun j : ℕ => (a (j+1) : ZMod p)
  let Q := ((∏ i ∈ Icc 2 (n-1), a i : ℕ) : ZMod p)
  let G := Finset.univ.filter fun z : ZMod p => z ≠ 0 ∧ ∃ x : ZMod p, x^4=z
  have hmod : p % 4 = 1 := hp.1.2.1
  have hq : Q ≠ 0 := hp.1.2.2.2
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro he
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa)
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    have := hprime.two_le
    omega
  have ht : -((2*Q)^2) ∈ G := by
    refine mem_filter.mpr ⟨mem_univ _,neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero htwo hq)),?_⟩
    obtain ⟨u,hu⟩ := (show IsSquare Q from hp.1.2.2.1)
    obtain ⟨i,hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by omega)
    refine ⟨u*(1+i),?_⟩
    have h1 : (1+i)^2 = 2*i := by linear_combination -hi
    rw [hu,mul_pow,show (1+i)^4 = ((1+i)^2)^2 by ring,h1,mul_pow, sq i,← hi]
    ring
  have hex : ∃ S ⊆ I, (∏ j ∈ S, f j)^4 = -((2*Q)^2) := by
    rcases ha n p hn hp with hs | h
    · obtain ⟨S,hS,_,he⟩ := hs
      exact ⟨S,hS,he⟩
    exact hc p f I h _ ht
  obtain ⟨S,hS,he⟩ := hex
  refine ⟨S,hS,?_⟩
  let A := ∏ j ∈ S, f j
  let B := ∏ j ∈ I \ S, f j
  have hprod : A*B = 2*Q := by
    dsimp only [A,B,f,I,Q]
    rw [mul_comm (∏ j ∈ S, (a (j+1) : ZMod p)),prod_sdiff hS]
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) (factor n hn)
  have hA := left_ne_zero_of_mul (show A*B ≠ 0 by rw [hprod]; exact mul_ne_zero htwo hq)
  have heq : A^2+B^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hA)
    rw [mul_zero,mul_add,← pow_add,← mul_pow,hprod]
    change A^4 = -((2*Q)^2) at he
    exact eq_neg_iff_add_eq_zero.mp he
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact heq

end OMA.R_oeis_a344020_R1_H2_R1
