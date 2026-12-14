import OMAReductions.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R2
import Mathlib
/-! The prefix product grows at most quadratically at each step. -/
namespace CubicSieve
open Finset

def mass (s : Finset ℕ) := ∏ q ∈ s, q
def phi (s : Finset ℕ) := ∏ q ∈ s, (q-1)

lemma phi_le (s : Finset ℕ) : phi s ≤ mass s :=
  prod_le_prod' fun _ _ => Nat.sub_le _ _

lemma loss (s : Finset ℕ) (Q : ℕ) (h : ∀ q ∈ s, Q ≤ q) :
    Q*mass s ≤ s.card*mass s + Q*phi s := by
  induction s using Finset.induction_on with
  | empty => simp [mass,phi]
  | @insert a s ha ih =>
    have hq := h a (mem_insert_self _ _)
    have h1 := ih (fun q hq => h q (mem_insert_of_mem hq))
    have h2 := phi_le s
    rw [show mass (insert a s)=a*mass s by unfold mass; rw [prod_insert ha],
      show phi (insert a s)=(a-1)*phi s by unfold phi; rw [prod_insert ha],card_insert_of_notMem ha]
    have h3 := Nat.mul_le_mul hq h2
    have h4 := Nat.mul_le_mul_left (Q*phi s) (show a ≤ a-1+1 by omega)
    linarith [Nat.mul_le_mul_left a h1]

lemma next_factor {p : ℕ} (hp : 11 ≤ p) (S : Finset ℕ) (hS : ∀ q ∈ S, 2 ≤ q)
    (he : 2*p*phi S = 2*(p-1)*mass S+p+1)
    (s : Finset ℕ) (hsub : s ⊆ S) (hsmall : s.card < S.card) :
    ∃ q ∈ S \ s, q ≤ (2*p*S.card)*mass s := by
  let t := S \ s
  have ht : t.Nonempty := sdiff_nonempty.mpr (fun h => hsmall.not_ge (card_le_card h))
  have hs : 0 < mass s := prod_pos fun i hi => by have := hS i (hsub hi); omega
  have hpos : 0 < mass t := prod_pos fun i hi => by have := hS i (mem_sdiff.mp hi).1; omega
  let q := t.min' ht
  have hq : q ∈ t := t.min'_mem ht
  refine ⟨q,hq,?_⟩
  have hmin (i) (hi : i ∈ t) : q ≤ i := t.min'_le i hi
  by_cases h : mass t ≤ p
  · have hq' := Nat.le_of_dvd hpos (dvd_prod_of_mem (fun i => i) hq)
    have hs' : p ≤ 2*p*S.card := le_trans (by omega : p ≤ 2*p)
      (Nat.le_mul_of_pos_right _ (by omega))
    exact hq'.trans (h.trans (hs'.trans (Nat.le_mul_of_pos_right _ hs)))
  have ht' : t.card ≤ S.card := card_le_card sdiff_subset
  have hmass : mass t * mass s = mass S := prod_sdiff hsub
  have hphi : phi t * phi s = phi S := prod_sdiff hsub
  rw [← hmass,← hphi] at he
  have hlo : (p-1)*mass s+1 ≤ p*phi s := by
    by_contra! hbad
    have h1 : p*phi s ≤ (p-1)*mass s := by omega
    linarith [Nat.mul_le_mul h1 (phi_le t)]
  have heq : mass t + 2*p*phi s*phi t ≤ 2*p*phi s*mass t := by
    linarith [Nat.mul_le_mul_right (mass t) hlo,show p+1 ≤ mass t by omega]
  have h1 := Nat.mul_le_mul_left q heq
  have h2 := Nat.mul_le_mul_left (2*p*phi s) (loss t q hmin)
  have h3 := Nat.mul_le_mul_left (2*p*mass t) (Nat.mul_le_mul (phi_le s) ht')
  apply le_of_mul_le_mul_right _ hpos
  linarith

lemma size (p u : ℕ) (hp : 11 ≤ p) (S : Finset ℕ) (hS : ∀ q ∈ S, 2 ≤ q)
    (hm : 2*mass S = p^(8*u)+1)
    (he : 2*p*phi S = 2*(p-1)*mass S+p+1) :
    8*u < (S.card+1)*2^S.card := by
  let k := S.card
  let C := p^(k+1)
  have hc : 2 ≤ C := le_trans (by omega : 2 ≤ p) (Nat.le_self_pow (by omega) _)
  have hd : 2*p*k ≤ C := by
    have e (i : ℕ) : 2*i ≤ p^i := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ]
        have h1 : 0 < p^i := by exact pow_pos (by omega) _
        nlinarith
    unfold C
    rw [pow_succ]
    linarith [Nat.mul_le_mul_right p (e k)]
  have aux (i : ℕ) (hi : i ≤ k) :
      ∃ s ⊆ S, s.card = i ∧ C*mass s ≤ C^(2^i) := by
    induction i with
    | zero => exact ⟨∅,empty_subset _,rfl,by simp [mass]⟩
    | succ i ih =>
      obtain ⟨s,hs,hc',hmin⟩ := ih (by omega)
      obtain ⟨q,hq,hq'⟩ := next_factor hp S hS he s hs
        (by change s.card < k; omega)
      obtain ⟨hqS,hqs⟩ := mem_sdiff.mp hq
      refine ⟨insert q s,insert_subset hqS hs,by rw [card_insert_of_notMem hqs,hc'],?_⟩
      have hqC := hq'.trans (Nat.mul_le_mul_right (mass s) hd)
      rw [show mass (insert q s) = q*mass s by unfold mass; rw [prod_insert hqs],
        pow_succ 2, pow_mul,pow_two,show C*(q*mass s)=q*(C*mass s) by ring]
      exact Nat.mul_le_mul (hqC.trans hmin) hmin
  obtain ⟨s,hs,hc',h⟩ := aux k le_rfl
  have eq := eq_of_subset_of_card_le hs (show S.card ≤ s.card from hc'.ge)
  subst s
  apply (Nat.pow_lt_pow_iff_right (by omega : 1 < p)).mp
  rw [pow_mul p (S.card+1)]
  exact lt_of_lt_of_le (by omega : p^(8*u) < 2*mass S)
    ((Nat.mul_le_mul_right _ hc).trans h)

lemma cubic (k : ℕ) : (k+1)^3 ≤ 8*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k < 4
    · interval_cases k <;> decide
    rw [pow_succ 2 k]
    have h1 : (k+2)^3 ≤ 2*(k+1)^3 := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      ring_nf
      omega
    linarith

theorem precision (p u : ℕ) (hp : 11 ≤ p) (S : Finset ℕ) (hS : ∀ q ∈ S, 2 ≤ q)
    (hm : 2*mass S = p^(8*u)+1)
    (he : 2*p*phi S = 2*(p-1)*mass S+p+1) :
    64*u^3 < 2^(4*S.card) := by
  have h := size p u hp S hS hm he
  have ht := Nat.pow_lt_pow_left h (by decide : (3:ℕ) ≠ 0)
  rw [mul_pow,mul_pow] at ht
  have hu := Nat.mul_le_mul_right ((2^S.card)^3) (cubic S.card)
  rw [mul_comm 4, pow_mul]
  linarith

end CubicSieve

theorem OMA.solution : OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R2.H2 := CubicSieve.precision
