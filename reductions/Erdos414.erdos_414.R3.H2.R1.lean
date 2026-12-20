import OMAReductions.R_Erdos414_erdos_414_R3
import Mathlib

/-! Locally filtered crossings for the divisor-successor graph.

Following the frontier idea of Eric Li and the finite experiment in
Desk note 1019626, first restrict possible predecessor positions by
a sixth-power bound. Then strip all factors below a chosen trial
threshold. An unfactored cofactor smaller than the next power of
that threshold has a cheap upper bound on its divisor count.
H3 only asks for synchronization of the remaining possible exits
at arbitrarily large cutoffs. The cofactor split may depend on the
individual predecessor. -/

namespace OMA.R_Erdos414_erdos_414_R3_H2_R1
open Erdos414 Function

lemma first {x N : ℕ} (hx : 0 < x) (hN : x < N) :
    ∃ i : ℕ, h^[i] x < N ∧ N ≤ h (h^[i] x) := by
  have grow (j : ℕ) : x+j ≤ h^[j] x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply']
      have := OMA.R_Erdos414_erdos_414_R3.step_increases
        (OMA.R_Erdos414_erdos_414_R3.iterate_positive hx j)
      omega
  have go : ∀ j : ℕ, N ≤ h^[j] x → ∃ i : ℕ, h^[i] x < N ∧ N ≤ h (h^[i] x) := by
    intro j
    induction j with
    | zero => simp [hN.not_ge]
    | succ j hj =>
      intro he
      by_cases hl : h^[j] x < N
      · exact ⟨j,hl,by rw [iterate_succ_apply'] at he;exact he⟩
      · exact hj (by omega)
  exact go N (by have := grow N; omega)

def H1 : Prop := ∀ n : ℕ, 0 < n → n.divisors.card ^ 6 ≤ 139^6*n

def H2 : Prop :=
  ∀ a b L t : ℕ, 0 < a → 0 < b → a.Coprime b → 2 ≤ L →
    (∀ p : ℕ, p.Prime → p ∣ b → L ≤ p) → b < L^(t+1) →
    (a*b).divisors.card ≤ a.divisors.card * 2^t

def H3 : Prop :=
  ∀ B : ℕ, ∃ N W T : ℕ, B < N ∧ 139^6*N ≤ W^6 ∧
    ∀ v : ℕ, 0 < v → v < N → N ≤ v+W →
      (∀ a b L t : ℕ, v = a*b → a.Coprime b → 2 ≤ L →
        (∀ p : ℕ, p.Prime → p ∣ b → L ≤ p) → b < L^(t+1) →
        N ≤ v + a.divisors.card * 2^t) →
      N ≤ h v → ∃ j : ℕ, h^[j] (h v) = T

theorem main : H1 → H2 → H3 → OMA.R_Erdos414_erdos_414_R3.H2 := by
  intro cap localBound sync n hn _ _
  obtain ⟨N,W,T,hN,hW,cert⟩ := sync n
  have all (x : ℕ) (hx : 0 < x) (hlt : x < N) : ∃ k : ℕ, h^[k] x = T := by
    obtain ⟨i,hi,he⟩ := first hx hlt
    let v := h^[i] x
    have hv : 0 < v := OMA.R_Erdos414_erdos_414_R3.iterate_positive hx i
    have hl : v.divisors.card ≤ W := by
      apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
      exact (cap v hv).trans ((Nat.mul_le_mul_left _ hi.le).trans hW)
    change N ≤ v + v.divisors.card at he
    have hw : N ≤ v+W := by omega
    have test : ∀ a b L t : ℕ, v = a*b → a.Coprime b → 2 ≤ L →
        (∀ p : ℕ, p.Prime → p ∣ b → L ≤ p) → b < L^(t+1) →
        N ≤ v + a.divisors.card * 2^t := by
      intro a b L t eq hc hL hp hb
      have hab : 0 < a*b := eq ▸ hv
      have ha : 0 < a := Nat.pos_of_ne_zero (fun e => by simp [e] at hab)
      have hb' : 0 < b := Nat.pos_of_ne_zero (fun e => by simp [e] at hab)
      apply he.trans
      apply Nat.add_le_add_left
      rw [eq]
      exact localBound a b L t ha hb' hc hL hp hb
    obtain ⟨j,hj⟩ := cert v hv hi hw test he
    refine ⟨j+(i+1),?_⟩
    rw [iterate_add_apply,iterate_succ_apply']
    exact hj
  obtain ⟨i,hi⟩ := all n (by omega) hN
  obtain ⟨j,hj⟩ := all 2 (by decide) (by omega)
  exact ⟨2,by decide,hn,by decide,i,j,hi.trans hj.symm⟩

end OMA.R_Erdos414_erdos_414_R3_H2_R1
