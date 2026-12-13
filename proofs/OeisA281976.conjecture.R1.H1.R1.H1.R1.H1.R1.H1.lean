import OMAReductions.R_OeisA281976_conjecture_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-! Package twelve integers per bit by representing 12j+1 with
a=6r, t=6s, one square root divisible by six, the other equal to
one or five modulo six. The bit decoder adapts the parent proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52ba5a3269a1058fb896e91d8707e83dd76780d8/reductions/OeisA281976.conjecture.R1.H1.R1.H1.R1.lean
-/
namespace Twelve
theorem decode {α : Type} {f : α → ℕ} {B n : ℕ} {l : List α}
    (h : (l.foldr (fun a v => (B <<< f a) ||| v) 0).testBit n=true) :
    ∃ a ∈ l, f a ≤ n ∧ B.testBit (n-f a)=true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hit | tail
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hit
      exact ⟨a,List.mem_cons_self,of_decide_eq_true hit.1,hit.2⟩
    · obtain ⟨b,hb,hl,hr⟩ := ih tail
      exact ⟨b,List.mem_cons_of_mem _ hb,hl,hr⟩


theorem squares (n : ℕ) (roots : List ℕ)
    (h : (roots.foldr (fun a v => (1 <<< (3*a^2)) ||| v) (0:ℕ)).testBit n=true) :
    ∃ c : ℕ, 12*n = c^2 := by
  obtain ⟨a,_,le,z⟩ := decode (f:=fun a : ℕ => 3*a^2) (B:=1) (l:=roots) h
  rw [show (1:ℕ)=2^1-1 by decide,Nat.testBit_two_pow_sub_one] at z
  have := of_decide_eq_true z
  exact ⟨6*a,by rw [show n=3*a^2 by omega];ring⟩

theorem pairs (n x : ℕ) (l : List ℕ)
    (sq : ∀ i, x.testBit i=true → ∃ c : ℕ, 12*i = c^2)
    (h : (l.foldr (fun b v => (x <<< (3*b^2+b)) ||| (x <<< (3*b^2+5*b+2)) ||| v) (0:ℕ)).testBit n=true) :
    ∃ c d : ℕ, 12*n+1=c^2+d^2 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at h
    rcases h with (hit|hit)|tail
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hit
      obtain ⟨c,hc⟩ := sq _ hit.2
      have := of_decide_eq_true hit.1
      refine ⟨c,6*b+1,?_⟩
      nlinarith [congrArg (12*·) (Nat.sub_add_cancel this)]
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hit
      obtain ⟨c,hc⟩ := sq _ hit.2
      have := of_decide_eq_true hit.1
      refine ⟨c,6*b+5,?_⟩
      nlinarith [congrArg (12*·) (Nat.sub_add_cancel this)]
    · exact ih tail

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 20000 in
theorem finite (n : ℕ) (lo : 331776 < n) (hi : n ≤ 50331648) (rem : n%12=1) :
    ∃ a t : ℕ, 6∣t*(a+t) ∧ let y := t*(a+t)/6
      a^4+y^2 ≤ n ∧ ∀ q ∈ (n-(a^4+y^2)).primeFactors, q%4=3 → Even (padicValNat q (n-(a^4+y^2))) := by
  let roots := List.range 1184
  let x := roots.foldr (fun a v => (1 <<< (3*a^2)) ||| v) (0:ℕ)
  let y := roots.foldr (fun b v => (x <<< (3*b^2+b)) ||| (x <<< (3*b^2+5*b+2)) ||| v) (0:ℕ)
  let choices : List (ℕ×ℕ) := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4), (2, 0), (2, 1), (0, 5), (2, 2), (2, 3), (1, 5), (2, 4), (0, 6), (1, 6), (2, 5), (0, 7), (2, 6), (3, 0), (3, 1), (3, 2), (1, 7), (3, 3), (3, 4), (0, 8), (3, 5), (2, 7), (1, 8), (3, 6), (0, 9), (2, 8), (3, 7), (1, 9), (4, 1), (4, 2), (4, 3), (0, 10), (4, 4), (3, 8), (1, 10)]
  let F (z : ℕ×ℕ) := 108*z.1^4 + 3*z.2^2*(z.1+z.2)^2
  let all := choices.foldr (fun z v => (y <<< F z) ||| v) (0:ℕ)
  have cert : (all ||| (2^27648-1)) &&& (2^4194304-1) = 2^4194304-1 := by decide +kernel
  let j := n/12
  have e : n = 12*j+1 := by dsimp [j];omega
  have bit := congrArg (fun z : ℕ => z.testBit j) cert
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    show j<4194304 by omega,show ¬j<27648 by omega,decide_true,decide_false,Bool.and_true,Bool.or_false] at bit
  obtain ⟨⟨r,s⟩,_,le,test⟩ := decode (f:=F) (l:=choices) (B:=y) bit
  obtain ⟨c,d,cd⟩ := pairs _ x roots (fun i => squares i roots) test
  have val : (6*s)*(6*r+6*s)=6*(6*s*(r+s)) := by ring
  refine ⟨6*r,6*s,⟨_,val⟩,?_⟩
  dsimp only
  rw [val,Nat.mul_div_cancel_left _ (by decide : 0<6)]
  have sum : (6*r)^4+(6*s*(r+s))^2 = 12*F (r,s) := by dsimp [F];ring
  rw [sum]
  exact ⟨by omega,Nat.eq_sq_add_sq_iff.mp ⟨c,d,by omega⟩⟩

end Twelve

theorem OMA.solution : OMA.R_OeisA281976_conjecture_R1_H1_R1_H1_R1_H1_R1.H1 := by
  exact Twelve.finite

