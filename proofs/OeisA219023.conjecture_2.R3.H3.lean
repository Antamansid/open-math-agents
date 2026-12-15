import OMAReductions.R_OeisA219023_conjecture_2_R3

import Mathlib

/-! A lower envelope for the three-form sieve over the displacement from n. -/
namespace SquareShifts
open Finset
noncomputable def g (p : ℕ) : ℝ := if 5 ≤ p ∧ p.Prime then 1-3/(p:ℝ) else 1

theorem gpos (p : ℕ) : 0 ≤ g p := by
  unfold g
  split
  next h =>
    have : (5:ℝ) ≤ p := by exact_mod_cast h.1
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
  norm_num


def test (p : ℕ) : Bool :=
  if p ≤ 59 then decide p.Prime
  else if p ≤ 3516 then decide (p.gcd 1922760350154212639070 = 1)
  else decide p.Prime

theorem catches (p : ℕ) (hp : p.Prime) : test p = true := by
  unfold test
  split
  · simp [hp]
  split
  swap
  · simp [hp]
  rw [decide_eq_true_eq]
  apply hp.coprime_iff_not_dvd.mpr
  rw [show 1922760350154212639070 = 2*3*5*7*11*13*17*19*23*29*31*37*41*43*47*53*59 by decide]
  simp only [hp.dvd_mul]
  have D (i : ℕ) (u : 0 < i) (v : i ≤ 59) : ¬ p ∣ i := Nat.not_dvd_of_pos_of_lt u (by omega)
  simp [D 2 (by decide) (by decide),
    D 3 (by decide) (by decide),
    D 5 (by decide) (by decide),
    D 7 (by decide) (by decide),
    D 11 (by decide) (by decide),
    D 13 (by decide) (by decide),
    D 17 (by decide) (by decide),
    D 19 (by decide) (by decide),
    D 23 (by decide) (by decide),
    D 29 (by decide) (by decide),
    D 31 (by decide) (by decide),
    D 37 (by decide) (by decide),
    D 41 (by decide) (by decide),
    D 43 (by decide) (by decide),
    D 47 (by decide) (by decide),
    D 53 (by decide) (by decide),
    D 59 (by decide) (by decide)]

def part : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 =>
    let w := part n
    if 5 ≤ n+1 ∧ test (n+1) then (w.1*(n+1-3),w.2*(n+1)) else w

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
theorem initial : 18 * (part 3516).2 < 3510 * (part 3516).1 := by decide +kernel

noncomputable def W (n : ℕ) := ∏ p ∈ range (n+1), g p

theorem nextW (n : ℕ) : W (n+1) = W n * g (n+1) := prod_range_succ _ _

theorem wn (n : ℕ) : 0 ≤ W n := prod_nonneg (fun i _ => gpos i)

theorem anti : Antitone W := by
  apply antitone_nat_of_succ_le
  intro n
  rw [nextW]
  apply mul_le_of_le_one_right (wn n)
  unfold g
  split
  · exact sub_le_self _ (by positivity)
  exact le_rfl

theorem transfer (n : ℕ) :
    0 < (part n).2 ∧ ((part n).1 : ℝ) ≤ W n * (part n).2 := by
  induction n with
  | zero => norm_num [part,W,g]
  | succ n ih =>
    rw [nextW,part]
    split
    next h =>
      have B : (5:ℝ) ≤ ↑(n+1) := by exact_mod_cast h.1
      refine ⟨Nat.mul_pos ih.1 (by omega),?_⟩
      rw [Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
      have T : (↑(n+1:ℕ):ℝ)-3 ≤ g (n+1)*↑(n+1:ℕ) := by
        unfold g
        split
        · rw [sub_mul,one_mul,div_mul_cancel₀ _ (by linarith)]
        linarith
      refine (mul_le_mul ih.2 T (by linarith) (mul_nonneg (wn n) (by positivity))).trans ?_
      exact le_of_eq (by ring)
    next h =>
      have E : g (n+1) = 1 := if_neg (by
        intro a
        exact h ⟨a.1,catches _ a.2⟩)
      rw [E,mul_one]
      exact ih

theorem factorLow (p : ℕ) : 1-3/(p:ℝ) ≤ g p := by
  unfold g
  split
  · exact le_rfl
  exact sub_le_self _ (by positivity)

theorem skip (p d : ℕ) (hd : 1 < d) (lt : d < p) (dv : d ∣ p) : g p = 1 := by
  unfold g
  apply if_neg
  intro h
  have := (Nat.dvd_prime h.2).mp dv
  omega

theorem six (n : ℕ) (small : 6 ≤ n) (div : 6 ∣ n) :
    ((n:ℝ)-6)*W n ≤ (n:ℝ)*W (n+6) := by
  have h2 := skip (n+2) 2 (by decide) (by omega) (by omega)
  have h3 := skip (n+3) 3 (by decide) (by omega) (by omega)
  have h4 := skip (n+4) 2 (by decide) (by omega) (by omega)
  have h6 := skip (n+6) 2 (by decide) (by omega) (by omega)
  rw [show n+6=n+5+1 by omega,nextW,h6,show n+5=n+4+1 by omega,nextW,
    show n+4=n+3+1 by omega,nextW,h4,show n+3=n+2+1 by omega,nextW,h3,
    show n+2=n+1+1 by omega,nextW,h2,nextW]
  simp only [mul_one]
  have low : (6:ℝ) ≤ n := by exact_mod_cast small
  have E : (n:ℝ)-6 ≤ n*(1-3/((n:ℝ)+1))*(1-3/((n:ℝ)+5)) := by
    field_simp
    linarith
  have a := factorLow (n+1)
  have b := factorLow (n+5)
  push_cast at a b
  have A : 0 ≤ 1-3/((n:ℝ)+1) := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have B : 0 ≤ 1-3/((n:ℝ)+5) := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have H := mul_le_mul a b B (gpos _)
  have J := mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α := ℝ) n)
  rw [← mul_assoc,← mul_assoc] at J
  exact (mul_le_mul_of_nonneg_right (E.trans J) (wn n)).trans (le_of_eq (by ring))

theorem start : 18 < (3516-6)*W 3516 := by
  have move (a b : ℕ) (w : ℝ) (hv : 0 < b ∧ (a:ℝ) ≤ w*b)
      (cert : 18*b < 3510*a) : 18 < (3516-6)*w := by
    have H : 18*(b:ℝ) < 3510*(a:ℝ) := by exact_mod_cast cert
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ b by positivity)
    linarith [hv.2]
  exact move _ _ _ (transfer 3516) initial

theorem lower : ∀ n : ℕ, 3512 < n →
    18 < ((n:ℝ)-1)*(∏ p ∈ range (n+1), (if 5 ≤ p ∧ p.Prime then 1-3/(p:ℝ) else 1)) := by
  intro n hn
  have strong (i : ℕ) (hi : 586 ≤ i) :
      18 < ((↑(6*i:ℕ):ℝ)-6)*W (6*i) := by
    induction i,hi using Nat.le_induction with
    | base => exact_mod_cast start
    | succ i hi ih =>
      have T := ih.trans_le (six (6*i) (by omega) (dvd_mul_right _ _))
      rw [Nat.mul_succ,Nat.cast_add,Nat.cast_ofNat,add_sub_cancel_right]
      exact T
  let i := (n+5)/6
  have h : 586 ≤ i := by unfold i;omega
  have le : n ≤ 6*i := by unfold i;omega
  have lo : 6*i+1 ≤ n+6 := by unfold i;omega
  have real : (↑(6*i:ℕ):ℝ)+1 ≤ n+6 := by exact_mod_cast lo
  exact (strong i h).trans_le (mul_le_mul (by linarith) (anti le) (wn _)
    (by have R : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        linarith))

end SquareShifts

theorem OMA.solution : OMA.R_OeisA219023_conjecture_2_R3.H3 := SquareShifts.lower
