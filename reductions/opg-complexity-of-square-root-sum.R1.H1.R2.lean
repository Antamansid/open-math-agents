import OMAReductions.R_opg_complexity_of_square_root_sum_R1
import Mathlib

/-!
The norm cost depends on the number of generators, not the length of
the list. Clear a common denominator C to allow rational dependencies.
For any fixed t, let W=(L+1)^t. Whenever at most log₂ W generators
and a denominator of at most W bits suffice, W+(W+L)W bits suffice
for separation. The remaining case H3 is unrestricted in the choice
of t. The polynomial bound for high rank is still open.
-/
namespace OMA.R_opg_complexity_of_square_root_sum_R1_H1_R2
open OMA.S_opg_complexity_of_square_root_sum

def H1 : Prop := ∀ (G A : List ℕ) (C N : ℕ), 0 < C →
    (∀ a ∈ A, ∃ b : ℕ, ∃ T : List ℕ,
      (∀ m ∈ T, m ∈ G) ∧ C^2*a = b^2*T.prod) →
    let S := (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum
    S ≠ (N : ℝ) →
    1 ≤ |(N : ℝ)-S| * C * (1 + C*((N : ℝ)+S))^(2^G.length-1)

def H2 : Prop := ∀ (N : ℕ) (A : List ℕ),
    1 + ((N : ℝ) + (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum) ≤
      (2 : ℝ)^(encodeInstance (N,A)).length

def H3 : Prop := ∃ (t : ℕ) (p : Polynomial ℕ), ∀ (N : ℕ) (A : List ℕ),
    let L := (encodeInstance (N,A)).length
    let W := (L+1)^t
    let S := (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum
    S ≠ (N : ℝ) →
    (¬ ∃ (G : List ℕ) (C : ℕ), 0 < C ∧ C ≤ 2^W ∧ 2^G.length ≤ W ∧
      (∀ a ∈ A, ∃ b : ℕ, ∃ T : List ℕ,
        (∀ m ∈ T, m ∈ G) ∧ C^2*a = b^2*T.prod)) →
    1 ≤ |(N : ℝ)-S| * (2 : ℝ)^(p.eval L)

theorem main : H1 → H2 → H3 → OMA.R_opg_complexity_of_square_root_sum_R1.H1 := by
  rintro hnorm hbits ⟨t,p,hhigh⟩
  let w : Polynomial ℕ := (Polynomial.X+1)^t
  refine ⟨p + (w + (w+Polynomial.X)*w), ?_⟩
  rintro ⟨N,A⟩ hne
  let L := (encodeInstance (N,A)).length
  let W := (L+1)^t
  let S := (A.map (fun a : ℕ => Real.sqrt (a : ℝ))).sum
  have hw : w.eval L = W := by simp [w,W]
  change 1 ≤ |(N : ℝ)-S| * (2 : ℝ)^((p + (w + (w+Polynomial.X)*w)).eval L)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, hw]
  by_cases h : ∃ (G : List ℕ) (C : ℕ), 0 < C ∧ C ≤ 2^W ∧ 2^G.length ≤ W ∧
      (∀ a ∈ A, ∃ b : ℕ, ∃ T : List ℕ,
      (∀ m ∈ T, m ∈ G) ∧ C^2*a = b^2*T.prod)
  · obtain ⟨G,C,hc,hC,hG,hgen⟩ := h
    have hu := hnorm G A C N hc hgen hne
    have hb : 1+((N:ℝ)+S) ≤ (2:ℝ)^L := hbits N A
    have hC' : (C:ℝ) ≤ (2:ℝ)^W := by exact_mod_cast hC
    have hc' : (1:ℝ) ≤ C := by exact_mod_cast hc
    have ha : 1 + C*((N:ℝ)+S) ≤ (2:ℝ)^(W+L) := by
      rw [pow_add]
      calc
        _ ≤ C*(1+((N:ℝ)+S)) := by linarith
        _ ≤ (2:ℝ)^W * 2^L := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg C)).trans
          (mul_le_mul_of_nonneg_right hC' (by positivity))
    have hs : 0 ≤ S := List.sum_nonneg (fun a ha => by
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
      exact Real.sqrt_nonneg _)
    have hpow : (1+C*((N:ℝ)+S))^(2^G.length-1) ≤ (2:ℝ)^((W+L)*W) := by
      rw [pow_mul]
      exact (pow_le_pow_left₀ (by positivity) ha _).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega))
    refine hu.trans ?_
    calc
      _ ≤ |(N : ℝ)-S| * 2^W * (2:ℝ)^((W+L)*W) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hC' (abs_nonneg _)) hpow
          (by positivity) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc, ← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _)
  · exact (hhigh N A hne h).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right (p.eval L) _)) (abs_nonneg _))

end OMA.R_opg_complexity_of_square_root_sum_R1_H1_R2
