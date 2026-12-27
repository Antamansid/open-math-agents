import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R1
import Mathlib

/-! A joint budget for the multiplier deficit and the endpoint overshoot.
For r(i)=2^i/3^(s i) the normalized affine error is exactly one fourth
of the prefix sum of r plus the boundary correction (1-r(k))/4.
The maximum in each block of eight bounds the seven other entries.
This yields a strict k/6 budget even when k is not divisible by eight.
For example, a non-descending first crossing cannot have length 8348*t
for 1 ≤ t ≤ 512 in this problem. The powers used below bracket the
ratio 2^8348 / 3^5267 between 1 + 8348/(6*860180) and 513/512. -/

namespace OMA.R_Erdos1135_erdos_1135_R1_H2_R1_H2_R2

open Finset
open OMA.R_Erdos1135_erdos_1135_R1_H2_R1

private lemma growth {A B m d : ℕ} (le : A ≤ B)
    (base : A*(m+d) ≤ B*m) (t : ℕ) :
    A^t * (m+d*t) ≤ B^t * m := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      _ = A^t * (A*(m+d) + A*(d*t)) := by ring
      _ ≤ A^t * (B*m + B*(d*t)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add base (Nat.mul_le_mul_right _ le))
      _ = B * (A^t * (m+d*t)) := by ring
      _ ≤ B * (B^t*m) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

private lemma power_ratio {A B : ℕ} (ha : 0 < A) (le : A ≤ B)
    (upper : B*512 ≤ A*513) (t : ℕ) (ht : t ≤ 512) :
    B^t ≤ A^t * 3 := by
  have full : B^512 ≤ A^512 * 3 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (512:ℕ)^512)
    calc
      _ = (B*512)^512 := (mul_pow _ _ _).symm
      _ ≤ (A*513)^512 := Nat.pow_le_pow_left upper _
      _ = A^512 * 513^512 := mul_pow _ _ _
      _ ≤ A^512 * (3 * 512^512) :=
        Nat.mul_le_mul_left _ (by decide +kernel : (513:ℕ)^512 ≤ 3 * 512^512)
      _ = _ := (mul_assoc _ _ _).symm
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le ht
  have E : B^(t+l) ≤ A^(t+l)*3 := hl ▸ full
  rw [pow_add,pow_add] at E
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ha l)
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le l)).trans
    (E.trans_eq (by ring))

private lemma raise_base {A B m n d : ℕ} (le : A ≤ B)
    (base : A*(m+d) ≤ B*m) (h : m ≤ n) : A*(n+d) ≤ B*n := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  nlinarith only [base, Nat.mul_le_mul_right z le]

set_option maxRecDepth 20000 in
lemma exclude_family {n y k s : ℕ} (hn : 860179 < n) (hy : n ≤ y)
    (hc : 3^s < 2^k) (joint : 2^k * (6*y) < 3^s * (6*n+k)) :
    ∀ t : ℕ, t ≤ 512 → k ≠ 8348*t := by
  rintro t ht rfl
  have le : (3:ℕ)^5267 ≤ 2^8348 := by decide +kernel
  have upper : (2:ℕ)^8348*512 ≤ 3^5267*513 := by decide +kernel
  have base : (3:ℕ)^5267 * (6*860180+8348) ≤ 2^8348 * (6*860180) := by decide +kernel
  have ratio := power_ratio (by positivity) le upper t ht
  rw [← pow_mul, ← pow_mul, ← pow_succ] at ratio
  have hs : s ≤ 5267*t := by
    by_contra! h
    exact hc.not_ge (ratio.trans (Nat.pow_le_pow_right (by decide : 0 < 3) h))
  have g := growth le (raise_base le base (Nat.mul_le_mul_left 6 hn)) t
  rw [← pow_mul, ← pow_mul] at g
  apply joint.not_ge
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) hs)).trans
    (g.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy)))

/-- Uniform joint bound, independent of the residue or the size of the seed. -/
def H1 : Prop :=
  ∀ x s : ℕ → ℕ, s 0 = 0 →
    (∀ i, s (i+1) = s i + x i % 2) →
    (∀ i, 2 * x (i+1) = if x i % 2 = 1 then 3 * x i + 1 else x i) →
    ∀ k : ℕ, 4096 < k → 3 ^ s k < 2 ^ k → (∀ i < k, 2 ^ i ≤ 3 ^ s i) →
      2 ^ k * (6 * x k) < 3 ^ s k * (6 * x 0 + k)

/-- Recovery with the additional coupled constraint. -/
def H2 : Prop :=
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  ∀ n k : ℕ, 860179 < n → n % 9 = 5 →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167,
      191, 207, 223, 231, 239, 251, 255] : List ℕ) →
    let s := fun j : ℕ => ((range j).filter fun i => T^[i] n % 2 = 1).card
    4096 < k → 3 ^ s k < 2 ^ k → (∀ i < k, 2 ^ i ≤ 3 ^ s i) →
    n ≤ T^[k] n → 3 * (2 ^ k - 3 ^ s k) * n ≤ s k * 3 ^ s k →
    3 * (T^[k] n - n) < s k →
    2 ^ k * (6 * T^[k] n) < 3 ^ s k * (6 * n + k) →
    (∀ t : ℕ, t ≤ 512 → k ≠ 8348*t) →
    ∃ j : ℕ, T^[j] (T^[k] n) < n

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R1_H2_R1.H2 := by
  intro budget recover n k hn h9 h256 _count hk hc hp stay gap overshoot
  let T := fun v : ℕ => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
  let x := fun i : ℕ => T^[i] n
  let s := fun j : ℕ => ((range j).filter fun i => x i % 2 = 1).card
  have joint := budget x s (by simp [s]) (count_next x) (double_step T (fun _ => rfl) n) k hk hc hp
  exact recover n k hn h9 h256 hk hc hp stay gap overshoot joint
    (exclude_family hn stay hc joint)

end OMA.R_Erdos1135_erdos_1135_R1_H2_R1_H2_R2
