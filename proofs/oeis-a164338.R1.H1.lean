import OMAReductions.R_oeis_a164338_R1
import Mathlib

/-!
The initial reversal sum depends only on the sums of opposite digits.
For all starting values below 10000 it suffices to check four short
families of such sums. A bounded walk from each sorted sum meets a
certified cycle representative or one of two points on the creeper.
-/

namespace ShortRats
open OMA.S_oeis_a164338

-- Adapted from the kernel-friendly R2 computation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3d64819b1202546b1d4c3ccae8b48604bd72f3ea/reductions/oeis-a164338.R2.lean#L18-L31 (via LTS Wiki)
def sorted (s : ℕ) := Nat.ofDigits 10 ((Nat.digits 10 s).insertionSort
    (fun a b : ℕ => b ≤ a))

def addReverse (n : ℕ) := n + Nat.ofDigits 10 (Nat.digits 10 n).reverse
def step (n : ℕ) := sorted (addReverse n)

lemma rats_eq : rats = step := by
  funext n
  simp only [rats, step, sorted, addReverse]
  rw [List.mergeSort_eq_insertionSort]

def good (n : ℕ) : Prop :=
  (∃ k p : ℕ, 0 < p ∧ (step^[k+p]) n = (step^[k]) n) ∨
    (∃ k j : ℕ, (step^[k]) n = (step^[j]) 12334444)

lemma back (x : ℕ) (h : good (step x)) : good x := by
  rcases h with ⟨k,p,hp,he⟩ | ⟨k,j,he⟩
  · left
    refine ⟨k+1,p,hp,?_⟩
    rw [show k+1+p = k+p+1 by omega, Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact he
  · exact Or.inr ⟨k+1,j,by rw [Function.iterate_succ_apply]; exact he⟩

def stop (n : ℕ) : Bool :=
  decide (n = 0 ∨ n = 78 ∨ n = 111 ∨ n = 117 ∨ n = 1223 ∨ n = 11127 ∨
    n = 111177 ∨ n = 11144445 ∨ n = 55667777 ∨ n = 556667777)

def walk : ℕ → ℕ → Bool
  | 0, n => stop n
  | t+1, n => if stop n then true else walk t (step n)

def check (s : ℕ) := walk 57 (sorted s)

def row (i : ℕ) : Bool :=
  check (2*i) && check (11*i) &&
    (List.range 19).all fun j => check (101*i + 20*j) && check (1001*i + 110*j)



set_option maxHeartbeats 2000000 in
lemma row0 : row 0 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row1 : row 1 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row2 : row 2 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row3 : row 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row4 : row 4 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row5 : row 5 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row6 : row 6 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row7 : row 7 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row8 : row 8 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row9 : row 9 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row10 : row 10 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row11 : row 11 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row12 : row 12 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row13 : row 13 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row14 : row 14 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row15 : row 15 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row16 : row 16 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row17 : row 17 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
lemma row18 : row 18 = true := by decide +kernel

lemma checked {i : ℕ} (hi : i < 19) : row i = true := by
  interval_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18

lemma fromStop {n : ℕ} (h : stop n = true) : good n := by
  simp only [stop, decide_eq_true_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨0,1,by decide,by decide +kernel⟩
  · exact Or.inl ⟨0,2,by decide,by decide +kernel⟩
  · exact Or.inl ⟨0,8,by decide,by decide +kernel⟩
  · exact Or.inl ⟨0,2,by decide,by decide +kernel⟩
  · exact Or.inl ⟨0,18,by decide,by decide +kernel⟩
  · exact Or.inl ⟨0,2,by decide,by decide +kernel⟩
  · exact Or.inl ⟨0,2,by decide,by decide +kernel⟩
  · exact Or.inl ⟨0,14,by decide,by decide +kernel⟩
  · exact Or.inr ⟨0,1,by decide +kernel⟩
  · exact Or.inr ⟨0,3,by decide +kernel⟩

lemma fromWalk {t n : ℕ} (h : walk t n = true) : good n := by
  induction t generalizing n with
  | zero => exact fromStop h
  | succ t ih =>
    rw [walk] at h
    split at h
    · exact fromStop (by assumption)
    · exact back n (ih h)

lemma compress (n : ℕ) (hn : n < 10000) : good n := by
  have hl : (Nat.digits 10 n).length ≤ 4 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr hn
  have hu : ∀ a ∈ Nat.digits 10 n, a < 10 :=
    fun _ ha => Nat.digits_lt_base (by decide : 1 < 10) ha
  have he := Nat.ofDigits_digits 10 n
  apply back
  apply fromWalk (t:=57)
  change check (addReverse n) = true
  unfold addReverse
  generalize Nat.digits 10 n = l at hl hu he ⊢
  have small (i : ℕ) (hi : i < 19) :
      check (2*i) = true ∧ check (11*i) = true ∧
        ∀ j < 19, check (101*i + 20*j) = true ∧ check (1001*i + 110*j) = true := by
    simpa only [row, Bool.and_eq_true, List.all_eq_true, List.mem_range, and_assoc] using checked hi
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,l⟩⟩⟩⟩⟩
  · simp [Nat.ofDigits] at he ⊢
    subst n
    exact (small 0 (by decide)).1
  · have ha : a < 10 := hu a (by simp)
    simp [Nat.ofDigits] at he ⊢
    rw [show n+a=2*a by omega]
    exact (small a (by omega)).1
  · have ha : a < 10 := hu a (by simp)
    have hb : b < 10 := hu b (by simp)
    simp [Nat.ofDigits] at he ⊢
    convert (small (a+b) (by omega)).2.1 using 2
    omega
  · have ha : a < 10 := hu a (by simp)
    have hb : b < 10 := hu b (by simp)
    have hc : c < 10 := hu c (by simp)
    simp [Nat.ofDigits] at he ⊢
    convert ((small (a+c) (by omega)).2.2 b (by omega)).1 using 2
    omega
  · have ha : a < 10 := hu a (by simp)
    have hb : b < 10 := hu b (by simp)
    have hc : c < 10 := hu c (by simp)
    have hd : d < 10 := hu d (by simp)
    simp [Nat.ofDigits] at he ⊢
    convert ((small (a+d) (by omega)).2.2 (b+c) (by omega)).2 using 2
    omega
  · simp at hl
    omega

end ShortRats

theorem OMA.solution : OMA.R_oeis_a164338_R1.H1 := by
  intro n _ hn
  rw [ShortRats.rats_eq]
  exact ShortRats.compress n (by omega)
