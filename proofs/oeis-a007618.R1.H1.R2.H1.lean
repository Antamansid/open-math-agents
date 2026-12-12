import OMAReductions.R_oeis_a007618_R1_H1_R2
namespace River
def forceNat (g : ℕ → ℕ × ℕ) (x : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (0,0) (fun y _ => g y) (x+1)
def walk (g : ℕ → ℕ → ℕ × ℕ) (s x : ℕ) : ℕ → ℕ × ℕ
  | 0 => (x,0)
  | i+1 =>
      let a := walk g s x i
      let b := forceNat (fun t => forceNat (g t) a.1) (s+i)
      (b.1, a.2 + b.2)
def cross : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, s, x => if x = 0 then (s-1,1) else (x-1,0)
  | k+1, s, x => walk (cross k) s x 10

def ds (x : ℕ) := (Nat.digits 10 x).sum
def step (x : ℕ) := x + ds x

theorem pos {x : ℕ} (h : 0 < x) : 0 < ds x := by
  have h' := Nat.getLast_digit_ne_zero 10 h.ne'
  exact (Nat.pos_of_ne_zero h').trans_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.getLast_mem (Nat.digits_ne_nil_iff_ne_zero (b := 10) |>.mpr h.ne')))

theorem digit (x i : ℕ) (hi : i < 10) : ds (10*x+i) = ds x + i := by
  unfold ds
  by_cases a : i ≠ 0 ∨ x ≠ 0
  · rw [add_comm, Nat.digits_add 10 (by decide) i x hi a,List.sum_cons,add_comm]
  push Not at a
  simp [a.1,a.2]

theorem force_eq (g : ℕ → ℕ × ℕ) (x : ℕ) : forceNat g x = g x := by rfl

theorem sound (k q x : ℕ) (h : 0 < q*10^k+x) :
    step^[(cross k (ds q) x).2] (q*10^k+x) = (q+1)*10^k + (cross k (ds q) x).1 := by
  induction k generalizing q x with
  | zero =>
    simp only [pow_zero,mul_one] at h ⊢
    rw [cross]
    split
    · subst x
      have := pos (x := q) (by omega)
      simp only [Function.iterate_one,step,add_zero]
      omega
    · simp only [Function.iterate_zero_apply]
      omega
  | succ k ih =>
    have w (i : ℕ) (hi : i ≤ 10) :
        step^[(walk (cross k) (ds q) x i).2] (q*10^(k+1)+x) =
          (10*q+i)*10^k + (walk (cross k) (ds q) x i).1 := by
      induction i with
      | zero => simp only [walk,Function.iterate_zero_apply]; ring
      | succ i prev =>
        have p : 0 < (10*q+i)*10^k + (walk (cross k) (ds q) x i).1 := by
          by_cases z : 10*q+i = 0
          · have iz : i = 0 := by omega
            have qz : q = 0 := by omega
            subst i
            subst q
            simpa [walk] using h
          exact Nat.add_pos_left (Nat.mul_pos (Nat.pos_of_ne_zero z) (by positivity)) _
        rw [walk]
        simp only [force_eq,← digit q i (by omega)]
        rw [Nat.add_comm (walk _ _ _ i).2,Function.iterate_add_apply,prev (by omega)]
        exact ih (10*q+i) _ p
    rw [cross,w 10 le_rfl]
    ring

theorem nines (t : ℕ) : ds (10^t-1) = 9*t := by
  induction t with
  | zero => simp [ds]
  | succ t ih =>
    have p : 0 < 10^t := by positivity
    rw [show 10^(t+1)-1=10*(10^t-1)+9 by rw [pow_succ]; omega,digit _ _ (by decide),ih]
    omega
end River

open River

theorem OMA.solution : OMA.R_oeis_a007618_R1_H1_R2.H1 := by
  refine ⟨fun b s x => (cross b s x).1,fun b s x i => (walk (cross b) s x i).1,?_,?_,?_,?_,?_⟩
  · intro s x
    simp only [cross]
    split <;> rfl
  · intro b s x
    rfl
  · intro b s x
    rfl
  · intro b s x i
    rfl
  · intro b t x ht
    have big : 10 ≤ 10^t := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 10) ht
    have p : 0 < 10^t-1 := by omega
    have a := sound b (10^t-1) x (Nat.add_pos_left (Nat.mul_pos p (by positivity)) _)
    rw [nines, Nat.sub_add_cancel (by omega),← pow_add,add_comm t b] at a
    exact ⟨_,a⟩

