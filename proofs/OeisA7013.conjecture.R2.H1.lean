import OMAReductions.R_OeisA7013_conjecture_R2

import Mathlib

private theorem detect (f : ℕ → ℕ) {e : ℕ} (he : 1 < e)
    (pos : 0 < f 1) (inc : StrictMono f)
    (div : ∀ i j, i ∣ j → j ∣ e → f i ∣ f j)
    (hp : Nat.Prime (f e / f 1)) : e.Prime := by
  by_contra no
  let d := e.minFac
  have hd : 1 < d := (Nat.minFac_prime (by omega : e ≠ 1)).two_le
  have le : d < e := (Nat.not_prime_iff_minFac_lt he).mp no
  have dd : d ∣ e := Nat.minFac_dvd _
  have small := div 1 d (one_dvd _) dd
  have large := div d e dd (dvd_refl _)
  have both := small.trans large
  have s := Nat.div_lt_div_of_lt_of_dvd small (inc hd)
  rw [Nat.div_self pos] at s
  have t := Nat.div_lt_div_of_lt_of_dvd both (inc le)
  have := hp.eq_one_or_self_of_dvd _ (Nat.div_dvd_div small large)
  omega
theorem negative : ∀ A B e : ℕ, 0 < B → B < A → 1 < e →
    Nat.Prime ((A^e-B^e)/(A-B)) → e.Prime := by
  intro A B e hb ha he hp
  apply detect (fun j => A^j-B^j) he (by simp [ha])
  · apply strictMono_nat_of_lt_succ
    intro m
    have le := Nat.pow_le_pow_left ha.le m
    have pos := Nat.pow_pos hb (n := m)
    have h : B^m * (B-1) < A^m * (A-1) :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) pos) (Nat.mul_le_mul_right _ le)
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_one] at h
    rw [pow_succ,pow_succ]
    have := Nat.le_mul_of_pos_right (B^m) hb
    omega
  · exact fun _ _ h _ => Nat.pow_sub_pow_dvd_pow_sub_pow A B h
  · simpa using hp

theorem OMA.solution : OMA.R_OeisA7013_conjecture_R2.H1 := negative
