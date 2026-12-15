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
theorem positive : ∀ A B e : ℕ, 0 < B → B < A → 1 < e → Odd e →
    Nat.Prime ((A^e+B^e)/(A+B)) → e.Prime := by
  intro A B e hb ha he odd hp
  apply detect (fun j => A^j+B^j) he (by simp;omega)
  · intro i j h
    exact Nat.add_lt_add_of_lt_of_le (Nat.pow_lt_pow_right (by omega) h)
      (Nat.pow_le_pow_right hb h.le)
  · intro i j hij hje
    have hj := odd.of_dvd_nat hje
    obtain ⟨k,rfl⟩ := hij
    rw [pow_mul,pow_mul]
    exact Odd.nat_add_dvd_pow_add_pow _ _ (Nat.odd_mul.mp hj).2
  · simpa using hp

theorem OMA.solution : OMA.R_OeisA7013_conjecture_R2.H2 := positive
