import OMAReductions.R_Erdos409_erdos_409_parts_ii_R1_H2_R2
import Mathlib
open scoped Nat
namespace InverseTotient

theorem power_shape {x : ℕ} (h : IsPrimePow x) (ho : Odd x) (hn : ¬ x.Prime) :
    ∃ p a : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ a ∧ x = p^(a+1) := by
  obtain ⟨p,_|a,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
  · omega
  have ha : 1 ≤ a := by
    by_contra! h
    have e : a=0 := by omega
    exact hn (by simpa [e] using hp)
  exact ⟨p,a,hp,ho.of_dvd_nat (dvd_pow_self _ (by omega)),ha,rfl⟩


theorem factorial {y : ℕ} (hy : 0 < y) : y ∣ Nat.factorial (2*φ y) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hd
  cases k with
  | zero => simp
  | succ k =>
    have h := Nat.le_of_dvd (Nat.totient_pos.mpr hy) (Nat.totient_dvd_of_dvd hd)
    rw [Nat.totient_prime_pow_succ hp] at h
    apply Nat.dvd_factorial (pow_pos hp.pos _)
    rw [pow_succ]
    have := Nat.mul_le_mul_left (p^k) (show p ≤ 2*(p-1) by have := hp.two_le; omega)
    nlinarith

theorem cap (b : ℕ → ℕ) (l : ℕ)
    (ht : ∀ i < l, Odd (b (i+1)) ∧ b i < b (i+1) ∧ φ (b (i+1))+1 = b i)
    (hpow : ∀ i < l, IsPrimePow (b (i+1))) : b l ≤ 3^l*b 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h := ih (fun i hi => ht i (by omega)) (fun i hi => hpow i (by omega))
    obtain ⟨ho,hl,he⟩ := ht l (by omega)
    obtain ⟨p,a,hp,_,_,hpw⟩ := power_shape (hpow l (by omega)) ho (by
      intro hp
      rw [Nat.totient_prime hp] at he
      omega)
    rw [hpw,Nat.totient_prime_pow_succ hp] at he
    rw [hpw,pow_succ,pow_succ]
    have := Nat.mul_le_mul_left (p^a) (show p ≤ 3*(p-1) by have := hp.two_le; omega)
    nlinarith

end InverseTotient

theorem OMA.solution : OMA.R_Erdos409_erdos_409_parts_ii_R1_H2_R2.H2 :=
  ⟨fun _ h => InverseTotient.factorial h, InverseTotient.cap⟩
