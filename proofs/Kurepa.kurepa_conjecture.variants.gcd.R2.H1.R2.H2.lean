import OMAReductions.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H1_R2
import Mathlib

/-! A lifting alternative over the residue zero for polynomials with
natural coefficients. The coefficient controlling the first lift is
the constant term of divX. -/
namespace ZeroLift
open Polynomial

theorem respect (P : ℕ[X]) {m x y : ℕ} (h : x ≡ y [MOD m]) :
    P.eval x ≡ P.eval y [MOD m] := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add,eval_add]; exact hf.add hg
  | monomial n a =>
    rw [eval_monomial,eval_monomial]
    exact (h.pow n).mul_left a

theorem atPoint (P : ℕ[X]) (x : ℕ) :
    P.eval x = x*P.divX.eval x + P.coeff 0 := by
  have h := congrArg (eval x) P.X_mul_divX_add
  rwa [eval_add,eval_mul,eval_X,eval_C,eq_comm] at h

theorem linearize (P : ℕ[X]) (p m x t : ℕ) (hx : p ∣ x) (hm : p ∣ m) :
    P.eval (m*t+x) ≡ P.eval x + m*(t*P.divX.eval 0) [MOD m*p] := by
  have h := respect P.divX (show m*t+x ≡ x [MOD m] from Nat.ModEq.modulus_mul_add)
  have g := respect P.divX (Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_mul_of_dvd_left hm t) hx))
  have a : x * P.divX.eval (m*t+x) ≡ x * P.divX.eval x [MOD m*p] := by
    obtain ⟨y,hy⟩ := hx
    have u := (h.mul_left y).mul_left' p
    rw [mul_comm p m,← mul_assoc,← mul_assoc,← hy] at u
    exact u
  have b := (g.mul_left t).mul_left' m
  rw [atPoint P (m*t+x),atPoint P x,add_mul,mul_assoc]
  simpa only [add_assoc,add_comm,add_left_comm] using
    (b.add a).add_right (P.coeff 0)

theorem digit {p : ℕ} (hp : p.Prime) (a b : ℕ) (unit : ¬p ∣ b) :
    ∃ t : ℕ, t < p ∧ p ∣ a+t*b := by
  let : Fact p.Prime := ⟨hp⟩
  let z : ZMod p := -(a : ZMod p) / (b : ZMod p)
  have nz : (b : ZMod p) ≠ 0 := by rwa [Ne,CharP.cast_eq_zero_iff]
  refine ⟨z.val,ZMod.val_lt _,?_⟩
  rw [← CharP.cast_eq_zero_iff (ZMod p) p,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
  unfold z
  rw [div_mul_cancel₀ _ nz,add_neg_cancel]

theorem alternative (p : ℕ) (P : ℕ[X]) (hp : p.Prime) (root : p ∣ P.eval 0) :
    (∀ x : ℕ, p ∣ x → P.eval x ≡ P.eval 0 [MOD p^2]) ∨
    (∀ k : ℕ, 1 ≤ k → ∃ x : ℕ, x < p^k ∧ p ∣ x ∧ p^k ∣ P.eval x) := by
  by_cases c : p ∣ P.divX.eval 0
  · left
    rintro _ ⟨t,rfl⟩
    have h := linearize P p p 0 t (dvd_zero _) (dvd_refl _)
    have z : p * (t * P.divX.eval 0) ≡ 0 [MOD p*p] :=
      Nat.modEq_zero_iff_dvd.mpr (mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right c t))
    rw [add_zero] at h
    rw [sq]
    simpa using h.trans (z.add_left (P.eval 0))
  right
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨0,by simpa using hp.pos,dvd_zero _,by simpa using root⟩
  | succ k pos ih =>
    obtain ⟨x,small,hx,a,eq⟩ := ih
    obtain ⟨t,lt,dv⟩ := digit hp a _ c
    have pm : p ∣ p^k := dvd_pow_self p (by omega)
    have h := linearize P p (p^k) x t hx pm
    rw [eq,← mul_add] at h
    rw [pow_succ]
    refine ⟨p^k*t+x,?_,dvd_add (dvd_mul_of_dvd_left pm t) hx,?_⟩
    · have u := Nat.mul_le_mul_left (p^k) lt
      rw [Nat.mul_succ] at u
      omega
    · exact (h.dvd_iff (dvd_refl _)).mpr (mul_dvd_mul (dvd_refl _) dv)

end ZeroLift

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H1_R2.H2 := by
  exact ZeroLift.alternative

