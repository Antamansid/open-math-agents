import OMAReductions.R_oeis_a275648_R1_H3_R1
import Mathlib

namespace SunSlice

theorem modfour (t : ℕ) : t^2 % 4 = t%2 := by
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd t (show 2 ∣ 4 by decide)]
  have := Nat.mod_lt t (by decide : 0 < 4)
  interval_cases t%4 <;> decide

theorem balanced {a b c m : ℕ} (hm : m%4 = 1) (he : a^2+b^2+c^2=m)
    (hab : a ≤ b) (hbc : b ≤ c) (hca : c ≤ 2*a) :
    ∃ y z w : ℕ, y ≤ z ∧ z ≤ w ∧ 4*(y^2+z^2)+w^2=m := by
  have ha := modfour a
  have hb := modfour b
  have hc := modfour c
  have par : (b=2*(b/2) ∧ c=2*(c/2)) ∨
      (a=2*(a/2) ∧ c=2*(c/2)) ∨ (a=2*(a/2) ∧ b=2*(b/2)) := by omega
  rcases par with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · refine ⟨b/2,c/2,a,by omega,by omega,?_⟩
    rw [h,k] at he
    nlinarith
  · refine ⟨a/2,c/2,b,by omega,by omega,?_⟩
    rw [h,k] at he
    nlinarith
  · refine ⟨a/2,b/2,c,by omega,by omega,?_⟩
    rw [h,k] at he
    nlinarith

theorem aligned {m s u v : ℕ} (hm : m%4 = 1)
    (he : s^2+2*(u^2+u*v+v^2)=3*m) (hb : 28*(u^2+u*v+v^2) ≤ s^2)
    (hr : s ≡ 2*u+v [MOD 3]) :
    ∃ y z w : ℕ, y ≤ z ∧ z ≤ w ∧ 4*(y^2+z^2)+w^2=m := by
  have hs : 5*u+4*v ≤ s := by
    zify at hb ⊢
    nlinarith [sq_nonneg ((u : ℤ)-2*v)]
  let a := (s-(2*u+v))/3
  have ha : s = 3*a+2*u+v := by
    unfold Nat.ModEq at hr
    dsimp [a]
    omega
  refine balanced (a := a) (b := a+u) (c := a+u+v) hm ?_ (by omega) (by omega) (by omega)
  rw [ha] at he
  nlinarith

theorem sector : ∀ m s u v : ℕ, m % 4 = 1 →
    s^2 + 2*(u^2 + u*v + v^2) = 3*m → 28*(u^2 + u*v + v^2) ≤ s^2 →
    ∃ y z w : ℕ, y ≤ z ∧ z ≤ w ∧ 4*(y^2+z^2)+w^2 = m := by
  intro m s u v hm he hb
  have mod3 : ∀ x y z : ZMod 3, x^2+2*(y^2+y*z+z^2)=0 →
      x=2*y+z ∨ x=2*z+y := by decide
  have h := congrArg (Nat.cast : ℕ → ZMod 3) he
  push_cast at h
  rw [show (3 : ZMod 3) = 0 by decide, zero_mul] at h
  rcases mod3 s u v h with hr | hr
  · apply aligned hm he hb
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact hr
  · apply aligned (u := v) (v := u) (s := s) hm (by nlinarith) (by nlinarith)
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact hr

end SunSlice

theorem OMA.solution : OMA.R_oeis_a275648_R1_H3_R1.H2 := SunSlice.sector
