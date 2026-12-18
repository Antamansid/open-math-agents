import OMAReductions.R_OeisA167604_conjecture_R2
import Mathlib
/-! An elementary long second moment for quadratic characters at odd primes. -/
namespace ChuaMoment
open Finset

private theorem toChar (p n : ℕ) [Fact p.Prime] :
    jacobiSym (n : ℤ) p = quadraticChar (ZMod p) (n : ZMod p) := by
  rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast]

theorem full {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ho : Odd r) (ne : r ≠ s) :
    ∑ m ∈ range (r*s), jacobiSym (m:ℤ) r * jacobiSym (m:ℤ) s = 0 := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact s.Prime := ⟨hs⟩
  let : NeZero (r*s) := ⟨mul_ne_zero hr.ne_zero hs.ne_zero⟩
  let e : Fin (r*s) ≃ ZMod (r*s) :=
    { toFun := fun i => (i.val : ZMod (r*s))
      invFun := fun a => ⟨a.val, ZMod.val_lt a⟩
      left_inv := fun i => Fin.ext (ZMod.val_cast_of_lt i.isLt)
      right_inv := fun a => ZMod.natCast_zmod_val a }
  let cr := ZMod.chineseRemainder ((Nat.coprime_primes hr hs).mpr ne)
  let f (z : ZMod r × ZMod s) := quadraticChar (ZMod r) z.1 * quadraticChar (ZMod s) z.2
  rw [Finset.sum_range]
  calc
    _ = ∑ z : ZMod r × ZMod s, f z := by
      apply Fintype.sum_equiv (e.trans cr.toEquiv)
      intro i
      change jacobiSym (i.val:ℤ) r * jacobiSym (i.val:ℤ) s =
        f (cr (i.val : ZMod (r*s)))
      rw [map_natCast, toChar, toChar]
      rfl
    _ = 0 := by
      rw [Fintype.sum_prod_type]
      simp only [f, ← Finset.mul_sum, ← Finset.sum_mul]
      have h := quadraticChar_sum_zero (F := ZMod r)
        (by rw [ZMod.ringChar_zmod_n]; rintro rfl; norm_num at ho)
      rw [h,zero_mul]

theorem partial_bound {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (ho : Odd r)
    (ne : r ≠ s) (M : ℕ) :
    ∑ m ∈ range M, jacobiSym (m:ℤ) r * jacobiSym (m:ℤ) s ≤ (r:ℤ)*s := by
  let f (m : ℕ) := jacobiSym (m:ℤ) r * jacobiSym (m:ℤ) s
  have shift (m : ℕ) : f (r*s + m) = f m := by
    let : Fact r.Prime := ⟨hr⟩
    let : Fact s.Prime := ⟨hs⟩
    simp only [f, toChar, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      mul_zero, zero_add]
  change ∑ m ∈ range M, f m ≤ _
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases h : M < r*s
    · calc
        _ ≤ ∑ _m ∈ range M, (1:ℤ) := by
          refine sum_le_sum ?_
          intro m _
          unfold f
          rcases jacobiSym.trichotomy (m:ℤ) r with u|u|u <;>
            rcases jacobiSym.trichotomy (m:ℤ) s with v|v|v <;> rw [u,v] <;> decide
        _ = (M:ℤ) := by simp
        _ ≤ _ := by exact_mod_cast h.le
    have d : 0 < r*s := mul_pos hr.pos hs.pos
    have lo := ih (M-r*s) (by omega)
    have z : ∑ m ∈ range (r*s), f m = 0 := full hr hs ho ne
    rw [show M = r*s+(M-r*s) by omega, sum_range_add, z, zero_add]
    simpa only [shift] using lo

theorem moment (A : Finset ℕ) (X Y : ℕ) (hx : 1 ≤ X) (hy : X^3 ≤ Y)
    (ha : ∀ r ∈ A, r.Prime ∧ Odd r ∧ r ≤ X) :
    (∑ m ∈ range (Y+1), (∑ r ∈ A, jacobiSym m r)^2) ≤ 3 * (Y:ℤ) * A.card := by
  let c (r s : ℕ) := ∑ m ∈ range (Y+1), jacobiSym (m:ℤ) r * jacobiSym (m:ℤ) s
  have size : A.card ≤ X := by
    have h : A ⊆ Icc 1 X := fun r hr => mem_Icc.mpr ⟨(ha r hr).1.pos,(ha r hr).2.2⟩
    simpa using card_le_card h
  have each (r : ℕ) (hr : r ∈ A) : ∑ s ∈ A, c r s ≤ 3*(Y:ℤ) := by
    rw [← sum_erase_add _ _ hr]
    have diag : c r r ≤ (Y:ℤ) + 1 := by
      calc
        _ ≤ ∑ _m ∈ range (Y+1), (1:ℤ) := by
          refine sum_le_sum ?_
          intro m _
          rcases jacobiSym.trichotomy (m:ℤ) r with u|u|u <;> rw [u] <;> decide
        _ = _ := by simp
    have off : ∑ s ∈ A.erase r, c r s ≤ (Y:ℤ) := by
      calc
        _ ≤ ∑ _s ∈ A.erase r, (↑(X^2 : ℕ):ℤ) := by
          refine sum_le_sum ?_
          intro s hs
          obtain ⟨hne,hsA⟩ := mem_erase.mp hs
          refine (partial_bound (ha r hr).1 (ha s hsA).1 (ha r hr).2.1 (Ne.symm hne) _).trans ?_
          exact_mod_cast (show r*s ≤ X^2 by
            rw [sq]; exact Nat.mul_le_mul (ha r hr).2.2 (ha s hsA).2.2)
        _ = ↑((A.erase r).card * X^2) := by rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
        _ ≤ _ := by
          have h := (card_le_card (erase_subset r A)).trans size
          exact_mod_cast (Nat.mul_le_mul_right (X^2) h).trans (by rwa [mul_comm, ← pow_succ])
    have : 1 ≤ Y := le_trans (Nat.one_le_pow _ _ hx) hy
    omega
  simp_rw [sq,sum_mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _r ∈ A, 3 * (Y:ℤ) := by
      refine sum_le_sum ?_
      intro r hr
      rw [sum_comm]
      exact each r hr
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

end ChuaMoment

theorem OMA.solution : OMA.R_OeisA167604_conjecture_R2.H2 := ChuaMoment.moment
