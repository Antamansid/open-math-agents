import OMAReductions.R_oeis_a263647_R3_H2_R1
import Mathlib

/-! Three sheets of the rectangle [0,19m) × [0,12m).
Two translate into opposite quadrants. The third is cut on the
line 12x+19y=228m, translating only the lower half diagonally.
The resulting set has weight width strictly less than 456m.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a263647.R3.lean
-- Credit: @MBimrose for the parent hexagon argument and root count.
-/

namespace DenseBand

private abbrev Tile (m : ℕ) := Fin 3 × Fin (19*m) × Fin (12*m)

private def pack {m : ℕ} (z : Tile m) : ℕ × ℕ :=
  let x := z.2.1.val
  let y := z.2.2.val
  if z.1.val = 0 then (x+19*m,y)
  else if z.1.val = 1 then (x,y+12*m)
  else if 12*x+19*y < 228*m then (x+19*m,y+12*m)
  else (x,y)

private lemma packed {m : ℕ} (z : Tile m) :
    (pack z).1 < 38*m ∧ (pack z).2 < 24*m ∧
    228*m ≤ 12*(pack z).1 + 19*(pack z).2 ∧
    12*(pack z).1 + 19*(pack z).2 < 684*m := by
  simp only [pack]
  split_ifs <;> simp only <;> omega

set_option maxHeartbeats 800000 in
private lemma separate {m : ℕ} : Function.Injective (pack (m := m)) := by
  rintro ⟨i,x,y⟩ ⟨j,u,v⟩ e
  simp only [pack] at e
  simp only [Prod.mk.injEq, Fin.ext_iff]
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

private lemma small {m u v : ℕ} (weight : 12*u+19*v < 456*m) :
    2^u * 3^v < 3^(24*m) := by
  apply (Nat.pow_lt_pow_iff_left (by decide : 19 ≠ 0)).mp
  calc
    _ = ((2:ℕ)^19)^u * 3^(v*19) := by
      rw [mul_pow,← pow_mul,Nat.mul_comm u, pow_mul 2, ← pow_mul 3]
    _ ≤ (3^12)^u * 3^(v*19) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : (2:ℕ)^19 ≤ 3^12) _)
    _ = 3^(12*u+v*19) := by rw [← pow_mul, pow_add]
    _ < (3^(24*m))^19 := by
      rw [← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

private lemma bound {m : ℕ} (z w : Tile m) :
    2^((pack z).1 - (pack w).1) * 3^((pack z).2 - (pack w).2) < 3^(24*m) := by
  apply small
  have := packed z
  have := packed w
  omega

private lemma recover {a b c d : ℕ} (e : 2^a * 3^b = 2^c * 3^d) :
    a = c ∧ b = d := by
  have f := congrArg Nat.factorization e
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity), Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization_pow, Nat.prime_two.factorization_pow,
    Nat.prime_three.factorization_pow] at f
  constructor
  · simpa [Finsupp.single_apply] using DFunLike.congr_fun f 2
  · simpa [Finsupp.single_apply] using DFunLike.congr_fun f 3

private lemma decomp (q a b c d : ℕ) :
    (2:ZMod q)^a * 3^b =
      ((2:ZMod q)^(min a c) * 3^(min b d)) * ↑(2^(a-c) * 3^(b-d) : ℕ) := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    mul_mul_mul_comm, ← pow_add, ← pow_add,
    show min a c + (a-c) = a by omega, show min b d + (b-d) = b by omega]

private lemma map_inj {m q : ℕ} [Fact q.Prime] (h2 : (2:ZMod q) ≠ 0)
    (h3 : (3:ZMod q) ≠ 0) (large : 3^(24*m) ≤ q) :
    Function.Injective (fun z : Tile m => (2:ZMod q)^(pack z).1 * 3^(pack z).2) := by
  intro z w e
  let a := (pack z).1
  let b := (pack z).2
  let c := (pack w).1
  let d := (pack w).2
  change (2:ZMod q)^a * 3^b = (2:ZMod q)^c * 3^d at e
  rw [decomp q a b c d, decomp q c d a b, min_comm c a, min_comm d b] at e
  have E := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) e
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp E
  change (2^(a-c) * 3^(b-d)) % q = (2^(c-a) * 3^(d-b)) % q at h
  rw [Nat.mod_eq_of_lt ((bound z w).trans_le large),
      Nat.mod_eq_of_lt ((bound w z).trans_le large)] at h
  obtain ⟨eq1,eq2⟩ := recover h
  apply separate
  exact Prod.ext (show a = c by omega) (show b = d by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a263647.R3.lean
-- Credit: @MBimrose (adapted conversion to roots of unity)
private lemma root {a p q : ℕ} (ha : 0 < a) (h : q ∣ a^p - 1) :
    (a : ZMod q)^p = 1 := by
  have hz : ((a^p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [Nat.cast_sub (Nat.one_le_pow p a ha), Nat.cast_pow, Nat.cast_one] at hz
  exact sub_eq_zero.mp hz

end DenseBand
open DenseBand Finset

theorem OMA.solution : OMA.R_oeis_a263647_R3_H2_R1.H1 := by
  intro p q m hp hq h2 h3 large
  let _ : Fact q.Prime := ⟨hq⟩
  have two : (2:ZMod q)^p = 1 := by simpa using root (by decide : 0 < 2) h2
  have three : (3:ZMod q)^p = 1 := by simpa using root (by decide : 0 < 3) h3
  have tn : (2:ZMod q) ≠ 0 := fun h => by rw [h,zero_pow hp.ne'] at two; exact zero_ne_one two
  have sn : (3:ZMod q) ≠ 0 := fun h => by rw [h,zero_pow hp.ne'] at three; exact zero_ne_one three
  let f (z : Tile m) := (2:ZMod q)^(pack z).1 * 3^(pack z).2
  have subset : univ.image f ⊆ Polynomial.nthRootsFinset p (1:ZMod q) := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    apply (Polynomial.mem_nthRootsFinset hp _).mpr
    unfold f
    rw [mul_pow, pow_right_comm (2:ZMod q), pow_right_comm (3:ZMod q), two, three,
      one_pow, one_pow, one_mul]
  have h := card_le_card subset
  rw [card_image_of_injective _ (map_inj tn sn large), card_univ,
    Polynomial.nthRootsFinset_def] at h
  have done := h.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots p 1))
  simpa only [Tile, Fintype.card_prod, Fintype.card_fin,
    show 3 * (19*m * (12*m)) = 684 * m^2 by ring] using done
