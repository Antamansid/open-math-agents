import OMAReductions.R_OeisA7406_conjecture_R1_H2_R2_H2_R2
import Mathlib
/-! Transferring the square-prefix argument to the second Wolstenholme prime.
Cleared-numerator checks are divided into blocks with verified initial
and terminal states. Every block is checked by kernel reduction.

The underlying rational and finite-ring lemmas, scan soundness, and
descent adapt the merged proof at 16843 in the other A007406 tree.
Source https://github.com/lefttosolve2/open-math-agents/blob/0d750674bcade66b901d92dacab99cb31e6da4c4/reductions/OeisA7406.conjecture.R2.H2.R1.H3.R1.lean (via LTS Wiki)
-/

/- Harmonic sums at the cube of a prime. -/
open Finset

namespace OMA.CubicHarmonic

/-- A rational and a finite-ring residue with a common unit denominator. -/
private def represents (m : ℕ) (x : ℚ) (z : ZMod m) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, b ≠ 0 ∧ b.Coprime m ∧ x * b = a ∧ z * b = a

private theorem repr_zero (m : ℕ) : represents m 0 0 :=
  ⟨0,1,by decide,by simp,by simp,by simp⟩

private theorem repr_add {m : ℕ} {x y : ℚ} {z w : ZMod m}
    (hx : represents m x z) (hy : represents m y w) : represents m (x+y) (z+w) := by
  obtain ⟨a,b,hb,cb,r₁,s₁⟩ := hx
  obtain ⟨c,d,hd,cd,r₂,s₂⟩ := hy
  refine ⟨a*d+c*b,b*d,mul_ne_zero hb hd,cb.mul_left cd,?_,?_⟩
  · push_cast
    linear_combination (d:ℚ)*r₁+(b:ℚ)*r₂
  · push_cast
    linear_combination (d:ZMod m)*s₁+(b:ZMod m)*s₂

private theorem repr_neg {m : ℕ} {x : ℚ} {z : ZMod m}
    (hx : represents m x z) : represents m (-x) (-z) := by
  obtain ⟨a,b,hb,cb,r,s⟩ := hx
  exact ⟨-a,b,hb,cb,by simp [neg_mul,r],by simp [neg_mul,s]⟩

private theorem repr_sum {m : ℕ} {ι : Type*} (S : Finset ι) {x : ι → ℚ} {z : ι → ZMod m}
    (agree : ∀ i ∈ S, represents m (x i) (z i)) :
    represents m (∑ i ∈ S, x i) (∑ i ∈ S, z i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using repr_zero m
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact repr_add (agree a (by simp)) (ih fun i hi => agree i (by simp [hi]))

private theorem repr_canonical {m : ℕ} {x : ℚ} {z : ZMod m} (hx : represents m x z) :
    x.den.Coprime m ∧ z * x.den = x.num := by
  obtain ⟨a,b,hb,cb,r,s⟩ := hx
  have frac : x = Rat.divInt a (b : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    exact (eq_div_iff (by exact_mod_cast hb)).mpr r
  have dvd : x.den ∣ b := by
    exact_mod_cast frac ▸ Rat.den_dvd a (b : ℤ)
  refine ⟨cb.coprime_dvd_left dvd, ?_⟩
  have canon : x * (x.den : ℚ) = x.num :=
    (div_eq_iff (by exact_mod_cast x.den_ne_zero)).mp x.num_div_den
      |>.symm
  have cross : (x.num : ℤ) * b = a * x.den := by
    exact_mod_cast (show (x.num : ℚ) * b = a * x.den by
      linear_combination (b:ℚ)*canon.symm+(x.den:ℚ)*r)
  have castCross := congrArg (fun n : ℤ => (n : ZMod m)) cross
  push_cast at castCross
  have unit : IsUnit (b : ZMod m) := (ZMod.unitOfCoprime b cb).isUnit
  apply unit.mul_left_inj.mp
  linear_combination (x.den : ZMod m)*s - castCross

private theorem repr_zero_iff {m : ℕ} {x : ℚ} {z : ZMod m} (hx : represents m x z) :
    z = 0 ↔ m ∣ x.num.natAbs := by
  obtain ⟨cop,h⟩ := repr_canonical hx
  have u : IsUnit (x.den : ZMod m) := (ZMod.unitOfCoprime x.den cop).isUnit
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← h]
  simpa using (u.mul_left_inj (b := z) (c := 0)).symm

private theorem repr_inv_sq {m n : ℕ} (hn : n ≠ 0) (h : n.Coprime m) :
    represents m (1/(n:ℚ)^2) (((n:ZMod m)⁻¹)^2) := by
  have u : IsUnit (n : ZMod m) := (ZMod.unitOfCoprime n h).isUnit
  refine ⟨1,n^2,pow_ne_zero _ hn,h.pow_left _,?_,?_⟩
  · push_cast
    field_simp
  · push_cast
    rw [← mul_pow, ZMod.inv_mul_of_unit _ u, one_pow]


/-- The second-order reciprocal-square expansion is exact in any residue
ring when the displacement has cube zero. -/
theorem translate_inverse_square {M : ℕ} (x h : ZMod M) (ux : IsUnit x) (nil : h^3 = 0) :
    ((x+h)⁻¹)^2 = (x⁻¹)^2 - 2*h*(x⁻¹)^3 + 3*h^2*(x⁻¹)^4 := by
  let z := x⁻¹
  let v := h*z
  have xz : x*z=1 := ZMod.mul_inv_of_unit x ux
  have scaled : (x+h)*z=1+v := by rw [add_mul,xz]
  have nv : v^3=0 := by dsimp [v]; rw [mul_pow,nil,zero_mul]
  have one : (x+h) * (z*(1-v+v^2)) = 1 := by
    rw [← mul_assoc,scaled]
    linear_combination nv
  have inv := ZMod.inv_eq_of_mul_eq_one M _ _ one
  rw [inv]
  change (z*(1-v+v^2))^2 = z^2 - 2*h*z^3 + 3*h^2*z^4
  calc
    _ = z^2*(1-2*v+3*v^2) := by linear_combination z^2*(v-2)*nv
    _ = _ := by dsimp [v]; ring

private theorem base_cube (p j : ℕ) :
    ((j : ZMod (p^3)) * p)^3 = 0 := by
  rw [mul_pow, ← Nat.cast_pow p 3, ZMod.natCast_self, mul_zero]

private theorem negative_inv {M : ℕ} (x : ZMod M) (u : IsUnit x) : (-x)⁻¹ = -x⁻¹ :=
  ZMod.inv_eq_of_mul_eq_one M _ _ (by rw [neg_mul_neg, ZMod.mul_inv_of_unit _ u])

/-- The p³ residue of a reflected tail uses only inverse powers at the
smaller digit. This handles the full linear and quadratic correction terms. -/
theorem reflected_tail (p j s : ℕ) (hp : p.Prime) (hj : 0 < j) (hs : s < p) :
    represents (p^3)
      (∑ k ∈ Icc 1 s, 1 / ((j*p-k : ℕ) : ℚ)^2)
      (∑ k ∈ Icc 1 s, (((k : ZMod (p^3))⁻¹)^2 +
        2*(j*p:ZMod (p^3))*((k : ZMod (p^3))⁻¹)^3 +
        3*(j*p:ZMod (p^3))^2*((k : ZMod (p^3))⁻¹)^4)) := by
  apply repr_sum
  intro k hk
  obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hk
  have kp : k < p := lt_of_le_of_lt hk₂ hs
  have before : k < j*p := kp.trans_le (by nlinarith)
  have kn : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk₁ kp
  have diff : ¬ p ∣ j*p-k := by
    intro d
    apply kn
    have e := Nat.dvd_sub (dvd_mul_left p j) d
    rwa [Nat.sub_sub_self before.le] at e
  have ku : IsUnit (k : ZMod (p^3)) :=
    (ZMod.unitOfCoprime k ((hp.coprime_iff_not_dvd.mpr kn).symm.pow_right 3)).isUnit
  have term := repr_inv_sq (m:=p^3) (Nat.sub_ne_zero_of_lt before)
    ((hp.coprime_iff_not_dvd.mpr diff).symm.pow_right 3)
  have shift := translate_inverse_square (-(k : ZMod (p^3))) (j*p)
    ku.neg (base_cube p j)
  rw [negative_inv _ ku] at shift
  have eqCast : ((j*p-k : ℕ) : ZMod (p^3)) = -k+j*p := by
    rw [Nat.cast_sub before.le,Nat.cast_mul]; ring
  rw [eqCast,shift] at term
  convert term using 1; ring


private theorem power_field (d : ℕ) (hd : 0 < d) {p : ℕ} [Fact p.Prime] (hp : d < p-1) :
    ∑ i ∈ Icc 1 (p-1), ((i : ZMod p)⁻¹)^d = 0 := by
  have all : ∑ i ∈ range p, ((i : ZMod p)⁻¹)^d = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have e (i : Fin p) : (ZMod.finEquiv p i : ZMod p) = (i.val : ZMod p) := by
      cases p with
      | zero => omega
      | succ n => exact (Fin.cast_val_eq_self _).symm
    simp_rw [← e]
    calc
      _ = ∑ y : ZMod p, y⁻¹^d := Equiv.sum_comp (ZMod.finEquiv p).toEquiv _
      _ = ∑ y : ZMod p, y^d := Equiv.sum_comp (Equiv.inv (ZMod p)) _
      _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)
  have split : range p = insert 0 (Icc 1 (p-1)) := by ext x; simp; omega
  rw [split, Finset.sum_insert (by simp)] at all
  simpa [zero_pow hd.ne'] using all

private theorem scaled_fourth {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    (p : ZMod (p^3))^2 * (∑ k ∈ Icc 1 (p-1), ((k : ZMod (p^3))⁻¹)^4) = 0 := by
  let F := ZMod.castHom (show p ∣ p^3 by exact dvd_pow_self _ (by decide)) (ZMod p)
  let S : ZMod (p^3) := ∑ k ∈ Icc 1 (p-1), ((k : ZMod (p^3))⁻¹)^4
  have hS : F S = 0 := by
    unfold S
    rw [map_sum, ← power_field 4 (by decide) (by omega : 4 < p-1)]
    apply sum_congr rfl
    intro k hk
    have kp : k < p := by have := mem_Icc.mp hk; omega
    have nc : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt (mem_Icc.mp hk).1 kp
    have unit : IsUnit (k : ZMod (p^3)) := (ZMod.isUnit_iff_coprime ..).mpr
      (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr nc).symm.pow_right _)
    have id₁ := congrArg F (ZMod.mul_inv_of_unit _ unit)
    rw [map_mul, map_natCast, map_one] at id₁
    have iv := ZMod.inv_eq_of_mul_eq_one p _ _ id₁
    rw [map_pow, ← iv]
  have vv : (S.val : ZMod p) = 0 := by
    calc
      _ = F (S.val : ZMod (p^3)) := (map_natCast F _).symm
      _ = 0 := by rwa [ZMod.natCast_zmod_val]
  obtain ⟨c,hc⟩ := (ZMod.natCast_eq_zero_iff ..).mp vv
  change (p : ZMod (p^3))^2 * S = 0
  rw [← ZMod.natCast_zmod_val S, hc, Nat.cast_mul]
  have nil : (p : ZMod (p^3))^3 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  linear_combination (c : ZMod (p^3))*nil

private theorem cube_reflection (p : ℕ) (x : ZMod (p^3)) (unit : IsUnit x) :
    (p : ZMod (p^3))*(((p:ZMod (p^3))-x)⁻¹)^3 =
      -((p:ZMod (p^3))*(x⁻¹)^3) - 3*(p:ZMod (p^3))^2*(x⁻¹)^4 := by
  let P : ZMod (p^3) := p
  let z := x⁻¹
  let v := P*z
  have xz : x*z=1 := ZMod.mul_inv_of_unit _ unit
  have nil : P^3=0 := by dsimp [P]; rw [← Nat.cast_pow,ZMod.natCast_self]
  have vn : v^3=0 := by dsimp [v]; rw [mul_pow,nil,zero_mul]
  have fac : (P-x)*(-z) = 1-v := by dsimp [v]; linear_combination xz
  have inv : (P-x)⁻¹ = -z*(1+v+v^2) := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [← mul_assoc,fac]
    linear_combination -vn
  change P*((P-x)⁻¹)^3 = -(P*z^3)-3*P^2*z^4
  rw [inv, mul_pow]
  have red : (1+v+v^2)^3 = 1+3*v+v^2*(6+7*v+6*v^2+3*v^3+v^4) := by ring
  rw [red]
  dsimp only [v]
  linear_combination -(z^5*(6+7*(P*z)+6*(P*z)^2+3*(P*z)^3+(P*z)^4))*nil

private theorem scaled_third {p : ℕ} [Fact p.Prime] (hp : 5 < p) :
    (p : ZMod (p^3)) * (∑ k ∈ Icc 1 (p-1), ((k : ZMod (p^3))⁻¹)^3) = 0 := by
  let S := Icc 1 (p-1)
  let P : ZMod (p^3) := p
  let z (k : ℕ) : ZMod (p^3) := (k : ZMod (p^3))⁻¹
  have reflected : (∑ k ∈ S, P*z k^3) = ∑ k ∈ S, P*z (p-k)^3 := by
    apply sum_nbij' (fun k => p-k) (fun k => p-k)
    all_goals intro k hk; have h := mem_Icc.mp hk
    · apply mem_Icc.mpr; omega
    · apply mem_Icc.mpr; omega
    · omega
    · omega
    · rw [Nat.sub_sub_self (by omega : k ≤ p)]
  have point (k : ℕ) (hk : k ∈ S) :
      P*z (p-k)^3 = -(P*z k^3)-3*P^2*z k^4 := by
    have h := mem_Icc.mp hk
    have cop := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt h.1 (by omega : k < p))
    dsimp [P,z]
    rw [Nat.cast_sub (by omega : k ≤ p)]
    exact cube_reflection _ _ ((ZMod.isUnit_iff_coprime ..).mpr (cop.symm.pow_right _))
  rw [sum_congr rfl point, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum] at reflected
  have zero4 : P^2*(∑ k ∈ S, z k^4) = 0 := scaled_fourth hp
  have two : (2 : ZMod (p^3)) * (P * ∑ k ∈ S, z k^3) = 0 := by
    linear_combination reflected - 3*zero4
  have unit : IsUnit (2 : ZMod (p^3)) := by
    have cop := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
    exact (ZMod.isUnit_iff_coprime 2 _).mpr (cop.symm.pow_right 3)
  exact unit.mul_right_inj.mp (by simpa using two)


private def squareHarmonic (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, 1/(k:ℚ)^2
private def band (p j n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, 1/((j*p+k:ℕ):ℚ)^2
private def blockValue (p : ℕ) : ZMod (p^3) := ∑ k ∈ Icc 1 (p-1), ((k:ZMod (p^3))⁻¹)^2
private def tailValue (p j s : ℕ) : ZMod (p^3) :=
  ∑ k ∈ Icc 1 s, (((k : ZMod (p^3))⁻¹)^2 + 2*(j*p:ZMod (p^3))*((k : ZMod (p^3))⁻¹)^3 +
    3*(j*p:ZMod (p^3))^2*((k : ZMod (p^3))⁻¹)^4)

private theorem harmonic_succ (n : ℕ) : squareHarmonic (n+1) = squareHarmonic n + 1/((n+1:ℕ):ℚ)^2 := by
  unfold squareHarmonic
  rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1),sum_insert (by simp),add_comm]

private theorem band_succ (p j n : ℕ) :
    band p j (n+1) = band p j n + 1/((j*p+(n+1):ℕ):ℚ)^2 := by
  unfold band
  rw [← insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1),sum_insert (by simp),add_comm]

private theorem band_split (p j n : ℕ) :
    squareHarmonic (j*p+n) = squareHarmonic (j*p) + band p j n := by
  induction n with
  | zero => simp [band]
  | succ n ih => rw [← Nat.add_assoc,harmonic_succ,ih,band_succ,add_assoc,Nat.add_assoc]

/-- Complete blocks of p−1 unit denominators have a common reciprocal-square
sum modulo p³, independently of the block index. -/
theorem complete_block {p : ℕ} [Fact p.Prime] (hp : 5 < p) (j : ℕ) :
    (∑ k ∈ Icc 1 (p-1), ((j*p + k : ZMod (p^3))⁻¹)^2) = blockValue p := by
  let J : ZMod (p^3) := j
  let P : ZMod (p^3) := p
  let z (k : ℕ) := (k : ZMod (p^3))⁻¹
  calc
    _ = ∑ k ∈ Icc 1 (p-1), (z k^2 - 2*(J*P)*z k^3 + 3*(J*P)^2*z k^4) := by
      apply sum_congr rfl
      intro k hk
      have h := mem_Icc.mp hk
      have cop := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt h.1 (by omega : k < p))
      rw [add_comm (j*p : ZMod (p^3))]
      exact translate_inverse_square _ _ ((ZMod.isUnit_iff_coprime ..).mpr (cop.symm.pow_right _))
        (base_cube p j)
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
      have z₃ : P*(∑ k ∈ Icc 1 (p-1),z k^3) = 0 := scaled_third hp
      have z₄ : P^2*(∑ k ∈ Icc 1 (p-1),z k^4) = 0 := scaled_fourth hp
      change _ = ∑ k ∈ Icc 1 (p-1),z k^2
      linear_combination -2*J*z₃ + 3*J^2*z₄

private theorem full_remainder {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (full : ∀ j : ℕ, (∑ k ∈ Icc 1 (p-1), ((j*p+k:ZMod (p^3))⁻¹)^2) = blockValue p)
    (j : ℕ) : represents (p^3) (squareHarmonic (j*p) - squareHarmonic j / (p:ℚ)^2)
      ((j:ZMod (p^3))*blockValue p) := by
  induction j with
  | zero => simpa [squareHarmonic] using repr_zero (p^3)
  | succ j ih =>
    have oneBlock : represents (p^3) (band p j (p-1)) (blockValue p) := by
      rw [← full j]
      apply repr_sum
      intro k hk
      have h := mem_Icc.mp hk
      have nd : ¬ p ∣ j*p+k := by
        intro hd
        have d := (Nat.dvd_add_right (dvd_mul_left p j)).mp hd
        exact Nat.not_dvd_of_pos_of_lt h.1 (by omega : k < p) d
      simpa using repr_inv_sq (m:=p^3) (show j*p+k ≠ 0 by omega)
        (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr nd).symm.pow_right 3)
    have pos : (p:ℚ) ≠ 0 := by positivity
    have jq : ((j+1:ℕ):ℚ) ≠ 0 := by positivity
    have addE : squareHarmonic ((j+1)*p) - squareHarmonic (j+1)/(p:ℚ)^2 =
        (squareHarmonic (j*p) - squareHarmonic j/(p:ℚ)^2) + band p j (p-1) := by
      have e : (j+1)*p = (j*p+(p-1))+1 := by rw [Nat.succ_mul]; omega
      rw [e,harmonic_succ, band_split,harmonic_succ]
      rw [← e,Nat.cast_mul]
      field_simp; ring
    rw [addE,Nat.cast_add_one,add_mul,one_mul]
    exact repr_add ih oneBlock

private theorem tail_split (p j r : ℕ) (hr : r < p) :
    band p j r + (∑ k ∈ Icc 1 (p-1-r), 1/(((j+1)*p-k:ℕ):ℚ)^2) = band p j (p-1) := by
  have union : Icc 1 (p-1) = Icc 1 r ∪ Icc (r+1) (p-1) := by
    ext i; simp; omega
  have disjoint : Disjoint (Icc 1 r) (Icc (r+1) (p-1)) := by
    rw [Finset.disjoint_left]; intro i hi hj; have := mem_Icc.mp hi; have := mem_Icc.mp hj; omega
  unfold band
  rw [union,sum_union disjoint]
  congr 1
  apply sum_nbij' (fun k => p-k) (fun k => p-k)
  all_goals intro k hk; have a := mem_Icc.mp hk
  · apply mem_Icc.mpr; omega
  · apply mem_Icc.mpr; omega
  · omega
  · omega
  · rw [Nat.succ_mul]; congr 3; omega

private theorem child_remainder {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (full : ∀ j : ℕ, (∑ k ∈ Icc 1 (p-1), ((j*p+k:ZMod (p^3))⁻¹)^2) = blockValue p)
    (t r : ℕ) (hr : r < p) :
    represents (p^3) (squareHarmonic (t*p+r)-squareHarmonic t/(p:ℚ)^2)
      (((t+1:ℕ):ZMod (p^3))*blockValue p-tailValue p (t+1) (p-1-r)) := by
  have ht := reflected_tail p (t+1) (p-1-r) Fact.out (by omega) (by omega)
  have whole := full_remainder hp full (t+1)
  have div : (t+1)*p = t*p+(p-1)+1 := by rw [Nat.succ_mul]; omega
  have e : squareHarmonic (t*p+r)-squareHarmonic t/(p:ℚ)^2 =
      (squareHarmonic ((t+1)*p)-squareHarmonic (t+1)/(p:ℚ)^2) -
        (∑ k ∈ Icc 1 (p-1-r), 1/(((t+1)*p-k:ℕ):ℚ)^2) := by
    rw [div,harmonic_succ,band_split,band_split,harmonic_succ,← div,Nat.cast_mul]
    have split := tail_split p t r hr
    have a : (p:ℚ) ≠ 0 := by positivity
    have b : ((t+1:ℕ):ℚ) ≠ 0 := by positivity
    field_simp
    linear_combination (p:ℚ)^2*(((t+1:ℕ):ℚ))^2*split
  rw [e]
  simpa only [sub_eq_add_neg,tailValue] using repr_add whole (repr_neg ht)

end OMA.CubicHarmonic

namespace OMA.CubicHarmonic

private theorem repr_lower {M N : ℕ} (dvd : M ∣ N) {q : ℚ} {z : ZMod N}
    (h : represents N q z) : represents M q (ZMod.castHom dvd (ZMod M) z) := by
  obtain ⟨a,b,hb,cb,rat,finite⟩ := h
  refine ⟨a,b,hb,cb.coprime_dvd_right dvd,rat,?_⟩
  simpa only [map_mul,map_intCast,map_natCast] using congrArg (ZMod.castHom dvd (ZMod M)) finite

private theorem repr_unique {M : ℕ} {q : ℚ} {x y : ZMod M}
    (hx : represents M q x) (hy : represents M q y) : x = y := by
  obtain ⟨u,e⟩ := repr_canonical hx
  exact ((ZMod.isUnit_iff_coprime ..).mpr u).mul_left_inj.mp (e.trans (repr_canonical hy).2.symm)

private theorem numerator_zero {p e : ℕ} (_hp : p.Prime) (he : e ≠ 0) {q : ℚ}
    (h : p^e ∣ q.num.natAbs) : represents (p^e) q 0 := by
  have cb := (q.reduced.coprime_dvd_left ((dvd_pow_self p he).trans h)).symm.pow_right e
  refine ⟨q.num,q.den,q.den_ne_zero,cb,
    ((div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den).symm,?_⟩
  rw [zero_mul,eq_comm,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.natCast_dvd.mpr h

/-- A child divisible even once by the prime requires a square-divisible parent. -/
theorem parent_of_single {p : ℕ} [Fact p.Prime] (hp : 5 < p) (t r : ℕ)
    (hr : r < p) (single : p ∣ (squareHarmonic (t*p+r)).num.natAbs) :
    p^2 ∣ (squareHarmonic t).num.natAbs := by
  let q := squareHarmonic (t*p+r)
  have cop : q.den.Coprime (p^2) := (q.reduced.coprime_dvd_left single).symm.pow_right _
  have unit := (ZMod.isUnit_iff_coprime ..).mpr cop
  let z : ZMod (p^2) := q.num*(q.den:ZMod (p^2))⁻¹
  have reg : represents (p^2) q z := by
    refine ⟨q.num,q.den,q.den_ne_zero,cop,
      ((div_eq_iff (by exact_mod_cast q.den_ne_zero)).mp q.num_div_den).symm,?_⟩
    dsimp [z]; rw [mul_assoc,ZMod.inv_mul_of_unit _ unit,mul_one]
  have u := repr_add reg (repr_neg (repr_lower (pow_dvd_pow p (by decide : 2 ≤ 3))
    (child_remainder hp (complete_block hp) t r hr)))
  change represents _ (q + -(q - squareHarmonic t/(p:ℚ)^2)) _ at u
  rw [show q + -(q-squareHarmonic t/(p:ℚ)^2) = squareHarmonic t/(p:ℚ)^2 by ring] at u
  obtain ⟨a,b,nb,cb,rat,_⟩ := u
  apply (repr_zero_iff (z:=(0 : ZMod (p^2))) (x:=squareHarmonic t) ?_).mp rfl
  refine ⟨a*(p:ℤ)^2,b,nb,cb,?_,?_⟩
  · push_cast
    have pn : (p:ℚ) ≠ 0 := by positivity
    field_simp at rat
    linarith only [rat]
  · push_cast
    rw [← Nat.cast_pow p 2, ZMod.natCast_self,mul_zero,zero_mul]

/-- A square-divisible child must descend from a square-divisible parent.
The statement covers every depth of the base-p prefix tree. -/
theorem square_parent {p : ℕ} [Fact p.Prime] (hp : 5 < p) (t r : ℕ) (hr : r < p)
    (h : p^2 ∣ (squareHarmonic (t*p+r)).num.natAbs) :
    p^2 ∣ (squareHarmonic t).num.natAbs :=
  parent_of_single hp t r hr ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h)

private theorem no_shift_at_square {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (exceptional : p^2 ∣ (squareHarmonic (p-1)).num.natAbs) (t : ℕ) :
    represents (p^2) (squareHarmonic (t*p)-squareHarmonic t/(p:ℚ)^2) 0 := by
  let F := ZMod.castHom (show p^2 ∣ p^3 by exact pow_dvd_pow _ (by decide)) (ZMod (p^2))
  have B : represents (p^3) (squareHarmonic (p-1)) (blockValue p) := by
    apply repr_sum
    intro i hi
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    have cp := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt a (by omega : i < p))
    exact repr_inv_sq (by omega) (cp.symm.pow_right 3)
  have z : F (blockValue p) = 0 := repr_unique (repr_lower _ B) (numerator_zero Fact.out (by decide) exceptional)
  have lowered : represents (p^2) _ (F _) := repr_lower _
    (full_remainder hp (complete_block hp) t)
  simpa only [map_mul,z,mul_zero] using lowered

end OMA.CubicHarmonic

namespace OMA.SecondWolstenholme
open Finset

/-- Checks successive cleared numerator and denominator residues for a block
of nonmultiples of p. The predicate can record exact exceptional states. -/
private def scan (m offset : ℕ) (accept : ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, i, u, v =>
    let w := (offset+i+1)^2
    let u' := (u*w+v)%m
    let v' := v*w%m
    accept (i+1) u' v' && scan m offset accept k (i+1) u' v'

private theorem scan_sound {m p offset : ℕ} (accept : ℕ → ℕ → ℕ → Bool) (f : ℕ → ℚ)
    (k i A B : ℕ) (bpos : 0 < B) (cop : B.Coprime p) (eqn : f i * B = A)
    (regular : ∀ n, i < n → n ≤ i+k → (offset+n).Coprime p)
    (evol : ∀ n, i < n+1 → n+1 ≤ i+k →
      f (n+1) = f n + 1/((offset+n+1:ℕ):ℚ)^2)
    (check : scan m offset accept k i (A%m) (B%m) = true) :
    ∀ n, i < n → n ≤ i+k → ∃ a b : ℕ, 0 < b ∧ b.Coprime p ∧
      f n * b = a ∧ accept n (a%m) (b%m) = true := by
  induction k generalizing i A B with
  | zero => omega
  | succ k ih =>
    let w := (offset+i+1)^2
    have modA : ((A%m)*w+(B%m))%m = (A*w+B)%m :=
      ((Nat.mod_modEq A m).mul_right w).add (Nat.mod_modEq B m)
    have modB : (B%m*w)%m = B*w%m := (Nat.mod_modEq B m).mul_right w
    change (_ && scan m offset accept k (i+1) _ _) = true at check
    rw [Bool.and_eq_true,modA,modB] at check
    have cp : (offset+i+1).Coprime p := by simpa [Nat.add_assoc] using regular (i+1) (by omega) (by omega)
    have cq : (B*w).Coprime p := cop.mul_left (cp.pow_left _)
    have positive : 0 < B*w := by dsimp [w]; positivity
    have next : f (i+1) * (B*w : ℕ) = ((A*w+B : ℕ):ℚ) := by
      rw [evol i (by omega) (by omega)]
      dsimp [w]
      push_cast
      have nz : (offset:ℚ)+i+1 ≠ 0 := by positivity
      field_simp
      linear_combination ((offset:ℚ)+i+1)^2 * eqn
    intro n h₁ h₂
    rcases (show n = i+1 ∨ i+1 < n by omega) with rfl | later
    · exact ⟨A*w+B,B*w,positive,cq,next,check.1⟩
    · exact ih (i+1) (A*w+B) (B*w) positive cq next
        (fun n a b => regular n (by omega) (by omega))
        (fun n a b => evol n (by omega) (by omega)) check.2 n later (by omega)

private def rootOK (i a d : ℕ) : Bool :=
  if i == 1062339 then a == 15067341197027072810073279 && d == 3933221317348283511922280
  else if i == 2124678 then a == 2123739317346640966206563 && d == 176220915512771770890799
  else a % 2124679^2 != 0


private def blockTrace (m offset : ℕ) (accept : ℕ → ℕ → ℕ → Bool) (x y : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, u, v => u == x && v == y
  | k+1, i, u, v =>
    let w := (offset+i+1)^2
    let u' := (u*w+v)%m
    let v' := v*w%m
    accept (i+1) u' v' && blockTrace m offset accept x y k (i+1) u' v'

private theorem splice {m o : ℕ} {a : ℕ → ℕ → ℕ → Bool} (k t x y : ℕ)
    {i u v : ℕ} (h : blockTrace m o a x y k i u v = true)
    (tail : scan m o a t (i+k) x y = true) :
    scan m o a (k+t) i u v = true := by
  induction k generalizing i u v with
  | zero =>
    simp only [blockTrace,Bool.and_eq_true,beq_iff_eq] at h
    simpa [h.1,h.2] using tail
  | succ k ih =>
    rw [Nat.succ_add,scan,Bool.and_eq_true]
    rw [blockTrace,Bool.and_eq_true] at h
    exact ⟨h.1,ih h.2 (by rwa [show i+1+k = i+(k+1) by omega])⟩


set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_2100000 :
    scan 20378551049298456998947681 0 rootOK 24678 2100000 5476945882418880563007033 4070520777861984068194461 = true := by
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_2075000 :
    scan 20378551049298456998947681 0 rootOK 49678 2075000 15373633705657513942862100 5655939156050850849220082 = true := by
  refine splice 25000 24678 5476945882418880563007033 4070520777861984068194461 ?_ root_table_2100000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_2050000 :
    scan 20378551049298456998947681 0 rootOK 74678 2050000 3881471987919459634633375 13200441448395835537070883 = true := by
  refine splice 25000 49678 15373633705657513942862100 5655939156050850849220082 ?_ root_table_2075000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_2025000 :
    scan 20378551049298456998947681 0 rootOK 99678 2025000 10016892834992392692614247 7220183789775213799609881 = true := by
  refine splice 25000 74678 3881471987919459634633375 13200441448395835537070883 ?_ root_table_2050000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_2000000 :
    scan 20378551049298456998947681 0 rootOK 124678 2000000 12231589720753892745850967 17858811666369574536019245 = true := by
  refine splice 25000 99678 10016892834992392692614247 7220183789775213799609881 ?_ root_table_2025000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1975000 :
    scan 20378551049298456998947681 0 rootOK 149678 1975000 2091317409041207849579188 11294816975913435702066463 = true := by
  refine splice 25000 124678 12231589720753892745850967 17858811666369574536019245 ?_ root_table_2000000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1950000 :
    scan 20378551049298456998947681 0 rootOK 174678 1950000 7900742899704103614473089 18879360922466158108030487 = true := by
  refine splice 25000 149678 2091317409041207849579188 11294816975913435702066463 ?_ root_table_1975000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1925000 :
    scan 20378551049298456998947681 0 rootOK 199678 1925000 12038947236934910804695457 1377820400632320458008540 = true := by
  refine splice 25000 174678 7900742899704103614473089 18879360922466158108030487 ?_ root_table_1950000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1900000 :
    scan 20378551049298456998947681 0 rootOK 224678 1900000 9348135028474446554816152 19904536488523755683215991 = true := by
  refine splice 25000 199678 12038947236934910804695457 1377820400632320458008540 ?_ root_table_1925000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1875000 :
    scan 20378551049298456998947681 0 rootOK 249678 1875000 20376840532655149887824832 15238648798645339200820743 = true := by
  refine splice 25000 224678 9348135028474446554816152 19904536488523755683215991 ?_ root_table_1900000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1850000 :
    scan 20378551049298456998947681 0 rootOK 274678 1850000 16538484026467694680430869 13497134203423700062892063 = true := by
  refine splice 25000 249678 20376840532655149887824832 15238648798645339200820743 ?_ root_table_1875000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1825000 :
    scan 20378551049298456998947681 0 rootOK 299678 1825000 17076620997585064471530047 2594267298421073370252444 = true := by
  refine splice 25000 274678 16538484026467694680430869 13497134203423700062892063 ?_ root_table_1850000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1800000 :
    scan 20378551049298456998947681 0 rootOK 324678 1800000 8519555585097017256781055 5577102985698963959350791 = true := by
  refine splice 25000 299678 17076620997585064471530047 2594267298421073370252444 ?_ root_table_1825000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1775000 :
    scan 20378551049298456998947681 0 rootOK 349678 1775000 3694293051736181221527521 12292708269634222684318115 = true := by
  refine splice 25000 324678 8519555585097017256781055 5577102985698963959350791 ?_ root_table_1800000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1750000 :
    scan 20378551049298456998947681 0 rootOK 374678 1750000 5740453850432508363092441 2575971078294449174664396 = true := by
  refine splice 25000 349678 3694293051736181221527521 12292708269634222684318115 ?_ root_table_1775000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1725000 :
    scan 20378551049298456998947681 0 rootOK 399678 1725000 333750551106143538837542 16773877975749823824854671 = true := by
  refine splice 25000 374678 5740453850432508363092441 2575971078294449174664396 ?_ root_table_1750000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1700000 :
    scan 20378551049298456998947681 0 rootOK 424678 1700000 4556193350294461613828181 2333918753369366479964960 = true := by
  refine splice 25000 399678 333750551106143538837542 16773877975749823824854671 ?_ root_table_1725000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1675000 :
    scan 20378551049298456998947681 0 rootOK 449678 1675000 9302457143150740831371168 18403304051359712221647742 = true := by
  refine splice 25000 424678 4556193350294461613828181 2333918753369366479964960 ?_ root_table_1700000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1650000 :
    scan 20378551049298456998947681 0 rootOK 474678 1650000 4654176910864586035216727 5940580902661596582829835 = true := by
  refine splice 25000 449678 9302457143150740831371168 18403304051359712221647742 ?_ root_table_1675000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1625000 :
    scan 20378551049298456998947681 0 rootOK 499678 1625000 6340392717878668842333539 13148686690734261730153015 = true := by
  refine splice 25000 474678 4654176910864586035216727 5940580902661596582829835 ?_ root_table_1650000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1600000 :
    scan 20378551049298456998947681 0 rootOK 524678 1600000 5924035335813881989654483 8930046894802759509614926 = true := by
  refine splice 25000 499678 6340392717878668842333539 13148686690734261730153015 ?_ root_table_1625000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1575000 :
    scan 20378551049298456998947681 0 rootOK 549678 1575000 1267558595750992990732574 15584308818252002505513928 = true := by
  refine splice 25000 524678 5924035335813881989654483 8930046894802759509614926 ?_ root_table_1600000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1550000 :
    scan 20378551049298456998947681 0 rootOK 574678 1550000 1134525083895075520955263 15510055321262892789301703 = true := by
  refine splice 25000 549678 1267558595750992990732574 15584308818252002505513928 ?_ root_table_1575000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1525000 :
    scan 20378551049298456998947681 0 rootOK 599678 1525000 946973371570941021319844 9685175016555048640335284 = true := by
  refine splice 25000 574678 1134525083895075520955263 15510055321262892789301703 ?_ root_table_1550000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1500000 :
    scan 20378551049298456998947681 0 rootOK 624678 1500000 9473967842123803962959261 10293410332911112493803502 = true := by
  refine splice 25000 599678 946973371570941021319844 9685175016555048640335284 ?_ root_table_1525000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1475000 :
    scan 20378551049298456998947681 0 rootOK 649678 1475000 16490086334709768143110190 7092357630073859239920484 = true := by
  refine splice 25000 624678 9473967842123803962959261 10293410332911112493803502 ?_ root_table_1500000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1450000 :
    scan 20378551049298456998947681 0 rootOK 674678 1450000 19572002706027908041053332 10207352152321717028306369 = true := by
  refine splice 25000 649678 16490086334709768143110190 7092357630073859239920484 ?_ root_table_1475000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1425000 :
    scan 20378551049298456998947681 0 rootOK 699678 1425000 17523157920594102676392781 8287761212301522968249134 = true := by
  refine splice 25000 674678 19572002706027908041053332 10207352152321717028306369 ?_ root_table_1450000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1400000 :
    scan 20378551049298456998947681 0 rootOK 724678 1400000 1547070910297762403104887 12634398393612337664423478 = true := by
  refine splice 25000 699678 17523157920594102676392781 8287761212301522968249134 ?_ root_table_1425000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1375000 :
    scan 20378551049298456998947681 0 rootOK 749678 1375000 5290160627929167669097846 14850072125475941530105748 = true := by
  refine splice 25000 724678 1547070910297762403104887 12634398393612337664423478 ?_ root_table_1400000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1350000 :
    scan 20378551049298456998947681 0 rootOK 774678 1350000 12091102185641803512545790 9686417527049887937395497 = true := by
  refine splice 25000 749678 5290160627929167669097846 14850072125475941530105748 ?_ root_table_1375000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1325000 :
    scan 20378551049298456998947681 0 rootOK 799678 1325000 1224087220119602358793985 2827614205903513706248665 = true := by
  refine splice 25000 774678 12091102185641803512545790 9686417527049887937395497 ?_ root_table_1350000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1300000 :
    scan 20378551049298456998947681 0 rootOK 824678 1300000 4948846004080492863627090 19118453294477715127356622 = true := by
  refine splice 25000 799678 1224087220119602358793985 2827614205903513706248665 ?_ root_table_1325000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1275000 :
    scan 20378551049298456998947681 0 rootOK 849678 1275000 5446835806951746735120277 11686968153175721786618491 = true := by
  refine splice 25000 824678 4948846004080492863627090 19118453294477715127356622 ?_ root_table_1300000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1250000 :
    scan 20378551049298456998947681 0 rootOK 874678 1250000 13106129350522161245286290 18935107192371428705556073 = true := by
  refine splice 25000 849678 5446835806951746735120277 11686968153175721786618491 ?_ root_table_1275000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1225000 :
    scan 20378551049298456998947681 0 rootOK 899678 1225000 1496875114179861785545505 5459652594192091842580842 = true := by
  refine splice 25000 874678 13106129350522161245286290 18935107192371428705556073 ?_ root_table_1250000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1200000 :
    scan 20378551049298456998947681 0 rootOK 924678 1200000 16310032866296538850448528 11006089123403715632374895 = true := by
  refine splice 25000 899678 1496875114179861785545505 5459652594192091842580842 ?_ root_table_1225000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1175000 :
    scan 20378551049298456998947681 0 rootOK 949678 1175000 3942508440933353351179264 5879001040362367750897654 = true := by
  refine splice 25000 924678 16310032866296538850448528 11006089123403715632374895 ?_ root_table_1200000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1150000 :
    scan 20378551049298456998947681 0 rootOK 974678 1150000 11434334411337943170887093 17316006987279184844192069 = true := by
  refine splice 25000 949678 3942508440933353351179264 5879001040362367750897654 ?_ root_table_1175000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1125000 :
    scan 20378551049298456998947681 0 rootOK 999678 1125000 197954346144965374230677 9436578118894061850538003 = true := by
  refine splice 25000 974678 11434334411337943170887093 17316006987279184844192069 ?_ root_table_1150000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1100000 :
    scan 20378551049298456998947681 0 rootOK 1024678 1100000 11178054197493119381970148 2314901762961244343807945 = true := by
  refine splice 25000 999678 197954346144965374230677 9436578118894061850538003 ?_ root_table_1125000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1075000 :
    scan 20378551049298456998947681 0 rootOK 1049678 1075000 14233599353057445587695602 11590565951258268605827718 = true := by
  refine splice 25000 1024678 11178054197493119381970148 2314901762961244343807945 ?_ root_table_1100000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1050000 :
    scan 20378551049298456998947681 0 rootOK 1074678 1050000 15553772868449801060697404 16523083066658225685834074 = true := by
  refine splice 25000 1049678 14233599353057445587695602 11590565951258268605827718 ?_ root_table_1075000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1025000 :
    scan 20378551049298456998947681 0 rootOK 1099678 1025000 9632998400107951842216595 2842419869121583382916045 = true := by
  refine splice 25000 1074678 15553772868449801060697404 16523083066658225685834074 ?_ root_table_1050000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_1000000 :
    scan 20378551049298456998947681 0 rootOK 1124678 1000000 14478227790810351624535679 11904132000246765879988247 = true := by
  refine splice 25000 1099678 9632998400107951842216595 2842419869121583382916045 ?_ root_table_1025000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_975000 :
    scan 20378551049298456998947681 0 rootOK 1149678 975000 5822891668522562147491285 17264466457677013596823257 = true := by
  refine splice 25000 1124678 14478227790810351624535679 11904132000246765879988247 ?_ root_table_1000000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_950000 :
    scan 20378551049298456998947681 0 rootOK 1174678 950000 8207738053124136445565060 12688868343318247855416884 = true := by
  refine splice 25000 1149678 5822891668522562147491285 17264466457677013596823257 ?_ root_table_975000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_925000 :
    scan 20378551049298456998947681 0 rootOK 1199678 925000 18776015168411939991057694 4649701150521810179507669 = true := by
  refine splice 25000 1174678 8207738053124136445565060 12688868343318247855416884 ?_ root_table_950000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_900000 :
    scan 20378551049298456998947681 0 rootOK 1224678 900000 19718152554077674274134380 14514157009767395430827493 = true := by
  refine splice 25000 1199678 18776015168411939991057694 4649701150521810179507669 ?_ root_table_925000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_875000 :
    scan 20378551049298456998947681 0 rootOK 1249678 875000 18652560415128852051821105 20137184818119071246583337 = true := by
  refine splice 25000 1224678 19718152554077674274134380 14514157009767395430827493 ?_ root_table_900000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_850000 :
    scan 20378551049298456998947681 0 rootOK 1274678 850000 4093995537832881294048012 10468326566556717386813887 = true := by
  refine splice 25000 1249678 18652560415128852051821105 20137184818119071246583337 ?_ root_table_875000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_825000 :
    scan 20378551049298456998947681 0 rootOK 1299678 825000 5867928938056504096455791 12611665170784984692222579 = true := by
  refine splice 25000 1274678 4093995537832881294048012 10468326566556717386813887 ?_ root_table_850000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_800000 :
    scan 20378551049298456998947681 0 rootOK 1324678 800000 11182959920229741533065952 17318514019881255172469220 = true := by
  refine splice 25000 1299678 5867928938056504096455791 12611665170784984692222579 ?_ root_table_825000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_775000 :
    scan 20378551049298456998947681 0 rootOK 1349678 775000 19191268314055520214265935 12865628525247350529326163 = true := by
  refine splice 25000 1324678 11182959920229741533065952 17318514019881255172469220 ?_ root_table_800000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_750000 :
    scan 20378551049298456998947681 0 rootOK 1374678 750000 11925208070178973501216641 3390690140194074083169466 = true := by
  refine splice 25000 1349678 19191268314055520214265935 12865628525247350529326163 ?_ root_table_775000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_725000 :
    scan 20378551049298456998947681 0 rootOK 1399678 725000 14309248480651405380391720 6004059554685489175805993 = true := by
  refine splice 25000 1374678 11925208070178973501216641 3390690140194074083169466 ?_ root_table_750000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_700000 :
    scan 20378551049298456998947681 0 rootOK 1424678 700000 11475325645255807813259631 9863059783580069848383560 = true := by
  refine splice 25000 1399678 14309248480651405380391720 6004059554685489175805993 ?_ root_table_725000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_675000 :
    scan 20378551049298456998947681 0 rootOK 1449678 675000 15967229316041363336550381 12735424256662818767559392 = true := by
  refine splice 25000 1424678 11475325645255807813259631 9863059783580069848383560 ?_ root_table_700000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_650000 :
    scan 20378551049298456998947681 0 rootOK 1474678 650000 4568037495533041858276742 9839545894732503048073415 = true := by
  refine splice 25000 1449678 15967229316041363336550381 12735424256662818767559392 ?_ root_table_675000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_625000 :
    scan 20378551049298456998947681 0 rootOK 1499678 625000 14574678955109394817005124 9900243628737985483417963 = true := by
  refine splice 25000 1474678 4568037495533041858276742 9839545894732503048073415 ?_ root_table_650000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_600000 :
    scan 20378551049298456998947681 0 rootOK 1524678 600000 12826569134091906052674912 8798239749147965601674942 = true := by
  refine splice 25000 1499678 14574678955109394817005124 9900243628737985483417963 ?_ root_table_625000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_575000 :
    scan 20378551049298456998947681 0 rootOK 1549678 575000 11609258324112793605678896 6976442252178135853959841 = true := by
  refine splice 25000 1524678 12826569134091906052674912 8798239749147965601674942 ?_ root_table_600000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_550000 :
    scan 20378551049298456998947681 0 rootOK 1574678 550000 16766926194233342656090334 9559220872899505777446357 = true := by
  refine splice 25000 1549678 11609258324112793605678896 6976442252178135853959841 ?_ root_table_575000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_525000 :
    scan 20378551049298456998947681 0 rootOK 1599678 525000 19704478787522371949180123 3737842288926131276403129 = true := by
  refine splice 25000 1574678 16766926194233342656090334 9559220872899505777446357 ?_ root_table_550000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_500000 :
    scan 20378551049298456998947681 0 rootOK 1624678 500000 8217103573335484946196907 7809305179945070952389230 = true := by
  refine splice 25000 1599678 19704478787522371949180123 3737842288926131276403129 ?_ root_table_525000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_475000 :
    scan 20378551049298456998947681 0 rootOK 1649678 475000 13905825238202900944448303 2465242372754619595699319 = true := by
  refine splice 25000 1624678 8217103573335484946196907 7809305179945070952389230 ?_ root_table_500000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_450000 :
    scan 20378551049298456998947681 0 rootOK 1674678 450000 4934169618530223380938275 2758113279390665539464165 = true := by
  refine splice 25000 1649678 13905825238202900944448303 2465242372754619595699319 ?_ root_table_475000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_425000 :
    scan 20378551049298456998947681 0 rootOK 1699678 425000 10331917076764736369449568 14825959946944886304311863 = true := by
  refine splice 25000 1674678 4934169618530223380938275 2758113279390665539464165 ?_ root_table_450000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_400000 :
    scan 20378551049298456998947681 0 rootOK 1724678 400000 466428207923606859516394 6475574270046919844989190 = true := by
  refine splice 25000 1699678 10331917076764736369449568 14825959946944886304311863 ?_ root_table_425000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_375000 :
    scan 20378551049298456998947681 0 rootOK 1749678 375000 15051582205343401667252708 3861030704594675632838232 = true := by
  refine splice 25000 1724678 466428207923606859516394 6475574270046919844989190 ?_ root_table_400000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_350000 :
    scan 20378551049298456998947681 0 rootOK 1774678 350000 794750680828431847870600 13866548263581269382421478 = true := by
  refine splice 25000 1749678 15051582205343401667252708 3861030704594675632838232 ?_ root_table_375000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_325000 :
    scan 20378551049298456998947681 0 rootOK 1799678 325000 8887081448218786279725737 5016317011390862813823714 = true := by
  refine splice 25000 1774678 794750680828431847870600 13866548263581269382421478 ?_ root_table_350000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_300000 :
    scan 20378551049298456998947681 0 rootOK 1824678 300000 18014252438617849750071361 15507789234738794652911562 = true := by
  refine splice 25000 1799678 8887081448218786279725737 5016317011390862813823714 ?_ root_table_325000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_275000 :
    scan 20378551049298456998947681 0 rootOK 1849678 275000 5627255733311441630593549 7959849889923055817215281 = true := by
  refine splice 25000 1824678 18014252438617849750071361 15507789234738794652911562 ?_ root_table_300000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_250000 :
    scan 20378551049298456998947681 0 rootOK 1874678 250000 17815700125290120346345530 11442372748005391392069420 = true := by
  refine splice 25000 1849678 5627255733311441630593549 7959849889923055817215281 ?_ root_table_275000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_225000 :
    scan 20378551049298456998947681 0 rootOK 1899678 225000 6693734259038181654562621 8656095200820597441401952 = true := by
  refine splice 25000 1874678 17815700125290120346345530 11442372748005391392069420 ?_ root_table_250000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_200000 :
    scan 20378551049298456998947681 0 rootOK 1924678 200000 886002638151781014215288 13399108492356932645919883 = true := by
  refine splice 25000 1899678 6693734259038181654562621 8656095200820597441401952 ?_ root_table_225000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_175000 :
    scan 20378551049298456998947681 0 rootOK 1949678 175000 15599568226023687062250072 18651369834700717490169757 = true := by
  refine splice 25000 1924678 886002638151781014215288 13399108492356932645919883 ?_ root_table_200000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_150000 :
    scan 20378551049298456998947681 0 rootOK 1974678 150000 15235539050669114151337559 17787461014272755661392256 = true := by
  refine splice 25000 1949678 15599568226023687062250072 18651369834700717490169757 ?_ root_table_175000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_125000 :
    scan 20378551049298456998947681 0 rootOK 1999678 125000 12287971226723435867109267 5224902666927081926026713 = true := by
  refine splice 25000 1974678 15235539050669114151337559 17787461014272755661392256 ?_ root_table_150000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_100000 :
    scan 20378551049298456998947681 0 rootOK 2024678 100000 6247107603725073307563843 4981085102501995954840917 = true := by
  refine splice 25000 1999678 12287971226723435867109267 5224902666927081926026713 ?_ root_table_125000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_75000 :
    scan 20378551049298456998947681 0 rootOK 2049678 75000 4895245688056811408854820 15916577175883226706024451 = true := by
  refine splice 25000 2024678 6247107603725073307563843 4981085102501995954840917 ?_ root_table_100000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_50000 :
    scan 20378551049298456998947681 0 rootOK 2074678 50000 9462243530685622098914126 2243824397254016600895017 = true := by
  refine splice 25000 2049678 4895245688056811408854820 15916577175883226706024451 ?_ root_table_75000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table_25000 :
    scan 20378551049298456998947681 0 rootOK 2099678 25000 4818649480067239012876350 13164506912115476135542528 = true := by
  refine splice 25000 2074678 9462243530685622098914126 2243824397254016600895017 ?_ root_table_50000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem root_table :
    scan 20378551049298456998947681 0 rootOK 2124678 0 0 1 = true := by
  refine splice 25000 2099678 4818649480067239012876350 13164506912115476135542528 ?_ root_table_25000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_2100000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 24678 2100000 3272505901520 4007027691158 = true := by
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_2075000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 49678 2075000 1269543681367 3799952310501 = true := by
  refine splice 25000 24678 3272505901520 4007027691158 ?_ first_child_table_2100000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_2050000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 74678 2050000 2740573129148 870309409965 = true := by
  refine splice 25000 49678 1269543681367 3799952310501 ?_ first_child_table_2075000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_2025000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 99678 2025000 2383761059591 4439150654149 = true := by
  refine splice 25000 74678 2740573129148 870309409965 ?_ first_child_table_2050000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_2000000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 124678 2000000 2623042700884 2648682597206 = true := by
  refine splice 25000 99678 2383761059591 4439150654149 ?_ first_child_table_2025000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1975000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 149678 1975000 786029199154 1291784558625 = true := by
  refine splice 25000 124678 2623042700884 2648682597206 ?_ first_child_table_2000000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1950000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 174678 1950000 2148537735579 4485110920848 = true := by
  refine splice 25000 149678 786029199154 1291784558625 ?_ first_child_table_1975000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1925000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 199678 1925000 671128841372 3419026497815 = true := by
  refine splice 25000 174678 2148537735579 4485110920848 ?_ first_child_table_1950000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1900000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 224678 1900000 3631267748206 2691328705848 = true := by
  refine splice 25000 199678 671128841372 3419026497815 ?_ first_child_table_1925000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1875000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 249678 1875000 773004250765 453851521864 = true := by
  refine splice 25000 224678 3631267748206 2691328705848 ?_ first_child_table_1900000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1850000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 274678 1850000 3785845490690 3238863255227 = true := by
  refine splice 25000 249678 773004250765 453851521864 ?_ first_child_table_1875000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1825000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 299678 1825000 2802694434849 3382763427355 = true := by
  refine splice 25000 274678 3785845490690 3238863255227 ?_ first_child_table_1850000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1800000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 324678 1800000 1895531854129 3418687391182 = true := by
  refine splice 25000 299678 2802694434849 3382763427355 ?_ first_child_table_1825000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1775000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 349678 1775000 3947774640289 3895828438968 = true := by
  refine splice 25000 324678 1895531854129 3418687391182 ?_ first_child_table_1800000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1750000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 374678 1750000 611376203795 71992364844 = true := by
  refine splice 25000 349678 3947774640289 3895828438968 ?_ first_child_table_1775000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1725000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 399678 1725000 731632533332 2984223992167 = true := by
  refine splice 25000 374678 611376203795 71992364844 ?_ first_child_table_1750000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1700000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 424678 1700000 1217438634417 2508909134202 = true := by
  refine splice 25000 399678 731632533332 2984223992167 ?_ first_child_table_1725000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1675000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 449678 1675000 1905979378141 4494502027561 = true := by
  refine splice 25000 424678 1217438634417 2508909134202 ?_ first_child_table_1700000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1650000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 474678 1650000 535241183492 3889024399975 = true := by
  refine splice 25000 449678 1905979378141 4494502027561 ?_ first_child_table_1675000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1625000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 499678 1625000 3795122126867 1702672267260 = true := by
  refine splice 25000 474678 535241183492 3889024399975 ?_ first_child_table_1650000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1600000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 524678 1600000 4171019243420 2040068704881 = true := by
  refine splice 25000 499678 3795122126867 1702672267260 ?_ first_child_table_1625000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1575000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 549678 1575000 2928040668380 4216764258641 = true := by
  refine splice 25000 524678 4171019243420 2040068704881 ?_ first_child_table_1600000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1550000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 574678 1550000 2849784993450 3032260718077 = true := by
  refine splice 25000 549678 2928040668380 4216764258641 ?_ first_child_table_1575000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1525000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 599678 1525000 1294995140749 1920695971780 = true := by
  refine splice 25000 574678 2849784993450 3032260718077 ?_ first_child_table_1550000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1500000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 624678 1500000 3112719302709 4204821252682 = true := by
  refine splice 25000 599678 1294995140749 1920695971780 ?_ first_child_table_1525000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1475000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 649678 1475000 986047060285 4222252939859 = true := by
  refine splice 25000 624678 3112719302709 4204821252682 ?_ first_child_table_1500000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1450000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 674678 1450000 1565656318099 203146233152 = true := by
  refine splice 25000 649678 986047060285 4222252939859 ?_ first_child_table_1475000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1425000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 699678 1425000 3252647338289 1563160042392 = true := by
  refine splice 25000 674678 1565656318099 203146233152 ?_ first_child_table_1450000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1400000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 724678 1400000 3680046545140 1774543197796 = true := by
  refine splice 25000 699678 3252647338289 1563160042392 ?_ first_child_table_1425000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1375000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 749678 1375000 1614689203844 3280879004053 = true := by
  refine splice 25000 724678 3680046545140 1774543197796 ?_ first_child_table_1400000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1350000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 774678 1350000 2864724617835 758750554016 = true := by
  refine splice 25000 749678 1614689203844 3280879004053 ?_ first_child_table_1375000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1325000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 799678 1325000 1748339284753 797261614498 = true := by
  refine splice 25000 774678 2864724617835 758750554016 ?_ first_child_table_1350000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1300000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 824678 1300000 3551233301064 52180950733 = true := by
  refine splice 25000 799678 1748339284753 797261614498 ?_ first_child_table_1325000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1275000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 849678 1275000 2008263128485 3227573551972 = true := by
  refine splice 25000 824678 3551233301064 52180950733 ?_ first_child_table_1300000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1250000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 874678 1250000 1176580995267 2876430536205 = true := by
  refine splice 25000 849678 2008263128485 3227573551972 ?_ first_child_table_1275000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1225000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 899678 1225000 181572824456 388524940888 = true := by
  refine splice 25000 874678 1176580995267 2876430536205 ?_ first_child_table_1250000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1200000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 924678 1200000 372107671848 4233485916631 = true := by
  refine splice 25000 899678 181572824456 388524940888 ?_ first_child_table_1225000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1175000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 949678 1175000 1537752033138 1005290562954 = true := by
  refine splice 25000 924678 372107671848 4233485916631 ?_ first_child_table_1200000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1150000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 974678 1150000 822267345782 226979822874 = true := by
  refine splice 25000 949678 1537752033138 1005290562954 ?_ first_child_table_1175000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1125000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 999678 1125000 2527660664270 4169709793833 = true := by
  refine splice 25000 974678 822267345782 226979822874 ?_ first_child_table_1150000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1100000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1024678 1100000 1726392319199 830912720670 = true := by
  refine splice 25000 999678 2527660664270 4169709793833 ?_ first_child_table_1125000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1075000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1049678 1075000 1253761198692 4406596665432 = true := by
  refine splice 25000 1024678 1726392319199 830912720670 ?_ first_child_table_1100000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1050000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1074678 1050000 2970342317419 3227058688598 = true := by
  refine splice 25000 1049678 1253761198692 4406596665432 ?_ first_child_table_1075000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1025000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1099678 1025000 1033792058377 3858833273156 = true := by
  refine splice 25000 1074678 2970342317419 3227058688598 ?_ first_child_table_1050000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_1000000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1124678 1000000 3112442269207 1893478709775 = true := by
  refine splice 25000 1099678 1033792058377 3858833273156 ?_ first_child_table_1025000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_975000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1149678 975000 2536500895737 3064115907151 = true := by
  refine splice 25000 1124678 3112442269207 1893478709775 ?_ first_child_table_1000000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_950000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1174678 950000 1671385269658 3293552567142 = true := by
  refine splice 25000 1149678 2536500895737 3064115907151 ?_ first_child_table_975000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_925000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1199678 925000 2152089005078 2429104213978 = true := by
  refine splice 25000 1174678 1671385269658 3293552567142 ?_ first_child_table_950000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_900000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1224678 900000 2186441968748 3694356974349 = true := by
  refine splice 25000 1199678 2152089005078 2429104213978 ?_ first_child_table_925000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_875000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1249678 875000 4487635202998 2808410025588 = true := by
  refine splice 25000 1224678 2186441968748 3694356974349 ?_ first_child_table_900000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_850000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1274678 850000 1130348555946 1462467862417 = true := by
  refine splice 25000 1249678 4487635202998 2808410025588 ?_ first_child_table_875000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_825000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1299678 825000 1271696017546 2007734399156 = true := by
  refine splice 25000 1274678 1130348555946 1462467862417 ?_ first_child_table_850000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_800000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1324678 800000 179426733173 50118788156 = true := by
  refine splice 25000 1299678 1271696017546 2007734399156 ?_ first_child_table_825000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_775000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1349678 775000 1724254792669 2586761565336 = true := by
  refine splice 25000 1324678 179426733173 50118788156 ?_ first_child_table_800000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_750000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1374678 750000 201090500347 6058338477 = true := by
  refine splice 25000 1349678 1724254792669 2586761565336 ?_ first_child_table_775000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_725000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1399678 725000 4466522182489 2517814538530 = true := by
  refine splice 25000 1374678 201090500347 6058338477 ?_ first_child_table_750000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_700000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1424678 700000 1356776614497 130039116263 = true := by
  refine splice 25000 1399678 4466522182489 2517814538530 ?_ first_child_table_725000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_675000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1449678 675000 1238308419575 4173720975207 = true := by
  refine splice 25000 1424678 1356776614497 130039116263 ?_ first_child_table_700000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_650000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1474678 650000 6434565616 2271328516699 = true := by
  refine splice 25000 1449678 1238308419575 4173720975207 ?_ first_child_table_675000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_625000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1499678 625000 1811194951965 4218326289251 = true := by
  refine splice 25000 1474678 6434565616 2271328516699 ?_ first_child_table_650000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_600000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1524678 600000 3968136679399 652728929452 = true := by
  refine splice 25000 1499678 1811194951965 4218326289251 ?_ first_child_table_625000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_575000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1549678 575000 4045643127378 2334233057800 = true := by
  refine splice 25000 1524678 3968136679399 652728929452 ?_ first_child_table_600000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_550000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1574678 550000 1419059992194 23747176529 = true := by
  refine splice 25000 1549678 4045643127378 2334233057800 ?_ first_child_table_575000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_525000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1599678 525000 2286887655070 2014435111830 = true := by
  refine splice 25000 1574678 1419059992194 23747176529 ?_ first_child_table_550000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_500000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1624678 500000 4336143026269 1736757751205 = true := by
  refine splice 25000 1599678 2286887655070 2014435111830 ?_ first_child_table_525000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_475000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1649678 475000 1193663013915 3265614281754 = true := by
  refine splice 25000 1624678 4336143026269 1736757751205 ?_ first_child_table_500000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_450000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1674678 450000 1201534091768 1420761894791 = true := by
  refine splice 25000 1649678 1193663013915 3265614281754 ?_ first_child_table_475000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_425000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1699678 425000 2365233897183 3314781951874 = true := by
  refine splice 25000 1674678 1201534091768 1420761894791 ?_ first_child_table_450000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_400000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1724678 400000 791961504148 4246658521035 = true := by
  refine splice 25000 1699678 2365233897183 3314781951874 ?_ first_child_table_425000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_375000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1749678 375000 2111602966822 3526262940487 = true := by
  refine splice 25000 1724678 791961504148 4246658521035 ?_ first_child_table_400000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_350000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1774678 350000 4232462162295 1389327267647 = true := by
  refine splice 25000 1749678 2111602966822 3526262940487 ?_ first_child_table_375000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_325000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1799678 325000 4307580192974 213341419701 = true := by
  refine splice 25000 1774678 4232462162295 1389327267647 ?_ first_child_table_350000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_300000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1824678 300000 1320059414052 2224440641938 = true := by
  refine splice 25000 1799678 4307580192974 213341419701 ?_ first_child_table_325000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_275000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1849678 275000 4455376362606 2723810654038 = true := by
  refine splice 25000 1824678 1320059414052 2224440641938 ?_ first_child_table_300000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_250000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1874678 250000 2396834177861 1511820677666 = true := by
  refine splice 25000 1849678 4455376362606 2723810654038 ?_ first_child_table_275000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_225000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1899678 225000 2476713376322 1754761543818 = true := by
  refine splice 25000 1874678 2396834177861 1511820677666 ?_ first_child_table_250000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_200000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1924678 200000 4030661731976 1677220795199 = true := by
  refine splice 25000 1899678 2476713376322 1754761543818 ?_ first_child_table_225000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_175000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1949678 175000 4249308492449 1943811048569 = true := by
  refine splice 25000 1924678 4030661731976 1677220795199 ?_ first_child_table_200000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_150000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1974678 150000 3875805623517 18146720865 = true := by
  refine splice 25000 1949678 4249308492449 1943811048569 ?_ first_child_table_175000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_125000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 1999678 125000 1478827910708 1106503959868 = true := by
  refine splice 25000 1974678 3875805623517 18146720865 ?_ first_child_table_150000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_100000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 2024678 100000 2355312257962 2624786823422 = true := by
  refine splice 25000 1999678 1478827910708 1106503959868 ?_ first_child_table_125000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_75000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 2049678 75000 4217726219805 2079307044653 = true := by
  refine splice 25000 2024678 2355312257962 2624786823422 ?_ first_child_table_100000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_50000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 2074678 50000 1819065430769 3789374196359 = true := by
  refine splice 25000 2049678 4217726219805 2079307044653 ?_ first_child_table_75000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table_25000 :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 2099678 25000 1744259852931 2651326251944 = true := by
  refine splice 25000 2074678 1819065430769 3789374196359 ?_ first_child_table_50000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem first_child_table :
    scan 4514260853041 2257129364181 (fun _ a _ => a != 0) 2124678 0 3337720545519 1079339056680 = true := by
  refine splice 25000 2099678 1744259852931 2651326251944 ?_ first_child_table_25000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_2100000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 24678 2100000 2610529890351 1743173717942 = true := by
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_2075000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 49678 2075000 3177360521905 85900810514 = true := by
  refine splice 25000 24678 2610529890351 1743173717942 ?_ second_child_table_2100000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_2050000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 74678 2050000 3143674805201 1973209032075 = true := by
  refine splice 25000 49678 3177360521905 85900810514 ?_ second_child_table_2075000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_2025000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 99678 2025000 3801655499471 2536458116069 = true := by
  refine splice 25000 74678 3143674805201 1973209032075 ?_ second_child_table_2050000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_2000000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 124678 2000000 1216013018937 1195468026255 = true := by
  refine splice 25000 99678 3801655499471 2536458116069 ?_ second_child_table_2025000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1975000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 149678 1975000 862083348768 3062181834091 = true := by
  refine splice 25000 124678 1216013018937 1195468026255 ?_ second_child_table_2000000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1950000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 174678 1950000 120432231147 236073747377 = true := by
  refine splice 25000 149678 862083348768 3062181834091 ?_ second_child_table_1975000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1925000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 199678 1925000 3921868883413 1481155649532 = true := by
  refine splice 25000 174678 120432231147 236073747377 ?_ second_child_table_1950000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1900000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 224678 1900000 727749774565 4112809071255 = true := by
  refine splice 25000 199678 3921868883413 1481155649532 ?_ second_child_table_1925000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1875000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 249678 1875000 334444069888 215868351753 = true := by
  refine splice 25000 224678 727749774565 4112809071255 ?_ second_child_table_1900000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1850000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 274678 1850000 3231515384931 2348828848090 = true := by
  refine splice 25000 249678 334444069888 215868351753 ?_ second_child_table_1875000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1825000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 299678 1825000 1032522598181 1305681486313 = true := by
  refine splice 25000 274678 3231515384931 2348828848090 ?_ second_child_table_1850000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1800000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 324678 1800000 1481303151089 847116158396 = true := by
  refine splice 25000 299678 1032522598181 1305681486313 ?_ second_child_table_1825000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1775000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 349678 1775000 4189156227946 4131387350340 = true := by
  refine splice 25000 324678 1481303151089 847116158396 ?_ second_child_table_1800000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1750000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 374678 1750000 2159060353654 1034491073955 = true := by
  refine splice 25000 349678 4189156227946 4131387350340 ?_ second_child_table_1775000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1725000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 399678 1725000 2156385931340 2284029653680 = true := by
  refine splice 25000 374678 2159060353654 1034491073955 ?_ second_child_table_1750000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1700000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 424678 1700000 494771994668 3401556896509 = true := by
  refine splice 25000 399678 2156385931340 2284029653680 ?_ second_child_table_1725000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1675000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 449678 1675000 3152978709167 3931763796979 = true := by
  refine splice 25000 424678 494771994668 3401556896509 ?_ second_child_table_1700000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1650000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 474678 1650000 1262837317312 194694170466 = true := by
  refine splice 25000 449678 3152978709167 3931763796979 ?_ second_child_table_1675000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1625000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 499678 1625000 4002029775665 3032113663066 = true := by
  refine splice 25000 474678 1262837317312 194694170466 ?_ second_child_table_1650000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1600000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 524678 1600000 2921247778889 1802393613225 = true := by
  refine splice 25000 499678 4002029775665 3032113663066 ?_ second_child_table_1625000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1575000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 549678 1575000 297171766020 1469643548159 = true := by
  refine splice 25000 524678 2921247778889 1802393613225 ?_ second_child_table_1600000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1550000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 574678 1550000 2682050278398 3607413448056 = true := by
  refine splice 25000 549678 297171766020 1469643548159 ?_ second_child_table_1575000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1525000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 599678 1525000 1015161240543 4146456575205 = true := by
  refine splice 25000 574678 2682050278398 3607413448056 ?_ second_child_table_1550000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1500000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 624678 1500000 2653752447696 1806989271084 = true := by
  refine splice 25000 599678 1015161240543 4146456575205 ?_ second_child_table_1525000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1475000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 649678 1475000 3218447819453 2266339317508 = true := by
  refine splice 25000 624678 2653752447696 1806989271084 ?_ second_child_table_1500000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1450000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 674678 1450000 4404560572712 2434651968593 = true := by
  refine splice 25000 649678 3218447819453 2266339317508 ?_ second_child_table_1475000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1425000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 699678 1425000 3878598831479 170968377000 = true := by
  refine splice 25000 674678 4404560572712 2434651968593 ?_ second_child_table_1450000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1400000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 724678 1400000 2168902629454 3626013974544 = true := by
  refine splice 25000 699678 3878598831479 170968377000 ?_ second_child_table_1425000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1375000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 749678 1375000 2213016044181 1472103651810 = true := by
  refine splice 25000 724678 2168902629454 3626013974544 ?_ second_child_table_1400000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1350000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 774678 1350000 4105543574421 1036176265083 = true := by
  refine splice 25000 749678 2213016044181 1472103651810 ?_ second_child_table_1375000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1325000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 799678 1325000 2176054882819 964195518849 = true := by
  refine splice 25000 774678 4105543574421 1036176265083 ?_ second_child_table_1350000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1300000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 824678 1300000 2971819969032 2918143439 = true := by
  refine splice 25000 799678 2176054882819 964195518849 ?_ second_child_table_1325000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1275000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 849678 1275000 3005724000750 2401440990439 = true := by
  refine splice 25000 824678 2971819969032 2918143439 ?_ second_child_table_1300000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1250000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 874678 1250000 2458056524771 1359301371576 = true := by
  refine splice 25000 849678 3005724000750 2401440990439 ?_ second_child_table_1275000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1225000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 899678 1225000 608181613684 2531310455326 = true := by
  refine splice 25000 874678 2458056524771 1359301371576 ?_ second_child_table_1250000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1200000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 924678 1200000 689724873184 2437318409574 = true := by
  refine splice 25000 899678 608181613684 2531310455326 ?_ second_child_table_1225000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1175000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 949678 1175000 2491970510525 3601308352314 = true := by
  refine splice 25000 924678 689724873184 2437318409574 ?_ second_child_table_1200000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1150000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 974678 1150000 61285366397 3985779187280 = true := by
  refine splice 25000 949678 2491970510525 3601308352314 ?_ second_child_table_1175000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1125000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 999678 1125000 3210384696306 3261692103640 = true := by
  refine splice 25000 974678 61285366397 3985779187280 ?_ second_child_table_1150000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1100000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1024678 1100000 365519957735 1425742102868 = true := by
  refine splice 25000 999678 3210384696306 3261692103640 ?_ second_child_table_1125000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1075000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1049678 1075000 3708050092789 466060758082 = true := by
  refine splice 25000 1024678 365519957735 1425742102868 ?_ second_child_table_1100000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1050000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1074678 1050000 2510723719805 2149920799363 = true := by
  refine splice 25000 1049678 3708050092789 466060758082 ?_ second_child_table_1075000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1025000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1099678 1025000 3585262444061 3649803103778 = true := by
  refine splice 25000 1074678 2510723719805 2149920799363 ?_ second_child_table_1050000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_1000000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1124678 1000000 1064199851782 1160421961195 = true := by
  refine splice 25000 1099678 3585262444061 3649803103778 ?_ second_child_table_1025000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_975000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1149678 975000 3590733571417 505721933523 = true := by
  refine splice 25000 1124678 1064199851782 1160421961195 ?_ second_child_table_1000000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_950000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1174678 950000 2379764862645 4468451186525 = true := by
  refine splice 25000 1149678 3590733571417 505721933523 ?_ second_child_table_975000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_925000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1199678 925000 3644079306857 1764304902952 = true := by
  refine splice 25000 1174678 2379764862645 4468451186525 ?_ second_child_table_950000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_900000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1224678 900000 1972157878589 4251350072915 = true := by
  refine splice 25000 1199678 3644079306857 1764304902952 ?_ second_child_table_925000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_875000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1249678 875000 823034708466 529560067990 = true := by
  refine splice 25000 1224678 1972157878589 4251350072915 ?_ second_child_table_900000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_850000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1274678 850000 2259301393107 2043578192312 = true := by
  refine splice 25000 1249678 823034708466 529560067990 ?_ second_child_table_875000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_825000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1299678 825000 425231981268 1090971530199 = true := by
  refine splice 25000 1274678 2259301393107 2043578192312 ?_ second_child_table_850000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_800000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1324678 800000 4221082600396 3413241307071 = true := by
  refine splice 25000 1299678 425231981268 1090971530199 ?_ second_child_table_825000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_775000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1349678 775000 3985319019067 2876914103613 = true := by
  refine splice 25000 1324678 4221082600396 3413241307071 ?_ second_child_table_800000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_750000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1374678 750000 679629447093 3428178943864 = true := by
  refine splice 25000 1349678 3985319019067 2876914103613 ?_ second_child_table_775000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_725000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1399678 725000 4145603343151 1156590069563 = true := by
  refine splice 25000 1374678 679629447093 3428178943864 ?_ second_child_table_750000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_700000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1424678 700000 349773946450 1060011114563 = true := by
  refine splice 25000 1399678 4145603343151 1156590069563 ?_ second_child_table_725000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_675000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1449678 675000 1135944574986 4364755113455 = true := by
  refine splice 25000 1424678 349773946450 1060011114563 ?_ second_child_table_700000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_650000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1474678 650000 1886870644118 2446045120227 = true := by
  refine splice 25000 1449678 1135944574986 4364755113455 ?_ second_child_table_675000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_625000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1499678 625000 62715007082 487831898483 = true := by
  refine splice 25000 1474678 1886870644118 2446045120227 ?_ second_child_table_650000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_600000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1524678 600000 1815221041824 1753384890538 = true := by
  refine splice 25000 1499678 62715007082 487831898483 ?_ second_child_table_625000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_575000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1549678 575000 2369975360201 3103640939391 = true := by
  refine splice 25000 1524678 1815221041824 1753384890538 ?_ second_child_table_600000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_550000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1574678 550000 884377923313 3246445410976 = true := by
  refine splice 25000 1549678 2369975360201 3103640939391 ?_ second_child_table_575000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_525000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1599678 525000 1178703577438 1685498683087 = true := by
  refine splice 25000 1574678 884377923313 3246445410976 ?_ second_child_table_550000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_500000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1624678 500000 1496296010783 613114888018 = true := by
  refine splice 25000 1599678 1178703577438 1685498683087 ?_ second_child_table_525000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_475000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1649678 475000 4369041400286 2459564186129 = true := by
  refine splice 25000 1624678 1496296010783 613114888018 ?_ second_child_table_500000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_450000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1674678 450000 1215135927975 2868530913465 = true := by
  refine splice 25000 1649678 4369041400286 2459564186129 ?_ second_child_table_475000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_425000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1699678 425000 2241823201016 1514902630604 = true := by
  refine splice 25000 1674678 1215135927975 2868530913465 ?_ second_child_table_450000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_400000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1724678 400000 781527738984 2708586395503 = true := by
  refine splice 25000 1699678 2241823201016 1514902630604 ?_ second_child_table_425000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_375000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1749678 375000 4264705888959 2819866663999 = true := by
  refine splice 25000 1724678 781527738984 2708586395503 ?_ second_child_table_400000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_350000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1774678 350000 3999647439036 2498632796942 = true := by
  refine splice 25000 1749678 4264705888959 2819866663999 ?_ second_child_table_375000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_325000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1799678 325000 166864322852 4287963694062 = true := by
  refine splice 25000 1774678 3999647439036 2498632796942 ?_ second_child_table_350000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_300000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1824678 300000 3300177077414 2451039781967 = true := by
  refine splice 25000 1799678 166864322852 4287963694062 ?_ second_child_table_325000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_275000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1849678 275000 2196191647752 3562750780583 = true := by
  refine splice 25000 1824678 3300177077414 2451039781967 ?_ second_child_table_300000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_250000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1874678 250000 4099073467415 3951464217305 = true := by
  refine splice 25000 1849678 2196191647752 3562750780583 ?_ second_child_table_275000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_225000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1899678 225000 2147047259135 245136745417 = true := by
  refine splice 25000 1874678 4099073467415 3951464217305 ?_ second_child_table_250000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_200000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1924678 200000 2475442975100 1498616029101 = true := by
  refine splice 25000 1899678 2147047259135 245136745417 ?_ second_child_table_225000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_175000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1949678 175000 1267425928402 323241886825 = true := by
  refine splice 25000 1924678 2475442975100 1498616029101 ?_ second_child_table_200000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_150000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1974678 150000 2268965476262 2159923012778 = true := by
  refine splice 25000 1949678 1267425928402 323241886825 ?_ second_child_table_175000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_125000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 1999678 125000 2187784690675 226803991387 = true := by
  refine splice 25000 1974678 2268965476262 2159923012778 ?_ second_child_table_150000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_100000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 2024678 100000 2916861244541 2054478361563 = true := by
  refine splice 25000 1999678 2187784690675 226803991387 ?_ second_child_table_125000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_75000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 2049678 75000 3115912017051 3978778569369 = true := by
  refine splice 25000 2024678 2916861244541 2054478361563 ?_ second_child_table_100000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_50000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 2074678 50000 2379357103874 4142393861567 = true := by
  refine splice 25000 2049678 3115912017051 3978778569369 ?_ second_child_table_75000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table_25000 :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 2099678 25000 994682545146 959903294908 = true := by
  refine splice 25000 2074678 2379357103874 4142393861567 ?_ second_child_table_50000
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 190000 in
private theorem second_child_table :
    scan 4514260853041 4514258728362 (fun _ a _ => a != 0) 2124678 0 470451173843 366757839623 = true := by
  refine splice 25000 2099678 994682545146 959903294908 ?_ second_child_table_25000
  decide +kernel


end OMA.SecondWolstenholme

namespace OMA.SecondWolstenholme
open OMA.CubicHarmonic Finset
local instance : Fact (Nat.Prime (2124679 : ℕ)) := ⟨by norm_num⟩

private theorem fraction_dvd (q : ℚ) (A B : ℕ) (hb : 0 < B) (eqn : q*B=A) :
    q.num.natAbs ∣ A := by
  have eq : q = Rat.divInt (A:ℤ) (B:ℤ) := by
    rw [Rat.divInt_eq_div]; push_cast
    exact (eq_div_iff (by positivity)).mpr eqn
  have h := Rat.num_dvd (A:ℤ) (show (B:ℤ) ≠ 0 by positivity)
  rw [← eq] at h
  exact_mod_cast Int.natAbs_dvd_natAbs.mpr h

set_option maxRecDepth 8000 in
private theorem root_witness (t : ℕ) (ht : 0 < t) (small : t < (2124679 : ℕ)) :
    ∃ A B : ℕ, 0 < B ∧ B.Coprime (2124679 : ℕ) ∧ squareHarmonic t * B = A ∧
      rootOK t (A%(2124679 : ℕ)^4) (B%(2124679 : ℕ)^4) = true := by
  apply scan_sound (m:=(2124679 : ℕ)^4) (offset:=0) rootOK squareHarmonic 2124678 0 0 1
    (by decide) (by simp) (by simp [squareHarmonic]) _ _ ?_ t ht (by omega)
  · intro n pos bound
    simp only [zero_add] at *
    exact ((Fact.out : Nat.Prime (2124679 : ℕ)).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt pos (by omega))).symm
  · intro n _ _
    simpa using CubicHarmonic.harmonic_succ n
  · have one : 1 % (2124679 : ℕ)^4 = 1 := by decide
    rw [Nat.zero_mod, one]
    exact root_table

private theorem only_roots {t : ℕ} (ht : 0 < t) (small : t < (2124679 : ℕ))
    (sq : (2124679 : ℕ)^2 ∣ (squareHarmonic t).num.natAbs) : t=1062339 ∨ t=2124678 := by
  obtain ⟨A,B,hB,_,eqn,ok⟩ := root_witness t ht small
  by_contra! other
  have v := Nat.mod_eq_zero_of_dvd (sq.trans (fraction_dvd _ _ _ hB eqn))
  have nonzero : A%(2124679 : ℕ)^2 ≠ 0 := by simpa [rootOK,other.1,other.2,Nat.mod_mod_of_dvd A (by decide : (2124679 : ℕ)^2 ∣ (2124679 : ℕ)^4)] using ok
  exact nonzero v

private theorem divisible_iff_witness {A B : ℕ} {t : ℕ} (hB : 0 < B) (cop : B.Coprime (2124679 : ℕ))
    (eqn : squareHarmonic t*B=A) (sq : (2124679 : ℕ)^2 ∣ A) : (2124679 : ℕ)^2 ∣ (squareHarmonic t).num.natAbs := by
  apply (repr_zero_iff (z:=(0 : ZMod ((2124679 : ℕ)^2))) (x:=squareHarmonic t) ?_).mp rfl
  refine ⟨A,B,hB.ne',cop.pow_right 2,by exact_mod_cast eqn,?_⟩
  rw [zero_mul, Int.cast_natCast, eq_comm, ZMod.natCast_eq_zero_iff]
  exact sq

private theorem other_mod (a c : ℕ) (h : a%(2124679 : ℕ)^4=c) : a%(2124679 : ℕ)^2 = c%(2124679 : ℕ)^2 := by
  rw [← h, Nat.mod_mod_of_dvd _ (by decide : (2124679 : ℕ)^2 ∣ (2124679 : ℕ)^4)]

set_option maxRecDepth 8000 in
private theorem root_data {t : ℕ} (which : t=1062339 ∨ t=2124678) :
    ∃ A B : ℕ, 0 < B ∧ B.Coprime (2124679 : ℕ) ∧ squareHarmonic t*B = A ∧
      (2124679 : ℕ)^2 ∣ A ∧ ¬(2124679 : ℕ)^3 ∣ A ∧ (A/(2124679 : ℕ)^2)%(2124679 : ℕ)^2 ≠ 0 ∧
      scan ((2124679 : ℕ)^2) (t*(2124679 : ℕ)) (fun _ a _ => a != 0) 2124678 0 ((A/(2124679 : ℕ)^2)%(2124679 : ℕ)^2) (B%(2124679 : ℕ)^2)=true := by
  obtain ⟨A,B,hB,cop,eqn,ok⟩ := root_witness t (by omega) (by omega)
  refine ⟨A,B,hB,cop,eqn,?_⟩
  have divRes : A/(2124679 : ℕ)^2 % (2124679 : ℕ)^2 = (A%(2124679 : ℕ)^4)/(2124679 : ℕ)^2 := by
    exact (Nat.mod_mul_right_div_self A ((2124679 : ℕ)^2) ((2124679 : ℕ)^2)).symm
  have combine (c d : ℕ) (hu : A%(2124679 : ℕ)^4=c) (hv : B%(2124679 : ℕ)^4=d) (hs : c%(2124679 : ℕ)^2=0)
      (hn : c%(2124679 : ℕ)^3≠0) (hz : c/(2124679 : ℕ)^2≠0)
      (scan_ok : scan ((2124679 : ℕ)^2) (t*(2124679 : ℕ)) (fun _ a _ => a != 0) 2124678 0 (c/(2124679 : ℕ)^2) (d%(2124679 : ℕ)^2)=true) :
      (2124679 : ℕ)^2 ∣ A ∧ ¬(2124679 : ℕ)^3 ∣ A ∧ (A/(2124679 : ℕ)^2)%(2124679 : ℕ)^2 ≠ 0 ∧
      scan ((2124679 : ℕ)^2) (t*(2124679 : ℕ)) (fun _ a _ => a != 0) 2124678 0 ((A/(2124679 : ℕ)^2)%(2124679 : ℕ)^2) (B%(2124679 : ℕ)^2)=true := by
    rw [divRes,hu,other_mod _ _ hv]
    refine ⟨Nat.dvd_iff_mod_eq_zero.mpr ((other_mod _ _ hu).trans hs),?_,hz,scan_ok⟩
    intro h
    rw [← hu,Nat.mod_mod_of_dvd A (by decide : (2124679 : ℕ)^3 ∣ (2124679 : ℕ)^4)] at hn
    exact hn (Nat.mod_eq_zero_of_dvd h)
  rcases which with rfl | rfl
  · have data : A%(2124679 : ℕ)^4=15067341197027072810073279 ∧ B%(2124679 : ℕ)^4=3933221317348283511922280 := by simpa [rootOK] using ok
    exact combine _ _ data.1 data.2 (by decide) (by decide) (by decide) first_child_table
  · have data : A%(2124679 : ℕ)^4=2123739317346640966206563 ∧ B%(2124679 : ℕ)^4=176220915512771770890799 := by simpa [rootOK] using ok
    exact combine _ _ data.1 data.2 (by decide) (by decide) (by decide) second_child_table

private theorem full_square : (2124679 : ℕ)^2 ∣ (squareHarmonic ((2124679 : ℕ)-1)).num.natAbs := by
  obtain ⟨A,B,hB,cop,eqn,sq,_⟩ := root_data (t:=2124678) (Or.inr rfl)
  exact divisible_iff_witness hB cop eqn sq

set_option maxRecDepth 8000 in
private theorem no_square_child {t r : ℕ} (which : t=1062339 ∨ t=2124678) (hr : r < (2124679 : ℕ)) :
    ¬ (2124679 : ℕ)^2 ∣ (squareHarmonic (t*(2124679 : ℕ)+r)).num.natAbs := by
  obtain ⟨A,B,bpos,cb,eqn,divA,_,zeroOK,table⟩ := root_data which
  let f (i : ℕ) := squareHarmonic t/((2124679 : ℕ):ℚ)^2 + band (2124679 : ℕ) t i
  have init : f 0 * B = ((A/(2124679 : ℕ)^2:ℕ):ℚ) := by
    have a : (((A/(2124679 : ℕ)^2 : ℕ):ℚ))*((2124679 : ℕ):ℚ)^2=A := by exact_mod_cast Nat.div_mul_cancel divA
    simp [f,band]
    linarith only [eqn,a]
  have safe : ∃ a b : ℕ, 0 < b ∧ f r*b=a ∧ a%(2124679 : ℕ)^2≠0 := by
    by_cases zero : r=0
    · subst r; exact ⟨A/(2124679 : ℕ)^2,B,bpos,init,zeroOK⟩
    have cert := scan_sound (m:=(2124679 : ℕ)^2) (offset:=t*(2124679 : ℕ)) (fun _ a _ => a != 0) f
      2124678 0 (A/(2124679 : ℕ)^2) B bpos cb init (by
        intro n pos bound
        apply Nat.Coprime.symm
        apply (Fact.out : Nat.Prime (2124679 : ℕ)).coprime_iff_not_dvd.mpr
        intro dv
        exact Nat.not_dvd_of_pos_of_lt pos (by omega : n < (2124679 : ℕ))
          ((Nat.dvd_add_right (dvd_mul_left (2124679 : ℕ) t)).mp dv)) (by
        intro n _ _
        simp only [f,band_succ,add_assoc]) table r (by omega) (by omega)
    obtain ⟨a,b,pos,_,rat,ok⟩ := cert
    exact ⟨a,b,pos,rat,by simpa using ok⟩
  intro sq
  have reg := no_shift_at_square (p:=(2124679 : ℕ)) (by decide) full_square t
  have child := numerator_zero (Fact.out : Nat.Prime (2124679 : ℕ)) (by decide : 2≠0) sq
  have transfer := repr_add child (repr_neg reg)
  rw [band_split (2124679 : ℕ) t r] at transfer
  have simpl : squareHarmonic (t*(2124679 : ℕ)) + band (2124679 : ℕ) t r + -(squareHarmonic (t*(2124679 : ℕ))-squareHarmonic t/((2124679 : ℕ):ℚ)^2)
      = f r := by dsimp [f]; ring
  rw [simpl,neg_zero,add_zero] at transfer
  obtain ⟨a,b,pos,rat,nonzero⟩ := safe
  exact nonzero (Nat.mod_eq_zero_of_dvd (((repr_zero_iff transfer).mp rfl).trans
    (fraction_dvd _ _ _ pos rat)))

/-- At the second Wolstenholme prime, these are all positive indices whose
reduced reciprocal-square numerator is divisible by the prime squared. -/
theorem all_squares (n : ℕ) (hn : 0 < n) :
    (2124679 : ℕ)^2 ∣ (squareHarmonic n).num.natAbs ↔ n=1062339 ∨ n=2124678 := by
  constructor
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      intro sq
      by_cases small : n < (2124679 : ℕ)
      · exact only_roots hn small sq
      let t := n/(2124679 : ℕ)
      let r := n%(2124679 : ℕ)
      have e : t*(2124679 : ℕ)+r = n := Nat.div_add_mod' n (2124679 : ℕ)
      have hr : r < (2124679 : ℕ) := Nat.mod_lt _ (by decide)
      have ht : 0 < t := Nat.div_pos (by omega) (by decide)
      have prior := square_parent (p:=(2124679 : ℕ)) (by decide) t r hr (e ▸ sq)
      have roots := ih t (Nat.div_lt_self hn (by decide)) ht prior
      exact False.elim (no_square_child roots hr (e ▸ sq))
  · intro roots
    obtain ⟨A,B,pos,cop,rat,sq,_⟩ := root_data roots
    exact divisible_iff_witness pos cop rat sq

/-- No positive index has numerator divisible by the cube of 2124679. -/
theorem no_cube (n : ℕ) (hn : 0 < n) : ¬(2124679 : ℕ)^3 ∣ (squareHarmonic n).num.natAbs := by
  intro cube
  have roots := (all_squares n hn).mp ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans cube)
  obtain ⟨A,B,pos,_,rat,_,nc,_⟩ := root_data roots
  exact nc (cube.trans (fraction_dvd _ _ _ pos rat))

end OMA.SecondWolstenholme

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R1_H2_R2_H2_R2.H1 :=
  OMA.SecondWolstenholme.all_squares
