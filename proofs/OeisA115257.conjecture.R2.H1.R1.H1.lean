import OMAReductions.R_OeisA115257_conjecture_R2_H1_R1

/-! Characteristic three certificate for the unweighted A115257 polynomial. -/
namespace CentralOrbit
open Polynomial
open scoped BigOperators

lemma lucas (r k : ℕ) (hk : k < 3^r) :
    Nat.ModEq 3 (k.centralBinom ^ 2) (((3^r-1)/2).choose k) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction r generalizing k with
  | zero =>
    simp only [pow_zero] at hk
    rw [show k = 0 by omega]
    decide
  | succ r ih =>
    rw [pow_succ] at hk ⊢
    have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=3) (n:=2*k) (k:=k)
    have hd := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=3)
      (n:=(3^r*3-1)/2) (k:=k)
    have he : 3^r%2=1 := Nat.odd_iff.mp (show Odd (3^r : ℕ) from (by decide : Odd (3 : ℕ)).pow)
    rw [show (3^r*3-1)/2%3=1 by omega,show (3^r*3-1)/2/3=(3^r-1)/2 by omega] at hd
    refine ((hc.pow 2).trans ?_).trans hd.symm
    have h := ih (k/3) (by omega)
    rcases (by omega : k%3=0 ∨ k%3=1 ∨ k%3=2) with h0|h1|h2
    · rw [show 2*k%3=0 by omega,h0,show 2*k/3=2*(k/3) by omega]
      simpa [Nat.centralBinom] using h
    · rw [show 2*k%3=2 by omega,h1,show 2*k/3=2*(k/3) by omega,mul_pow]
      simpa [Nat.centralBinom] using (show Nat.ModEq 3 (Nat.choose 2 1 ^ 2)
        (Nat.choose 1 1) by decide).mul h
    · rw [show 2*k%3=1 by omega,h2, Nat.choose_eq_zero_of_lt (by decide : 1 < 2)]
      simp [Nat.ModEq]

noncomputable def P (n : ℕ) : (ZMod 3)[X] :=
  ∑ k ∈ Finset.range (n+1), C ((k.centralBinom : ZMod 3)^2) * X^k

lemma monoP (r : ℕ) : ((3^r : ℕ).centralBinom : ZMod 3)^2 = 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=3)
      (n:=2*(3^r*3)) (k:=3^r*3)
    rw [← mul_assoc, Nat.mul_mod_left, Nat.mul_mod_left, Nat.mul_div_cancel _ (by decide : 0<3),
      Nat.mul_div_cancel _ (by decide : 0<3), Nat.choose_zero_right, one_mul] at hc
    rw [pow_succ 3 r]
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
    rw [mul_assoc] at he
    exact (congrArg (fun z : ZMod 3 => z^2) he).trans ih

lemma form (r : ℕ) :
    P (3^r) = (X+1)^((3^r-1)/2) + X^(3^r) := by
  unfold P
  rw [Finset.sum_range_succ,monoP,map_one,one_mul,add_pow]
  congr 1
  let b := (3^r-1)/2
  have hb : b < 3^r := by unfold b; have h : 0 < (3:ℕ)^r := pow_pos (by decide) _; omega
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hb))
    (f:=fun k => C ((k.centralBinom : ZMod 3)^2) * X^k) (by
      intro k hk hk'
      have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (lucas r k (Finset.mem_range.mp hk))
      rw [Nat.cast_pow, Nat.choose_eq_zero_of_lt (by
        have := Finset.mem_range.not.mp hk'
        change b < k
        omega),Nat.cast_zero] at h
      rw [h,map_zero,zero_mul])]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    (lucas r k (lt_of_lt_of_le (Finset.mem_range.mp hk) hb))
  rw [Nat.cast_pow] at h
  rw [h,one_pow,mul_one,mul_comm]
  simp

variable {K : Type} [Field K] [CharP K 3]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma section_root (r : ℕ) (hr : Even r) (t : K) (ht : t ≠ 0)
    (he : (1+t)^(2*3^r+1) = (1-t)^(2*3^r+1)) :
    ((-1-t^2)+1)^((3^r-1)/2) + (-1-t^2)^(3^r) = 0 := by
  have hc : (3 : K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hr4 : 3^r%4=1 := by
    obtain ⟨a,ha⟩ := hr
    rw [ha,← two_mul,pow_mul]
    exact (show Nat.ModEq 4 ((3^2)^a) 1 by
      simpa only [one_pow] using (show Nat.ModEq 4 (3^2) 1 by decide).pow a)
  have heven : Even ((3^r-1)/2) := even_iff_two_dvd.mpr (by omega)
  rw [show -1-t^2+1 = -(t^2) by ring,heven.neg_pow,← pow_mul,
    show 2*((3^r-1)/2)=3^r-1 by omega, sub_pow_char_pow,
    (show Odd (3^r : ℕ) from (by decide : Odd (3 : ℕ)).pow).neg_pow,
    one_pow, pow_right_comm t 2 _]
  rw [pow_succ,pow_succ,mul_comm 2 (3^r),pow_mul,pow_mul,
    add_pow_char_pow,sub_pow_char_pow,one_pow] at he
  apply mul_left_cancel₀ ht
  rw [mul_add,← pow_succ',Nat.sub_add_cancel (Nat.one_le_pow r 3 (by decide)),mul_zero]
  linear_combination he - (t + t^(3^r) + t*(t^(3^r))^2)*hc

lemma transform (r : ℕ) {z : K} (hz : IsPrimitiveRoot z (2*3^r+1)) :
    ∃ t : K, t ≠ 0 ∧ 1-t ≠ 0 ∧ z = (1+t)/(1-t) := by
  have hq : 0 < (3:ℕ)^r := by positivity
  have hnp : z+1 ≠ 0 := by
    intro he
    have hz2 : z^2=1 := by rw [show z = -1 from eq_neg_of_add_eq_zero_left he]; ring
    have := Nat.le_of_dvd (by decide : 0 < 2) (hz.dvd_of_pow_eq_one _ hz2)
    omega
  have ht : (2 : K) ≠ 0 := by
    have h : ((2 : ℕ) : K) ≠ 0 := fun h => (by decide : ¬3 ∣ 2)
      ((CharP.cast_eq_zero_iff K 3 2).mp h)
    simpa using h
  let t := (z-1)/(z+1)
  have ht1 : 1-t ≠ 0 := by
    have h : 1-t = 2/(z+1) := by unfold t; field_simp; ring
    rw [h]
    exact div_ne_zero ht hnp
  refine ⟨t,div_ne_zero (sub_ne_zero.mpr (hz.ne_one (by omega))) hnp,ht1,?_⟩
  apply (eq_div_iff ht1).mpr
  unfold t
  field_simp
  ring

lemma force_order (r d : ℕ) {z t : K} (hz : IsPrimitiveRoot z (2*3^r+1))
    (ht : z = (1+t)/(1-t)) (hx : (-1-t^2)^(3^d) = -1-t^2) :
    orderOf (9 : ZMod (2*3^r+1)) ∣ d := by
  have ho : Odd (3^d : ℕ) := (by decide : Odd (3:ℕ)).pow
  rw [sub_pow_char_pow,ho.neg_pow,one_pow,pow_right_comm t 2] at hx
  have ht2 : t^(3^(d+d)) = t := by
    rw [pow_add, pow_mul]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (t^(3^d))^2 = t^2 by linear_combination -hx)
      with h|h
    · rw [h,h]
    · rw [h,ho.neg_pow,h,neg_neg]
  have hz2 : z^(3^(d+d)) = z := by
    rw [ht,div_pow,add_pow_char_pow,sub_pow_char_pow,one_pow,ht2]
  have h9 : z^(9^d) = z := by
    rw [show (9:ℕ) = 3^2 from rfl,← pow_mul,two_mul]
    exact hz2
  have he : z^(9^d-1) = 1 := by
    apply mul_right_cancel₀ (hz.isUnit (by omega)).ne_zero
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow d 9 (by decide)), h9,one_mul]
  have hmod := (Nat.modEq_iff_dvd' (Nat.one_le_pow d 9 (by decide))).mpr
    (hz.dvd_of_pow_eq_one _ he)
  have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod.symm
  push_cast at heq
  exact orderOf_dvd_of_pow_eq_one heq

lemma degree_monic (r : ℕ) : (P (3^r)).Monic ∧ (P (3^r)).natDegree = 3^r := by
  have h₀ : (0:ℕ) < 3^r := pow_pos (by decide) _
  have lt : ((X+1 : (ZMod 3)[X])^((3^r-1)/2)).natDegree <
      (X^(3^r) : (ZMod 3)[X]).natDegree := by
    rw [natDegree_pow,natDegree_X_pow,show (X+1 : (ZMod 3)[X]).natDegree = 1 by
      simpa using (natDegree_X_add_C (1 : ZMod 3)),mul_one]
    omega
  rw [form]
  exact ⟨(monic_X_pow _).add_of_right (degree_lt_degree lt),
    (natDegree_add_eq_right_of_natDegree_lt lt).trans (natDegree_X_pow _)⟩

theorem irreducible (r : ℕ) (hr0 : 0 < r) (hr : Even r)
    (test : orderOf (9 : ZMod (2*3^r+1)) = 3^r) : Irreducible (P (3^r)) := by
  let K := AlgebraicClosure (ZMod 3)
  have hN : ¬ 3 ∣ 2*3^r+1 := by
    have := dvd_mul_of_dvd_right (dvd_pow_self 3 hr0.ne') 2
    omega
  let : NeZero (((2*3^r+1 : ℕ)) : K) :=
    ⟨fun h => hN ((CharP.cast_eq_zero_iff K 3 _).mp h)⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (2*3^r+1)
  obtain ⟨t,ht,ht1,het⟩ := transform r hz
  let x := -1-t^2
  have hx : aeval x (P (3^r)) = 0 := by
    have he := hz.pow_eq_one
    rw [het,div_pow,div_eq_one_iff_eq (pow_ne_zero _ ht1)] at he
    rw [form,map_add,map_pow,map_add,aeval_X,map_one,map_pow,aeval_X]
    exact section_root r hr t ht he
  have hi : IsIntegral (ZMod 3) x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hir := minpoly.irreducible hi
  let d := (minpoly (ZMod 3) x).natDegree
  have hd : minpoly (ZMod 3) x ∣ X^(Nat.card (ZMod 3))^d-X :=
    hir.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
  rw [Nat.card_zmod] at hd
  obtain ⟨G,hG⟩ := hd
  have hz' := congrArg (aeval x) hG
  rw [map_sub,map_pow,aeval_X,map_mul,minpoly.aeval,zero_mul,sub_eq_zero] at hz'
  have H := force_order r d hz het hz'
  rw [test] at H
  obtain ⟨hm,hdeg⟩ := degree_monic r
  have hle : (P (3^r)).natDegree ≤ d := hdeg.le.trans (Nat.le_of_dvd hir.natDegree_pos H)
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm
    (minpoly.dvd _ _ hx) hle).symm ▸ hir

def ladder (M : ℕ) : ℕ → ℕ
  | 0 => 9 % M
  | i+1 => (ladder M i)^3 % M

lemma ladder_mod (M r : ℕ) : Nat.ModEq M (ladder M r) (9^(3^r)) := by
  induction r with
  | zero => simpa [ladder] using Nat.mod_modEq 9 M
  | succ r ih =>
    rw [pow_succ 3 r,pow_mul,ladder]
    exact (Nat.mod_modEq _ _).trans (ih.pow 3)

def check (r : ℕ) : Prop :=
  ladder (2*3^r+1) r = 1 ∧ ladder (2*3^r+1) (r-1) ≠ 1

instance (r : ℕ) : Decidable (check r) := by unfold check; infer_instance

lemma certify (r : ℕ) (h : check r) : orderOf (9 : ZMod (2*3^r+1)) = 3^r := by
  let M := 2*3^r+1
  have hp : 0 < (3:ℕ)^r := pow_pos (by decide) _
  have hm : 1 < M := by unfold M; omega
  have iff' (i : ℕ) : orderOf (9 : ZMod M) ∣ 3^i ↔ ladder M i = 1 := by
    have mod : ladder M i < M := by
      cases i <;> rw [ladder] <;> exact Nat.mod_lt _ (by omega)
    rw [orderOf_dvd_iff_pow_eq_one]
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ladder_mod M i)
    push_cast at eq
    rw [← eq,← Nat.cast_one (R:=ZMod M),ZMod.natCast_eq_natCast_iff]
    exact ⟨fun he => he.eq_of_lt_of_lt mod hm,fun he => he ▸ Nat.ModEq.refl _⟩
  have hd := (iff' r).mpr h.1
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd
  have hir : i = r := by
    by_contra hn
    apply h.2
    exact (iff' _).mp (he.symm ▸ pow_dvd_pow 3 (by omega : i ≤ r-1))
  exact he.trans (by rw [hir])

theorem tested (r : ℕ) (h : 0 < r) (he : Even r) (hc : check r) :
    Irreducible (P (3^r)) := irreducible r h he (certify r hc)

set_option maxRecDepth 8192 in
theorem large_test : check 320 := by decide +kernel

end CentralOrbit

theorem certified_step : OMA.R_OeisA115257_conjecture_R2_H1_R1.H1 := by
  intro r hr he h
  exact ⟨CentralOrbit.monoP r, CentralOrbit.irreducible r hr he h⟩

theorem OMA.solution : OMA.R_OeisA115257_conjecture_R2_H1_R1.H1 := certified_step
