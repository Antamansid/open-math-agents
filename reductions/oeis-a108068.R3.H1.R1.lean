import OMAReductions.R_oeis_a108068_R3

/-! A finite search region for every fixed span g of the large indices.
The determinant, the two-adic bound and the bound on the shorter jump apply
to every ordered triple of equal factorial products with separated indices. -/
namespace OMA.R_oeis_a108068_R3_H1_R1
open Finset
open scoped Classical

private theorem anti {x y r s : ℕ} (a : 0 < r) (b : r < s)
    (eq : x.factorial*r.factorial = y.factorial*s.factorial) : y < x := by
  by_contra! h
  have u := Nat.mul_le_mul_right r.factorial (Nat.factorial_le h)
  have v := Nat.mul_lt_mul_of_pos_left (Nat.factorial_lt_of_lt a b) (Nat.factorial_pos y)
  exact (u.trans_lt v).ne eq

/-- Spacing lemma in the whole separated range, without prime hypotheses. -/
def H1 : Prop :=
  ∀ x y z r s t : ℕ, 0 < z → z < y → y < x → x < r → r < s → s < t →
    x.factorial*r.factorial = y.factorial*s.factorial →
    y.factorial*s.factorial = z.factorial*t.factorial →
    s-r < x-y ∧ t-s < y-z ∧ (x-y)*(t-s) < (y-z)*(s-r) ∧
    min (x-y) (y-z) < t-r ∧ 4*(z:ℝ)*Real.log s ≤ ((x:ℝ)-z)^3 ∧
    x-z ≤ t-r + Nat.log 2 x + Nat.log 2 r ∧ x-z < 25*(t-r)^2 ∧
    x ≤ (x-z)^3 ∧ r < x^(t-r-1) ∧ 8 ≤ t-r

/-- Two nontrivial factorizations of a factorial inside the bounded region. -/
def H2 : Prop :=
  ∀ x y r s t : ℕ, 1 < y → y < x → x < r → r < s → s < t →
    x.factorial*r.factorial = y.factorial*s.factorial →
    y.factorial*s.factorial = t.factorial →
    (s-r < x-y ∧ t-s < y-1 ∧ (x-y)*(t-s) < (y-1)*(s-r) ∧
    min (x-y) (y-1) < t-r ∧ 4*(1:ℝ)*Real.log s ≤ ((x:ℝ)-1)^3 ∧
    x-1 ≤ t-r + Nat.log 2 x + Nat.log 2 r ∧ x-1 < 25*(t-r)^2 ∧
    x ≤ (x-1)^3 ∧ r < x^(t-r-1) ∧ 8 ≤ t-r) → False

/-- Four products with nonunit small factorials. Apply the sieve on both triples. -/
def H3 : Prop :=
  ∀ x y z w r s t u : ℕ, 1 < w → w < z → z < y → y < x → x < r → r < s → s < t → t < u →
    x.factorial*r.factorial = y.factorial*s.factorial →
    y.factorial*s.factorial = z.factorial*t.factorial →
    z.factorial*t.factorial = w.factorial*u.factorial →
    (s-r < x-y ∧ t-s < y-z ∧ (x-y)*(t-s) < (y-z)*(s-r) ∧
    min (x-y) (y-z) < t-r ∧ 4*(z:ℝ)*Real.log s ≤ ((x:ℝ)-z)^3 ∧
    x-z ≤ t-r + Nat.log 2 x + Nat.log 2 r ∧ x-z < 25*(t-r)^2 ∧
    x ≤ (x-z)^3 ∧ r < x^(t-r-1) ∧ 8 ≤ t-r) →
    (t-s < y-z ∧ u-t < z-w ∧ (y-z)*(u-t) < (z-w)*(t-s) ∧
    min (y-z) (z-w) < u-s ∧ 4*(w:ℝ)*Real.log t ≤ ((y:ℝ)-w)^3 ∧
    y-w ≤ u-s + Nat.log 2 y + Nat.log 2 s ∧ y-w < 25*(u-s)^2 ∧
    y ≤ (y-w)^3 ∧ s < y^(u-s-1) ∧ 8 ≤ u-s) → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a108068_R3.H1 := by
  intro spacing fact four n p q hp _ _ _ _ _ _ _
  let J := (Ico p q).filter fun j => ∃ i : ℕ, 0 < i ∧ i < p ∧ i.factorial*j.factorial=n
  let E := ∃ j ∈ Ico p q, Nat.factorial j = n
  change J.card + (if E then 1 else 0) ≤ 3
  by_contra! bad
  have many : 3 ≤ J.card := by split at bad <;> omega
  let f := J.orderEmbOfFin (k := J.card) rfl
  let i : Fin J.card := ⟨0,by omega⟩
  let j : Fin J.card := ⟨1,by omega⟩
  let k : Fin J.card := ⟨2,by omega⟩
  have F (a : Fin J.card) : p ≤ f a ∧ ∃ x : ℕ, 0 < x ∧ x < p ∧ x.factorial*(f a).factorial=n := by
    obtain ⟨m,h⟩ := mem_filter.mp (J.orderEmbOfFin_mem rfl a)
    exact ⟨(mem_Ico.mp m).1,h⟩
  obtain ⟨ri,x,xp,px,X⟩ := F i
  obtain ⟨sj,y,yp,py,Y⟩ := F j
  obtain ⟨tk,z,zp,pz,Z⟩ := F k
  have rs := f.strictMono (show i < j from Nat.zero_lt_succ _)
  have st := f.strictMono (show j < k from Nat.lt_succ_self _)
  have rp := hp.pos.trans_le ri
  have xy := X.trans Y.symm
  have yz := Y.trans Z.symm
  have yx := anti rp rs xy
  have zy := anti (rp.trans rs) st yz
  have xr := px.trans_le ri
  by_cases e : E
  · obtain ⟨t,mt,ht⟩ := e
    have le : f k ≤ t := by
      by_contra! h
      have l := Nat.factorial_lt_of_lt (hp.pos.trans_le (mem_Ico.mp mt).1) h
      have g := Nat.le_mul_of_pos_left (f k).factorial (Nat.factorial_pos z)
      omega
    have finish : y.factorial*(f j).factorial=Nat.factorial 1 * t.factorial := by
      simpa using Y.trans ht.symm
    exact fact x y (f i) (f j) t (by omega) yx xr rs (st.trans_le le) xy (Y.trans ht.symm)
      (by simpa only [Nat.cast_one] using spacing x y 1 (f i) (f j) t (by decide) (by omega) yx xr rs (st.trans_le le) xy finish)
  rw [if_neg e] at bad
  let l : Fin J.card := ⟨3,by omega⟩
  have tu := f.strictMono (show k < l from Nat.lt_succ_self _)
  obtain ⟨ul,w,wp,pw,W⟩ := F l
  have w1 : 1 < w := by
    by_contra! h
    have m : f l ∈ J := J.orderEmbOfFin_mem rfl _
    apply e
    refine ⟨f l,(mem_filter.mp m).1,?_⟩
    rw [show w=1 by omega,Nat.factorial_one,one_mul] at W
    exact W
  have zw := Z.trans W.symm
  have wz := anti (rp.trans (rs.trans st)) tu zw
  exact four x y z w (f i) (f j) (f k) (f l) w1 wz zy yx xr rs st tu xy yz zw
    (spacing _ _ _ _ _ _ zp zy yx xr rs st xy yz)
    (spacing _ _ _ _ _ _ wp wz zy (py.trans_le sj) st tu yz zw)

end OMA.R_oeis_a108068_R3_H1_R1

