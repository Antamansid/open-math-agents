import FormalConjectures.OEIS.«104320»

/-! Two-sided exclusions around the periods 2*3^d.
Combine a signed ternary tree with growing bounds at both ends.
Negative offsets one and three are kept separate. -/
namespace OMA.R_OeisA104320_conjecture_R2
open OeisA104320

private theorem per (d : ℕ) : 4^(3^d) ≡ 1 [MOD 3^(d+1)] := by
  induction d with
  | zero => decide
  | succ d ih =>
    have pp : 1 ≤ 4^(3^d) := Nat.succ_le_of_lt (by positivity)
    obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' pp).mp ih.symm
    have e : 4^(3^d) = 1+3^(d+1)*v := by omega
    rw [pow_succ 3 d,pow_mul,e]
    symm
    apply (Nat.modEq_iff_dvd' (show 1 ≤ (1+3^(d+1)*v)^3 from Nat.succ_le_of_lt (by positivity))).mpr
    refine ⟨v+3^(d+1)*v^2+3^(d+1)*3^d*v^3,?_⟩
    rw [show (1+3^(d+1)*v)^3 = 1 + 3^(d+1+1)*(v+3^(d+1)*v^2+3^(d+1)*3^d*v^3) by
      rw [pow_succ 3 (d+1),pow_succ 3 d]; ring]
    omega


private theorem at_digit {x a i : ℕ} (e : x ≡ a [MOD 3^(i+1)]) :
    x / 3^i % 3 = a / 3^i % 3 := by
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self a,← pow_succ]
  exact congrArg (fun z => z / 3^i) (show x % 3^(i+1)=a % 3^(i+1) from e)


private theorem period (d k : ℕ) : 2^(2*3^d*k) ≡ 1 [MOD 3^(d+1)] := by
  rw [pow_mul 2 _ k,pow_mul 2 2,show 2^2=4 by decide]
  simpa only [one_pow] using (per d).pow k

private theorem exists_digit {n i : ℕ} (size : 3^i ≤ 2^n)
    (bad : 2^n / 3^i % 3 = 0) : 0 < a n := by
  have ht := Nat.lt_base_pow_length_digits (m:=2^n) (by decide : 1 < 3)
  have hi : i < (Nat.digits 3 (2^n)).length := by
    by_contra! h
    exact ht.not_ge ((Nat.pow_le_pow_right (by decide) h).trans size)
  have e := Nat.getD_digits (2^n) i (b:=3) (by decide)
  rw [bad,List.getD_eq_getElem _ _ hi] at e
  apply List.count_pos_iff.mpr
  exact e ▸ List.getElem_mem (l:=Nat.digits 3 (2^n)) hi

private theorem enough {n i : ℕ} (hi : i < 57) (hn : 120 ≤ n) : 3^i ≤ 2^n :=
  (Nat.pow_le_pow_right (by decide : 0 < 3) hi.le).trans
    ((by decide : 3^57 ≤ 2^120).trans (Nat.pow_le_pow_right (by decide) hn))

private theorem first : ∀ n ∈ Finset.Icc 16 119, ∃ i ∈ Finset.range 57,
    3^i ≤ 2^n ∧ 2^n / 3^i % 3 = 0 := by decide +kernel

private theorem back {n r d k : ℕ} (e : n+r=2*3^d*k) (hd : 56 ≤ d)
    (i : ℕ) (hi : i < 57) :
    2^n / 3^i % 3 = ((3^64+1)/2)^r / 3^i % 3 := by
  have unit : 2*((3^64+1)/2) ≡ 1 [MOD 3^(i+1)] :=
    Nat.ModEq.of_dvd (pow_dvd_pow 3 (show i+1 ≤ 64 by omega))
      (show 2*((3^64+1)/2) ≡ 1 [MOD 3^64] by decide)
  have g : 2^(n+r) ≡ 1 [MOD 3^(i+1)] := by
    rw [e]
    exact (period d k).of_dvd (pow_dvd_pow _ (by omega))
  apply at_digit
  have u := (unit.pow r).mul_left (2^n)
  rw [mul_pow,one_pow,mul_one,← mul_assoc,← pow_add] at u
  exact u.symm.trans (by simpa only [one_mul] using g.mul_right (((3^64+1)/2)^r))

private theorem frontSize (d k r : ℕ) (hk : 0 < k) : 3^d ≤ 2^(2*3^d*k+r) := by
  have p := Nat.le_mul_of_pos_right (2*3^d) hk
  exact (Nat.lt_two_pow_self (n:=3^d)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))


/-- Small offsets in either direction. The second base is the inverse of two modulo 3^64. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 2*3^17 →
    (∃ i < 57, 2^r / 3^i % 3 = 0) ∧
    (r ≠ 1 → r ≠ 3 → ∃ i < 57, ((3^64+1)/2)^r / 3^i % 3 = 0)

/-- Arbitrarily large backwards offsets, with an explicit safe depth. -/
def H2 : Prop :=
  ∀ n r d k : ℕ, n+r=2*3^d*k → 2 ≤ r → r ≠ 3 → 2^r ≤ d →
    ∃ i ≤ d, 2^n / 3^i % 3 = 0

/-- Exceptional inverse powers. -/
def H3 : Prop :=
  ∀ n : ℕ, 2*3^17 ≤ n → (2*3^56 ∣ n+1 ∨ 2*3^56 ∣ n+3) → 0 < a n

/-- All other potential exceptions stay far from both ends of each period. -/
def H4 : Prop :=
  ∀ n : ℕ, 2*3^17 ≤ n →
    (∀ d k r : ℕ, 56 ≤ d → 0 < k →
      (n = 2*3^d*k+r → 2*3^17 ≤ r ∧ 3^d ≤ 2^r) ∧
      (n+r = 2*3^d*k → 2*3^17 ≤ r ∧ d < 2^r)) → 0 < a n

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA104320.conjecture := by
  intro small neg special rest n hn
  by_contra miss
  have large : 120 ≤ n := by
    by_contra! h
    obtain ⟨i,_,size,z⟩ := first n (Finset.mem_Icc.mpr ⟨hn,by omega⟩)
    exact miss (exists_digit size z)
  have cut : 2*3^17 ≤ n := by
    by_contra! h
    obtain ⟨i,l,z⟩ := (small n h).1
    exact miss (exists_digit (enough l large) z)
  have ne := mt (special n cut) miss
  apply miss
  apply rest n cut
  intro d k r hd hk
  constructor
  · intro eq
    have low (i : ℕ) (u : i ≤ d) : 2^r / 3^i % 3 ≠ 0 := by
      intro bad
      have g : 2^n ≡ 2^r [MOD 3^(d+1)] := by
        rw [eq,pow_add 2 _ r]
        simpa only [one_mul] using (period d k).mul_right (2^r)
      have good := at_digit (i:=i) (g.of_dvd (pow_dvd_pow _ (by omega)))
      have size := (Nat.pow_le_pow_right (by decide : 0 < 3) u).trans (frontSize d k r hk)
      rw [← eq] at size
      exact miss (exists_digit size (good.trans bad))
    constructor
    · by_contra! h
      obtain ⟨i,l,z⟩ := (small r h).1
      exact low i (by omega) z
    · by_contra! h
      exact low d le_rfl (by rw [Nat.div_eq_of_lt h])
  · intro eq
    have ex : r ≠ 1 ∧ r ≠ 3 := by
      have v : 2*3^56 ∣ n+r := by
        rw [eq]
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 hd)) k
      exact ⟨fun a => ne (Or.inl (a ▸ v)),fun a => ne (Or.inr (a ▸ v))⟩
    have br : 2*3^17 ≤ r := by
      by_contra! h
      obtain ⟨i,l,z⟩ := (small r h).2 ex.1 ex.2
      exact miss (exists_digit (enough l large) ((back eq hd i l).trans z))
    refine ⟨br,?_⟩
    by_contra! h
    obtain ⟨i,u,z⟩ := neg n r d k eq (by omega) ex.2 h
    have f : r < d := (Nat.lt_two_pow_self (n:=r)).trans_le h
    have t : d < 3^d := (Nat.lt_two_pow_self (n:=d)).trans_le
      (Nat.pow_le_pow_left (by decide) _)
    have g := Nat.le_mul_of_pos_right (2*3^d) hk
    have size : 3^i ≤ 2^n :=
      (Nat.pow_le_pow_right (by decide : 0 < 3) u).trans
        ((Nat.lt_two_pow_self (n:=3^d)).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    exact miss (exists_digit size z)

end OMA.R_OeisA104320_conjecture_R2
