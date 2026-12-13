import OMAReductions.R_OeisA104320_conjecture_R2

/-! Locate a zero of inverse powers by computing the exact two-adic order
of 3 raised to a power of two, minus one. -/
namespace SignedTree

theorem per (d : ℕ) : 4^(3^d) ≡ 1 [MOD 3^(d+1)] := by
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

theorem at_digit {x a i : ℕ} (e : x ≡ a [MOD 3^(i+1)]) :
    x / 3^i % 3 = a / 3^i % 3 := by
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self a,← pow_succ]
  exact congrArg (fun z => z / 3^i) (show x % 3^(i+1)=a % 3^(i+1) from e)

private theorem period (d k : ℕ) : 2^(2*3^d*k) ≡ 1 [MOD 3^(d+1)] := by
  rw [pow_mul 2 _ k,pow_mul 2 2,show 2^2=4 by decide]
  simpa only [one_pow] using (per d).pow k


theorem doubling (a : ℕ) (ha : 3 ≤ a) :
    ∃ k : ℕ, 3^(2^(a-2)) = 1+2^a*(2*k+1) := by
  induction a,ha using Nat.le_induction with
  | base => exact ⟨0,by decide⟩
  | succ a h ih =>
    obtain ⟨k,e⟩ := ih
    refine ⟨k+2^(a-2)*(2*k+1)^2,?_⟩
    rw [show a+1-2=a-2+1 by omega,pow_succ 2 (a-2),pow_mul 3,e,
      pow_succ 2 a,show 2^a=2^(a-2)*4 by
        calc
          2^a = 2^(a-2+2) := by rw [Nat.sub_add_cancel (by omega : 2 ≤ a)]
          _ = 2^(a-2)*4 := by rw [pow_add]; rfl]
    ring

theorem inverse_witness (r : ℕ) (hr : 2 ≤ r) (ne : r ≠ 3) :
    ∃ i u : ℕ, 0 < i ∧ i ≤ 2^r ∧ u < 2^r ∧ 3 ∣ u ∧ 2^r ∣ 1+3^i*u := by
  by_cases two : r=2
  · subst r
    exact ⟨2,3,by decide⟩
  let a := 2*(r/2)
  have ap : 4 ≤ a := by unfold a; omega
  have ar : a ≤ r := by unfold a; omega
  have ra : r ≤ a+1 := by unfold a; omega
  obtain ⟨k,e⟩ := doubling a (by omega)
  let u := 2^a-1
  have powpos : 0 < 2^a := by positivity
  have up : u+1=2^a := by unfold u; omega
  have dv : 3 ∣ u := by
    have m := (show 2^2 ≡ 1 [MOD 3] by decide).pow (r/2)
    rw [← pow_mul,one_pow] at m
    exact (Nat.modEq_iff_dvd' powpos).mp m.symm
  have odd : 2 ∣ 1+u*(2*k+1) := by
    have w : 2 ∣ 2^a := dvd_pow (dvd_refl _) (by omega)
    rw [← up] at w
    have y : 1+u*(2*k+1)=u+1+2*(u*k) := by ring
    rw [y]
    exact dvd_add w (dvd_mul_right _ _)
  refine ⟨2^(a-2),u,by positivity,Nat.pow_le_pow_right (by decide) (by omega),
    lt_of_lt_of_le (by unfold u; omega : u < 2^a) (Nat.pow_le_pow_right (by decide) ar),dv,?_⟩
  have form : 1+3^(2^(a-2))*u=2^a*(1+u*(2*k+1)) := by
    rw [e]
    nlinarith
  rw [form]
  exact (pow_dvd_pow 2 ra).trans (by rw [pow_succ]; exact Nat.mul_dvd_mul (dvd_refl _) odd)

theorem backward : ∀ n r d k : ℕ, n+r=2*3^d*k → 2 ≤ r → r ≠ 3 → 2^r ≤ d →
    ∃ i ≤ d, 2^n / 3^i % 3 = 0 := by
  intro n r d k e hr ne bound
  obtain ⟨i,u,ip,il,ul,div,dv⟩ := inverse_witness r hr ne
  obtain ⟨z,eq⟩ := dv
  have ipow : 1 < 3^i := one_lt_pow₀ (by decide) ip.ne'
  have small : z < 3^i := by
    by_contra! h
    have a := Nat.mul_le_mul_right (3^i) (show u+1 ≤ 2^r from ul)
    have b := Nat.mul_le_mul_left (2^r) h
    nlinarith
  have cong : 2^n ≡ z [MOD 3^(i+1)] := by
    apply Nat.ModEq.cancel_left_of_coprime
      (((show Nat.Coprime 3 2 by decide).pow_left (i+1)).pow_right r).gcd_eq_one
    rw [← pow_add,add_comm r n,e,← eq]
    have right : 1 ≡ 1+3^i*u [MOD 3^(i+1)] := by
      apply (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
      rw [Nat.add_sub_cancel_left,pow_succ]
      exact Nat.mul_dvd_mul (dvd_refl _) div
    exact ((period d k).of_dvd (pow_dvd_pow _ (by omega))).trans right
  refine ⟨i,by omega,?_⟩
  rw [at_digit cong,Nat.div_eq_of_lt small]

end SignedTree

theorem OMA.solution : OMA.R_OeisA104320_conjecture_R2.H2 := by
  exact SignedTree.backward

