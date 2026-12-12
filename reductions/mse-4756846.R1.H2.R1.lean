import OMAReductions.R_mse_4756846_R1
import Mathlib

/-! Local sieve for the Fibonacci quotient. With p = 2m+1 prime,
the ramified obstruction is a zero of F(n+2) modulo p. Away from this
case a divisor q must carry a nontrivial pth root of unity, so is
1 modulo 2p. The cutoff F(n+1)^m loses no prime values for m at least 2.

There is no fixed finite congruence obstruction. For any positive modulus,
one arithmetic progression makes the quotient 1 simultaneously for all
odd exponents. What remains is the growing cutoff and the explicit
index-three certificate for p = 83. -/

namespace OMA.R_mse_4756846_R1_H2_R1
open Finset

theorem divides (a b p q : ℕ) (hb : 1 < b) (cop : a.Coprime b)
    (hp : p.Prime) (odd : Odd p) (hq : q.Prime) :
    q ∣ (a^p + b^p) / (a+b) ↔
      (q = p ∧ q ∣ a+b) ∨ (2*p ∣ q-1 ∧ ¬ q ∣ a+b ∧ q ∣ a^p+b^p) := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : Fact p.Prime := ⟨hp⟩
  let Q := (a^p+b^p)/(a+b)
  have e : Q * (a+b) = a^p+b^p := Nat.div_mul_cancel (odd.nat_add_dvd_pow_add_pow a b)
  have cannot (ha : q ∣ a) (hb : q ∣ b) : False := by
    have d := Nat.dvd_gcd ha hb
    rw [cop.gcd_eq_one] at d
    exact hq.not_dvd_one d
  by_cases ram : q ∣ a+b
  · have zb : (b : ZMod q) ≠ 0 := by
      intro h
      have db := (ZMod.natCast_eq_zero_iff b q).mp h
      exact cannot ((Nat.dvd_add_iff_left db).mpr ram) db
    have formula : (Q : ℤ) =
        ∑ i ∈ range p, (a : ℤ)^i * (-(b : ℤ))^(p-1-i) := by
      apply mul_right_cancel₀ (show (a : ℤ) - (-(b : ℤ)) ≠ 0 by omega)
      rw [geom_sum₂_mul,odd.neg_pow,sub_neg_eq_add,sub_neg_eq_add]
      exact_mod_cast e
    have eq : (Q : ZMod q) = (p : ZMod q) * (-(b : ZMod q))^(p-1) := by
      have hh := congrArg (fun z : ℤ => (z : ZMod q)) formula
      push_cast at hh
      have sum : (a : ZMod q) + b = 0 := by
        simpa using (ZMod.natCast_eq_zero_iff _ _).mpr ram
      rw [eq_neg_of_add_eq_zero_left sum,geom_sum₂_self] at hh
      exact hh
    have iff : q ∣ Q ↔ q = p := by
      rw [← ZMod.natCast_eq_zero_iff,eq,mul_eq_zero,
        or_iff_left (pow_ne_zero _ (neg_ne_zero.mpr zb)),ZMod.natCast_eq_zero_iff]
      exact Nat.prime_dvd_prime_iff_eq hq hp
    simpa [Q,ram] using iff
  · have quot : q ∣ Q ↔ q ∣ a^p+b^p := by
      rw [← e,hq.dvd_mul,or_iff_left ram]
    simp only [ram,not_false_eq_true,and_false,true_and,false_or]
    change q ∣ Q ↔ _
    rw [quot]
    refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
    have zb : (b : ZMod q) ≠ 0 := by
      intro gz
      have db := (ZMod.natCast_eq_zero_iff b q).mp gz
      exact cannot (hq.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (dvd_pow db hp.ne_zero)).mpr h)) db
    let x := (a : ZMod q) / (-(b : ZMod q))
    have xp : x^p = 1 := by
      have hsum : (a : ZMod q)^p + (b : ZMod q)^p = 0 := by
        simpa using (ZMod.natCast_eq_zero_iff _ _).mpr h
      unfold x
      rw [div_pow,odd.neg_pow,eq_neg_of_add_eq_zero_left hsum,div_self (neg_ne_zero.mpr (pow_ne_zero _ zb))]
    have x1 : x ≠ 1 := by
      intro he
      have ha := (div_eq_one_iff_eq (neg_ne_zero.mpr zb)).mp he
      apply ram
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,ha,neg_add_cancel]
    have x0 : x ≠ 0 := by
      intro hz
      rw [hz,zero_pow hp.ne_zero] at xp
      exact zero_ne_one xp
    have div : p ∣ q-1 := by
      rw [← orderOf_eq_prime xp x1, orderOf_dvd_iff_pow_eq_one]
      exact ZMod.pow_card_sub_one_eq_one x0
    have q2 : q ≠ 2 := by
      intro eq
      rw [eq] at div
      exact hp.not_dvd_one div
    exact (Nat.coprime_two_left.mpr odd).mul_dvd_of_dvd_of_dvd
      (even_iff_two_dvd.mp (hq.even_sub_one q2)) div

theorem sieve (a b m : ℕ) (ha : 0 < a) (hab : a < b) (cop : a.Coprime b)
    (hm : 2 ≤ m) (hp : (2*m+1).Prime) :
    ((a^(2*m+1)+b^(2*m+1))/(a+b)).Prime ↔
      ¬ (2*m+1) ∣ a+b ∧
      ∀ q : ℕ, q.Prime → 2*(2*m+1) ∣ q-1 → q ≤ b^m → ¬ q ∣ a+b →
        ¬ q ∣ a^(2*m+1)+b^(2*m+1) := by
  let Q := (a^(2*m+1)+b^(2*m+1))/(a+b)
  have odd : Odd (2*m+1) := ⟨m,rfl⟩
  have eq : Q * (a+b) = a^(2*m+1)+b^(2*m+1) :=
    Nat.div_mul_cancel (odd.nat_add_dvd_pow_add_pow a b)
  have hb : 1 < b := by omega
  have lo : b^m < Q := by
    have hh : 2 ≤ b^m := le_trans hb (Nat.le_self_pow (by omega) _)
    have h : b^m*(a+b) < b^(2*m+1) := by
      rw [two_mul,pow_succ,pow_add,mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
    exact lt_of_mul_lt_mul_right (h.trans_le ((Nat.le_add_left _ _).trans eq.ge)) (by omega)
  have up : Q ≤ (b^m)^2 := by
    have h : a^(2*m) ≤ b^(2*m) := Nat.pow_le_pow_left hab.le _
    apply le_of_mul_le_mul_right _ (show 0 < a+b by omega)
    rw [eq,pow_succ a (2*m),pow_succ b (2*m),pow_two,← pow_add,← two_mul,mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right a h) _
  have big : 2*m+1 < Q := by
    have h : 2*m+1 ≤ 2^m + 1 := by
      have exp (l : ℕ) : 2*l ≤ 2^l := by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [pow_succ]
          by_cases h : l = 0
          · subst l; decide
          omega
      exact Nat.add_le_add_right (exp m) _
    have hl := Nat.pow_le_pow_left (show 2 ≤ b by omega) m
    by_cases eqb : b = 2
    · subst b
      have ea : a = 1 := by omega
      subst a
      rw [one_pow,two_mul,pow_succ,pow_add] at eq
      have h4 : 4 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2 ≤ m)
      nlinarith
    · have hlt := Nat.pow_lt_pow_left (show 2 < b by omega) (by omega : m ≠ 0)
      omega
  change Q.Prime ↔ _
  constructor
  · intro prime
    constructor
    · intro hd
      have div : 2*m+1 ∣ Q := (divides a b _ _ hb cop hp odd hp).mpr (Or.inl ⟨rfl,hd⟩)
      exact (ne_of_lt big) ((Nat.prime_dvd_prime_iff_eq hp prime).mp div)
    · intro q hq hmod hqle denom num
      have div : q ∣ Q := (divides a b _ q hb cop hp odd hq).mpr (Or.inr ⟨hmod,denom,num⟩)
      exact (ne_of_lt (hqle.trans_lt lo)) ((Nat.prime_dvd_prime_iff_eq hq prime).mp div)
  · rintro ⟨notp,h⟩
    by_contra comp
    have mp := Nat.minFac_prime (show Q ≠ 1 by omega)
    have sq := Nat.minFac_sq_le_self (show 0 < Q by omega) comp
    have le : Q.minFac ≤ b^m := by
      by_contra! h
      exact (not_lt_of_ge (sq.trans up)) (Nat.pow_lt_pow_left h (by decide))
    rcases (divides a b _ _ hb cop hp odd mp).mp (Nat.minFac_dvd Q) with ⟨e,d⟩|⟨t,d,l⟩
    · exact notp (e ▸ d)
    · exact h _ mp t le d l

theorem returns (M : ℕ) (hm : 0 < M) :
    ∃ d : ℕ, 0 < d ∧ ∀ t : ℕ, (Nat.fib (d*t) : ZMod M) = 0 ∧
      (Nat.fib (d*t+1) : ZMod M) = 1 := by
  let _ : NeZero M := ⟨hm.ne'⟩
  let f (i : ℕ) := ((Nat.fib i : ZMod M),(Nat.fib (i+1) : ZMod M))
  have step (i : ℕ) : f (i+1) = ((f i).2,(f i).1+(f i).2) := by
    simp [f,Nat.fib_add_two]
  obtain ⟨a,b,ab,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have coll : ∃ a d : ℕ, 0 < d ∧ f a = f (a+d) := by
    rcases lt_or_gt_of_ne ab with h|h
    · exact ⟨a,b-a,by omega,by rwa [Nat.add_sub_of_le h.le]⟩
    · exact ⟨b,a-b,by omega,by rw [Nat.add_sub_of_le h.le,e]⟩
  obtain ⟨i,d,hd,hi⟩ := coll
  have back (j : ℕ) (hj : f j = f (j+d)) : f 0 = f d := by
    induction j with
    | zero => simpa using hj
    | succ j ih =>
      apply ih
      rw [show j+1+d=j+d+1 by omega,step,step (j+d)] at hj
      obtain ⟨h1,h2⟩ := Prod.mk.inj hj
      rw [h1] at h2
      exact Prod.ext (add_right_cancel h2) h1
  have per (j : ℕ) : f j = f (d+j) := by
    induction j with
    | zero => simpa using back i hi
    | succ j ih => rw [← Nat.add_assoc,step,step (d+j),ih]
  have ret (t : ℕ) : f (d*t) = f 0 := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ,Nat.add_comm,← per,ih]
  refine ⟨d,hd,fun t => ?_⟩
  simpa [f] using ret t

theorem finiteAvoidance (M : ℕ) (hm : 0 < M) :
    ∃ d : ℕ, 0 < d ∧ ∀ t p : ℕ, Odd p →
      ((Nat.fib (d*t)^p + Nat.fib (d*t+1)^p) /
        (Nat.fib (d*t) + Nat.fib (d*t+1))) ≡ 1 [MOD M] := by
  obtain ⟨d,hd,h⟩ := returns M hm
  refine ⟨d,hd,?_⟩
  intro t p odd
  let a := Nat.fib (d*t)
  let b := Nat.fib (d*t+1)
  let Q := (a^p+b^p)/(a+b)
  have he : Q * (a+b) = a^p+b^p := Nat.div_mul_cancel (odd.nat_add_dvd_pow_add_pow a b)
  have hz : (Q : ZMod M)*((a : ZMod M)+b) = (a : ZMod M)^p+(b : ZMod M)^p := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow] using congrArg (fun z : ℕ => (z : ZMod M)) he
  have ax : (a : ZMod M) = 0 := (h t).1
  have bx : (b : ZMod M) = 1 := (h t).2
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  change (Q : ZMod M) = ((1 : ℕ) : ZMod M)
  have nz : p ≠ 0 := by obtain ⟨i,hi⟩ := odd; omega
  simpa [ax,bx,zero_pow nz] using hz

def H1 : Prop :=
  ((Nat.fib 3 ^ 83 + Nat.fib 4 ^ 83) / (Nat.fib 3 + Nat.fib 4)).Prime

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → (2*m+1).Prime → 2*m+1 ≠ 83 → ¬ ((2^(2*m+1)+1)/3).Prime →
    ∃ n : ℕ, 2 < n ∧ ¬ (2*m+1) ∣ Nat.fib (n+2) ∧
      ∀ q : ℕ, q.Prime → 2*(2*m+1) ∣ q-1 → q ≤ Nat.fib (n+1)^m →
        ¬ q ∣ Nat.fib (n+2) → ¬ q ∣ Nat.fib n^(2*m+1)+Nat.fib (n+1)^(2*m+1)

theorem main : H1 → H2 → OMA.R_mse_4756846_R1.H2 := by
  intro small large m hm hp base
  by_cases h : 2*m+1 = 83
  · exact ⟨3,by decide,by rw [h]; exact small⟩
  have hm' : 2 ≤ m := by
    by_contra! h
    have e : m = 1 := by omega
    subst m
    exact base (by norm_num)
  obtain ⟨n,hn,dp,other⟩ := large m hm' hp h base
  rw [Nat.fib_add_two] at dp other
  exact ⟨n,by omega,(sieve _ _ m (Nat.fib_pos.mpr (by omega))
    (Nat.fib_lt_fib_succ (by omega)) (Nat.fib_coprime_fib_succ n) hm' hp).mpr ⟨dp,other⟩⟩

end OMA.R_mse_4756846_R1_H2_R1

