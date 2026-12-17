import OMAReductions.R_oeis_a373848_R1_H1_R1

/-! A finite digit search below the primorial through 31 and a discriminant
test for the tail. The second condition is sufficient and deliberately
stronger: the reconstructed roots need not be prime. A positive digit
at any radix r already forces a nonzero negative square modulo r.
-/
namespace OMA.R_oeis_a373848_R1_H1_R1_H1_R1
open OMA.S_oeis_a373848

def H1 : Prop :=
  ∀ a b : ℕ, a.Prime → b.Prime → 5 ≤ a → a < b → a*b < 200560490130 →
    pbe (a*b) ≠ a+b

def H2 : Prop :=
  ∀ n : ℕ, 200560490130 ≤ n → n%4 = 1 → n%3 ≠ 0 →
    5*pbe n ≤ n+25 → 4*n < pbe n * pbe n →
    (∀ r : ℕ, r.Prime → r ∣ pbe n →
      ∃ t : ℕ, 0 < t ∧ t < r ∧ (t*t+n)%r = 0) →
    ¬ IsSquare (pbe n * pbe n - 4*n)

lemma unfold_go (p n i : ℕ) (e : Nat.nth Nat.Prime i=p) :
    go n i = p^(n%p)*go (n/p) (i+1) := by
  cases n with
  | zero => simp [go]
  | succ n => rw [go,e]

theorem bound {a b : ℕ} (h : 5 ≤ a) (ab : a < b) :
    5*(a+b) ≤ a*b+25 := by nlinarith [Nat.mul_le_mul h (h.trans ab.le)]

private theorem odd_go (n i : ℕ) (hi : 0 < i) : Odd (go n i) := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    cases n with
    | zero => simp [go]
    | succ n =>
      have hp := Nat.prime_nth_prime i
      have := Nat.add_two_le_nth_prime i
      rw [go]
      exact ((hp.odd_of_ne_two (by omega)).pow).mul
        (ih _ (Nat.div_lt_self (by omega) hp.one_lt) _ (by omega))

theorem odd_product {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (h : 5 ≤ a)
    (ab : a < b) (he : pbe (a*b)=a+b) : a*b%4=1 := by
  have oa := Nat.odd_iff.mp (ha.odd_of_ne_two (by omega))
  have ob := Nat.odd_iff.mp (hb.odd_of_ne_two (by omega))
  rw [pbe,unfold_go 2 _ 0 Nat.nth_prime_zero_eq_two] at he
  rw [Nat.mul_mod a b 2,oa,ob] at he
  norm_num at he
  have odd := odd_go (a*b/2) 1 (by decide)
  rw [Nat.odd_iff] at odd
  rw [Nat.mul_mod a b 4]
  have aa : a%4=1 ∨ a%4=3 := by omega
  have bb : b%4=1 ∨ b%4=3 := by omega
  rcases aa with u|u <;> rcases bb with v|v <;> rw [u,v] <;> first | decide | omega

theorem main : H1 → H2 → OMA.R_oeis_a373848_R1_H1_R1.H1 := by
  intro initial tail a b ha hb h ab fixed
  rcases lt_or_ge (a*b) 200560490130 with small|large
  · exact initial a b ha hb h ab small fixed
  have n3 : a*b%3 ≠ 0 := by
    intro e
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero e) with l|r
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ha).mp l
      omega
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hb).mp r
      omega
  have sq : (a+b)*(a+b) = 4*(a*b)+(b-a)*(b-a) := by
    obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le ab.le
    rw [h,Nat.add_sub_cancel_left]
    ring
  have pos := Nat.mul_pos (Nat.sub_pos_of_lt ab) (Nat.sub_pos_of_lt ab)
  have no := tail (a*b) large (odd_product ha hb h ab fixed) n3
  rw [fixed] at no
  apply no (bound h ab) (by omega)
  · intro r hr dv
    have ne : a%r ≠ 0 := by
      intro e
      have l := Nat.dvd_of_mod_eq_zero e
      have v := (Nat.dvd_add_iff_right l).mpr dv
      have w := (Nat.prime_dvd_prime_iff_eq hr ha).mp l
      have z := (Nat.prime_dvd_prime_iff_eq hr hb).mp v
      omega
    refine ⟨a%r, Nat.pos_of_ne_zero ne,Nat.mod_lt _ hr.pos,?_⟩
    rw [Nat.add_mod, ← Nat.mul_mod, ← Nat.add_mod, ← mul_add]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right dv _)
  · exact ⟨b-a,by omega⟩

end OMA.R_oeis_a373848_R1_H1_R1_H1_R1
