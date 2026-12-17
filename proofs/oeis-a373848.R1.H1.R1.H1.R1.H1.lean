import OMAReductions.R_oeis_a373848_R1_H1_R1_H1_R1
import Mathlib
/-! An obstruction at every positive primorial digit and an exact
branch search with a bound on the running prime product. -/
namespace PrimorialSearch
open OMA.S_oeis_a373848

def testResidue (p n : ℕ) : Bool :=
  (List.range p).any fun t => (t != 0 && (t*t+n)%p == 0)

def valid (p n : ℕ) := testResidue p (n%p)

def leaf (n m : ℕ) : Bool :=
  let d := m*m-4*n
  35 ≤ n && n%4 == 1 && 5*m ≤ n+25 && 4*n ≤ m*m && d.sqrt*d.sqrt == d

def search (C : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], n, _, m => leaf n m
  | p :: ps, n, P, m =>
    (List.range (min p (Nat.log p (C/m)+1))).any fun t =>
      let N := n+P*t
      ((t==0) || valid p N) && search C ps N (P*p) (m*p^t)

def Ordered : ℕ → List ℕ → Prop
  | _, [] => True
  | i, p::ps => Nat.nth Nat.Prime i=p ∧ Ordered (i+1) ps

theorem digit {a b p v w : ℕ} (ha : a.Prime) (hb : b.Prime) (ab : a < b)
    (hp : p.Prime) (dv : p ∣ a+b) (prod : a*b = v+p*w) : valid p v = true := by
  have ne : a%p ≠ 0 := by
    intro e
    have d := Nat.dvd_of_mod_eq_zero e
    have f := (Nat.dvd_add_iff_right d).mpr dv
    have h := (Nat.prime_dvd_prime_iff_eq hp ha).mp d
    have g := (Nat.prime_dvd_prime_iff_eq hp hb).mp f
    omega
  have h : (a*a+a*b)%p=0 := by
    rw [← mul_add]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right dv _)
  rw [prod,← add_assoc, Nat.add_mul_mod_self_left] at h
  apply List.any_eq_true.mpr
  refine ⟨a%p,List.mem_range.mpr (Nat.mod_lt _ hp.pos),?_⟩
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  exact ⟨ne,by rw [Nat.add_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod, h]⟩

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

theorem sound {a b C : ℕ} (ha : a.Prime) (hb : b.Prime) (ab : a < b)
    (low : 5 ≤ a) (par : a*b%4=1) (le : a+b ≤ C)
    (ps : List ℕ) (i n u P m : ℕ) (ord : Ordered i ps)
    (lim : n < ps.prod) (e : a*b=u+P*n) (f : a+b=m*go n i) (pos : 0 < m) :
    search C ps u P m = true := by
  induction ps generalizing i n u P m with
  | nil =>
    simp at lim
    subst n
    simp [go] at e f
    subst u m
    have sev : 7 ≤ b := by
      by_contra! h
      interval_cases b <;> omega
    have h35 : 35 ≤ a*b := Nat.mul_le_mul low sev
    have eq : (a+b)*(a+b) = 4*(a*b)+(b-a)*(b-a) := by
      obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le ab.le
      rw [h,Nat.add_sub_cancel_left]
      ring
    have d : (a+b)*(a+b)-4*(a*b)=(b-a)*(b-a) := by omega
    have ge : 4*(a*b) ≤ (a+b)*(a+b) := by omega
    simp only [search,leaf, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨⟨⟨⟨h35,par⟩,bound low ab⟩,ge⟩,by rw [d,Nat.sqrt_eq]⟩
  | cons p ps ih =>
    rw [Ordered] at ord
    have hp : p.Prime := ord.1 ▸ Nat.prime_nth_prime i
    rw [unfold_go p n i ord.1, ← mul_assoc] at f
    rw [List.prod_cons] at lim
    have pow_le : p^(n%p) ≤ C/m := by
      rw [Nat.le_div_iff_mul_le pos,mul_comm]
      have h : 0 < go (n/p) (i+1) := Nat.pos_of_mul_pos_left
        (show 0 < m*p^(n%p)*go (n/p) (i+1) by rw [←f]; omega)
      exact (Nat.le_mul_of_pos_right _ h).trans (f ▸ le)
    have split : a*b = (u+P*(n%p))+(P*p)*(n/p) := by
      rw [e,add_assoc,mul_assoc P p,← mul_add,Nat.mod_add_div]
    rw [search]
    apply List.any_eq_true.mpr
    refine ⟨n%p,List.mem_range.mpr (lt_min (Nat.mod_lt _ hp.pos)
      (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt pow_le))),?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine ⟨?_,ih _ _ _ _ _ ord.2 (Nat.div_lt_of_lt_mul lim) split f
      (Nat.mul_pos pos (pow_pos hp.pos _))⟩
    by_cases zero : n%p=0
    · exact Or.inl zero
    have dv : p ∣ a+b := by
      rw [f]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p zero) _) _
    exact Or.inr (digit ha hb ab hp dv (w:=P*(n/p)) (by rw [split]; ring))

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8192 in
theorem empty : search 40112098030 [2,3,5,7,11,13,17,19,23,29,31] 0 1 1 = false := by decide +kernel

theorem init (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (h : 5 ≤ a) (ab : a < b)
    (lt : a*b < 200560490130) : pbe (a*b) ≠ a+b := by
  intro eq
  have ord : Ordered 0 [2,3,5,7,11,13,17,19,23,29,31] := by
    simp only [Ordered, Nat.reduceAdd, and_true]
    refine ⟨(show Nat.nth Nat.Prime 0 = 2 from (by rw [show 0=Nat.count Nat.Prime 2 by decide +kernel]; exact Nat.nth_count (by decide : Nat.Prime 2))),
      (show Nat.nth Nat.Prime 1 = 3 from (by rw [show 1=Nat.count Nat.Prime 3 by decide +kernel]; exact Nat.nth_count (by decide : Nat.Prime 3))),
      (show Nat.nth Nat.Prime 2 = 5 from (by rw [show 2=Nat.count Nat.Prime 5 by decide +kernel]; exact Nat.nth_count (by decide : Nat.Prime 5))),
      (show Nat.nth Nat.Prime 3 = 7 from (by rw [show 3=Nat.count Nat.Prime 7 by decide +kernel]; exact Nat.nth_count (by decide : Nat.Prime 7))),
      (show Nat.nth Nat.Prime 4 = 11 from (by rw [show 4=Nat.count Nat.Prime 11 by decide +kernel]; exact Nat.nth_count (by decide : Nat.Prime 11))),
      (show Nat.nth Nat.Prime 5 = 13 from (by rw [show 5=Nat.count Nat.Prime 13 by decide +kernel]; exact Nat.nth_count (by decide : Nat.Prime 13))),
      (show Nat.nth Nat.Prime 6 = 17 from (by rw [show 6=Nat.count Nat.Prime 17 by decide +kernel]; exact Nat.nth_count (by decide : Nat.Prime 17))),
      (show Nat.nth Nat.Prime 7 = 19 from (by rw [show 7=Nat.count Nat.Prime 19 by decide +kernel]; exact Nat.nth_count (by decide : Nat.Prime 19))),
      (show Nat.nth Nat.Prime 8 = 23 from (by rw [show 8=Nat.count Nat.Prime 23 by decide +kernel]; exact Nat.nth_count (by decide : Nat.Prime 23))),
      (show Nat.nth Nat.Prime 9 = 29 from (by rw [show 9=Nat.count Nat.Prime 29 by decide +kernel]; exact Nat.nth_count (by decide : Nat.Prime 29))),
      (show Nat.nth Nat.Prime 10 = 31 from (by rw [show 10=Nat.count Nat.Prime 31 by decide +kernel]; exact Nat.nth_count (by decide : Nat.Prime 31)))⟩
  have hc : a+b ≤ 40112098030 := by have := bound h ab;omega
  have hl : a*b < ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).prod := by
    rw [show ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ).prod=200560490130 by decide];exact lt
  have v := sound ha hb ab h (odd_product ha hb h ab eq) hc _ 0 (a*b) 0 1 1 ord hl
    (by simp) (by simpa [pbe] using eq.symm) (by decide)
  rw [empty] at v
  contradiction

end PrimorialSearch

theorem OMA.solution : OMA.R_oeis_a373848_R1_H1_R1_H1_R1.H1 := PrimorialSearch.init
