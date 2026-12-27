import OMAReductions.R_OeisA80101_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-! Local isolation certificates for higher prime powers in (100000,10^9].
Each row supplies two certified primes and upper and lower bounds on
integer roots for every exponent 2 through 29. No interval needs a
claim that the two primes are consecutive.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383235
-- Credit: @Antamansid, Lucas certificate lemmas.
-/

namespace PowerWindows

private def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, e => (residue p a d (e/2) ^ 2 * a^(e%2)) % p

private lemma residue_spec (p a d e : ℕ) (he : e < 2^d) :
    (residue p a d e : ZMod p) = (a : ZMod p)^e := by
  induction d generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [residue, this]
  | succ d ih =>
    rw [pow_succ] at he
    rw [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr he),
      ← pow_mul, ← pow_add, Nat.mul_comm (e/2), Nat.add_comm, Nat.mod_add_div]

private lemma listed (l : List ℕ) (hl : ∀ r ∈ l, Nat.Prime r)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | cons r rs ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h|h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hl r (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun t ht => hl t (by simp [ht])) h))

private lemma cert (p a d : ℕ) (l : List ℕ)
    (hl : ∀ r ∈ l, Nat.Prime r)
    (ok : 1 < p ∧ p < 2^d ∧ p-1 = l.prod ∧ residue p a d (p-1) = 1 ∧
      l.all (fun r => decide (residue p a d ((p-1)/r) % p ≠ 1)) = true) :
    Nat.Prime p := by
  obtain ⟨hp,hd,fac,ha,tests⟩ := ok
  apply lucas_primality p (a : ZMod p)
  · rw [← residue_spec p a d _ (by omega : p-1 < 2^d),ha,Nat.cast_one]
  intro q hq hdiv eq
  have mem := listed l hl hq (fac ▸ hdiv)
  have no := of_decide_eq_true (List.all_eq_true.mp tests q mem)
  have he : (p-1)/q < 2^d := (Nat.div_le_self _ _).trans_lt (by omega)
  rw [← residue_spec _ _ d _ he, ← Nat.cast_one (R := ZMod p)] at eq
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
  exact no (Eq.trans h (Nat.mod_eq_of_lt hp))


private def PrList (l : List ℕ) := ∀ p ∈ l, Nat.Prime p

private lemma empty : PrList [] := by simp [PrList]

private lemma cons {p : ℕ} {l : List ℕ} (h : Nat.Prime p) (t : PrList l) : PrList (p::l) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hm
  · exact h
  · exact t q hm

private def Good (x : ℕ) : Prop :=
  ∃ l r : ℕ, l.Prime ∧ r.Prime ∧ l < x ∧ x < r ∧
    ∀ y : ℕ, IsPrimePow y → ¬ y.Prime → l < y → y < r → y = x

private lemma verify {l r : ℕ} (x : ℕ) (hl : Nat.Prime l) (hr : Nat.Prime r)
    (bounds : List ℕ)
    (ok : l < x ∧ x < r ∧ r ≤ 2^30 ∧
      ∀ i : Fin 28, let a := bounds[i.val]?.getD 0
                    let d := i.val+2
                    a^d ≤ l ∧
                      (r ≤ (a+1)^d ∨ ((a+1)^d = x ∧ r ≤ (a+2)^d))) :
    Good x := by
  obtain ⟨le,lt,small,test⟩ := ok
  refine ⟨l,r,hl,hr,le,lt,?_⟩
  intro y py np low high
  obtain ⟨b,d,hb,hd,rfl⟩ := (isPrimePow_nat_iff y).mp py
  have two : 2 ≤ d := by
    have ne : d ≠ 1 := by rintro rfl; simp [hb] at np
    omega
  have stop : d < 30 := by
    by_contra! h
    exact high.not_ge (small.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.pow_le_pow_left hb.two_le d)))
  obtain ⟨i,hi,rfl⟩ : ∃ i : ℕ, i < 28 ∧ d = i+2 := ⟨d-2,by omega,by omega⟩
  let a := bounds[i]?.getD 0
  have row : a^(i+2) ≤ l ∧
      (r ≤ (a+1)^(i+2) ∨ ((a+1)^(i+2) = x ∧ r ≤ (a+2)^(i+2))) :=
    test ⟨i,hi⟩
  have ab : a < b := (Nat.pow_lt_pow_iff_left hd.ne').mp (row.1.trans_lt low)
  rcases row.2 with u|⟨eq,u⟩
  · exact (high.not_ge (u.trans (Nat.pow_le_pow_left ab _))).elim
  · have ba : b < a+2 := (Nat.pow_lt_pow_iff_left hd.ne').mp (high.trans_le u)
    rwa [show b = a+1 by omega]

private lemma add {l : List ℕ} {x : ℕ} (h : Good x) (t : ∀ y ∈ l, Good y) :
    ∀ y ∈ x::l, Good y := by
  intro y hy
  exact (List.mem_cons.mp hy).elim (fun e => e.symm ▸ h) (t y)

private lemma nil : ∀ y ∈ ([] : List ℕ), Good y := by simp


private lemma chain {l r : List ℕ} (a : ∀ i ∈ l, Good i) (b : ∀ i ∈ r, Good i) :
    ∀ i ∈ l ++ r, Good i := by
  intro i hi
  exact (List.mem_append.mp hi).elim (a i) (b i)

private lemma complete (L : List ℕ) (rows : ∀ x ∈ L, Good x)
    (test : ∀ b : Fin 1001, b.val.Prime → ∀ e : Fin 30, e.val = 3 →
      100000 < b.val ^ e.val → b.val ^ e.val ≤ 10^9 → b.val ^ e.val ∈ L) :
    OMA.R_OeisA80101_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro p e hp he low high
  have ge : 3 ≤ e := he.ge
  have b : p < 1001 := by
    by_contra! h
    have le := (Nat.pow_le_pow_right hp.pos ge).trans high
    exact (by decide : ¬ (1001:ℕ)^3 ≤ 10^9) ((Nat.pow_le_pow_left h 3).trans le)
  have k : e < 30 := by
    by_contra! h
    have le := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Nat.pow_le_pow_left hp.two_le e)
    exact (by decide : ¬ (2:ℕ)^30 ≤ 10^9) (le.trans high)
  exact rows _ (test ⟨p,b⟩ hp ⟨e,k⟩ he low high)


private lemma p0 : Nat.Prime 2 := by decide +kernel
private lemma p1 : Nat.Prime 3 := by decide +kernel
private lemma p2 : Nat.Prime 5 := by decide +kernel
private lemma p3 : Nat.Prime 7 := by decide +kernel
private lemma p4 : Nat.Prime 11 := by decide +kernel
private lemma p5 : Nat.Prime 13 := by decide +kernel
private lemma p6 : Nat.Prime 17 := by decide +kernel
private lemma p7 : Nat.Prime 19 := by decide +kernel
private lemma p8 : Nat.Prime 23 := by decide +kernel
private lemma p9 : Nat.Prime 29 := by decide +kernel
private lemma p10 : Nat.Prime 31 := by decide +kernel
private lemma p11 : Nat.Prime 37 := by decide +kernel
private lemma p12 : Nat.Prime 41 := by decide +kernel
private lemma p13 : Nat.Prime 43 := by decide +kernel
private lemma p14 : Nat.Prime 47 := by decide +kernel
private lemma p15 : Nat.Prime 53 := by decide +kernel
private lemma p16 : Nat.Prime 59 := by decide +kernel
private lemma p17 : Nat.Prime 61 := by decide +kernel
private lemma p18 : Nat.Prime 67 := by decide +kernel
private lemma p19 : Nat.Prime 71 := by decide +kernel
private lemma p20 : Nat.Prime 73 := by decide +kernel
private lemma p21 : Nat.Prime 79 := by decide +kernel
private lemma p22 : Nat.Prime 83 := by decide +kernel
private lemma p23 : Nat.Prime 89 := by decide +kernel
private lemma p24 : Nat.Prime 97 := by decide +kernel
private lemma p25 : Nat.Prime 101 := 
  cert 101 2 7 _ (cons p0 (cons p0 (cons p2 (cons p2 (empty))))) (by decide +kernel)
private lemma p26 : Nat.Prime 103 := 
  cert 103 5 7 _ (cons p0 (cons p1 (cons p6 (empty)))) (by decide +kernel)
private lemma p27 : Nat.Prime 107 := 
  cert 107 2 7 _ (cons p0 (cons p15 (empty))) (by decide +kernel)
private lemma p28 : Nat.Prime 109 := 
  cert 109 6 7 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (empty)))))) (by decide +kernel)
private lemma p29 : Nat.Prime 113 := 
  cert 113 3 7 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (empty)))))) (by decide +kernel)
private lemma p30 : Nat.Prime 127 := 
  cert 127 3 7 _ (cons p0 (cons p1 (cons p1 (cons p3 (empty))))) (by decide +kernel)
private lemma p31 : Nat.Prime 131 := 
  cert 131 2 8 _ (cons p0 (cons p2 (cons p5 (empty)))) (by decide +kernel)
private lemma p32 : Nat.Prime 137 := 
  cert 137 3 8 _ (cons p0 (cons p0 (cons p0 (cons p6 (empty))))) (by decide +kernel)
private lemma p33 : Nat.Prime 139 := 
  cert 139 2 8 _ (cons p0 (cons p1 (cons p8 (empty)))) (by decide +kernel)
private lemma p34 : Nat.Prime 149 := 
  cert 149 2 8 _ (cons p0 (cons p0 (cons p11 (empty)))) (by decide +kernel)
private lemma p35 : Nat.Prime 151 := 
  cert 151 6 8 _ (cons p0 (cons p1 (cons p2 (cons p2 (empty))))) (by decide +kernel)
private lemma p36 : Nat.Prime 157 := 
  cert 157 5 8 _ (cons p0 (cons p0 (cons p1 (cons p5 (empty))))) (by decide +kernel)
private lemma p37 : Nat.Prime 163 := 
  cert 163 2 8 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (empty)))))) (by decide +kernel)
private lemma p38 : Nat.Prime 167 := 
  cert 167 5 8 _ (cons p0 (cons p22 (empty))) (by decide +kernel)
private lemma p39 : Nat.Prime 179 := 
  cert 179 2 8 _ (cons p0 (cons p23 (empty))) (by decide +kernel)
private lemma p40 : Nat.Prime 181 := 
  cert 181 2 8 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (empty)))))) (by decide +kernel)
private lemma p41 : Nat.Prime 193 := 
  cert 193 5 8 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (empty)))))))) (by decide +kernel)
private lemma p42 : Nat.Prime 197 := 
  cert 197 2 8 _ (cons p0 (cons p0 (cons p3 (cons p3 (empty))))) (by decide +kernel)
private lemma p43 : Nat.Prime 199 := 
  cert 199 3 8 _ (cons p0 (cons p1 (cons p1 (cons p4 (empty))))) (by decide +kernel)
private lemma p44 : Nat.Prime 211 := 
  cert 211 2 8 _ (cons p0 (cons p1 (cons p2 (cons p3 (empty))))) (by decide +kernel)
private lemma p45 : Nat.Prime 223 := 
  cert 223 3 8 _ (cons p0 (cons p1 (cons p11 (empty)))) (by decide +kernel)
private lemma p46 : Nat.Prime 227 := 
  cert 227 2 8 _ (cons p0 (cons p29 (empty))) (by decide +kernel)
private lemma p47 : Nat.Prime 229 := 
  cert 229 6 8 _ (cons p0 (cons p0 (cons p1 (cons p7 (empty))))) (by decide +kernel)
private lemma p48 : Nat.Prime 239 := 
  cert 239 7 8 _ (cons p0 (cons p3 (cons p6 (empty)))) (by decide +kernel)
private lemma p49 : Nat.Prime 241 := 
  cert 241 7 8 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (empty))))))) (by decide +kernel)
private lemma p50 : Nat.Prime 251 := 
  cert 251 6 8 _ (cons p0 (cons p2 (cons p2 (cons p2 (empty))))) (by decide +kernel)
private lemma p51 : Nat.Prime 257 := 
  cert 257 3 9 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (empty))))))))) (by decide +kernel)
private lemma p52 : Nat.Prime 263 := 
  cert 263 5 9 _ (cons p0 (cons p31 (empty))) (by decide +kernel)
private lemma p53 : Nat.Prime 269 := 
  cert 269 2 9 _ (cons p0 (cons p0 (cons p18 (empty)))) (by decide +kernel)
private lemma p54 : Nat.Prime 277 := 
  cert 277 5 9 _ (cons p0 (cons p0 (cons p1 (cons p8 (empty))))) (by decide +kernel)
private lemma p55 : Nat.Prime 281 := 
  cert 281 3 9 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p3 (empty)))))) (by decide +kernel)
private lemma p56 : Nat.Prime 293 := 
  cert 293 2 9 _ (cons p0 (cons p0 (cons p20 (empty)))) (by decide +kernel)
private lemma p57 : Nat.Prime 311 := 
  cert 311 17 9 _ (cons p0 (cons p2 (cons p10 (empty)))) (by decide +kernel)
private lemma p58 : Nat.Prime 313 := 
  cert 313 10 9 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p5 (empty)))))) (by decide +kernel)
private lemma p59 : Nat.Prime 337 := 
  cert 337 10 9 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (empty))))))) (by decide +kernel)
private lemma p60 : Nat.Prime 367 := 
  cert 367 6 9 _ (cons p0 (cons p1 (cons p17 (empty)))) (by decide +kernel)
private lemma p61 : Nat.Prime 373 := 
  cert 373 2 9 _ (cons p0 (cons p0 (cons p1 (cons p10 (empty))))) (by decide +kernel)
private lemma p62 : Nat.Prime 379 := 
  cert 379 2 9 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p3 (empty)))))) (by decide +kernel)
private lemma p63 : Nat.Prime 389 := 
  cert 389 2 9 _ (cons p0 (cons p0 (cons p24 (empty)))) (by decide +kernel)
private lemma p64 : Nat.Prime 397 := 
  cert 397 5 9 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p4 (empty)))))) (by decide +kernel)
private lemma p65 : Nat.Prime 419 := 
  cert 419 2 9 _ (cons p0 (cons p4 (cons p7 (empty)))) (by decide +kernel)
private lemma p66 : Nat.Prime 421 := 
  cert 421 2 9 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p3 (empty)))))) (by decide +kernel)
private lemma p67 : Nat.Prime 449 := 
  cert 449 3 9 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (empty)))))))) (by decide +kernel)
private lemma p68 : Nat.Prime 461 := 
  cert 461 2 9 _ (cons p0 (cons p0 (cons p2 (cons p8 (empty))))) (by decide +kernel)
private lemma p69 : Nat.Prime 479 := 
  cert 479 13 9 _ (cons p0 (cons p48 (empty))) (by decide +kernel)
private lemma p70 : Nat.Prime 503 := 
  cert 503 5 9 _ (cons p0 (cons p50 (empty))) (by decide +kernel)
private lemma p71 : Nat.Prime 509 := 
  cert 509 2 9 _ (cons p0 (cons p0 (cons p30 (empty)))) (by decide +kernel)
private lemma p72 : Nat.Prime 523 := 
  cert 523 2 10 _ (cons p0 (cons p1 (cons p1 (cons p9 (empty))))) (by decide +kernel)
private lemma p73 : Nat.Prime 547 := 
  cert 547 2 10 _ (cons p0 (cons p1 (cons p3 (cons p5 (empty))))) (by decide +kernel)
private lemma p74 : Nat.Prime 571 := 
  cert 571 3 10 _ (cons p0 (cons p1 (cons p2 (cons p7 (empty))))) (by decide +kernel)
private lemma p75 : Nat.Prime 607 := 
  cert 607 3 10 _ (cons p0 (cons p1 (cons p25 (empty)))) (by decide +kernel)
private lemma p76 : Nat.Prime 613 := 
  cert 613 2 10 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p6 (empty)))))) (by decide +kernel)
private lemma p77 : Nat.Prime 617 := 
  cert 617 3 10 _ (cons p0 (cons p0 (cons p0 (cons p3 (cons p4 (empty)))))) (by decide +kernel)
private lemma p78 : Nat.Prime 641 := 
  cert 641 3 10 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (empty))))))))) (by decide +kernel)
private lemma p79 : Nat.Prime 653 := 
  cert 653 2 10 _ (cons p0 (cons p0 (cons p37 (empty)))) (by decide +kernel)
private lemma p80 : Nat.Prime 661 := 
  cert 661 2 10 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p4 (empty)))))) (by decide +kernel)
private lemma p81 : Nat.Prime 677 := 
  cert 677 2 10 _ (cons p0 (cons p0 (cons p5 (cons p5 (empty))))) (by decide +kernel)
private lemma p82 : Nat.Prime 683 := 
  cert 683 5 10 _ (cons p0 (cons p4 (cons p10 (empty)))) (by decide +kernel)
private lemma p83 : Nat.Prime 751 := 
  cert 751 3 10 _ (cons p0 (cons p1 (cons p2 (cons p2 (cons p2 (empty)))))) (by decide +kernel)
private lemma p84 : Nat.Prime 761 := 
  cert 761 6 10 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p7 (empty)))))) (by decide +kernel)
private lemma p85 : Nat.Prime 769 := 
  cert 769 11 10 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (empty)))))))))) (by decide +kernel)
private lemma p86 : Nat.Prime 809 := 
  cert 809 3 10 _ (cons p0 (cons p0 (cons p0 (cons p25 (empty))))) (by decide +kernel)
private lemma p87 : Nat.Prime 811 := 
  cert 811 3 10 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (empty))))))) (by decide +kernel)
private lemma p88 : Nat.Prime 829 := 
  cert 829 2 10 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p8 (empty)))))) (by decide +kernel)
private lemma p89 : Nat.Prime 859 := 
  cert 859 2 10 _ (cons p0 (cons p1 (cons p4 (cons p5 (empty))))) (by decide +kernel)
private lemma p90 : Nat.Prime 941 := 
  cert 941 2 10 _ (cons p0 (cons p0 (cons p2 (cons p14 (empty))))) (by decide +kernel)
private lemma p91 : Nat.Prime 947 := 
  cert 947 2 10 _ (cons p0 (cons p4 (cons p13 (empty)))) (by decide +kernel)
private lemma p92 : Nat.Prime 953 := 
  cert 953 3 10 _ (cons p0 (cons p0 (cons p0 (cons p3 (cons p6 (empty)))))) (by decide +kernel)
private lemma p93 : Nat.Prime 991 := 
  cert 991 6 10 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p4 (empty)))))) (by decide +kernel)
private lemma p94 : Nat.Prime 1013 := 
  cert 1013 3 10 _ (cons p0 (cons p0 (cons p4 (cons p8 (empty))))) (by decide +kernel)
private lemma p95 : Nat.Prime 1061 := 
  cert 1061 2 11 _ (cons p0 (cons p0 (cons p2 (cons p15 (empty))))) (by decide +kernel)
private lemma p96 : Nat.Prime 1063 := 
  cert 1063 3 11 _ (cons p0 (cons p1 (cons p1 (cons p16 (empty))))) (by decide +kernel)
private lemma p97 : Nat.Prime 1259 := 
  cert 1259 2 11 _ (cons p0 (cons p6 (cons p11 (empty)))) (by decide +kernel)
private lemma p98 : Nat.Prime 1297 := 
  cert 1297 10 11 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (empty))))))))) (by decide +kernel)
private lemma p99 : Nat.Prime 1307 := 
  cert 1307 2 11 _ (cons p0 (cons p79 (empty))) (by decide +kernel)
private lemma p100 : Nat.Prime 1321 := 
  cert 1321 13 11 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p4 (empty))))))) (by decide +kernel)
private lemma p101 : Nat.Prime 1433 := 
  cert 1433 3 11 _ (cons p0 (cons p0 (cons p0 (cons p39 (empty))))) (by decide +kernel)
private lemma p102 : Nat.Prime 1523 := 
  cert 1523 2 11 _ (cons p0 (cons p84 (empty))) (by decide +kernel)
private lemma p103 : Nat.Prime 1553 := 
  cert 1553 3 11 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p24 (empty)))))) (by decide +kernel)
private lemma p104 : Nat.Prime 1571 := 
  cert 1571 2 11 _ (cons p0 (cons p2 (cons p36 (empty)))) (by decide +kernel)
private lemma p105 : Nat.Prime 1579 := 
  cert 1579 3 11 _ (cons p0 (cons p1 (cons p52 (empty)))) (by decide +kernel)
private lemma p106 : Nat.Prime 1613 := 
  cert 1613 3 11 _ (cons p0 (cons p0 (cons p5 (cons p10 (empty))))) (by decide +kernel)
private lemma p107 : Nat.Prime 1657 := 
  cert 1657 11 11 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p8 (empty))))))) (by decide +kernel)
private lemma p108 : Nat.Prime 1693 := 
  cert 1693 2 11 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p14 (empty)))))) (by decide +kernel)
private lemma p109 : Nat.Prime 1759 := 
  cert 1759 6 11 _ (cons p0 (cons p1 (cons p56 (empty)))) (by decide +kernel)
private lemma p110 : Nat.Prime 1783 := 
  cert 1783 10 11 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p4 (empty))))))) (by decide +kernel)
private lemma p111 : Nat.Prime 1867 := 
  cert 1867 2 11 _ (cons p0 (cons p1 (cons p57 (empty)))) (by decide +kernel)
private lemma p112 : Nat.Prime 1877 := 
  cert 1877 2 11 _ (cons p0 (cons p0 (cons p3 (cons p18 (empty))))) (by decide +kernel)
private lemma p113 : Nat.Prime 1889 := 
  cert 1889 3 11 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p16 (empty))))))) (by decide +kernel)
private lemma p114 : Nat.Prime 1907 := 
  cert 1907 2 11 _ (cons p0 (cons p92 (empty))) (by decide +kernel)
private lemma p115 : Nat.Prime 1931 := 
  cert 1931 2 11 _ (cons p0 (cons p2 (cons p41 (empty)))) (by decide +kernel)
private lemma p116 : Nat.Prime 1993 := 
  cert 1993 5 11 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p22 (empty)))))) (by decide +kernel)
private lemma p117 : Nat.Prime 2003 := 
  cert 2003 5 11 _ (cons p0 (cons p3 (cons p4 (cons p5 (empty))))) (by decide +kernel)
private lemma p118 : Nat.Prime 2129 := 
  cert 2129 3 12 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (cons p7 (empty))))))) (by decide +kernel)
private lemma p119 : Nat.Prime 2239 := 
  cert 2239 3 12 _ (cons p0 (cons p1 (cons p61 (empty)))) (by decide +kernel)
private lemma p120 : Nat.Prime 2281 := 
  cert 2281 7 12 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p7 (empty))))))) (by decide +kernel)
private lemma p121 : Nat.Prime 2297 := 
  cert 2297 5 12 _ (cons p0 (cons p0 (cons p0 (cons p3 (cons p12 (empty)))))) (by decide +kernel)
private lemma p122 : Nat.Prime 2339 := 
  cert 2339 2 12 _ (cons p0 (cons p3 (cons p38 (empty)))) (by decide +kernel)
private lemma p123 : Nat.Prime 2381 := 
  cert 2381 3 12 _ (cons p0 (cons p0 (cons p2 (cons p3 (cons p6 (empty)))))) (by decide +kernel)
private lemma p124 : Nat.Prime 2393 := 
  cert 2393 3 12 _ (cons p0 (cons p0 (cons p0 (cons p5 (cons p8 (empty)))))) (by decide +kernel)
private lemma p125 : Nat.Prime 2473 := 
  cert 2473 5 12 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p26 (empty)))))) (by decide +kernel)
private lemma p126 : Nat.Prime 2503 := 
  cert 2503 3 12 _ (cons p0 (cons p1 (cons p1 (cons p33 (empty))))) (by decide +kernel)
private lemma p127 : Nat.Prime 2549 := 
  cert 2549 2 12 _ (cons p0 (cons p0 (cons p3 (cons p3 (cons p5 (empty)))))) (by decide +kernel)
private lemma p128 : Nat.Prime 2621 := 
  cert 2621 2 12 _ (cons p0 (cons p0 (cons p2 (cons p31 (empty))))) (by decide +kernel)
private lemma p129 : Nat.Prime 2741 := 
  cert 2741 2 12 _ (cons p0 (cons p0 (cons p2 (cons p32 (empty))))) (by decide +kernel)
private lemma p130 : Nat.Prime 2753 := 
  cert 2753 3 12 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p13 (empty)))))))) (by decide +kernel)
private lemma p131 : Nat.Prime 2791 := 
  cert 2791 6 12 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p10 (empty)))))) (by decide +kernel)
private lemma p132 : Nat.Prime 2857 := 
  cert 2857 11 12 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (cons p6 (empty))))))) (by decide +kernel)
private lemma p133 : Nat.Prime 3191 := 
  cert 3191 11 12 _ (cons p0 (cons p2 (cons p4 (cons p9 (empty))))) (by decide +kernel)
private lemma p134 : Nat.Prime 3557 := 
  cert 3557 2 12 _ (cons p0 (cons p0 (cons p3 (cons p30 (empty))))) (by decide +kernel)
private lemma p135 : Nat.Prime 3671 := 
  cert 3671 13 12 _ (cons p0 (cons p2 (cons p60 (empty)))) (by decide +kernel)
private lemma p136 : Nat.Prime 3719 := 
  cert 3719 7 12 _ (cons p0 (cons p4 (cons p5 (cons p5 (empty))))) (by decide +kernel)
private lemma p137 : Nat.Prime 3833 := 
  cert 3833 3 12 _ (cons p0 (cons p0 (cons p0 (cons p69 (empty))))) (by decide +kernel)
private lemma p138 : Nat.Prime 3863 := 
  cert 3863 5 12 _ (cons p0 (cons p115 (empty))) (by decide +kernel)
private lemma p139 : Nat.Prime 3881 := 
  cert 3881 13 12 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p24 (empty)))))) (by decide +kernel)
private lemma p140 : Nat.Prime 3967 := 
  cert 3967 6 12 _ (cons p0 (cons p1 (cons p80 (empty)))) (by decide +kernel)
private lemma p141 : Nat.Prime 4007 := 
  cert 4007 5 12 _ (cons p0 (cons p117 (empty))) (by decide +kernel)
private lemma p142 : Nat.Prime 4261 := 
  cert 4261 2 13 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p19 (empty)))))) (by decide +kernel)
private lemma p143 : Nat.Prime 4339 := 
  cert 4339 10 13 _ (cons p0 (cons p1 (cons p1 (cons p49 (empty))))) (by decide +kernel)
private lemma p144 : Nat.Prime 4787 := 
  cert 4787 2 13 _ (cons p0 (cons p124 (empty))) (by decide +kernel)
private lemma p145 : Nat.Prime 4801 := 
  cert 4801 7 13 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (empty)))))))))) (by decide +kernel)
private lemma p146 : Nat.Prime 4889 := 
  cert 4889 3 13 _ (cons p0 (cons p0 (cons p0 (cons p5 (cons p14 (empty)))))) (by decide +kernel)
private lemma p147 : Nat.Prime 5279 := 
  cert 5279 7 13 _ (cons p0 (cons p3 (cons p5 (cons p9 (empty))))) (by decide +kernel)
private lemma p148 : Nat.Prime 5407 := 
  cert 5407 3 13 _ (cons p0 (cons p1 (cons p6 (cons p15 (empty))))) (by decide +kernel)
private lemma p149 : Nat.Prime 5431 := 
  cert 5431 3 13 _ (cons p0 (cons p1 (cons p2 (cons p40 (empty))))) (by decide +kernel)
private lemma p150 : Nat.Prime 5441 := 
  cert 5441 3 13 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p6 (empty))))))))) (by decide +kernel)
private lemma p151 : Nat.Prime 5479 := 
  cert 5479 3 13 _ (cons p0 (cons p1 (cons p4 (cons p22 (empty))))) (by decide +kernel)
private lemma p152 : Nat.Prime 5507 := 
  cert 5507 2 13 _ (cons p0 (cons p130 (empty))) (by decide +kernel)
private lemma p153 : Nat.Prime 5683 := 
  cert 5683 2 13 _ (cons p0 (cons p1 (cons p91 (empty)))) (by decide +kernel)
private lemma p154 : Nat.Prime 6131 := 
  cert 6131 2 13 _ (cons p0 (cons p2 (cons p76 (empty)))) (by decide +kernel)
private lemma p155 : Nat.Prime 6271 := 
  cert 6271 11 13 _ (cons p0 (cons p1 (cons p2 (cons p4 (cons p7 (empty)))))) (by decide +kernel)
private lemma p156 : Nat.Prime 6317 := 
  cert 6317 2 13 _ (cons p0 (cons p0 (cons p105 (empty)))) (by decide +kernel)
private lemma p157 : Nat.Prime 6397 := 
  cert 6397 2 13 _ (cons p0 (cons p0 (cons p1 (cons p5 (cons p12 (empty)))))) (by decide +kernel)
private lemma p158 : Nat.Prime 6871 := 
  cert 6871 3 13 _ (cons p0 (cons p1 (cons p2 (cons p47 (empty))))) (by decide +kernel)
private lemma p159 : Nat.Prime 7121 := 
  cert 7121 3 13 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p23 (empty))))))) (by decide +kernel)
private lemma p160 : Nat.Prime 7309 := 
  cert 7309 6 13 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p3 (cons p9 (empty))))))) (by decide +kernel)
private lemma p161 : Nat.Prime 7333 := 
  cert 7333 6 13 _ (cons p0 (cons p0 (cons p1 (cons p5 (cons p14 (empty)))))) (by decide +kernel)
private lemma p162 : Nat.Prime 7481 := 
  cert 7481 6 13 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p4 (cons p6 (empty))))))) (by decide +kernel)
private lemma p163 : Nat.Prime 7727 := 
  cert 7727 5 13 _ (cons p0 (cons p138 (empty))) (by decide +kernel)
private lemma p164 : Nat.Prime 8161 := 
  cert 8161 7 13 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p6 (empty))))))))) (by decide +kernel)
private lemma p165 : Nat.Prime 8179 := 
  cert 8179 2 13 _ (cons p0 (cons p1 (cons p9 (cons p14 (empty))))) (by decide +kernel)
private lemma p166 : Nat.Prime 8647 := 
  cert 8647 3 14 _ (cons p0 (cons p1 (cons p4 (cons p31 (empty))))) (by decide +kernel)
private lemma p167 : Nat.Prime 8807 := 
  cert 8807 5 14 _ (cons p0 (cons p3 (cons p6 (cons p11 (empty))))) (by decide +kernel)
private lemma p168 : Nat.Prime 9161 := 
  cert 9161 3 14 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p47 (empty)))))) (by decide +kernel)
private lemma p169 : Nat.Prime 10037 := 
  cert 10037 2 14 _ (cons p0 (cons p0 (cons p5 (cons p41 (empty))))) (by decide +kernel)
private lemma p170 : Nat.Prime 10559 := 
  cert 10559 23 14 _ (cons p0 (cons p147 (empty))) (by decide +kernel)
private lemma p171 : Nat.Prime 10883 := 
  cert 10883 2 14 _ (cons p0 (cons p150 (empty))) (by decide +kernel)
private lemma p172 : Nat.Prime 11971 := 
  cert 11971 10 14 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p3 (cons p7 (empty))))))) (by decide +kernel)
private lemma p173 : Nat.Prime 12097 := 
  cert 12097 5 14 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p3 (empty))))))))))) (by decide +kernel)
private lemma p174 : Nat.Prime 12799 := 
  cert 12799 13 14 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p21 (empty))))))) (by decide +kernel)
private lemma p175 : Nat.Prime 12973 := 
  cert 12973 14 14 _ (cons p0 (cons p0 (cons p1 (cons p8 (cons p14 (empty)))))) (by decide +kernel)
private lemma p176 : Nat.Prime 16183 := 
  cert 16183 3 14 _ (cons p0 (cons p1 (cons p1 (cons p9 (cons p10 (empty)))))) (by decide +kernel)
private lemma p177 : Nat.Prime 17519 := 
  cert 17519 13 15 _ (cons p0 (cons p7 (cons p68 (empty)))) (by decide +kernel)
private lemma p178 : Nat.Prime 18253 := 
  cert 18253 5 15 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p5 (cons p5 (empty)))))))) (by decide +kernel)
private lemma p179 : Nat.Prime 18397 := 
  cert 18397 6 15 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p3 (cons p20 (empty))))))) (by decide +kernel)
private lemma p180 : Nat.Prime 19441 := 
  cert 19441 13 15 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (empty))))))))))) (by decide +kernel)
private lemma p181 : Nat.Prime 20393 := 
  cert 20393 3 15 _ (cons p0 (cons p0 (cons p0 (cons p127 (empty))))) (by decide +kernel)
private lemma p182 : Nat.Prime 21767 := 
  cert 21767 5 15 _ (cons p0 (cons p171 (empty))) (by decide +kernel)
private lemma p183 : Nat.Prime 22091 := 
  cert 22091 2 15 _ (cons p0 (cons p2 (cons p14 (cons p14 (empty))))) (by decide +kernel)
private lemma p184 : Nat.Prime 22651 := 
  cert 22651 3 15 _ (cons p0 (cons p1 (cons p2 (cons p2 (cons p35 (empty)))))) (by decide +kernel)
private lemma p185 : Nat.Prime 24419 := 
  cert 24419 2 15 _ (cons p0 (cons p9 (cons p66 (empty)))) (by decide +kernel)
private lemma p186 : Nat.Prime 24749 := 
  cert 24749 2 15 _ (cons p0 (cons p0 (cons p8 (cons p53 (empty))))) (by decide +kernel)
private lemma p187 : Nat.Prime 25031 := 
  cert 25031 13 15 _ (cons p0 (cons p2 (cons p126 (empty)))) (by decide +kernel)
private lemma p188 : Nat.Prime 28069 := 
  cert 28069 7 15 _ (cons p0 (cons p0 (cons p1 (cons p122 (empty))))) (by decide +kernel)
private lemma p189 : Nat.Prime 31327 := 
  cert 31327 6 15 _ (cons p0 (cons p1 (cons p8 (cons p46 (empty))))) (by decide +kernel)
private lemma p190 : Nat.Prime 33353 := 
  cert 33353 3 16 _ (cons p0 (cons p0 (cons p0 (cons p4 (cons p62 (empty)))))) (by decide +kernel)
private lemma p191 : Nat.Prime 33521 := 
  cert 33521 6 16 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p65 (empty))))))) (by decide +kernel)
private lemma p192 : Nat.Prime 36209 := 
  cert 36209 3 16 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p10 (cons p20 (empty))))))) (by decide +kernel)
private lemma p193 : Nat.Prime 39671 := 
  cert 39671 7 16 _ (cons p0 (cons p2 (cons p140 (empty)))) (by decide +kernel)
private lemma p194 : Nat.Prime 40231 := 
  cert 40231 3 16 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p34 (empty))))))) (by decide +kernel)
private lemma p195 : Nat.Prime 49499 := 
  cert 49499 2 16 _ (cons p0 (cons p186 (empty))) (by decide +kernel)
private lemma p196 : Nat.Prime 50359 := 
  cert 50359 3 16 _ (cons p0 (cons p1 (cons p3 (cons p4 (cons p28 (empty)))))) (by decide +kernel)
private lemma p197 : Nat.Prime 51197 := 
  cert 51197 2 16 _ (cons p0 (cons p0 (cons p174 (empty)))) (by decide +kernel)
private lemma p198 : Nat.Prime 51349 := 
  cert 51349 10 16 _ (cons p0 (cons p0 (cons p1 (cons p4 (cons p63 (empty)))))) (by decide +kernel)
private lemma p199 : Nat.Prime 51893 := 
  cert 51893 2 16 _ (cons p0 (cons p0 (cons p175 (empty)))) (by decide +kernel)
private lemma p200 : Nat.Prime 53101 := 
  cert 53101 2 16 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p2 (cons p16 (empty)))))))) (by decide +kernel)
private lemma p201 : Nat.Prime 56417 := 
  cert 56417 3 16 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p12 (cons p13 (empty)))))))) (by decide +kernel)
private lemma p202 : Nat.Prime 60623 := 
  cert 60623 5 16 _ (cons p0 (cons p6 (cons p110 (empty)))) (by decide +kernel)
private lemma p203 : Nat.Prime 62011 := 
  cert 62011 2 16 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p5 (cons p15 (empty))))))) (by decide +kernel)
private lemma p204 : Nat.Prime 67763 := 
  cert 67763 2 17 _ (cons p0 (cons p6 (cons p116 (empty)))) (by decide +kernel)
private lemma p205 : Nat.Prime 72547 := 
  cert 72547 2 17 _ (cons p0 (cons p1 (cons p27 (cons p29 (empty))))) (by decide +kernel)
private lemma p206 : Nat.Prime 73361 := 
  cert 73361 11 17 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p3 (cons p31 (empty)))))))) (by decide +kernel)
private lemma p207 : Nat.Prime 73589 := 
  cert 73589 2 17 _ (cons p0 (cons p0 (cons p179 (empty)))) (by decide +kernel)
private lemma p208 : Nat.Prime 76603 := 
  cert 76603 2 17 _ (cons p0 (cons p1 (cons p6 (cons p83 (empty))))) (by decide +kernel)
private lemma p209 : Nat.Prime 77471 := 
  cert 77471 7 17 _ (cons p0 (cons p2 (cons p17 (cons p30 (empty))))) (by decide +kernel)
private lemma p210 : Nat.Prime 79633 := 
  cert 79633 13 17 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p3 (cons p21 (empty))))))))) (by decide +kernel)
private lemma p211 : Nat.Prime 83117 := 
  cert 83117 2 17 _ (cons p0 (cons p0 (cons p4 (cons p113 (empty))))) (by decide +kernel)
private lemma p212 : Nat.Prime 89909 := 
  cert 89909 2 17 _ (cons p0 (cons p0 (cons p3 (cons p5 (cons p5 (cons p7 (empty))))))) (by decide +kernel)
private lemma p213 : Nat.Prime 98999 := 
  cert 98999 19 17 _ (cons p0 (cons p195 (empty))) (by decide +kernel)
private lemma p214 : Nat.Prime 99679 := 
  cert 99679 6 17 _ (cons p0 (cons p1 (cons p11 (cons p67 (empty))))) (by decide +kernel)
private lemma p215 : Nat.Prime 103787 := 
  cert 103787 2 17 _ (cons p0 (cons p199 (empty))) (by decide +kernel)
private lemma p216 : Nat.Prime 103841 := 
  cert 103841 3 17 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p4 (cons p16 (empty))))))))) (by decide +kernel)
private lemma p217 : Nat.Prime 110623 := 
  cert 110623 3 17 _ (cons p0 (cons p1 (cons p26 (cons p39 (empty))))) (by decide +kernel)
private lemma p218 : Nat.Prime 134047 := 
  cert 134047 6 18 _ (cons p0 (cons p1 (cons p1 (cons p4 (cons p81 (empty)))))) (by decide +kernel)
private lemma p219 : Nat.Prime 142421 := 
  cert 142421 2 18 _ (cons p0 (cons p0 (cons p2 (cons p159 (empty))))) (by decide +kernel)
private lemma p220 : Nat.Prime 148721 := 
  cert 148721 6 18 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p4 (cons p5 (cons p5 (empty))))))))) (by decide +kernel)
private lemma p221 : Nat.Prime 148921 := 
  cert 148921 13 18 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p6 (cons p20 (empty)))))))) (by decide +kernel)
private lemma p222 : Nat.Prime 161879 := 
  cert 161879 7 18 _ (cons p0 (cons p9 (cons p131 (empty)))) (by decide +kernel)
private lemma p223 : Nat.Prime 164233 := 
  cert 164233 5 18 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p120 (empty))))))) (by decide +kernel)
private lemma p224 : Nat.Prime 195353 := 
  cert 195353 3 18 _ (cons p0 (cons p0 (cons p0 (cons p185 (empty))))) (by decide +kernel)
private lemma p225 : Nat.Prime 205327 := 
  cert 205327 3 18 _ (cons p0 (cons p1 (cons p1 (cons p4 (cons p6 (cons p17 (empty))))))) (by decide +kernel)
private lemma p226 : Nat.Prime 205391 := 
  cert 205391 7 18 _ (cons p0 (cons p2 (cons p7 (cons p8 (cons p14 (empty)))))) (by decide +kernel)
private lemma p227 : Nat.Prime 222361 := 
  cert 222361 23 18 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p6 (cons p28 (empty)))))))) (by decide +kernel)
private lemma p228 : Nat.Prime 224201 := 
  cert 224201 3 18 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p2 (cons p7 (cons p16 (empty)))))))) (by decide +kernel)
private lemma p229 : Nat.Prime 226799 := 
  cert 226799 11 18 _ (cons p0 (cons p4 (cons p5 (cons p5 (cons p17 (empty)))))) (by decide +kernel)
private lemma p230 : Nat.Prime 227011 := 
  cert 227011 3 18 _ (cons p0 (cons p1 (cons p2 (cons p3 (cons p8 (cons p14 (empty))))))) (by decide +kernel)
private lemma p231 : Nat.Prime 300673 := 
  cert 300673 10 19 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p9 (empty))))))))))))) (by decide +kernel)
private lemma p232 : Nat.Prime 300821 := 
  cert 300821 2 19 _ (cons p0 (cons p0 (cons p2 (cons p5 (cons p5 (cons p23 (empty))))))) (by decide +kernel)
private lemma p233 : Nat.Prime 316681 := 
  cert 316681 33 19 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p3 (cons p5 (cons p9 (empty))))))))) (by decide +kernel)
private lemma p234 : Nat.Prime 349939 := 
  cert 349939 2 19 _ (cons p0 (cons p1 (cons p1 (cons p180 (empty))))) (by decide +kernel)
private lemma p235 : Nat.Prime 357859 := 
  cert 357859 3 19 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p14 (cons p14 (empty)))))))) (by decide +kernel)
private lemma p236 : Nat.Prime 358051 := 
  cert 358051 3 19 _ (cons p0 (cons p1 (cons p2 (cons p2 (cons p3 (cons p4 (cons p10 (empty)))))))) (by decide +kernel)
private lemma p237 : Nat.Prime 388963 := 
  cert 388963 3 19 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p3 (cons p3 (cons p3 (cons p3 (empty)))))))))) (by decide +kernel)
private lemma p238 : Nat.Prime 389161 := 
  cert 389161 7 19 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p8 (cons p14 (empty))))))))) (by decide +kernel)
private lemma p239 : Nat.Prime 392809 := 
  cert 392809 11 19 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p5 (cons p97 (empty))))))) (by decide +kernel)
private lemma p240 : Nat.Prime 400237 := 
  cert 400237 2 19 _ (cons p0 (cons p0 (cons p1 (cons p190 (empty))))) (by decide +kernel)
private lemma p241 : Nat.Prime 420457 := 
  cert 420457 5 19 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p177 (empty)))))) (by decide +kernel)
private lemma p242 : Nat.Prime 468421 := 
  cert 468421 2 19 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p11 (cons p44 (empty))))))) (by decide +kernel)
private lemma p243 : Nat.Prime 488401 := 
  cert 488401 23 19 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (cons p4 (cons p11 (empty)))))))))) (by decide +kernel)
private lemma p244 : Nat.Prime 493021 := 
  cert 493021 22 19 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p4 (cons p22 (empty))))))))) (by decide +kernel)
private lemma p245 : Nat.Prime 493121 := 
  cert 493121 6 19 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p8 (cons p18 (empty)))))))))) (by decide +kernel)
private lemma p246 : Nat.Prime 516421 := 
  cert 516421 2 19 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p7 (cons p35 (empty)))))))) (by decide +kernel)
private lemma p247 : Nat.Prime 571541 := 
  cert 571541 7 20 _ (cons p0 (cons p0 (cons p2 (cons p6 (cons p12 (cons p12 (empty))))))) (by decide +kernel)
private lemma p248 : Nat.Prime 571871 := 
  cert 571871 11 20 _ (cons p0 (cons p2 (cons p5 (cons p15 (cons p22 (empty)))))) (by decide +kernel)
private lemma p249 : Nat.Prime 604309 := 
  cert 604309 2 20 _ (cons p0 (cons p0 (cons p1 (cons p196 (empty))))) (by decide +kernel)
private lemma p250 : Nat.Prime 676721 := 
  cert 676721 6 20 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p4 (cons p85 (empty)))))))) (by decide +kernel)
private lemma p251 : Nat.Prime 689257 := 
  cert 689257 5 20 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p133 (empty)))))))) (by decide +kernel)
private lemma p252 : Nat.Prime 690839 := 
  cert 690839 7 20 _ (cons p0 (cons p9 (cons p13 (cons p54 (empty))))) (by decide +kernel)
private lemma p253 : Nat.Prime 704719 := 
  cert 704719 37 20 _ (cons p0 (cons p1 (cons p1 (cons p3 (cons p3 (cons p6 (cons p14 (empty)))))))) (by decide +kernel)
private lemma p254 : Nat.Prime 705161 := 
  cert 705161 3 20 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p6 (cons p6 (cons p17 (empty)))))))) (by decide +kernel)
private lemma p255 : Nat.Prime 705883 := 
  cert 705883 3 20 _ (cons p0 (cons p1 (cons p19 (cons p107 (empty))))) (by decide +kernel)
private lemma p256 : Nat.Prime 883121 := 
  cert 883121 3 20 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p3 (cons p7 (cons p22 (empty))))))))) (by decide +kernel)
private lemma p257 : Nat.Prime 912647 := 
  cert 912647 5 20 _ (cons p0 (cons p3 (cons p7 (cons p14 (cons p20 (empty)))))) (by decide +kernel)
private lemma p258 : Nat.Prime 912871 := 
  cert 912871 6 20 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p3 (cons p3 (cons p8 (empty)))))))))) (by decide +kernel)
private lemma p259 : Nat.Prime 1015507 := 
  cert 1015507 2 20 _ (cons p0 (cons p1 (cons p1 (cons p201 (empty))))) (by decide +kernel)
private lemma p260 : Nat.Prime 1023941 := 
  cert 1023941 2 20 _ (cons p0 (cons p0 (cons p2 (cons p197 (empty))))) (by decide +kernel)
private lemma p261 : Nat.Prime 1030247 := 
  cert 1030247 5 20 _ (cons p0 (cons p3 (cons p207 (empty)))) (by decide +kernel)
private lemma p262 : Nat.Prime 1030429 := 
  cert 1030429 6 20 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p3 (cons p9 (cons p14 (empty))))))))) (by decide +kernel)
private lemma p263 : Nat.Prime 1092463 := 
  cert 1092463 7 21 _ (cons p0 (cons p1 (cons p3 (cons p7 (cons p11 (cons p11 (empty))))))) (by decide +kernel)
private lemma p264 : Nat.Prime 1092961 := 
  cert 1092961 37 21 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p4 (cons p8 (empty)))))))))))) (by decide +kernel)
private lemma p265 : Nat.Prime 1129679 := 
  cert 1129679 11 21 _ (cons p0 (cons p4 (cons p198 (empty)))) (by decide +kernel)
private lemma p266 : Nat.Prime 1224257 := 
  cert 1224257 3 21 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p4 (cons p11 (cons p14 (empty)))))))))) (by decide +kernel)
private lemma p267 : Nat.Prime 1225361 := 
  cert 1225361 3 21 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p6 (cons p6 (cons p15 (empty))))))))) (by decide +kernel)
private lemma p268 : Nat.Prime 1294757 := 
  cert 1294757 2 21 _ (cons p0 (cons p0 (cons p14 (cons p19 (cons p24 (empty)))))) (by decide +kernel)
private lemma p269 : Nat.Prime 1295033 := 
  cert 1295033 3 21 _ (cons p0 (cons p0 (cons p0 (cons p222 (empty))))) (by decide +kernel)
private lemma p270 : Nat.Prime 1327297 := 
  cert 1327297 5 21 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p10 (cons p45 (empty)))))))))) (by decide +kernel)
private lemma p271 : Nat.Prime 1442873 := 
  cert 1442873 3 21 _ (cons p0 (cons p0 (cons p0 (cons p12 (cons p15 (cons p22 (empty))))))) (by decide +kernel)
private lemma p272 : Nat.Prime 1443157 := 
  cert 1443157 5 21 _ (cons p0 (cons p0 (cons p1 (cons p4 (cons p5 (cons p9 (cons p9 (empty)))))))) (by decide +kernel)
private lemma p273 : Nat.Prime 1955287 := 
  cert 1955287 3 21 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p192 (empty)))))) (by decide +kernel)
private lemma p274 : Nat.Prime 1990927 := 
  cert 1990927 3 21 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p3 (cons p8 (cons p47 (empty)))))))) (by decide +kernel)
private lemma p275 : Nat.Prime 2047883 := 
  cert 2047883 2 21 _ (cons p0 (cons p260 (empty))) (by decide +kernel)
private lemma p276 : Nat.Prime 2048593 := 
  cert 2048593 10 21 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (cons p3 (cons p5 (cons p18 (empty)))))))))) (by decide +kernel)
private lemma p277 : Nat.Prime 2209687 := 
  cert 2209687 5 22 _ (cons p0 (cons p1 (cons p51 (cons p101 (empty))))) (by decide +kernel)
private lemma p278 : Nat.Prime 2247851 := 
  cert 2247851 2 22 _ (cons p0 (cons p2 (cons p2 (cons p4 (cons p17 (cons p18 (empty))))))) (by decide +kernel)
private lemma p279 : Nat.Prime 2248429 := 
  cert 2248429 2 22 _ (cons p0 (cons p0 (cons p1 (cons p3 (cons p5 (cons p9 (cons p19 (empty)))))))) (by decide +kernel)
private lemma p280 : Nat.Prime 2266531 := 
  cert 2266531 3 22 _ (cons p0 (cons p1 (cons p2 (cons p3 (cons p13 (cons p50 (empty))))))) (by decide +kernel)
private lemma p281 : Nat.Prime 2298713 := 
  cert 2298713 5 22 _ (cons p0 (cons p0 (cons p0 (cons p5 (cons p8 (cons p10 (cons p10 (empty)))))))) (by decide +kernel)
private lemma p282 : Nat.Prime 2328509 := 
  cert 2328509 2 22 _ (cons p0 (cons p0 (cons p3 (cons p5 (cons p157 (empty)))))) (by decide +kernel)
private lemma p283 : Nat.Prime 2348083 := 
  cert 2348083 2 22 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p4 (cons p16 (cons p18 (empty)))))))) (by decide +kernel)
private lemma p284 : Nat.Prime 2571277 := 
  cert 2571277 2 22 _ (cons p0 (cons p0 (cons p1 (cons p14 (cons p14 (cons p24 (empty))))))) (by decide +kernel)
private lemma p285 : Nat.Prime 2571427 := 
  cert 2571427 3 22 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p4 (cons p5 (cons p11 (empty)))))))))) (by decide +kernel)
private lemma p286 : Nat.Prime 2685343 := 
  cert 2685343 3 22 _ (cons p0 (cons p1 (cons p4 (cons p8 (cons p9 (cons p17 (empty))))))) (by decide +kernel)
private lemma p287 : Nat.Prime 2685817 := 
  cert 2685817 5 22 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p3 (cons p20 (cons p20 (empty))))))))) (by decide +kernel)
private lemma p288 : Nat.Prime 2848421 := 
  cert 2848421 3 22 _ (cons p0 (cons p0 (cons p2 (cons p219 (empty))))) (by decide +kernel)
private lemma p289 : Nat.Prime 3036983 := 
  cert 3036983 5 22 _ (cons p0 (cons p5 (cons p6 (cons p158 (empty))))) (by decide +kernel)
private lemma p290 : Nat.Prime 3307201 := 
  cert 3307201 11 22 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (cons p5 (cons p15 (empty)))))))))))) (by decide +kernel)
private lemma p291 : Nat.Prime 3308089 := 
  cert 3308089 23 22 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (cons p3 (cons p9 (cons p24 (empty))))))))) (by decide +kernel)
private lemma p292 : Nat.Prime 3442841 := 
  cert 3442841 3 22 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p6 (cons p17 (cons p22 (empty)))))))) (by decide +kernel)
private lemma p293 : Nat.Prime 3443113 := 
  cert 3443113 10 22 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p6 (cons p9 (cons p24 (empty))))))))) (by decide +kernel)
private lemma p294 : Nat.Prime 3822653 := 
  cert 3822653 2 22 _ (cons p0 (cons p0 (cons p21 (cons p173 (empty))))) (by decide +kernel)
private lemma p295 : Nat.Prime 3869581 := 
  cert 3869581 10 22 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p4 (cons p4 (cons p5 (cons p12 (empty))))))))) (by decide +kernel)
private lemma p296 : Nat.Prime 3870001 := 
  cert 3870001 13 22 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p2 (cons p2 (cons p2 (cons p13 (empty)))))))))))) (by decide +kernel)
private lemma p297 : Nat.Prime 3879067 := 
  cert 3879067 2 22 _ (cons p0 (cons p1 (cons p34 (cons p143 (empty))))) (by decide +kernel)
private lemma p298 : Nat.Prime 4235299 := 
  cert 4235299 2 23 _ (cons p0 (cons p1 (cons p255 (empty)))) (by decide +kernel)
private lemma p299 : Nat.Prime 4330717 := 
  cert 4330717 7 23 _ (cons p0 (cons p0 (cons p1 (cons p5 (cons p6 (cons p8 (cons p19 (empty)))))))) (by decide +kernel)
private lemma p300 : Nat.Prime 4331051 := 
  cert 4331051 2 23 _ (cons p0 (cons p2 (cons p2 (cons p7 (cons p14 (cons p24 (empty))))))) (by decide +kernel)
private lemma p301 : Nat.Prime 4517437 := 
  cert 4517437 13 23 _ (cons p0 (cons p0 (cons p1 (cons p3 (cons p4 (cons p146 (empty))))))) (by decide +kernel)
private lemma p302 : Nat.Prime 4646167 := 
  cert 4646167 6 23 _ (cons p0 (cons p1 (cons p3 (cons p217 (empty))))) (by decide +kernel)
private lemma p303 : Nat.Prime 4657019 := 
  cert 4657019 2 23 _ (cons p0 (cons p282 (empty))) (by decide +kernel)
private lemma p304 : Nat.Prime 4657547 := 
  cert 4657547 2 23 _ (cons p0 (cons p7 (cons p8 (cons p20 (cons p20 (empty)))))) (by decide +kernel)
private lemma p305 : Nat.Prime 5177147 := 
  cert 5177147 2 23 _ (cons p0 (cons p5 (cons p5 (cons p6 (cons p6 (cons p15 (empty))))))) (by decide +kernel)
private lemma p306 : Nat.Prime 5177761 := 
  cert 5177761 29 23 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p3 (cons p8 (cons p18 (empty))))))))))) (by decide +kernel)
private lemma p307 : Nat.Prime 5734801 := 
  cert 5734801 13 23 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p16 (empty))))))))))))) (by decide +kernel)
private lemma p308 : Nat.Prime 5735599 := 
  cert 5735599 3 23 _ (cons p0 (cons p1 (cons p4 (cons p13 (cons p13 (cons p14 (empty))))))) (by decide +kernel)
private lemma p309 : Nat.Prime 5829227 := 
  cert 5829227 2 23 _ (cons p0 (cons p5 (cons p228 (empty)))) (by decide +kernel)
private lemma p310 : Nat.Prime 5929687 := 
  cert 5929687 5 23 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p3 (cons p3 (cons p22 (empty))))))))))) (by decide +kernel)
private lemma p311 : Nat.Prime 5929873 := 
  cert 5929873 5 23 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p5 (cons p5 (cons p6 (cons p13 (empty)))))))))) (by decide +kernel)
private lemma p312 : Nat.Prime 6288199 := 
  cert 6288199 3 23 _ (cons p0 (cons p1 (cons p3 (cons p6 (cons p167 (empty)))))) (by decide +kernel)
private lemma p313 : Nat.Prime 6419443 := 
  cert 6419443 3 23 _ (cons p0 (cons p1 (cons p42 (cons p149 (empty))))) (by decide +kernel)
private lemma p314 : Nat.Prime 6841537 := 
  cert 6841537 5 23 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p5 (cons p129 (empty)))))))))) (by decide +kernel)
private lemma p315 : Nat.Prime 6967657 := 
  cert 6967657 5 23 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p9 (cons p14 (cons p19 (empty))))))))) (by decide +kernel)
private lemma p316 : Nat.Prime 6969173 := 
  cert 6969173 2 23 _ (cons p0 (cons p0 (cons p3 (cons p3 (cons p10 (cons p10 (cons p11 (empty)))))))) (by decide +kernel)
private lemma p317 : Nat.Prime 7189027 := 
  cert 7189027 5 23 _ (cons p0 (cons p1 (cons p5 (cons p11 (cons p14 (cons p15 (empty))))))) (by decide +kernel)
private lemma p318 : Nat.Prime 7190063 := 
  cert 7190063 5 23 _ (cons p0 (cons p4 (cons p4 (cons p4 (cons p11 (cons p20 (empty))))))) (by decide +kernel)
private lemma p319 : Nat.Prime 7645307 := 
  cert 7645307 2 23 _ (cons p0 (cons p294 (empty))) (by decide +kernel)
private lemma p320 : Nat.Prime 7645681 := 
  cert 7645681 23 23 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p3 (cons p11 (cons p12 (empty))))))))))) (by decide +kernel)
private lemma p321 : Nat.Prime 7880251 := 
  cert 7880251 2 23 _ (cons p0 (cons p1 (cons p2 (cons p2 (cons p2 (cons p3 (cons p7 (cons p21 (empty))))))))) (by decide +kernel)
private lemma p322 : Nat.Prime 7880783 := 
  cert 7880783 5 23 _ (cons p0 (cons p3 (cons p5 (cons p7 (cons p13 (cons p15 (empty))))))) (by decide +kernel)
private lemma p323 : Nat.Prime 7923001 := 
  cert 7923001 13 23 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (cons p2 (cons p7 (cons p33 (empty)))))))))) (by decide +kernel)
private lemma p324 : Nat.Prime 7963783 := 
  cert 7963783 3 23 _ (cons p0 (cons p1 (cons p270 (empty)))) (by decide +kernel)
private lemma p325 : Nat.Prime 8004163 := 
  cert 8004163 2 23 _ (cons p0 (cons p1 (cons p89 (cons p103 (empty))))) (by decide +kernel)
private lemma p326 : Nat.Prime 8487221 := 
  cert 8487221 2 24 _ (cons p0 (cons p0 (cons p2 (cons p3 (cons p202 (empty)))))) (by decide +kernel)
private lemma p327 : Nat.Prime 9037433 := 
  cert 9037433 3 24 _ (cons p0 (cons p0 (cons p0 (cons p265 (empty))))) (by decide +kernel)
private lemma p328 : Nat.Prime 9095279 := 
  cert 9095279 7 24 _ (cons p0 (cons p45 (cons p181 (empty)))) (by decide +kernel)
private lemma p329 : Nat.Prime 9392333 := 
  cert 9392333 2 24 _ (cons p0 (cons p0 (cons p283 (empty)))) (by decide +kernel)
private lemma p330 : Nat.Prime 9394001 := 
  cert 9394001 6 24 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p2 (cons p2 (cons p3 (cons p4 (cons p17 (empty))))))))))) (by decide +kernel)
private lemma p331 : Nat.Prime 9944483 := 
  cert 9944483 2 24 _ (cons p0 (cons p87 (cons p154 (empty)))) (by decide +kernel)
private lemma p332 : Nat.Prime 10147649 := 
  cert 10147649 3 24 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (cons p184 (empty))))))))) (by decide +kernel)
private lemma p333 : Nat.Prime 10155071 := 
  cert 10155071 11 24 _ (cons p0 (cons p2 (cons p259 (empty)))) (by decide +kernel)
private lemma p334 : Nat.Prime 11089271 := 
  cert 11089271 7 24 _ (cons p0 (cons p2 (cons p6 (cons p11 (cons p12 (cons p13 (empty))))))) (by decide +kernel)
private lemma p335 : Nat.Prime 11089681 := 
  cert 11089681 65 24 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p3 (cons p3 (cons p8 (cons p12 (empty))))))))))) (by decide +kernel)
private lemma p336 : Nat.Prime 11696987 := 
  cert 11696987 2 24 _ (cons p0 (cons p3 (cons p3 (cons p3 (cons p6 (cons p6 (cons p16 (empty)))))))) (by decide +kernel)
private lemma p337 : Nat.Prime 11698201 := 
  cert 11698201 26 24 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p2 (cons p18 (cons p24 (empty)))))))))) (by decide +kernel)
private lemma p338 : Nat.Prime 12008657 := 
  cert 12008657 3 24 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p4 (cons p10 (cons p10 (cons p19 (empty))))))))) (by decide +kernel)
private lemma p339 : Nat.Prime 12009377 := 
  cert 12009377 3 24 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p15 (cons p20 (cons p24 (empty))))))))) (by decide +kernel)
private lemma p340 : Nat.Prime 12357379 := 
  cert 12357379 2 24 _ (cons p0 (cons p1 (cons p1 (cons p4 (cons p33 (cons p67 (empty))))))) (by decide +kernel)
private lemma p341 : Nat.Prime 12648529 := 
  cert 12648529 14 24 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p7 (cons p8 (cons p18 (empty))))))))))) (by decide +kernel)
private lemma p342 : Nat.Prime 12649561 := 
  cert 12649561 26 24 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p3 (cons p4 (cons p11 (cons p11 (empty)))))))))) (by decide +kernel)
private lemma p343 : Nat.Prime 13268663 := 
  cert 13268663 5 24 _ (cons p0 (cons p4 (cons p33 (cons p143 (empty))))) (by decide +kernel)
private lemma p344 : Nat.Prime 13651741 := 
  cert 13651741 6 24 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p15 (cons p15 (empty))))))))))) (by decide +kernel)
private lemma p345 : Nat.Prime 13652497 := 
  cert 13652497 5 24 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p4 (cons p5 (cons p5 (cons p6 (empty)))))))))))) (by decide +kernel)
private lemma p346 : Nat.Prime 13996291 := 
  cert 13996291 19 24 _ (cons p0 (cons p1 (cons p2 (cons p3 (cons p4 (cons p20 (cons p22 (empty)))))))) (by decide +kernel)
private lemma p347 : Nat.Prime 13998043 := 
  cert 13998043 2 24 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p15 (cons p18 (cons p20 (empty)))))))) (by decide +kernel)
private lemma p348 : Nat.Prime 14045107 := 
  cert 14045107 2 24 _ (cons p0 (cons p1 (cons p9 (cons p15 (cons p102 (empty)))))) (by decide +kernel)
private lemma p349 : Nat.Prime 15531317 := 
  cert 15531317 2 24 _ (cons p0 (cons p0 (cons p94 (cons p137 (empty))))) (by decide +kernel)
private lemma p350 : Nat.Prime 15812483 := 
  cert 15812483 2 24 _ (cons p0 (cons p3 (cons p6 (cons p9 (cons p9 (cons p21 (empty))))))) (by decide +kernel)
private lemma p351 : Nat.Prime 15813991 := 
  cert 15813991 3 24 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p9 (cons p20 (cons p22 (empty)))))))) (by decide +kernel)
private lemma p352 : Nat.Prime 15907781 := 
  cert 15907781 3 24 _ (cons p0 (cons p0 (cons p2 (cons p3 (cons p11 (cons p11 (cons p22 (empty)))))))) (by decide +kernel)
private lemma p353 : Nat.Prime 16669073 := 
  cert 16669073 3 24 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (cons p10 (cons p145 (empty)))))))) (by decide +kernel)
private lemma p354 : Nat.Prime 16974443 := 
  cert 16974443 2 25 _ (cons p0 (cons p326 (empty))) (by decide +kernel)
private lemma p355 : Nat.Prime 16974829 := 
  cert 16974829 2 25 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p5 (cons p7 (cons p8 (cons p22 (empty))))))))) (by decide +kernel)
private lemma p356 : Nat.Prime 17104543 := 
  cert 17104543 6 25 _ (cons p0 (cons p1 (cons p3 (cons p5 (cons p189 (empty)))))) (by decide +kernel)
private lemma p357 : Nat.Prime 18190559 := 
  cert 18190559 7 25 _ (cons p0 (cons p328 (empty))) (by decide +kernel)
private lemma p358 : Nat.Prime 18191707 := 
  cert 18191707 2 25 _ (cons p0 (cons p1 (cons p5 (cons p16 (cons p16 (cons p18 (empty))))))) (by decide +kernel)
private lemma p359 : Nat.Prime 18654659 := 
  cert 18654659 2 25 _ (cons p0 (cons p4 (cons p43 (cons p142 (empty))))) (by decide +kernel)
private lemma p360 : Nat.Prime 19464901 := 
  cert 19464901 6 25 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (cons p3 (cons p5 (cons p8 (cons p10 (empty)))))))))) (by decide +kernel)
private lemma p361 : Nat.Prime 19465601 := 
  cert 19465601 17 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p2 (cons p3 (cons p4 (cons p21 (empty))))))))))))) (by decide +kernel)
private lemma p362 : Nat.Prime 19901701 := 
  cert 19901701 10 25 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p3 (cons p5 (empty)))))))))))))) (by decide +kernel)
private lemma p363 : Nat.Prime 19903451 := 
  cert 19903451 2 25 _ (cons p0 (cons p2 (cons p2 (cons p3 (cons p7 (cons p12 (cons p20 (empty)))))))) (by decide +kernel)
private lemma p364 : Nat.Prime 21253849 := 
  cert 21253849 17 25 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (cons p3 (cons p4 (cons p10 (cons p15 (empty)))))))))) (by decide +kernel)
private lemma p365 : Nat.Prime 21254143 := 
  cert 21254143 5 25 _ (cons p0 (cons p1 (cons p3 (cons p3 (cons p5 (cons p18 (cons p22 (empty)))))))) (by decide +kernel)
private lemma p366 : Nat.Prime 21254279 := 
  cert 21254279 7 25 _ (cons p0 (cons p16 (cons p55 (cons p78 (empty))))) (by decide +kernel)
private lemma p367 : Nat.Prime 22187569 := 
  cert 22187569 11 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p5 (cons p10 (cons p10 (cons p11 (empty)))))))))) (by decide +kernel)
private lemma p368 : Nat.Prime 22188557 := 
  cert 22188557 2 25 _ (cons p0 (cons p0 (cons p5 (cons p15 (cons p22 (cons p24 (empty))))))) (by decide +kernel)
private lemma p369 : Nat.Prime 22663649 := 
  cert 22663649 3 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (cons p8 (cons p15 (cons p22 (empty)))))))))) (by decide +kernel)
private lemma p370 : Nat.Prime 22665217 := 
  cert 22665217 15 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (cons p6 (cons p10 (empty)))))))))))))))) (by decide +kernel)
private lemma p371 : Nat.Prime 23226677 := 
  cert 23226677 2 25 _ (cons p0 (cons p0 (cons p4 (cons p4 (cons p11 (cons p98 (empty))))))) (by decide +kernel)
private lemma p372 : Nat.Prime 24715469 := 
  cert 24715469 2 25 _ (cons p0 (cons p0 (cons p26 (cons p48 (cons p50 (empty)))))) (by decide +kernel)
private lemma p373 : Nat.Prime 24813253 := 
  cert 24813253 2 25 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p251 (empty)))))) (by decide +kernel)
private lemma p374 : Nat.Prime 25152797 := 
  cert 25152797 2 25 _ (cons p0 (cons p0 (cons p312 (empty)))) (by decide +kernel)
private lemma p375 : Nat.Prime 25154449 := 
  cert 25154449 13 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p4 (cons p4 (cons p17 (cons p19 (empty)))))))))) (by decide +kernel)
private lemma p376 : Nat.Prime 25857361 := 
  cert 25857361 11 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p172 (empty)))))))))) (by decide +kernel)
private lemma p377 : Nat.Prime 28934011 := 
  cert 28934011 3 25 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p3 (cons p3 (empty))))))))))))))) (by decide +kernel)
private lemma p378 : Nat.Prime 28934497 := 
  cert 28934497 13 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p17 (cons p17 (empty))))))))))))) (by decide +kernel)
private lemma p379 : Nat.Prime 29431991 := 
  cert 29431991 7 25 _ (cons p0 (cons p2 (cons p3 (cons p241 (empty))))) (by decide +kernel)
private lemma p380 : Nat.Prime 30079999 := 
  cert 30079999 6 25 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p5 (cons p8 (cons p8 (empty)))))))))))) (by decide +kernel)
private lemma p381 : Nat.Prime 30080321 := 
  cert 30080321 3 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p8 (cons p17 (cons p18 (empty))))))))))) (by decide +kernel)
private lemma p382 : Nat.Prime 30664063 := 
  cert 30664063 3 25 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p4 (cons p4 (cons p5 (cons p7 (cons p7 (empty)))))))))) (by decide +kernel)
private lemma p383 : Nat.Prime 30665377 := 
  cert 30665377 10 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p3 (cons p3 (cons p12 (cons p15 (empty)))))))))))) (by decide +kernel)
private lemma p384 : Nat.Prime 31284593 := 
  cert 31284593 3 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p273 (empty)))))) (by decide +kernel)
private lemma p385 : Nat.Prime 31854833 := 
  cert 31854833 3 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p274 (empty)))))) (by decide +kernel)
private lemma p386 : Nat.Prime 31855133 := 
  cert 31855133 2 25 _ (cons p0 (cons p0 (cons p324 (empty)))) (by decide +kernel)
private lemma p387 : Nat.Prime 32240693 := 
  cert 32240693 2 25 _ (cons p0 (cons p0 (cons p4 (cons p4 (cons p9 (cons p121 (empty))))))) (by decide +kernel)
private lemma p388 : Nat.Prime 32967673 := 
  cert 32967673 13 25 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p88 (cons p107 (empty))))))) (by decide +kernel)
private lemma p389 : Nat.Prime 32968063 := 
  cert 32968063 7 25 _ (cons p0 (cons p1 (cons p1 (cons p8 (cons p210 (empty)))))) (by decide +kernel)
private lemma p390 : Nat.Prime 33230807 := 
  cert 33230807 5 25 _ (cons p0 (cons p3 (cons p16 (cons p194 (empty))))) (by decide +kernel)
private lemma p391 : Nat.Prime 36264497 := 
  cert 36264497 3 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p280 (empty)))))) (by decide +kernel)
private lemma p392 : Nat.Prime 36264911 := 
  cert 36264911 7 26 _ (cons p0 (cons p2 (cons p4 (cons p4 (cons p6 (cons p12 (cons p13 (empty)))))))) (by decide +kernel)
private lemma p393 : Nat.Prime 37309319 := 
  cert 37309319 11 26 _ (cons p0 (cons p359 (empty))) (by decide +kernel)
private lemma p394 : Nat.Prime 38272501 := 
  cert 38272501 13 26 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (empty))))))))))))))) (by decide +kernel)
private lemma p395 : Nat.Prime 38272849 := 
  cert 38272849 7 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p6 (cons p6 (cons p10 (cons p23 (empty)))))))))) (by decide +kernel)
private lemma p396 : Nat.Prime 39614941 := 
  cert 39614941 2 26 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p206 (empty)))))))) (by decide +kernel)
private lemma p397 : Nat.Prime 40031531 := 
  cert 40031531 6 26 _ (cons p0 (cons p2 (cons p3 (cons p3 (cons p3 (cons p4 (cons p95 (empty)))))))) (by decide +kernel)
private lemma p398 : Nat.Prime 41781067 := 
  cert 41781067 5 26 _ (cons p0 (cons p1 (cons p11 (cons p15 (cons p15 (cons p18 (empty))))))) (by decide +kernel)
private lemma p399 : Nat.Prime 41783281 := 
  cert 41783281 26 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p3 (cons p3 (cons p4 (cons p6 (cons p7 (empty)))))))))))) (by decide +kernel)
private lemma p400 : Nat.Prime 42157891 := 
  cert 42157891 2 26 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p242 (empty)))))) (by decide +kernel)
private lemma p401 : Nat.Prime 42301631 := 
  cert 42301631 11 26 _ (cons p0 (cons p2 (cons p3 (cons p249 (empty))))) (by decide +kernel)
private lemma p402 : Nat.Prime 42302363 := 
  cert 42302363 2 26 _ (cons p0 (cons p99 (cons p176 (empty)))) (by decide +kernel)
private lemma p403 : Nat.Prime 42508511 := 
  cert 42508511 11 26 _ (cons p0 (cons p2 (cons p4 (cons p4 (cons p7 (cons p13 (cons p13 (empty)))))))) (by decide +kernel)
private lemma p404 : Nat.Prime 42508559 := 
  cert 42508559 7 26 _ (cons p0 (cons p366 (empty))) (by decide +kernel)
private lemma p405 : Nat.Prime 43986889 := 
  cert 43986889 13 26 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p4 (cons p4 (cons p4 (cons p6 (empty))))))))))))) (by decide +kernel)
private lemma p406 : Nat.Prime 43987501 := 
  cert 43987501 2 26 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p6 (cons p8 (empty)))))))))))) (by decide +kernel)
private lemma p407 : Nat.Prime 46267687 := 
  cert 46267687 3 26 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p10 (cons p11 (cons p22 (empty)))))))))) (by decide +kernel)
private lemma p408 : Nat.Prime 46268501 := 
  cert 46268501 2 26 _ (cons p0 (cons p0 (cons p2 (cons p2 (cons p2 (cons p11 (cons p12 (cons p17 (empty))))))))) (by decide +kernel)
private lemma p409 : Nat.Prime 46461671 := 
  cert 46461671 7 26 _ (cons p0 (cons p2 (cons p302 (empty)))) (by decide +kernel)
private lemma p410 : Nat.Prime 46633927 := 
  cert 46633927 3 26 _ (cons p0 (cons p1 (cons p8 (cons p40 (cons p111 (empty)))))) (by decide +kernel)
private lemma p411 : Nat.Prime 47722001 := 
  cert 47722001 3 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p2 (cons p2 (cons p27 (cons p45 (empty)))))))))) (by decide +kernel)
private lemma p412 : Nat.Prime 48024979 := 
  cert 48024979 10 26 _ (cons p0 (cons p1 (cons p325 (empty)))) (by decide +kernel)
private lemma p413 : Nat.Prime 48025069 := 
  cert 48025069 2 26 _ (cons p0 (cons p0 (cons p1 (cons p3 (cons p5 (cons p5 (cons p6 (cons p43 (empty))))))))) (by decide +kernel)
private lemma p414 : Nat.Prime 48029977 := 
  cert 48029977 10 26 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p227 (empty)))))))) (by decide +kernel)
private lemma p415 : Nat.Prime 49429517 := 
  cert 49429517 2 26 _ (cons p0 (cons p0 (cons p340 (empty)))) (by decide +kernel)
private lemma p416 : Nat.Prime 49430939 := 
  cert 49430939 2 26 _ (cons p0 (cons p372 (empty))) (by decide +kernel)
private lemma p417 : Nat.Prime 50447953 := 
  cert 50447953 5 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p45 (cons p104 (empty))))))))) (by decide +kernel)
private lemma p418 : Nat.Prime 50565577 := 
  cert 50565577 5 26 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p90 (cons p119 (empty))))))) (by decide +kernel)
private lemma p419 : Nat.Prime 51894001 := 
  cert 51894001 14 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p2 (cons p10 (cons p10 (empty))))))))))))) (by decide +kernel)
private lemma p420 : Nat.Prime 51895901 := 
  cert 51895901 2 26 _ (cons p0 (cons p0 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p6 (cons p23 (empty)))))))))) (by decide +kernel)
private lemma p421 : Nat.Prime 54438421 := 
  cert 54438421 14 26 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p6 (cons p7 (cons p15 (cons p15 (empty))))))))) (by decide +kernel)
private lemma p422 : Nat.Prime 54440863 := 
  cert 54440863 3 26 _ (cons p0 (cons p1 (cons p3 (cons p3 (cons p8 (cons p22 (cons p24 (empty)))))))) (by decide +kernel)
private lemma p423 : Nat.Prime 54950501 := 
  cert 54950501 2 26 _ (cons p0 (cons p0 (cons p2 (cons p2 (cons p2 (cons p4 (cons p24 (cons p26 (empty))))))))) (by decide +kernel)
private lemma p424 : Nat.Prime 54951161 := 
  cert 54951161 3 26 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p4 (cons p19 (cons p109 (empty)))))))) (by decide +kernel)
private lemma p425 : Nat.Prime 56180429 := 
  cert 56180429 2 26 _ (cons p0 (cons p0 (cons p348 (empty)))) (by decide +kernel)
private lemma p426 : Nat.Prime 56182699 := 
  cert 56182699 2 26 _ (cons p0 (cons p1 (cons p1 (cons p4 (cons p5 (cons p5 (cons p8 (cons p20 (empty))))))))) (by decide +kernel)
private lemma p427 : Nat.Prime 56514343 := 
  cert 56514343 5 26 _ (cons p0 (cons p1 (cons p33 (cons p204 (empty))))) (by decide +kernel)
private lemma p428 : Nat.Prime 57586279 := 
  cert 57586279 11 26 _ (cons p0 (cons p1 (cons p125 (cons p139 (empty))))) (by decide +kernel)
private lemma p429 : Nat.Prime 58285987 := 
  cert 58285987 2 26 _ (cons p0 (cons p1 (cons p4 (cons p256 (empty))))) (by decide +kernel)
private lemma p430 : Nat.Prime 58863521 := 
  cert 58863521 3 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p6 (cons p6 (cons p7 (cons p18 (empty))))))))))) (by decide +kernel)
private lemma p431 : Nat.Prime 58863983 := 
  cert 58863983 5 26 _ (cons p0 (cons p379 (empty))) (by decide +kernel)
private lemma p432 : Nat.Prime 59293873 := 
  cert 59293873 5 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p4 (cons p4 (cons p12 (cons p22 (empty))))))))))) (by decide +kernel)
private lemma p433 : Nat.Prime 62569187 := 
  cert 62569187 2 26 _ (cons p0 (cons p384 (empty))) (by decide +kernel)
private lemma p434 : Nat.Prime 62570881 := 
  cert 62570881 29 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p6 (cons p19 (empty))))))))))))))) (by decide +kernel)
private lemma p435 : Nat.Prime 64480901 := 
  cert 64480901 2 26 _ (cons p0 (cons p0 (cons p2 (cons p2 (cons p4 (cons p4 (cons p20 (cons p20 (empty))))))))) (by decide +kernel)
private lemma p436 : Nat.Prime 64481387 := 
  cert 64481387 2 26 _ (cons p0 (cons p387 (empty))) (by decide +kernel)
private lemma p437 : Nat.Prime 68417623 := 
  cert 68417623 5 27 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p3 (cons p3 (cons p5 (cons p5 (cons p6 (empty)))))))))))) (by decide +kernel)
private lemma p438 : Nat.Prime 68418173 := 
  cert 68418173 2 27 _ (cons p0 (cons p0 (cons p356 (empty)))) (by decide +kernel)
private lemma p439 : Nat.Prime 70701017 := 
  cert 70701017 3 27 _ (cons p0 (cons p0 (cons p0 (cons p106 (cons p151 (empty)))))) (by decide +kernel)
private lemma p440 : Nat.Prime 70710413 := 
  cert 70710413 2 27 _ (cons p0 (cons p0 (cons p6 (cons p33 (cons p162 (empty)))))) (by decide +kernel)
private lemma p441 : Nat.Prime 72200803 := 
  cert 72200803 2 27 _ (cons p0 (cons p1 (cons p6 (cons p64 (cons p110 (empty)))))) (by decide +kernel)
private lemma p442 : Nat.Prime 72201229 := 
  cert 72201229 2 27 _ (cons p0 (cons p0 (cons p1 (cons p4 (cons p34 (cons p135 (empty))))))) (by decide +kernel)
private lemma p443 : Nat.Prime 73558817 := 
  cert 73558817 3 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p281 (empty))))))) (by decide +kernel)
private lemma p444 : Nat.Prime 73560961 := 
  cert 73560961 13 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p4 (cons p13 (empty)))))))))))))))) (by decide +kernel)
private lemma p445 : Nat.Prime 74617901 := 
  cert 74617901 3 27 _ (cons p0 (cons p0 (cons p2 (cons p2 (cons p3 (cons p11 (cons p13 (cons p18 (empty))))))))) (by decide +kernel)
private lemma p446 : Nat.Prime 74618639 := 
  cert 74618639 7 27 _ (cons p0 (cons p393 (empty))) (by decide +kernel)
private lemma p447 : Nat.Prime 76205317 := 
  cert 76205317 2 27 _ (cons p0 (cons p0 (cons p1 (cons p4 (cons p4 (cons p10 (cons p108 (empty)))))))) (by decide +kernel)
private lemma p448 : Nat.Prime 79170251 := 
  cert 79170251 2 27 _ (cons p0 (cons p2 (cons p2 (cons p2 (cons p233 (empty)))))) (by decide +kernel)
private lemma p449 : Nat.Prime 80062669 := 
  cert 80062669 10 27 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p3 (cons p3 (cons p12 (cons p12 (empty)))))))))))) (by decide +kernel)
private lemma p450 : Nat.Prime 80063063 := 
  cert 80063063 5 27 _ (cons p0 (cons p397 (empty))) (by decide +kernel)
private lemma p451 : Nat.Prime 81181193 := 
  cert 81181193 3 27 _ (cons p0 (cons p0 (cons p0 (cons p332 (empty))))) (by decide +kernel)
private lemma p452 : Nat.Prime 81182821 := 
  cert 81182821 2 27 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p6 (cons p7 (cons p16 (cons p19 (empty))))))))) (by decide +kernel)
private lemma p453 : Nat.Prime 84603263 := 
  cert 84603263 5 27 _ (cons p0 (cons p401 (empty))) (by decide +kernel)
private lemma p454 : Nat.Prime 84604727 := 
  cert 84604727 5 27 _ (cons p0 (cons p402 (empty))) (by decide +kernel)
private lemma p455 : Nat.Prime 86058059 := 
  cert 86058059 2 27 _ (cons p0 (cons p134 (cons p173 (empty)))) (by decide +kernel)
private lemma p456 : Nat.Prime 86937593 := 
  cert 86937593 3 27 _ (cons p0 (cons p0 (cons p0 (cons p3 (cons p6 (cons p9 (cons p14 (cons p18 (empty))))))))) (by decide +kernel)
private lemma p457 : Nat.Prime 86938909 := 
  cert 86938909 6 27 _ (cons p0 (cons p0 (cons p1 (cons p3 (cons p7 (cons p7 (cons p14 (cons p17 (empty))))))))) (by decide +kernel)
private lemma p458 : Nat.Prime 90518513 := 
  cert 90518513 3 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (cons p9 (cons p9 (cons p10 (cons p10 (empty)))))))))) (by decide +kernel)
private lemma p459 : Nat.Prime 90519731 := 
  cert 90519731 7 27 _ (cons p0 (cons p2 (cons p3 (cons p6 (cons p9 (cons p13 (cons p17 (empty)))))))) (by decide +kernel)
private lemma p460 : Nat.Prime 92923777 := 
  cert 92923777 5 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p4 (cons p161 (empty)))))))))))) (by decide +kernel)
private lemma p461 : Nat.Prime 95442887 := 
  cert 95442887 5 27 _ (cons p0 (cons p3 (cons p3 (cons p4 (cons p9 (cons p13 (cons p19 (empty)))))))) (by decide +kernel)
private lemma p462 : Nat.Prime 95444003 := 
  cert 95444003 2 27 _ (cons p0 (cons p411 (empty))) (by decide +kernel)
private lemma p463 : Nat.Prime 96060163 := 
  cert 96060163 2 27 _ (cons p0 (cons p1 (cons p4 (cons p7 (cons p208 (empty)))))) (by decide +kernel)
private lemma p464 : Nat.Prime 97970797 := 
  cert 97970797 2 27 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p3 (cons p3 (cons p4 (cons p4 (cons p6 (empty))))))))))))) (by decide +kernel)
private lemma p465 : Nat.Prime 97973041 := 
  cert 97973041 14 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p4 (cons p6 (cons p11 (cons p16 (empty))))))))))) (by decide +kernel)
private lemma p466 : Nat.Prime 98457913 := 
  cert 98457913 5 27 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p3 (cons p224 (empty)))))))) (by decide +kernel)
private lemma p467 : Nat.Prime 98458303 := 
  cert 98458303 5 27 _ (cons p0 (cons p1 (cons p12 (cons p240 (empty))))) (by decide +kernel)
private lemma p468 : Nat.Prime 99251461 := 
  cert 99251461 2 27 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p3 (cons p3 (cons p4 (cons p4 (cons p10 (empty)))))))))))) (by decide +kernel)
private lemma p469 : Nat.Prime 99253013 := 
  cert 99253013 2 27 _ (cons p0 (cons p0 (cons p373 (empty)))) (by decide +kernel)
private lemma p470 : Nat.Prime 101846161 := 
  cert 101846161 23 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p5 (cons p5 (cons p10 (empty)))))))))))))) (by decide +kernel)
private lemma p471 : Nat.Prime 101848429 := 
  cert 101848429 2 27 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p4 (cons p6 (cons p12 (cons p12 (empty))))))))))) (by decide +kernel)
private lemma p472 : Nat.Prime 102543157 := 
  cert 102543157 2 27 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p288 (empty)))))) (by decide +kernel)
private lemma p473 : Nat.Prime 104263931 := 
  cert 104263931 2 27 _ (cons p0 (cons p2 (cons p69 (cons p182 (empty))))) (by decide +kernel)
private lemma p474 : Nat.Prime 105890809 := 
  cert 105890809 7 27 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p74 (cons p163 (empty))))))) (by decide +kernel)
private lemma p475 : Nat.Prime 107461001 := 
  cert 107461001 3 27 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p2 (cons p2 (cons p12 (cons p128 (empty))))))))) (by decide +kernel)
private lemma p476 : Nat.Prime 108449197 := 
  cert 108449197 2 27 _ (cons p0 (cons p0 (cons p1 (cons p327 (empty))))) (by decide +kernel)
private lemma p477 : Nat.Prime 108540119 := 
  cert 108540119 7 27 _ (cons p0 (cons p148 (cons p169 (empty)))) (by decide +kernel)
private lemma p478 : Nat.Prime 109901003 := 
  cert 109901003 2 27 _ (cons p0 (cons p423 (empty))) (by decide +kernel)
private lemma p479 : Nat.Prime 109902323 := 
  cert 109902323 2 27 _ (cons p0 (cons p424 (empty))) (by decide +kernel)
private lemma p480 : Nat.Prime 110177593 := 
  cert 110177593 5 27 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (cons p32 (cons p144 (empty)))))))) (by decide +kernel)
private lemma p481 : Nat.Prime 113689129 := 
  cert 113689129 37 27 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (cons p250 (empty))))))) (by decide +kernel)
private lemma p482 : Nat.Prime 115500529 := 
  cert 115500529 41 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p4 (cons p5 (cons p19 (cons p21 (empty))))))))))) (by decide +kernel)
private lemma p483 : Nat.Prime 115502689 := 
  cert 115502689 17 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p3 (cons p8 (cons p14 (cons p15 (empty)))))))))))) (by decide +kernel)
private lemma p484 : Nat.Prime 117442631 := 
  cert 117442631 11 27 _ (cons p0 (cons p2 (cons p6 (cons p252 (empty))))) (by decide +kernel)
private lemma p485 : Nat.Prime 118370401 := 
  cert 118370401 11 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (cons p10 (cons p11 (cons p13 (empty)))))))))))) (by decide +kernel)
private lemma p486 : Nat.Prime 118371511 := 
  cert 118371511 3 27 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p6 (cons p6 (cons p11 (cons p12 (empty)))))))))) (by decide +kernel)
private lemma p487 : Nat.Prime 118588373 := 
  cert 118588373 2 27 _ (cons p0 (cons p0 (cons p3 (cons p298 (empty))))) (by decide +kernel)
private lemma p488 : Nat.Prime 121860853 := 
  cert 121860853 2 27 _ (cons p0 (cons p0 (cons p1 (cons p333 (empty))))) (by decide +kernel)
private lemma p489 : Nat.Prime 123878189 := 
  cert 123878189 2 27 _ (cons p0 (cons p0 (cons p3 (cons p65 (cons p170 (empty)))))) (by decide +kernel)
private lemma p490 : Nat.Prime 124250537 := 
  cert 124250537 3 27 _ (cons p0 (cons p0 (cons p0 (cons p349 (empty))))) (by decide +kernel)
private lemma p491 : Nat.Prime 124251833 := 
  cert 124251833 3 27 _ (cons p0 (cons p0 (cons p0 (cons p14 (cons p14 (cons p21 (cons p23 (empty)))))))) (by decide +kernel)
private lemma p492 : Nat.Prime 125619863 := 
  cert 125619863 5 27 _ (cons p0 (cons p17 (cons p37 (cons p156 (empty))))) (by decide +kernel)
private lemma p493 : Nat.Prime 127262249 := 
  cert 127262249 3 27 _ (cons p0 (cons p0 (cons p0 (cons p352 (empty))))) (by decide +kernel)
private lemma p494 : Nat.Prime 127264001 := 
  cert 127264001 3 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p2 (cons p2 (cons p12 (cons p24 (empty)))))))))))))) (by decide +kernel)
private lemma p495 : Nat.Prime 131870693 := 
  cert 131870693 2 27 _ (cons p0 (cons p0 (cons p388 (empty)))) (by decide +kernel)
private lemma p496 : Nat.Prime 131872253 := 
  cert 131872253 2 27 _ (cons p0 (cons p0 (cons p389 (empty)))) (by decide +kernel)
private lemma p497 : Nat.Prime 135419309 := 
  cert 135419309 2 28 _ (cons p0 (cons p0 (cons p7 (cons p8 (cons p209 (empty)))))) (by decide +kernel)
private lemma p498 : Nat.Prime 139221833 := 
  cert 139221833 3 28 _ (cons p0 (cons p0 (cons p0 (cons p123 (cons p160 (empty)))))) (by decide +kernel)
private lemma p499 : Nat.Prime 139222763 := 
  cert 139222763 2 28 _ (cons p0 (cons p3 (cons p331 (empty)))) (by decide +kernel)
private lemma p500 : Nat.Prime 139360063 := 
  cert 139360063 3 28 _ (cons p0 (cons p1 (cons p371 (empty)))) (by decide +kernel)
private lemma p501 : Nat.Prime 141419969 := 
  cert 141419969 3 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p277 (empty)))))))) (by decide +kernel)
private lemma p502 : Nat.Prime 141420827 := 
  cert 141420827 2 28 _ (cons p0 (cons p440 (empty))) (by decide +kernel)
private lemma p503 : Nat.Prime 143054209 := 
  cert 143054209 61 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p4 (cons p15 (cons p19 (empty)))))))))))))) (by decide +kernel)
private lemma p504 : Nat.Prime 143056321 := 
  cert 143056321 37 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p4 (cons p7 (cons p8 (cons p10 (empty))))))))))))) (by decide +kernel)
private lemma p505 : Nat.Prime 143094821 := 
  cert 143094821 2 28 _ (cons p0 (cons p0 (cons p2 (cons p4 (cons p19 (cons p168 (empty))))))) (by decide +kernel)
private lemma p506 : Nat.Prime 143095763 := 
  cert 143095763 2 28 _ (cons p0 (cons p127 (cons p188 (empty)))) (by decide +kernel)
private lemma p507 : Nat.Prime 152409893 := 
  cert 152409893 2 28 _ (cons p0 (cons p0 (cons p24 (cons p239 (empty))))) (by decide +kernel)
private lemma p508 : Nat.Prime 155144651 := 
  cert 155144651 2 28 _ (cons p0 (cons p2 (cons p2 (cons p14 (cons p27 (cons p77 (empty))))))) (by decide +kernel)
private lemma p509 : Nat.Prime 155162681 := 
  cert 155162681 3 28 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p297 (empty)))))) (by decide +kernel)
private lemma p510 : Nat.Prime 158340001 := 
  cert 158340001 22 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p5 (cons p9 (empty)))))))))))))) (by decide +kernel)
private lemma p511 : Nat.Prime 158340503 := 
  cert 158340503 5 28 _ (cons p0 (cons p448 (empty))) (by decide +kernel)
private lemma p512 : Nat.Prime 159305273 := 
  cert 159305273 3 28 _ (cons p0 (cons p0 (cons p0 (cons p3 (cons p3 (cons p7 (cons p20 (cons p56 (empty))))))))) (by decide +kernel)
private lemma p513 : Nat.Prime 159306011 := 
  cert 159306011 6 28 _ (cons p0 (cons p2 (cons p24 (cons p223 (empty))))) (by decide +kernel)
private lemma p514 : Nat.Prime 163665793 := 
  cert 163665793 5 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p8 (cons p9 (cons p19 (empty)))))))))))))) (by decide +kernel)
private lemma p515 : Nat.Prime 163668737 := 
  cert 163668737 6 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (cons p4 (cons p7 (cons p7 (cons p8 (empty)))))))))))))) (by decide +kernel)
private lemma p516 : Nat.Prime 172116349 := 
  cert 172116349 2 28 _ (cons p0 (cons p0 (cons p1 (cons p27 (cons p218 (empty)))))) (by decide +kernel)
private lemma p517 : Nat.Prime 172235309 := 
  cert 172235309 3 28 _ (cons p0 (cons p0 (cons p3 (cons p59 (cons p178 (empty)))))) (by decide +kernel)
private lemma p518 : Nat.Prime 172236101 := 
  cert 172236101 2 28 _ (cons p0 (cons p0 (cons p2 (cons p2 (cons p86 (cons p118 (empty))))))) (by decide +kernel)
private lemma p519 : Nat.Prime 172807741 := 
  cert 172807741 18 28 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p3 (cons p8 (cons p18 (cons p23 (empty)))))))))) (by decide +kernel)
private lemma p520 : Nat.Prime 172808813 := 
  cert 172808813 2 28 _ (cons p0 (cons p0 (cons p4 (cons p4 (cons p18 (cons p20 (cons p20 (empty)))))))) (by decide +kernel)
private lemma p521 : Nat.Prime 174465859 := 
  cert 174465859 17 28 _ (cons p0 (cons p1 (cons p3 (cons p71 (cons p164 (empty)))))) (by decide +kernel)
private lemma p522 : Nat.Prime 178199639 := 
  cert 178199639 7 28 _ (cons p0 (cons p93 (cons p212 (empty)))) (by decide +kernel)
private lemma p523 : Nat.Prime 178453321 := 
  cert 178453321 22 28 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p7 (cons p8 (cons p12 (cons p22 (empty)))))))))) (by decide +kernel)
private lemma p524 : Nat.Prime 178454849 := 
  cert 178454849 3 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p4 (cons p5 (cons p6 (cons p10 (cons p11 (empty)))))))))))) (by decide +kernel)
private lemma p525 : Nat.Prime 184219583 := 
  cert 184219583 5 28 _ (cons p0 (cons p6 (cons p6 (cons p18 (cons p18 (cons p19 (empty))))))) (by decide +kernel)
private lemma p526 : Nat.Prime 184220161 := 
  cert 184220161 14 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p6 (cons p6 (cons p22 (empty))))))))))))))) (by decide +kernel)
private lemma p527 : Nat.Prime 186169073 := 
  cert 186169073 3 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p15 (cons p16 (cons p17 (cons p17 (empty))))))))) (by decide +kernel)
private lemma p528 : Nat.Prime 186170489 := 
  cert 186170489 3 28 _ (cons p0 (cons p0 (cons p0 (cons p3 (cons p9 (cons p9 (cons p16 (cons p18 (empty))))))))) (by decide +kernel)
private lemma p529 : Nat.Prime 192099917 := 
  cert 192099917 2 28 _ (cons p0 (cons p0 (cons p412 (empty)))) (by decide +kernel)
private lemma p530 : Nat.Prime 192100277 := 
  cert 192100277 2 28 _ (cons p0 (cons p0 (cons p413 (empty)))) (by decide +kernel)
private lemma p531 : Nat.Prime 192119909 := 
  cert 192119909 2 28 _ (cons p0 (cons p0 (cons p414 (empty)))) (by decide +kernel)
private lemma p532 : Nat.Prime 200440879 := 
  cert 200440879 6 28 _ (cons p0 (cons p1 (cons p4 (cons p289 (empty))))) (by decide +kernel)
private lemma p533 : Nat.Prime 200441587 := 
  cert 200441587 2 28 _ (cons p0 (cons p1 (cons p36 (cons p63 (cons p73 (empty)))))) (by decide +kernel)
private lemma p534 : Nat.Prime 201791813 := 
  cert 201791813 2 28 _ (cons p0 (cons p0 (cons p417 (empty)))) (by decide +kernel)
private lemma p535 : Nat.Prime 202261879 := 
  cert 202261879 6 28 _ (cons p0 (cons p1 (cons p1 (cons p3 (cons p5 (cons p7 (cons p18 (cons p24 (empty))))))))) (by decide +kernel)
private lemma p536 : Nat.Prime 202262309 := 
  cert 202262309 2 28 _ (cons p0 (cons p0 (cons p418 (empty)))) (by decide +kernel)
private lemma p537 : Nat.Prime 208527001 := 
  cert 208527001 17 28 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (cons p2 (cons p4 (cons p19 (cons p23 (empty))))))))))) (by decide +kernel)
private lemma p538 : Nat.Prime 208527863 := 
  cert 208527863 5 28 _ (cons p0 (cons p473 (empty))) (by decide +kernel)
private lemma p539 : Nat.Prime 212319193 := 
  cert 212319193 5 28 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p45 (cons p193 (empty))))))) (by decide +kernel)
private lemma p540 : Nat.Prime 214920379 := 
  cert 214920379 2 28 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p14 (cons p24 (cons p24 (empty)))))))))) (by decide +kernel)
private lemma p541 : Nat.Prime 214922003 := 
  cert 214922003 2 28 _ (cons p0 (cons p475 (empty))) (by decide +kernel)
private lemma p542 : Nat.Prime 217080239 := 
  cert 217080239 17 28 _ (cons p0 (cons p477 (empty))) (by decide +kernel)
private lemma p543 : Nat.Prime 217082849 := 
  cert 217082849 3 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p11 (cons p14 (cons p14 (cons p22 (empty)))))))))) (by decide +kernel)
private lemma p544 : Nat.Prime 223648349 := 
  cert 223648349 2 28 _ (cons p0 (cons p0 (cons p3 (cons p3 (cons p3 (cons p3 (cons p4 (cons p9 (cons p20 (empty)))))))))) (by decide +kernel)
private lemma p545 : Nat.Prime 223648813 := 
  cert 223648813 2 28 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p9 (cons p9 (cons p22 (cons p23 (empty))))))))) (by decide +kernel)
private lemma p546 : Nat.Prime 230345117 := 
  cert 230345117 2 28 _ (cons p0 (cons p0 (cons p428 (empty)))) (by decide +kernel)
private lemma p547 : Nat.Prime 230347349 := 
  cert 230347349 3 28 _ (cons p0 (cons p0 (cons p3 (cons p4 (cons p6 (cons p9 (cons p11 (cons p12 (empty))))))))) (by decide +kernel)
private lemma p548 : Nat.Prime 234883777 := 
  cert 234883777 5 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p7 (cons p10 (cons p10 (cons p18 (empty)))))))))))) (by decide +kernel)
private lemma p549 : Nat.Prime 234885263 := 
  cert 234885263 5 28 _ (cons p0 (cons p484 (empty))) (by decide +kernel)
private lemma p550 : Nat.Prime 237175493 := 
  cert 237175493 2 28 _ (cons p0 (cons p0 (cons p432 (empty)))) (by decide +kernel)
private lemma p551 : Nat.Prime 237176747 := 
  cert 237176747 2 28 _ (cons p0 (cons p487 (empty))) (by decide +kernel)
private lemma p552 : Nat.Prime 237465589 := 
  cert 237465589 6 28 _ (cons p0 (cons p0 (cons p1 (cons p6 (cons p58 (cons p136 (empty))))))) (by decide +kernel)
private lemma p553 : Nat.Prime 243721139 := 
  cert 243721139 2 28 _ (cons p0 (cons p12 (cons p72 (cons p153 (empty))))) (by decide +kernel)
private lemma p554 : Nat.Prime 247756813 := 
  cert 247756813 5 28 _ (cons p0 (cons p0 (cons p1 (cons p16 (cons p234 (empty)))))) (by decide +kernel)
private lemma p555 : Nat.Prime 251238079 := 
  cert 251238079 3 28 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p3 (cons p5 (cons p9 (cons p12 (cons p13 (empty)))))))))) (by decide +kernel)
private lemma p556 : Nat.Prime 251239727 := 
  cert 251239727 5 28 _ (cons p0 (cons p492 (empty))) (by decide +kernel)
private lemma p557 : Nat.Prime 253130021 := 
  cert 253130021 2 28 _ (cons p0 (cons p0 (cons p2 (cons p4 (cons p5 (cons p18 (cons p100 (empty)))))))) (by decide +kernel)
private lemma p558 : Nat.Prime 263374141 := 
  cert 263374141 2 28 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p10 (cons p11 (cons p13 (cons p23 (empty))))))))) (by decide +kernel)
private lemma p559 : Nat.Prime 263375971 := 
  cert 263375971 11 28 _ (cons p0 (cons p1 (cons p2 (cons p4 (cons p5 (cons p9 (cons p9 (cons p20 (empty))))))))) (by decide +kernel)
private lemma p560 : Nat.Prime 264737873 := 
  cert 264737873 6 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (cons p6 (cons p6 (cons p165 (empty))))))))) (by decide +kernel)
private lemma p561 : Nat.Prime 265846457 := 
  cert 265846457 3 28 _ (cons p0 (cons p0 (cons p0 (cons p390 (empty))))) (by decide +kernel)
private lemma p562 : Nat.Prime 265848337 := 
  cert 265848337 5 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p5 (cons p9 (cons p16 (cons p22 (empty))))))))))) (by decide +kernel)
private lemma p563 : Nat.Prime 266705921 := 
  cert 266705921 6 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p5 (cons p141 (empty)))))))))))))) (by decide +kernel)
private lemma p564 : Nat.Prime 270838619 := 
  cert 270838619 2 29 _ (cons p0 (cons p497 (empty))) (by decide +kernel)
private lemma p565 : Nat.Prime 270841429 := 
  cert 270841429 2 29 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p4 (cons p5 (cons p5 (cons p7 (cons p19 (empty))))))))))) (by decide +kernel)
private lemma p566 : Nat.Prime 276693083 := 
  cert 276693083 2 29 _ (cons p0 (cons p8 (cons p24 (cons p203 (empty))))) (by decide +kernel)
private lemma p567 : Nat.Prime 276694259 := 
  cert 276694259 2 29 _ (cons p0 (cons p114 (cons p205 (empty)))) (by decide +kernel)
private lemma p568 : Nat.Prime 278443667 := 
  cert 278443667 2 29 _ (cons p0 (cons p498 (empty))) (by decide +kernel)
private lemma p569 : Nat.Prime 278445527 := 
  cert 278445527 5 29 _ (cons p0 (cons p499 (empty))) (by decide +kernel)
private lemma p570 : Nat.Prime 282804773 := 
  cert 282804773 2 29 _ (cons p0 (cons p0 (cons p46 (cons p56 (cons p96 (empty)))))) (by decide +kernel)
private lemma p571 : Nat.Prime 284861459 := 
  cert 284861459 6 29 _ (cons p0 (cons p3 (cons p75 (cons p191 (empty))))) (by decide +kernel)
private lemma p572 : Nat.Prime 286189643 := 
  cert 286189643 2 29 _ (cons p0 (cons p505 (empty))) (by decide +kernel)
private lemma p573 : Nat.Prime 286191527 := 
  cert 286191527 5 29 _ (cons p0 (cons p506 (empty))) (by decide +kernel)
private lemma p574 : Nat.Prime 288803213 := 
  cert 288803213 2 29 _ (cons p0 (cons p0 (cons p441 (empty)))) (by decide +kernel)
private lemma p575 : Nat.Prime 288804917 := 
  cert 288804917 2 29 _ (cons p0 (cons p0 (cons p442 (empty)))) (by decide +kernel)
private lemma p576 : Nat.Prime 295294379 := 
  cert 295294379 2 29 _ (cons p0 (cons p8 (cons p313 (empty)))) (by decide +kernel)
private lemma p577 : Nat.Prime 295295051 := 
  cert 295295051 2 29 _ (cons p0 (cons p2 (cons p2 (cons p82 (cons p166 (empty)))))) (by decide +kernel)
private lemma p578 : Nat.Prime 304819787 := 
  cert 304819787 2 29 _ (cons p0 (cons p507 (empty))) (by decide +kernel)
private lemma p579 : Nat.Prime 304821269 := 
  cert 304821269 2 29 _ (cons p0 (cons p0 (cons p447 (empty)))) (by decide +kernel)
private lemma p580 : Nat.Prime 310288333 := 
  cert 310288333 6 29 _ (cons p0 (cons p0 (cons p1 (cons p376 (empty))))) (by decide +kernel)
private lemma p581 : Nat.Prime 310289303 := 
  cert 310289303 5 29 _ (cons p0 (cons p508 (empty))) (by decide +kernel)
private lemma p582 : Nat.Prime 310325363 := 
  cert 310325363 2 29 _ (cons p0 (cons p509 (empty))) (by decide +kernel)
private lemma p583 : Nat.Prime 314710703 := 
  cert 314710703 5 29 _ (cons p0 (cons p8 (cons p314 (empty)))) (by decide +kernel)
private lemma p584 : Nat.Prime 314712011 := 
  cert 314712011 6 29 _ (cons p0 (cons p2 (cons p7 (cons p11 (cons p23 (cons p70 (empty))))))) (by decide +kernel)
private lemma p585 : Nat.Prime 316920041 := 
  cert 316920041 6 29 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p323 (empty)))))) (by decide +kernel)
private lemma p586 : Nat.Prime 318610547 := 
  cert 318610547 2 29 _ (cons p0 (cons p512 (empty))) (by decide +kernel)
private lemma p587 : Nat.Prime 318612023 := 
  cert 318612023 5 29 _ (cons p0 (cons p513 (empty))) (by decide +kernel)
private lemma p588 : Nat.Prime 321367253 := 
  cert 321367253 2 29 _ (cons p0 (cons p0 (cons p6 (cons p23 (cons p200 (empty)))))) (by decide +kernel)
private lemma p589 : Nat.Prime 321367859 := 
  cert 321367859 2 29 _ (cons p0 (cons p3 (cons p14 (cons p243 (empty))))) (by decide +kernel)
private lemma p590 : Nat.Prime 329938129 := 
  cert 329938129 35 29 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p5 (cons p8 (cons p21 (cons p24 (empty))))))))))) (by decide +kernel)
private lemma p591 : Nat.Prime 329940001 := 
  cert 329940001 7 29 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p14 (empty))))))))))))))) (by decide +kernel)
private lemma p592 : Nat.Prime 341898971 := 
  cert 341898971 2 29 _ (cons p0 (cons p2 (cons p3 (cons p3 (cons p3 (cons p214 (empty))))))) (by decide +kernel)
private lemma p593 : Nat.Prime 344470619 := 
  cert 344470619 2 29 _ (cons p0 (cons p517 (empty))) (by decide +kernel)
private lemma p594 : Nat.Prime 344472203 := 
  cert 344472203 2 29 _ (cons p0 (cons p518 (empty))) (by decide +kernel)
private lemma p595 : Nat.Prime 348932141 := 
  cert 348932141 7 29 _ (cons p0 (cons p0 (cons p2 (cons p6 (cons p12 (cons p187 (empty))))))) (by decide +kernel)
private lemma p596 : Nat.Prime 356399279 := 
  cert 356399279 11 29 _ (cons p0 (cons p522 (empty))) (by decide +kernel)
private lemma p597 : Nat.Prime 356402251 := 
  cert 356402251 2 29 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p2 (cons p2 (cons p8 (cons p19 (cons p24 (empty)))))))))) (by decide +kernel)
private lemma p598 : Nat.Prime 371693369 := 
  cert 371693369 3 29 _ (cons p0 (cons p0 (cons p0 (cons p409 (empty))))) (by decide +kernel)
private lemma p599 : Nat.Prime 371695109 := 
  cert 371695109 2 29 _ (cons p0 (cons p0 (cons p460 (empty)))) (by decide +kernel)
private lemma p600 : Nat.Prime 384239819 := 
  cert 384239819 2 29 _ (cons p0 (cons p531 (empty))) (by decide +kernel)
private lemma p601 : Nat.Prime 384240653 := 
  cert 384240653 2 29 _ (cons p0 (cons p0 (cons p463 (empty)))) (by decide +kernel)
private lemma p602 : Nat.Prime 388076081 := 
  cert 388076081 3 29 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p3 (cons p3 (cons p213 (empty))))))))) (by decide +kernel)
private lemma p603 : Nat.Prime 393831653 := 
  cert 393831653 2 29 _ (cons p0 (cons p0 (cons p466 (empty)))) (by decide +kernel)
private lemma p604 : Nat.Prime 393833213 := 
  cert 393833213 2 29 _ (cons p0 (cons p0 (cons p467 (empty)))) (by decide +kernel)
private lemma p605 : Nat.Prime 403583129 := 
  cert 403583129 3 29 _ (cons p0 (cons p0 (cons p0 (cons p5 (cons p6 (cons p15 (cons p16 (cons p20 (empty))))))))) (by decide +kernel)
private lemma p606 : Nat.Prime 403583627 := 
  cert 403583627 2 29 _ (cons p0 (cons p534 (empty))) (by decide +kernel)
private lemma p607 : Nat.Prime 410171851 := 
  cert 410171851 3 29 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p4 (cons p4 (cons p10 (empty)))))))))))))) (by decide +kernel)
private lemma p608 : Nat.Prime 410172629 := 
  cert 410172629 2 29 _ (cons p0 (cons p0 (cons p472 (empty)))) (by decide +kernel)
private lemma p609 : Nat.Prime 416618921 := 
  cert 416618921 6 29 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p10 (cons p39 (cons p112 (empty)))))))) (by decide +kernel)
private lemma p610 : Nat.Prime 423563237 := 
  cert 423563237 2 29 _ (cons p0 (cons p0 (cons p474 (empty)))) (by decide +kernel)
private lemma p611 : Nat.Prime 423565633 := 
  cert 423565633 5 29 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p3 (cons p7 (cons p7 (cons p24 (empty)))))))))))))) (by decide +kernel)
private lemma p612 : Nat.Prime 424639079 := 
  cert 424639079 7 29 _ (cons p0 (cons p14 (cons p301 (empty)))) (by decide +kernel)
private lemma p613 : Nat.Prime 432760799 := 
  cert 432760799 7 29 _ (cons p0 (cons p65 (cons p246 (empty)))) (by decide +kernel)
private lemma p614 : Nat.Prime 432761711 := 
  cert 432761711 7 29 _ (cons p0 (cons p2 (cons p18 (cons p26 (cons p155 (empty)))))) (by decide +kernel)
private lemma p615 : Nat.Prime 433796789 := 
  cert 433796789 2 29 _ (cons p0 (cons p0 (cons p476 (empty)))) (by decide +kernel)
private lemma p616 : Nat.Prime 433799521 := 
  cert 433799521 19 29 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p3 (cons p4 (cons p4 (cons p4 (cons p24 (empty))))))))))))) (by decide +kernel)
private lemma p617 : Nat.Prime 440710373 := 
  cert 440710373 2 29 _ (cons p0 (cons p0 (cons p480 (empty)))) (by decide +kernel)
private lemma p618 : Nat.Prime 440711741 := 
  cert 440711741 2 29 _ (cons p0 (cons p0 (cons p2 (cons p3 (cons p6 (cons p8 (cons p22 (cons p24 (empty))))))))) (by decide +kernel)
private lemma p619 : Nat.Prime 454756517 := 
  cert 454756517 2 29 _ (cons p0 (cons p0 (cons p481 (empty)))) (by decide +kernel)
private lemma p620 : Nat.Prime 454756831 := 
  cert 454756831 3 29 _ (cons p0 (cons p1 (cons p2 (cons p4 (cons p7 (cons p9 (cons p12 (cons p17 (empty))))))))) (by decide +kernel)
private lemma p621 : Nat.Prime 461888641 := 
  cert 461888641 13 29 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p6 (cons p15 (cons p23 (empty)))))))))))))) (by decide +kernel)
private lemma p622 : Nat.Prime 461890001 := 
  cert 461890001 6 29 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p2 (cons p2 (cons p2 (cons p4 (cons p5 (cons p6 (cons p7 (empty))))))))))))) (by decide +kernel)
private lemma p623 : Nat.Prime 474930539 := 
  cert 474930539 2 29 _ (cons p0 (cons p132 (cons p211 (empty)))) (by decide +kernel)
private lemma p624 : Nat.Prime 486620549 := 
  cert 486620549 2 29 _ (cons p0 (cons p0 (cons p152 (cons p183 (empty))))) (by decide +kernel)
private lemma p625 : Nat.Prime 487442279 := 
  cert 487442279 7 29 _ (cons p0 (cons p553 (empty))) (by decide +kernel)
private lemma p626 : Nat.Prime 487443413 := 
  cert 487443413 2 29 _ (cons p0 (cons p0 (cons p488 (empty)))) (by decide +kernel)
private lemma p627 : Nat.Prime 506260043 := 
  cert 506260043 2 29 _ (cons p0 (cons p557 (empty))) (by decide +kernel)
private lemma p628 : Nat.Prime 506262791 := 
  cert 506262791 11 29 _ (cons p0 (cons p2 (cons p4 (cons p4 (cons p7 (cons p7 (cons p7 (cons p17 (empty))))))))) (by decide +kernel)
private lemma p629 : Nat.Prime 529473673 := 
  cert 529473673 5 29 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p3 (cons p5 (cons p12 (cons p20 (empty))))))))))))) (by decide +kernel)
private lemma p630 : Nat.Prime 529475747 := 
  cert 529475747 2 29 _ (cons p0 (cons p560 (empty))) (by decide +kernel)
private lemma p631 : Nat.Prime 533410337 := 
  cert 533410337 3 29 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p353 (empty))))))) (by decide +kernel)
private lemma p632 : Nat.Prime 533411843 := 
  cert 533411843 2 29 _ (cons p0 (cons p563 (empty))) (by decide +kernel)
private lemma p633 : Nat.Prime 553386167 := 
  cert 553386167 5 30 _ (cons p0 (cons p566 (empty))) (by decide +kernel)
private lemma p634 : Nat.Prime 553388519 := 
  cert 553388519 13 30 _ (cons p0 (cons p567 (empty))) (by decide +kernel)
private lemma p635 : Nat.Prime 557440253 := 
  cert 557440253 2 30 _ (cons p0 (cons p0 (cons p500 (empty)))) (by decide +kernel)
private lemma p636 : Nat.Prime 557442001 := 
  cert 557442001 11 30 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p2 (cons p10 (cons p11 (empty))))))))))))))) (by decide +kernel)
private lemma p637 : Nat.Prime 565608137 := 
  cert 565608137 3 30 _ (cons p0 (cons p0 (cons p0 (cons p439 (empty))))) (by decide +kernel)
private lemma p638 : Nat.Prime 565609547 := 
  cert 565609547 2 30 _ (cons p0 (cons p570 (empty))) (by decide +kernel)
private lemma p639 : Nat.Prime 569721241 := 
  cert 569721241 7 30 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p4 (cons p4 (cons p4 (cons p9 (cons p12 (empty)))))))))))) (by decide +kernel)
private lemma p640 : Nat.Prime 569722919 := 
  cert 569722919 23 30 _ (cons p0 (cons p571 (empty))) (by decide +kernel)
private lemma p641 : Nat.Prime 590588759 := 
  cert 590588759 13 30 _ (cons p0 (cons p576 (empty))) (by decide +kernel)
private lemma p642 : Nat.Prime 590590103 := 
  cert 590590103 5 30 _ (cons p0 (cons p577 (empty))) (by decide +kernel)
private lemma p643 : Nat.Prime 620649251 := 
  cert 620649251 2 30 _ (cons p0 (cons p2 (cons p2 (cons p2 (cons p5 (cons p7 (cons p7 (cons p8 (cons p8 (empty)))))))))) (by decide +kernel)
private lemma p644 : Nat.Prime 620650727 := 
  cert 620650727 5 30 _ (cons p0 (cons p582 (empty))) (by decide +kernel)
private lemma p645 : Nat.Prime 629421407 := 
  cert 629421407 5 30 _ (cons p0 (cons p583 (empty))) (by decide +kernel)
private lemma p646 : Nat.Prime 629424023 := 
  cert 629424023 5 30 _ (cons p0 (cons p584 (empty))) (by decide +kernel)
private lemma p647 : Nat.Prime 633839057 := 
  cert 633839057 3 30 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p396 (empty)))))) (by decide +kernel)
private lemma p648 : Nat.Prime 633840083 := 
  cert 633840083 2 30 _ (cons p0 (cons p585 (empty))) (by decide +kernel)
private lemma p649 : Nat.Prime 642734507 := 
  cert 642734507 2 30 _ (cons p0 (cons p588 (empty))) (by decide +kernel)
private lemma p650 : Nat.Prime 642735719 := 
  cert 642735719 13 30 _ (cons p0 (cons p589 (empty))) (by decide +kernel)
private lemma p651 : Nat.Prime 674525171 := 
  cert 674525171 2 30 _ (cons p0 (cons p2 (cons p4 (cons p11 (cons p15 (cons p15 (cons p16 (empty)))))))) (by decide +kernel)
private lemma p652 : Nat.Prime 674526257 := 
  cert 674526257 3 30 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p400 (empty)))))) (by decide +kernel)
private lemma p653 : Nat.Prime 683797181 := 
  cert 683797181 2 30 _ (cons p0 (cons p0 (cons p2 (cons p4 (cons p12 (cons p12 (cons p13 (cons p13 (empty))))))))) (by decide +kernel)
private lemma p654 : Nat.Prime 683797943 := 
  cert 683797943 5 30 _ (cons p0 (cons p592 (empty))) (by decide +kernel)
private lemma p655 : Nat.Prime 688464473 := 
  cert 688464473 3 30 _ (cons p0 (cons p0 (cons p0 (cons p455 (empty))))) (by decide +kernel)
private lemma p656 : Nat.Prime 688465397 := 
  cert 688465397 2 30 _ (cons p0 (cons p0 (cons p516 (empty)))) (by decide +kernel)
private lemma p657 : Nat.Prime 697863437 := 
  cert 697863437 2 30 _ (cons p0 (cons p0 (cons p521 (empty)))) (by decide +kernel)
private lemma p658 : Nat.Prime 697864283 := 
  cert 697864283 2 30 _ (cons p0 (cons p595 (empty))) (by decide +kernel)
private lemma p659 : Nat.Prime 746141057 := 
  cert 746141057 3 30 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p309 (empty))))))))) (by decide +kernel)
private lemma p660 : Nat.Prime 746142833 := 
  cert 746142833 3 30 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p410 (empty)))))) (by decide +kernel)
private lemma p661 : Nat.Prime 756056449 := 
  cert 756056449 26 30 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p3 (cons p9 (cons p15 (cons p17 (empty)))))))))))))) (by decide +kernel)
private lemma p662 : Nat.Prime 756058451 := 
  cert 756058451 6 30 _ (cons p0 (cons p2 (cons p2 (cons p3 (cons p7 (cons p12 (cons p14 (cons p16 (empty))))))))) (by decide +kernel)
private lemma p663 : Nat.Prime 776151377 := 
  cert 776151377 3 30 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (cons p3 (cons p3 (cons p4 (cons p5 (cons p8 (cons p13 (empty)))))))))))) (by decide +kernel)
private lemma p664 : Nat.Prime 776152163 := 
  cert 776152163 2 30 _ (cons p0 (cons p602 (empty))) (by decide +kernel)
private lemma p665 : Nat.Prime 801763517 := 
  cert 801763517 2 30 _ (cons p0 (cons p0 (cons p532 (empty)))) (by decide +kernel)
private lemma p666 : Nat.Prime 801766349 := 
  cert 801766349 2 30 _ (cons p0 (cons p0 (cons p533 (empty)))) (by decide +kernel)
private lemma p667 : Nat.Prime 822656251 := 
  cert 822656251 2 30 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (empty))))))))))))))) (by decide +kernel)
private lemma p668 : Nat.Prime 822657107 := 
  cert 822657107 2 30 _ (cons p0 (cons p10 (cons p343 (empty)))) (by decide +kernel)
private lemma p669 : Nat.Prime 833237059 := 
  cert 833237059 2 30 _ (cons p0 (cons p1 (cons p7 (cons p13 (cons p13 (cons p16 (cons p18 (empty)))))))) (by decide +kernel)
private lemma p670 : Nat.Prime 833237843 := 
  cert 833237843 2 30 _ (cons p0 (cons p609 (empty))) (by decide +kernel)
private lemma p671 : Nat.Prime 849276773 := 
  cert 849276773 2 30 _ (cons p0 (cons p0 (cons p539 (empty)))) (by decide +kernel)
private lemma p672 : Nat.Prime 849278159 := 
  cert 849278159 7 30 _ (cons p0 (cons p612 (empty))) (by decide +kernel)
private lemma p673 : Nat.Prime 865521599 := 
  cert 865521599 13 30 _ (cons p0 (cons p613 (empty))) (by decide +kernel)
private lemma p674 : Nat.Prime 865523423 := 
  cert 865523423 5 30 _ (cons p0 (cons p614 (empty))) (by decide +kernel)
private lemma p675 : Nat.Prime 904229489 := 
  cert 904229489 3 30 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p427 (empty)))))) (by decide +kernel)
private lemma p676 : Nat.Prime 904232449 := 
  cert 904232449 19 30 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p3 (cons p6 (cons p6 (cons p24 (empty)))))))))))))))) (by decide +kernel)
private lemma p677 : Nat.Prime 915497857 := 
  cert 915497857 10 30 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p3 (cons p5 (cons p12 (cons p19 (empty))))))))))))))) (by decide +kernel)
private lemma p678 : Nat.Prime 915499069 := 
  cert 915499069 6 30 _ (cons p0 (cons p0 (cons p1 (cons p4 (cons p4 (cons p4 (cons p10 (cons p13 (cons p13 (empty)))))))))) (by decide +kernel)
private lemma p679 : Nat.Prime 932573251 := 
  cert 932573251 2 30 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p2 (cons p3 (cons p6 (cons p13 (empty)))))))))))))) (by decide +kernel)
private lemma p680 : Nat.Prime 932575793 := 
  cert 932575793 3 30 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p429 (empty)))))) (by decide +kernel)
private lemma p681 : Nat.Prime 949861079 := 
  cert 949861079 13 30 _ (cons p0 (cons p623 (empty))) (by decide +kernel)
private lemma p682 : Nat.Prime 949862357 := 
  cert 949862357 2 30 _ (cons p0 (cons p0 (cons p552 (empty)))) (by decide +kernel)
private lemma p683 : Nat.Prime 973241099 := 
  cert 973241099 2 30 _ (cons p0 (cons p624 (empty))) (by decide +kernel)
private lemma p684 : Nat.Prime 973242397 := 
  cert 973242397 6 30 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p3 (cons p7 (cons p10 (cons p21 (cons p22 (empty)))))))))) (by decide +kernel)
private lemma p685 : Nat.Prime 991025513 := 
  cert 991025513 3 30 _ (cons p0 (cons p0 (cons p0 (cons p489 (empty))))) (by decide +kernel)
private lemma p686 : Nat.Prime 991027253 := 
  cert 991027253 2 30 _ (cons p0 (cons p0 (cons p554 (empty)))) (by decide +kernel)

set_option maxHeartbeats 600000 in
private lemma group0 : ∀ i ∈ [103823, 148877, 205379, 226981, 300763, 357911, 389017], Good i :=
  add (verify 103823 p215 p216 [322, 46, 17, 10, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 148877 p220 p221 [385, 52, 19, 10, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 205379 p225 p226 [453, 58, 21, 11, 7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 226981 p229 p230 [476, 60, 21, 11, 7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 300763 p231 p232 [548, 66, 23, 12, 8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 357911 p235 p236 [598, 70, 24, 12, 8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 389017 p237 p238 [623, 72, 24, 13, 8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group7 : ∀ i ∈ [493039, 571787, 704969, 912673, 1030301, 1092727, 1225043], Good i :=
  add (verify 493039 p244 p245 [702, 78, 26, 13, 8, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 571787 p247 p248 [756, 82, 27, 14, 9, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 704969 p253 p254 [839, 88, 28, 14, 9, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 912673 p257 p258 [955, 96, 30, 15, 9, 7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 1030301 p261 p262 [1015, 100, 31, 15, 10, 7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 1092727 p263 p264 [1045, 102, 32, 16, 10, 7, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 1225043 p266 p267 [1106, 106, 33, 16, 10, 7, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group14 : ∀ i ∈ [1295029, 1442897, 2048383, 2248091, 2571353, 2685619, 3307949], Good i :=
  add (verify 1295029 p268 p269 [1137, 108, 33, 16, 10, 7, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 1442897 p271 p272 [1201, 112, 34, 17, 10, 7, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 2048383 p275 p276 [1431, 126, 37, 18, 11, 7, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 2248091 p278 p279 [1499, 130, 38, 18, 11, 8, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 2571353 p284 p285 [1603, 136, 40, 19, 11, 8, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 2685619 p286 p287 [1638, 138, 40, 19, 11, 8, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 3307949 p290 p291 [1818, 148, 42, 20, 12, 8, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group21 : ∀ i ∈ [3442951, 3869893, 4330747, 4657463, 5177717, 5735339, 5929741], Good i :=
  add (verify 3442951 p292 p293 [1855, 150, 43, 20, 12, 8, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 3869893 p295 p296 [1967, 156, 44, 20, 12, 8, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 4330747 p299 p300 [2081, 162, 45, 21, 12, 8, 6, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 4657463 p303 p304 [2158, 166, 46, 21, 12, 8, 6, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 5177717 p305 p306 [2275, 172, 47, 22, 13, 9, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 5735339 p307 p308 [2394, 178, 48, 22, 13, 9, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 5929741 p310 p311 [2435, 180, 49, 22, 13, 9, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group28 : ∀ i ∈ [6967871, 7189057, 7645373, 7880599, 9393931, 11089567, 11697083], Good i :=
  add (verify 6967871 p315 p316 [2639, 190, 51, 23, 13, 9, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 7189057 p317 p318 [2681, 192, 51, 23, 13, 9, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 7645373 p319 p320 [2765, 196, 52, 23, 14, 9, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 7880599 p321 p322 [2807, 198, 52, 23, 14, 9, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 9393931 p329 p330 [3064, 210, 55, 24, 14, 9, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 11089567 p334 p335 [3330, 222, 57, 25, 14, 10, 7, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 11697083 p336 p337 [3420, 226, 58, 25, 15, 10, 7, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group35 : ∀ i ∈ [12008989, 12649337, 13651919, 13997521, 15813251, 16974593, 18191447], Good i :=
  add (verify 12008989 p338 p339 [3465, 228, 58, 26, 15, 10, 7, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 12649337 p341 p342 [3556, 232, 59, 26, 15, 10, 7, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 13651919 p344 p345 [3694, 238, 60, 26, 15, 10, 7, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 13997521 p346 p347 [3741, 240, 61, 26, 15, 10, 7, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 15813251 p350 p351 [3976, 250, 63, 27, 15, 10, 7, 6, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 16974593 p354 p355 [4120, 256, 64, 27, 16, 10, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 18191447 p357 p358 [4265, 262, 65, 28, 16, 10, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group42 : ∀ i ∈ [19465109, 19902511, 21253933, 22188041, 22665187, 25153757, 28934443], Good i :=
  add (verify 19465109 p360 p361 [4411, 268, 66, 28, 16, 10, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 19902511 p362 p363 [4461, 270, 66, 28, 16, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 21253933 p364 p365 [4610, 276, 67, 29, 16, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 22188041 p367 p368 [4710, 280, 68, 29, 16, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 22665187 p369 p370 [4760, 282, 68, 29, 16, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 25153757 p374 p375 [5015, 292, 70, 30, 17, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 28934443 p377 p378 [5379, 306, 73, 31, 17, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group49 : ∀ i ∈ [30080231, 30664297, 31855013, 36264691, 38272753, 41781923, 42508549], Good i :=
  add (verify 30080231 p380 p381 [5484, 310, 74, 31, 17, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 30664297 p382 p383 [5537, 312, 74, 31, 17, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 31855013 p385 p386 [5644, 316, 75, 31, 17, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 36264691 p391 p392 [6022, 330, 77, 32, 18, 12, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 38272753 p394 p395 [6186, 336, 78, 32, 18, 12, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 41781923 p398 p399 [6463, 346, 80, 33, 18, 12, 8, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 42508549 p403 p404 [6519, 348, 80, 33, 18, 12, 8, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group56 : ∀ i ∈ [43986977, 46268279, 49430863, 51895117, 54439939, 56181887, 58863869], Good i :=
  add (verify 43986977 p405 p406 [6632, 352, 81, 33, 18, 12, 9, 7, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 46268279 p407 p408 [6802, 358, 82, 34, 18, 12, 9, 7, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 49430863 p415 p416 [7030, 366, 83, 34, 19, 12, 9, 7, 5, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 51895117 p419 p420 [7203, 372, 84, 34, 19, 12, 9, 7, 5, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 54439939 p421 p422 [7378, 378, 85, 35, 19, 12, 9, 7, 5, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 56181887 p425 p426 [7495, 382, 86, 35, 19, 12, 9, 7, 5, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 58863869 p430 p431 [7672, 388, 87, 35, 19, 12, 9, 7, 5, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group63 : ∀ i ∈ [62570773, 64481201, 68417929, 73560059, 74618461, 80062991, 81182737], Good i :=
  add (verify 62570773 p433 p434 [7910, 396, 88, 36, 19, 12, 9, 7, 6, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 64481201 p435 p436 [8030, 400, 89, 36, 20, 13, 9, 7, 6, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 68417929 p437 p438 [8271, 408, 90, 36, 20, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 73560059 p443 p444 [8576, 418, 92, 37, 20, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 74618461 p445 p446 [8638, 420, 92, 37, 20, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 80062991 p449 p450 [8947, 430, 94, 38, 20, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 81182737 p451 p452 [9010, 432, 94, 38, 20, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group70 : ∀ i ∈ [84604519, 86938307, 90518849, 95443993, 97972181, 99252847, 101847563], Good i :=
  add (verify 84604519 p453 p454 [9198, 438, 95, 38, 20, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 86938307 p456 p457 [9324, 442, 96, 38, 21, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 90518849 p458 p459 [9514, 448, 97, 39, 21, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 95443993 p461 p462 [9769, 456, 98, 39, 21, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 97972181 p464 p465 [9898, 460, 99, 39, 21, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 99252847 p468 p469 [9962, 462, 99, 39, 21, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 101847563 p470 p471 [10091, 466, 100, 39, 21, 13, 10, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group77 : ∀ i ∈ [109902239, 115501303, 118370771, 124251499, 127263527, 131872229, 141420761], Good i :=
  add (verify 109902239 p478 p479 [10483, 478, 102, 40, 21, 14, 10, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 115501303 p482 p483 [10747, 486, 103, 40, 22, 14, 10, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 118370771 p485 p486 [10879, 490, 104, 41, 22, 14, 10, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 124251499 p490 p491 [11146, 498, 105, 41, 22, 14, 10, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 127263527 p493 p494 [11281, 502, 106, 41, 22, 14, 10, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 131872229 p495 p496 [11483, 508, 107, 42, 22, 14, 10, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 141420761 p501 p502 [11892, 520, 109, 42, 22, 14, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group84 : ∀ i ∈ [143055667, 158340421, 163667323, 172808693, 178453547, 184220009, 186169411], Good i :=
  add (verify 143055667 p503 p504 [11960, 522, 109, 42, 22, 14, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 158340421 p510 p511 [12583, 540, 112, 43, 23, 14, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 163667323 p514 p515 [12793, 546, 113, 43, 23, 14, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 172808693 p519 p520 [13145, 556, 114, 44, 23, 15, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 178453547 p523 p524 [13358, 562, 115, 44, 23, 15, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 184220009 p525 p526 [13572, 568, 116, 44, 23, 15, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 186169411 p527 p528 [13644, 570, 116, 45, 23, 15, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group91 : ∀ i ∈ [192100033, 202262003, 208527857, 214921799, 217081801, 223648543, 230346397], Good i :=
  add (verify 192100033 p529 p530 [13860, 576, 117, 45, 24, 15, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 202262003 p535 p536 [14221, 586, 119, 45, 24, 15, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 208527857 p537 p538 [14440, 592, 120, 46, 24, 15, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 214921799 p540 p541 [14660, 598, 121, 46, 24, 15, 11, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 217081801 p542 p543 [14733, 600, 121, 46, 24, 15, 11, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 223648543 p544 p545 [14954, 606, 122, 46, 24, 15, 11, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 230346397 p546 p547 [15177, 612, 123, 47, 24, 15, 11, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group98 : ∀ i ∈ [234885113, 237176659, 251239591, 263374721, 265847707, 270840023, 278445077], Good i :=
  add (verify 234885113 p548 p549 [15325, 616, 123, 47, 24, 15, 11, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 237176659 p550 p551 [15400, 618, 124, 47, 24, 15, 11, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 251239591 p555 p556 [15850, 630, 125, 47, 25, 15, 11, 8, 6, 5, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 263374721 p558 p559 [16228, 640, 127, 48, 25, 15, 11, 8, 6, 5, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 265847707 p561 p562 [16304, 642, 127, 48, 25, 15, 11, 8, 6, 5, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 270840023 p564 p565 [16457, 646, 128, 48, 25, 16, 11, 8, 6, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 278445077 p568 p569 [16686, 652, 129, 48, 25, 16, 11, 8, 6, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group105 : ∀ i ∈ [286191179, 288804781, 304821217, 310288733, 318611987, 329939371, 344472101], Good i :=
  add (verify 286191179 p572 p573 [16917, 658, 130, 49, 25, 16, 11, 8, 7, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 288804781 p574 p575 [16994, 660, 130, 49, 25, 16, 11, 8, 7, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 304821217 p578 p579 [17459, 672, 132, 49, 25, 16, 11, 8, 7, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 310288733 p580 p581 [17615, 676, 132, 49, 26, 16, 11, 8, 7, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 318611987 p586 p587 [17849, 682, 133, 50, 26, 16, 11, 8, 7, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 329939371 p590 p591 [18164, 690, 134, 50, 26, 16, 11, 8, 7, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 344472101 p593 p594 [18559, 700, 136, 50, 26, 16, 11, 8, 7, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group112 : ∀ i ∈ [356400829, 371694959, 384240583, 393832837, 403583419, 410172407, 423564751], Good i :=
  add (verify 356400829 p596 p597 [18878, 708, 137, 51, 26, 16, 11, 8, 7, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 371694959 p598 p599 [19279, 718, 138, 51, 26, 16, 11, 8, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 384240583 p600 p601 [19602, 726, 140, 52, 26, 16, 11, 8, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 393832837 p603 p604 [19845, 732, 140, 52, 27, 16, 11, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 403583419 p605 p606 [20089, 738, 141, 52, 27, 16, 11, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 410172407 p607 p608 [20252, 742, 142, 52, 27, 16, 11, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 423564751 p610 p611 [20580, 750, 143, 53, 27, 17, 11, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group119 : ∀ i ∈ [433798093, 440711081, 454756609, 461889917, 487443403, 506261573, 529475129], Good i :=
  add (verify 433798093 p615 p616 [20827, 756, 144, 53, 27, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 440711081 p617 p618 [20993, 760, 144, 53, 27, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 454756609 p619 p620 [21325, 768, 146, 53, 27, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 461889917 p621 p622 [21491, 772, 146, 54, 27, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 487443403 p625 p626 [22078, 786, 148, 54, 28, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 506261573 p627 p628 [22500, 796, 150, 55, 28, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 529475129 p629 p630 [23010, 808, 151, 55, 28, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group126 : ∀ i ∈ [533411731, 553387661, 557441767, 565609283, 569722789, 590589719, 620650477], Good i :=
  add (verify 533411731 p631 p632 [23095, 810, 151, 55, 28, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 553387661 p633 p634 [23524, 820, 153, 56, 28, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 557441767 p635 p636 [23610, 822, 153, 56, 28, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 565609283 p637 p638 [23782, 826, 154, 56, 28, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 569722789 p639 p640 [23868, 828, 154, 56, 28, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 590589719 p641 p642 [24302, 838, 155, 56, 28, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 620650477 p643 p644 [24912, 852, 157, 57, 29, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group133 : ∀ i ∈ [629422793, 633839779, 642735647, 674526133, 683797841, 688465387, 697864103], Good i :=
  add (verify 629422793 p645 p646 [25088, 856, 158, 57, 29, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 633839779 p647 p648 [25176, 858, 158, 57, 29, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 642735647 p649 p650 [25352, 862, 159, 57, 29, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 674526133 p651 p652 [25971, 876, 161, 58, 29, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 683797841 p653 p654 [26149, 880, 161, 58, 29, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 688465387 p655 p656 [26238, 882, 161, 58, 29, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 697864103 p657 p658 [26417, 886, 162, 58, 29, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group140 : ∀ i ∈ [746142643, 756058031, 776151559, 801765089, 822656953, 833237621, 849278123], Good i :=
  add (verify 746142643 p659 p660 [27315, 906, 165, 59, 30, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 756058031 p661 p662 [27496, 910, 165, 59, 30, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 776151559 p663 p664 [27859, 918, 166, 59, 30, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 801765089 p665 p666 [28315, 928, 168, 60, 30, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 822656953 p667 p668 [28681, 936, 169, 60, 30, 18, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 833237621 p669 p670 [28865, 940, 169, 60, 30, 18, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 849278123 p671 p672 [29142, 946, 170, 61, 30, 18, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group147 : ∀ i ∈ [865523177, 904231063, 915498611, 932574833, 949862087, 973242271, 991026973], Good i :=
  add (verify 865523177 p673 p674 [29419, 952, 171, 61, 30, 18, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 904231063 p675 p676 [30070, 966, 173, 61, 31, 19, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 915498611 p677 p678 [30257, 970, 173, 61, 31, 19, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 932574833 p679 p680 [30538, 976, 174, 62, 31, 19, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 949862087 p681 p682 [30819, 982, 175, 62, 31, 19, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 973242271 p683 p684 [31196, 990, 176, 62, 31, 19, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 991026973 p685 p686 [31480, 996, 177, 62, 31, 19, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  nil

end PowerWindows
open PowerWindows

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_OeisA80101_conjecture_R1_H2_R1_H2_R1.H1 := by
  refine complete _ (chain (chain (chain (chain group0 group7) (chain group14 (chain group21 group28))) (chain (chain group35 (chain group42 group49)) (chain group56 (chain group63 group70)))) (chain (chain (chain group77 group84) (chain group91 (chain group98 group105))) (chain (chain group112 (chain group119 group126)) (chain group133 (chain group140 group147))))) ?_
  exact OMA.R_OeisA80101_conjecture_R1_H2_R1_H2_R1.covered1
