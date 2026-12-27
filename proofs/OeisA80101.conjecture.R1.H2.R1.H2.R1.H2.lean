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
    (test : ∀ b : Fin 1001, b.val.Prime → ∀ e : Fin 30, 4 ≤ e.val →
      100000 < b.val ^ e.val → b.val ^ e.val ≤ 10^9 → b.val ^ e.val ∈ L) :
    OMA.R_OeisA80101_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro p e hp he low high
  have b : p < 1001 := by
    by_contra! h
    have le := (Nat.pow_le_pow_right hp.pos (show 3 ≤ e by omega)).trans high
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
private lemma p30 : Nat.Prime 131 := 
  cert 131 2 8 _ (cons p0 (cons p2 (cons p5 (empty)))) (by decide +kernel)
private lemma p31 : Nat.Prime 137 := 
  cert 137 3 8 _ (cons p0 (cons p0 (cons p0 (cons p6 (empty))))) (by decide +kernel)
private lemma p32 : Nat.Prime 139 := 
  cert 139 2 8 _ (cons p0 (cons p1 (cons p8 (empty)))) (by decide +kernel)
private lemma p33 : Nat.Prime 149 := 
  cert 149 2 8 _ (cons p0 (cons p0 (cons p11 (empty)))) (by decide +kernel)
private lemma p34 : Nat.Prime 157 := 
  cert 157 5 8 _ (cons p0 (cons p0 (cons p1 (cons p5 (empty))))) (by decide +kernel)
private lemma p35 : Nat.Prime 163 := 
  cert 163 2 8 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (empty)))))) (by decide +kernel)
private lemma p36 : Nat.Prime 167 := 
  cert 167 5 8 _ (cons p0 (cons p22 (empty))) (by decide +kernel)
private lemma p37 : Nat.Prime 173 := 
  cert 173 2 8 _ (cons p0 (cons p0 (cons p13 (empty)))) (by decide +kernel)
private lemma p38 : Nat.Prime 179 := 
  cert 179 2 8 _ (cons p0 (cons p23 (empty))) (by decide +kernel)
private lemma p39 : Nat.Prime 193 := 
  cert 193 5 8 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (empty)))))))) (by decide +kernel)
private lemma p40 : Nat.Prime 223 := 
  cert 223 3 8 _ (cons p0 (cons p1 (cons p11 (empty)))) (by decide +kernel)
private lemma p41 : Nat.Prime 227 := 
  cert 227 2 8 _ (cons p0 (cons p29 (empty))) (by decide +kernel)
private lemma p42 : Nat.Prime 229 := 
  cert 229 6 8 _ (cons p0 (cons p0 (cons p1 (cons p7 (empty))))) (by decide +kernel)
private lemma p43 : Nat.Prime 233 := 
  cert 233 3 8 _ (cons p0 (cons p0 (cons p0 (cons p9 (empty))))) (by decide +kernel)
private lemma p44 : Nat.Prime 241 := 
  cert 241 7 8 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (empty))))))) (by decide +kernel)
private lemma p45 : Nat.Prime 293 := 
  cert 293 2 9 _ (cons p0 (cons p0 (cons p20 (empty)))) (by decide +kernel)
private lemma p46 : Nat.Prime 307 := 
  cert 307 5 9 _ (cons p0 (cons p1 (cons p1 (cons p6 (empty))))) (by decide +kernel)
private lemma p47 : Nat.Prime 311 := 
  cert 311 17 9 _ (cons p0 (cons p2 (cons p10 (empty)))) (by decide +kernel)
private lemma p48 : Nat.Prime 347 := 
  cert 347 2 9 _ (cons p0 (cons p37 (empty))) (by decide +kernel)
private lemma p49 : Nat.Prime 359 := 
  cert 359 7 9 _ (cons p0 (cons p38 (empty))) (by decide +kernel)
private lemma p50 : Nat.Prime 373 := 
  cert 373 2 9 _ (cons p0 (cons p0 (cons p1 (cons p10 (empty))))) (by decide +kernel)
private lemma p51 : Nat.Prime 389 := 
  cert 389 2 9 _ (cons p0 (cons p0 (cons p24 (empty)))) (by decide +kernel)
private lemma p52 : Nat.Prime 431 := 
  cert 431 7 9 _ (cons p0 (cons p2 (cons p13 (empty)))) (by decide +kernel)
private lemma p53 : Nat.Prime 433 := 
  cert 433 5 9 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (empty)))))))) (by decide +kernel)
private lemma p54 : Nat.Prime 449 := 
  cert 449 3 9 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (empty)))))))) (by decide +kernel)
private lemma p55 : Nat.Prime 491 := 
  cert 491 2 9 _ (cons p0 (cons p2 (cons p3 (cons p3 (empty))))) (by decide +kernel)
private lemma p56 : Nat.Prime 521 := 
  cert 521 3 10 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p5 (empty)))))) (by decide +kernel)
private lemma p57 : Nat.Prime 523 := 
  cert 523 2 10 _ (cons p0 (cons p1 (cons p1 (cons p9 (empty))))) (by decide +kernel)
private lemma p58 : Nat.Prime 569 := 
  cert 569 3 10 _ (cons p0 (cons p0 (cons p0 (cons p19 (empty))))) (by decide +kernel)
private lemma p59 : Nat.Prime 593 := 
  cert 593 3 10 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p11 (empty)))))) (by decide +kernel)
private lemma p60 : Nat.Prime 619 := 
  cert 619 2 10 _ (cons p0 (cons p1 (cons p26 (empty)))) (by decide +kernel)
private lemma p61 : Nat.Prime 691 := 
  cert 691 3 10 _ (cons p0 (cons p1 (cons p2 (cons p8 (empty))))) (by decide +kernel)
private lemma p62 : Nat.Prime 709 := 
  cert 709 2 10 _ (cons p0 (cons p0 (cons p1 (cons p16 (empty))))) (by decide +kernel)
private lemma p63 : Nat.Prime 809 := 
  cert 809 3 10 _ (cons p0 (cons p0 (cons p0 (cons p25 (empty))))) (by decide +kernel)
private lemma p64 : Nat.Prime 857 := 
  cert 857 3 10 _ (cons p0 (cons p0 (cons p0 (cons p27 (empty))))) (by decide +kernel)
private lemma p65 : Nat.Prime 877 := 
  cert 877 2 10 _ (cons p0 (cons p0 (cons p1 (cons p20 (empty))))) (by decide +kernel)
private lemma p66 : Nat.Prime 883 := 
  cert 883 2 10 _ (cons p0 (cons p1 (cons p1 (cons p3 (cons p3 (empty)))))) (by decide +kernel)
private lemma p67 : Nat.Prime 919 := 
  cert 919 7 10 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p6 (empty)))))) (by decide +kernel)
private lemma p68 : Nat.Prime 997 := 
  cert 997 7 10 _ (cons p0 (cons p0 (cons p1 (cons p22 (empty))))) (by decide +kernel)
private lemma p69 : Nat.Prime 1049 := 
  cert 1049 3 11 _ (cons p0 (cons p0 (cons p0 (cons p30 (empty))))) (by decide +kernel)
private lemma p70 : Nat.Prime 1069 := 
  cert 1069 6 11 _ (cons p0 (cons p0 (cons p1 (cons p23 (empty))))) (by decide +kernel)
private lemma p71 : Nat.Prime 1091 := 
  cert 1091 2 11 _ (cons p0 (cons p2 (cons p28 (empty)))) (by decide +kernel)
private lemma p72 : Nat.Prime 1151 := 
  cert 1151 17 11 _ (cons p0 (cons p2 (cons p2 (cons p8 (empty))))) (by decide +kernel)
private lemma p73 : Nat.Prime 1259 := 
  cert 1259 2 11 _ (cons p0 (cons p6 (cons p11 (empty)))) (by decide +kernel)
private lemma p74 : Nat.Prime 1301 := 
  cert 1301 2 11 _ (cons p0 (cons p0 (cons p2 (cons p2 (cons p5 (empty)))))) (by decide +kernel)
private lemma p75 : Nat.Prime 1451 := 
  cert 1451 2 11 _ (cons p0 (cons p2 (cons p2 (cons p9 (empty))))) (by decide +kernel)
private lemma p76 : Nat.Prime 1483 := 
  cert 1483 2 11 _ (cons p0 (cons p1 (cons p5 (cons p7 (empty))))) (by decide +kernel)
private lemma p77 : Nat.Prime 1531 := 
  cert 1531 2 11 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p6 (empty)))))) (by decide +kernel)
private lemma p78 : Nat.Prime 1621 := 
  cert 1621 2 11 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (empty)))))))) (by decide +kernel)
private lemma p79 : Nat.Prime 1733 := 
  cert 1733 2 11 _ (cons p0 (cons p0 (cons p53 (empty)))) (by decide +kernel)
private lemma p80 : Nat.Prime 2129 := 
  cert 2129 3 12 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (cons p7 (empty))))))) (by decide +kernel)
private lemma p81 : Nat.Prime 2239 := 
  cert 2239 3 12 _ (cons p0 (cons p1 (cons p50 (empty)))) (by decide +kernel)
private lemma p82 : Nat.Prime 2333 := 
  cert 2333 2 12 _ (cons p0 (cons p0 (cons p4 (cons p15 (empty))))) (by decide +kernel)
private lemma p83 : Nat.Prime 2437 := 
  cert 2437 2 12 _ (cons p0 (cons p0 (cons p1 (cons p3 (cons p9 (empty)))))) (by decide +kernel)
private lemma p84 : Nat.Prime 2521 := 
  cert 2521 17 12 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p3 (empty)))))))) (by decide +kernel)
private lemma p85 : Nat.Prime 2677 := 
  cert 2677 2 12 _ (cons p0 (cons p0 (cons p1 (cons p40 (empty))))) (by decide +kernel)
private lemma p86 : Nat.Prime 2741 := 
  cert 2741 2 12 _ (cons p0 (cons p0 (cons p2 (cons p31 (empty))))) (by decide +kernel)
private lemma p87 : Nat.Prime 2833 := 
  cert 2833 5 12 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p16 (empty))))))) (by decide +kernel)
private lemma p88 : Nat.Prime 2837 := 
  cert 2837 2 12 _ (cons p0 (cons p0 (cons p62 (empty)))) (by decide +kernel)
private lemma p89 : Nat.Prime 2903 := 
  cert 2903 5 12 _ (cons p0 (cons p75 (empty))) (by decide +kernel)
private lemma p90 : Nat.Prime 3067 := 
  cert 3067 2 12 _ (cons p0 (cons p1 (cons p3 (cons p20 (empty))))) (by decide +kernel)
private lemma p91 : Nat.Prime 3083 := 
  cert 3083 2 12 _ (cons p0 (cons p8 (cons p18 (empty)))) (by decide +kernel)
private lemma p92 : Nat.Prime 3089 := 
  cert 3089 3 12 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p39 (empty)))))) (by decide +kernel)
private lemma p93 : Nat.Prime 3319 := 
  cert 3319 6 12 _ (cons p0 (cons p1 (cons p3 (cons p21 (empty))))) (by decide +kernel)
private lemma p94 : Nat.Prime 3461 := 
  cert 3461 2 12 _ (cons p0 (cons p0 (cons p2 (cons p37 (empty))))) (by decide +kernel)
private lemma p95 : Nat.Prime 3467 := 
  cert 3467 2 12 _ (cons p0 (cons p79 (empty))) (by decide +kernel)
private lemma p96 : Nat.Prime 3761 := 
  cert 3761 3 12 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p14 (empty))))))) (by decide +kernel)
private lemma p97 : Nat.Prime 3929 := 
  cert 3929 3 12 _ (cons p0 (cons p0 (cons p0 (cons p55 (empty))))) (by decide +kernel)
private lemma p98 : Nat.Prime 4259 := 
  cert 4259 2 13 _ (cons p0 (cons p80 (empty))) (by decide +kernel)
private lemma p99 : Nat.Prime 4397 := 
  cert 4397 2 13 _ (cons p0 (cons p0 (cons p3 (cons p34 (empty))))) (by decide +kernel)
private lemma p100 : Nat.Prime 4483 := 
  cert 4483 2 13 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p22 (empty)))))) (by decide +kernel)
private lemma p101 : Nat.Prime 4831 := 
  cert 4831 3 13 _ (cons p0 (cons p1 (cons p2 (cons p3 (cons p8 (empty)))))) (by decide +kernel)
private lemma p102 : Nat.Prime 5351 := 
  cert 5351 11 13 _ (cons p0 (cons p2 (cons p2 (cons p27 (empty))))) (by decide +kernel)
private lemma p103 : Nat.Prime 5483 := 
  cert 5483 2 13 _ (cons p0 (cons p86 (empty))) (by decide +kernel)
private lemma p104 : Nat.Prime 5807 := 
  cert 5807 5 13 _ (cons p0 (cons p89 (empty))) (by decide +kernel)
private lemma p105 : Nat.Prime 5903 := 
  cert 5903 5 13 _ (cons p0 (cons p5 (cons p41 (empty)))) (by decide +kernel)
private lemma p106 : Nat.Prime 6863 := 
  cert 6863 5 13 _ (cons p0 (cons p14 (cons p20 (empty)))) (by decide +kernel)
private lemma p107 : Nat.Prime 7151 := 
  cert 7151 7 13 _ (cons p0 (cons p2 (cons p2 (cons p4 (cons p5 (empty)))))) (by decide +kernel)
private lemma p108 : Nat.Prime 7333 := 
  cert 7333 6 13 _ (cons p0 (cons p0 (cons p1 (cons p5 (cons p14 (empty)))))) (by decide +kernel)
private lemma p109 : Nat.Prime 7349 := 
  cert 7349 2 13 _ (cons p0 (cons p0 (cons p4 (cons p36 (empty))))) (by decide +kernel)
private lemma p110 : Nat.Prime 7351 := 
  cert 7351 6 13 _ (cons p0 (cons p1 (cons p2 (cons p2 (cons p3 (cons p3 (empty))))))) (by decide +kernel)
private lemma p111 : Nat.Prime 8329 := 
  cert 8329 7 14 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p48 (empty)))))) (by decide +kernel)
private lemma p112 : Nat.Prime 8389 := 
  cert 8389 6 14 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p43 (empty)))))) (by decide +kernel)
private lemma p113 : Nat.Prime 9041 := 
  cert 9041 3 14 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p29 (empty))))))) (by decide +kernel)
private lemma p114 : Nat.Prime 9781 := 
  cert 9781 6 14 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p35 (empty)))))) (by decide +kernel)
private lemma p115 : Nat.Prime 10597 := 
  cert 10597 5 14 _ (cons p0 (cons p0 (cons p1 (cons p66 (empty))))) (by decide +kernel)
private lemma p116 : Nat.Prime 11057 := 
  cert 11057 3 14 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p61 (empty)))))) (by decide +kernel)
private lemma p117 : Nat.Prime 11807 := 
  cert 11807 5 14 _ (cons p0 (cons p105 (empty))) (by decide +kernel)
private lemma p118 : Nat.Prime 12269 := 
  cert 12269 2 14 _ (cons p0 (cons p0 (cons p90 (empty)))) (by decide +kernel)
private lemma p119 : Nat.Prime 13999 := 
  cert 13999 3 14 _ (cons p0 (cons p1 (cons p82 (empty)))) (by decide +kernel)
private lemma p120 : Nat.Prime 14303 := 
  cert 14303 5 14 _ (cons p0 (cons p107 (empty))) (by decide +kernel)
private lemma p121 : Nat.Prime 14561 := 
  cert 14561 6 14 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p3 (cons p5 (empty))))))))) (by decide +kernel)
private lemma p122 : Nat.Prime 14699 := 
  cert 14699 2 14 _ (cons p0 (cons p109 (empty))) (by decide +kernel)
private lemma p123 : Nat.Prime 15073 := 
  cert 15073 5 14 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p34 (empty)))))))) (by decide +kernel)
private lemma p124 : Nat.Prime 24413 := 
  cert 24413 2 15 _ (cons p0 (cons p0 (cons p6 (cons p49 (empty))))) (by decide +kernel)
private lemma p125 : Nat.Prime 31237 := 
  cert 31237 6 15 _ (cons p0 (cons p0 (cons p1 (cons p7 (cons p31 (empty)))))) (by decide +kernel)
private lemma p126 : Nat.Prime 34273 := 
  cert 34273 5 16 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p3 (cons p6 (empty)))))))))) (by decide +kernel)
private lemma p127 : Nat.Prime 34843 := 
  cert 34843 2 16 _ (cons p0 (cons p1 (cons p104 (empty)))) (by decide +kernel)
private lemma p128 : Nat.Prime 47933 := 
  cert 47933 2 16 _ (cons p0 (cons p0 (cons p8 (cons p56 (empty))))) (by decide +kernel)
private lemma p129 : Nat.Prime 52301 := 
  cert 52301 2 16 _ (cons p0 (cons p0 (cons p2 (cons p2 (cons p57 (empty)))))) (by decide +kernel)
private lemma p130 : Nat.Prime 56489 := 
  cert 56489 3 16 _ (cons p0 (cons p0 (cons p0 (cons p8 (cons p46 (empty)))))) (by decide +kernel)
private lemma p131 : Nat.Prime 57973 := 
  cert 57973 5 16 _ (cons p0 (cons p0 (cons p1 (cons p101 (empty))))) (by decide +kernel)
private lemma p132 : Nat.Prime 66343 := 
  cert 66343 5 17 _ (cons p0 (cons p1 (cons p116 (empty)))) (by decide +kernel)
private lemma p133 : Nat.Prime 112831 := 
  cert 112831 12 17 _ (cons p0 (cons p1 (cons p2 (cons p96 (empty))))) (by decide +kernel)
private lemma p134 : Nat.Prime 117239 := 
  cert 117239 11 17 _ (cons p0 (cons p4 (cons p20 (cons p20 (empty))))) (by decide +kernel)
private lemma p135 : Nat.Prime 117577 := 
  cert 117577 5 17 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p8 (cons p19 (empty)))))))) (by decide +kernel)
private lemma p136 : Nat.Prime 117671 := 
  cert 117671 11 17 _ (cons p0 (cons p2 (cons p3 (cons p12 (cons p12 (empty)))))) (by decide +kernel)
private lemma p137 : Nat.Prime 130241 := 
  cert 130241 3 17 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p4 (cons p11 (empty)))))))))) (by decide +kernel)
private lemma p138 : Nat.Prime 130369 := 
  cert 130369 11 17 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (cons p24 (empty)))))))))) (by decide +kernel)
private lemma p139 : Nat.Prime 131059 := 
  cert 131059 2 17 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p63 (empty))))))) (by decide +kernel)
private lemma p140 : Nat.Prime 131101 := 
  cert 131101 17 18 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (cons p7 (cons p8 (empty)))))))) (by decide +kernel)
private lemma p141 : Nat.Prime 143609 := 
  cert 143609 3 18 _ (cons p0 (cons p0 (cons p0 (cons p9 (cons p60 (empty)))))) (by decide +kernel)
private lemma p142 : Nat.Prime 160817 := 
  cert 160817 3 18 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p7 (cons p8 (cons p8 (empty)))))))) (by decide +kernel)
private lemma p143 : Nat.Prime 161071 := 
  cert 161071 11 18 _ (cons p0 (cons p1 (cons p2 (cons p3 (cons p5 (cons p16 (empty))))))) (by decide +kernel)
private lemma p144 : Nat.Prime 177101 := 
  cert 177101 2 18 _ (cons p0 (cons p0 (cons p2 (cons p2 (cons p3 (cons p4 (cons p8 (empty)))))))) (by decide +kernel)
private lemma p145 : Nat.Prime 177217 := 
  cert 177217 5 18 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p5 (cons p19 (empty)))))))))) (by decide +kernel)
private lemma p146 : Nat.Prime 187423 := 
  cert 187423 5 18 _ (cons p0 (cons p1 (cons p125 (empty)))) (by decide +kernel)
private lemma p147 : Nat.Prime 192173 := 
  cert 192173 2 18 _ (cons p0 (cons p0 (cons p27 (cons p54 (empty))))) (by decide +kernel)
private lemma p148 : Nat.Prime 197381 := 
  cert 197381 2 18 _ (cons p0 (cons p0 (cons p2 (cons p19 (cons p32 (empty)))))) (by decide +kernel)
private lemma p149 : Nat.Prime 219311 := 
  cert 219311 11 18 _ (cons p0 (cons p2 (cons p3 (cons p5 (cons p44 (empty)))))) (by decide +kernel)
private lemma p150 : Nat.Prime 241169 := 
  cert 241169 3 18 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p123 (empty)))))) (by decide +kernel)
private lemma p151 : Nat.Prime 261061 := 
  cert 261061 10 18 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p7 (cons p42 (empty))))))) (by decide +kernel)
private lemma p152 : Nat.Prime 262133 := 
  cert 262133 2 18 _ (cons p0 (cons p0 (cons p5 (cons p19 (cons p19 (empty)))))) (by decide +kernel)
private lemma p153 : Nat.Prime 262237 := 
  cert 262237 7 19 _ (cons p0 (cons p0 (cons p1 (cons p5 (cons p12 (cons p12 (empty))))))) (by decide +kernel)
private lemma p154 : Nat.Prime 279553 := 
  cert 279553 10 19 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (cons p5 (empty)))))))))))))) (by decide +kernel)
private lemma p155 : Nat.Prime 279883 := 
  cert 279883 2 19 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p19 (cons p20 (empty))))))) (by decide +kernel)
private lemma p156 : Nat.Prime 325477 := 
  cert 325477 2 19 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p113 (empty)))))) (by decide +kernel)
private lemma p157 : Nat.Prime 341641 := 
  cert 341641 7 19 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p5 (cons p20 (empty))))))))) (by decide +kernel)
private lemma p158 : Nat.Prime 348431 := 
  cert 348431 13 19 _ (cons p0 (cons p2 (cons p127 (empty)))) (by decide +kernel)
private lemma p159 : Nat.Prime 362749 := 
  cert 362749 6 19 _ (cons p0 (cons p0 (cons p1 (cons p7 (cons p11 (cons p13 (empty))))))) (by decide +kernel)
private lemma p160 : Nat.Prime 370091 := 
  cert 370091 2 19 _ (cons p0 (cons p2 (cons p3 (cons p6 (cons p47 (empty)))))) (by decide +kernel)
private lemma p161 : Nat.Prime 371281 := 
  cert 371281 19 19 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p3 (cons p5 (cons p6 (empty)))))))))) (by decide +kernel)
private lemma p162 : Nat.Prime 371359 := 
  cert 371359 15 19 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p5 (cons p8 (cons p8 (empty)))))))) (by decide +kernel)
private lemma p163 : Nat.Prime 390433 := 
  cert 390433 5 19 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (cons p3 (cons p22 (empty)))))))))) (by decide +kernel)
private lemma p164 : Nat.Prime 390721 := 
  cert 390721 23 19 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p4 (cons p11 (empty))))))))))) (by decide +kernel)
private lemma p165 : Nat.Prime 497851 := 
  cert 497851 23 19 _ (cons p0 (cons p1 (cons p2 (cons p2 (cons p93 (empty)))))) (by decide +kernel)
private lemma p166 : Nat.Prime 524197 := 
  cert 524197 2 19 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p121 (empty)))))) (by decide +kernel)
private lemma p167 : Nat.Prime 524287 := 
  cert 524287 3 19 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p3 (cons p7 (cons p20 (empty)))))))) (by decide +kernel)
private lemma p168 : Nat.Prime 524521 := 
  cert 524521 22 20 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p10 (cons p14 (empty))))))))) (by decide +kernel)
private lemma p169 : Nat.Prime 531197 := 
  cert 531197 2 20 _ (cons p0 (cons p0 (cons p12 (cons p12 (cons p21 (empty)))))) (by decide +kernel)
private lemma p170 : Nat.Prime 531571 := 
  cert 531571 3 20 _ (cons p0 (cons p1 (cons p2 (cons p5 (cons p9 (cons p14 (empty))))))) (by decide +kernel)
private lemma p171 : Nat.Prime 598229 := 
  cert 598229 2 20 _ (cons p0 (cons p0 (cons p48 (cons p52 (empty))))) (by decide +kernel)
private lemma p172 : Nat.Prime 621871 := 
  cert 621871 15 20 _ (cons p0 (cons p1 (cons p2 (cons p7 (cons p71 (empty)))))) (by decide +kernel)
private lemma p173 : Nat.Prime 707131 := 
  cert 707131 15 20 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p24 (empty)))))))))) (by decide +kernel)
private lemma p174 : Nat.Prime 707293 := 
  cert 707293 2 20 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p11 (cons p16 (empty))))))))) (by decide +kernel)
private lemma p175 : Nat.Prime 823447 := 
  cert 823447 3 20 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p5 (cons p6 (cons p8 (empty))))))))) (by decide +kernel)
private lemma p176 : Nat.Prime 823601 := 
  cert 823601 6 20 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p2 (cons p9 (cons p19 (empty))))))))) (by decide +kernel)
private lemma p177 : Nat.Prime 923441 := 
  cert 923441 6 20 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p3 (cons p6 (cons p24 (empty))))))))) (by decide +kernel)
private lemma p178 : Nat.Prime 923743 := 
  cert 923743 3 20 _ (cons p0 (cons p1 (cons p1 (cons p7 (cons p11 (cons p20 (empty))))))) (by decide +kernel)
private lemma p179 : Nat.Prime 1048573 := 
  cert 1048573 2 20 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p3 (cons p7 (cons p20 (empty))))))))) (by decide +kernel)
private lemma p180 : Nat.Prime 1049201 := 
  cert 1049201 3 21 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p2 (cons p13 (cons p17 (empty))))))))) (by decide +kernel)
private lemma p181 : Nat.Prime 1223179 := 
  cert 1223179 2 21 _ (cons p0 (cons p1 (cons p4 (cons p13 (cons p52 (empty)))))) (by decide +kernel)
private lemma p182 : Nat.Prime 1419377 := 
  cert 1419377 3 21 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (cons p7 (cons p8 (cons p9 (empty))))))))) (by decide +kernel)
private lemma p183 : Nat.Prime 1419947 := 
  cert 1419947 2 21 _ (cons p0 (cons p4 (cons p7 (cons p13 (cons p21 (empty)))))) (by decide +kernel)
private lemma p184 : Nat.Prime 1588231 := 
  cert 1588231 3 21 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p3 (cons p84 (empty))))))) (by decide +kernel)
private lemma p185 : Nat.Prime 1594297 := 
  cert 1594297 7 21 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p4 (cons p4 (cons p17 (empty)))))))))) (by decide +kernel)
private lemma p186 : Nat.Prime 1594771 := 
  cert 1594771 2 21 _ (cons p0 (cons p1 (cons p2 (cons p6 (cons p15 (cons p16 (empty))))))) (by decide +kernel)
private lemma p187 : Nat.Prime 1771201 := 
  cert 1771201 7 21 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p12 (empty))))))))))))) (by decide +kernel)
private lemma p188 : Nat.Prime 1772473 := 
  cert 1772473 7 21 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p5 (cons p5 (cons p7 (cons p8 (empty))))))))) (by decide +kernel)
private lemma p189 : Nat.Prime 1873021 := 
  cert 1873021 2 21 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p7 (cons p10 (cons p15 (empty)))))))) (by decide +kernel)
private lemma p190 : Nat.Prime 1874503 := 
  cert 1874503 3 21 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p3 (cons p7 (cons p9 (empty)))))))))) (by decide +kernel)
private lemma p191 : Nat.Prime 1953043 := 
  cert 1953043 2 21 _ (cons p0 (cons p1 (cons p3 (cons p3 (cons p3 (cons p5 (cons p20 (empty)))))))) (by decide +kernel)
private lemma p192 : Nat.Prime 1953157 := 
  cert 1953157 7 21 _ (cons p0 (cons p0 (cons p1 (cons p11 (cons p15 (cons p22 (empty))))))) (by decide +kernel)
private lemma p193 : Nat.Prime 2096789 := 
  cert 2096789 2 21 _ (cons p0 (cons p0 (cons p166 (empty)))) (by decide +kernel)
private lemma p194 : Nat.Prime 2097397 := 
  cert 2097397 5 22 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p3 (cons p3 (cons p9 (cons p12 (empty))))))))) (by decide +kernel)
private lemma p195 : Nat.Prime 2154137 := 
  cert 2154137 3 22 _ (cons p0 (cons p0 (cons p0 (cons p45 (cons p67 (empty)))))) (by decide +kernel)
private lemma p196 : Nat.Prime 2441407 := 
  cert 2441407 3 22 _ (cons p0 (cons p1 (cons p4 (cons p19 (cons p56 (empty)))))) (by decide +kernel)
private lemma p197 : Nat.Prime 2475721 := 
  cert 2475721 7 22 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p5 (cons p8 (cons p8 (empty)))))))))) (by decide +kernel)
private lemma p198 : Nat.Prime 2476189 := 
  cert 2476189 14 22 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p4 (cons p5 (cons p5 (cons p11 (empty))))))))) (by decide +kernel)
private lemma p199 : Nat.Prime 2825551 := 
  cert 2825551 3 22 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p3 (cons p5 (cons p8 (empty)))))))))) (by decide +kernel)
private lemma p200 : Nat.Prime 2826463 := 
  cert 2826463 6 22 _ (cons p0 (cons p1 (cons p18 (cons p21 (cons p23 (empty)))))) (by decide +kernel)
private lemma p201 : Nat.Prime 3051779 := 
  cert 3051779 2 22 _ (cons p0 (cons p8 (cons p132 (empty)))) (by decide +kernel)
private lemma p202 : Nat.Prime 3418669 := 
  cert 3418669 6 22 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p4 (cons p23 (cons p24 (empty)))))))) (by decide +kernel)
private lemma p203 : Nat.Prime 3419051 := 
  cert 3419051 2 22 _ (cons p0 (cons p2 (cons p2 (cons p7 (cons p16 (cons p17 (empty))))))) (by decide +kernel)
private lemma p204 : Nat.Prime 4194301 := 
  cert 4194301 7 22 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (cons p4 (cons p10 (cons p12 (empty))))))))) (by decide +kernel)
private lemma p205 : Nat.Prime 4194581 := 
  cert 4194581 3 23 _ (cons p0 (cons p0 (cons p2 (cons p5 (cons p5 (cons p6 (cons p20 (empty)))))))) (by decide +kernel)
private lemma p206 : Nat.Prime 4334023 := 
  cert 4334023 5 23 _ (cons p0 (cons p1 (cons p1 (cons p3 (cons p4 (cons p15 (cons p16 (empty)))))))) (by decide +kernel)
private lemma p207 : Nat.Prime 4782961 := 
  cert 4782961 11 23 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p3 (cons p5 (cons p20 (empty))))))))))) (by decide +kernel)
private lemma p208 : Nat.Prime 4782977 := 
  cert 4782977 3 23 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p4 (cons p13 (cons p21 (empty))))))))))) (by decide +kernel)
private lemma p209 : Nat.Prime 4823381 := 
  cert 4823381 2 23 _ (cons p0 (cons p0 (cons p2 (cons p150 (empty))))) (by decide +kernel)
private lemma p210 : Nat.Prime 4826641 := 
  cert 4826641 43 23 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p3 (cons p5 (cons p5 (cons p6 (empty))))))))))) (by decide +kernel)
private lemma p211 : Nat.Prime 4827241 := 
  cert 4827241 7 23 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p4 (cons p8 (cons p15 (empty)))))))))) (by decide +kernel)
private lemma p212 : Nat.Prime 4878721 := 
  cert 4878721 23 23 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p3 (cons p4 (cons p4 (empty)))))))))))))) (by decide +kernel)
private lemma p213 : Nat.Prime 4879711 := 
  cert 4879711 3 23 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p4 (cons p10 (cons p15 (empty))))))))) (by decide +kernel)
private lemma p214 : Nat.Prime 4892717 := 
  cert 4892717 2 23 _ (cons p0 (cons p0 (cons p181 (empty)))) (by decide +kernel)
private lemma p215 : Nat.Prime 5719079 := 
  cert 5719079 7 23 _ (cons p0 (cons p51 (cons p110 (empty)))) (by decide +kernel)
private lemma p216 : Nat.Prime 5764501 := 
  cert 5764501 6 23 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p2 (cons p3 (cons p17 (empty))))))))))) (by decide +kernel)
private lemma p217 : Nat.Prime 5765491 := 
  cert 5765491 3 23 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p9 (cons p14 (cons p14 (empty)))))))) (by decide +kernel)
private lemma p218 : Nat.Prime 6436151 := 
  cert 6436151 21 23 _ (cons p0 (cons p2 (cons p2 (cons p3 (cons p3 (cons p11 (cons p19 (empty)))))))) (by decide +kernel)
private lemma p219 : Nat.Prime 6436351 := 
  cert 6436351 3 23 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p2 (cons p120 (empty))))))) (by decide +kernel)
private lemma p220 : Nat.Prime 7034341 := 
  cert 7034341 6 23 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p134 (empty)))))) (by decide +kernel)
private lemma p221 : Nat.Prime 7178837 := 
  cert 7178837 2 23 _ (cons p0 (cons p0 (cons p3 (cons p22 (cons p92 (empty)))))) (by decide +kernel)
private lemma p222 : Nat.Prime 7842851 := 
  cert 7842851 2 23 _ (cons p0 (cons p2 (cons p2 (cons p41 (cons p61 (empty)))))) (by decide +kernel)
private lemma p223 : Nat.Prime 7890373 := 
  cert 7890373 6 23 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p3 (cons p3 (cons p3 (cons p19 (empty))))))))))) (by decide +kernel)
private lemma p224 : Nat.Prime 7890611 := 
  cert 7890611 6 23 _ (cons p0 (cons p2 (cons p3 (cons p5 (cons p5 (cons p8 (cons p9 (empty)))))))) (by decide +kernel)
private lemma p225 : Nat.Prime 8071177 := 
  cert 8071177 5 23 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p24 (cons p95 (empty))))))) (by decide +kernel)
private lemma p226 : Nat.Prime 8387809 := 
  cert 8387809 7 23 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p4 (cons p5 (cons p5 (cons p14 (empty))))))))))) (by decide +kernel)
private lemma p227 : Nat.Prime 8388953 := 
  cert 8388953 3 24 _ (cons p0 (cons p0 (cons p0 (cons p4 (cons p5 (cons p108 (empty))))))) (by decide +kernel)
private lemma p228 : Nat.Prime 8389093 := 
  cert 8389093 5 24 _ (cons p0 (cons p0 (cons p1 (cons p6 (cons p6 (cons p12 (cons p16 (empty)))))))) (by decide +kernel)
private lemma p229 : Nat.Prime 9252143 := 
  cert 9252143 5 24 _ (cons p0 (cons p12 (cons p133 (empty)))) (by decide +kernel)
private lemma p230 : Nat.Prime 9765211 := 
  cert 9765211 2 24 _ (cons p0 (cons p1 (cons p2 (cons p3 (cons p3 (cons p3 (cons p5 (cons p20 (empty))))))))) (by decide +kernel)
private lemma p231 : Nat.Prime 9765629 := 
  cert 9765629 2 24 _ (cons p0 (cons p0 (cons p196 (empty)))) (by decide +kernel)
private lemma p232 : Nat.Prime 10255673 := 
  cert 10255673 3 24 _ (cons p0 (cons p0 (cons p0 (cons p3 (cons p13 (cons p98 (empty))))))) (by decide +kernel)
private lemma p233 : Nat.Prime 10761689 := 
  cert 10761689 29 24 _ (cons p0 (cons p0 (cons p0 (cons p3 (cons p147 (empty)))))) (by decide +kernel)
private lemma p234 : Nat.Prime 10839373 := 
  cert 10839373 2 24 _ (cons p0 (cons p0 (cons p1 (cons p11 (cons p124 (empty)))))) (by decide +kernel)
private lemma p235 : Nat.Prime 12116861 := 
  cert 12116861 2 24 _ (cons p0 (cons p0 (cons p2 (cons p3 (cons p8 (cons p15 (cons p19 (empty)))))))) (by decide +kernel)
private lemma p236 : Nat.Prime 12117709 := 
  cert 12117709 6 24 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p9 (cons p15 (cons p20 (empty))))))))) (by decide +kernel)
private lemma p237 : Nat.Prime 13845001 := 
  cert 13845001 17 24 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p19 (empty))))))))))) (by decide +kernel)
private lemma p238 : Nat.Prime 13846141 := 
  cert 13846141 6 24 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p3 (cons p4 (cons p11 (empty)))))))))))) (by decide +kernel)
private lemma p239 : Nat.Prime 14348801 := 
  cert 14348801 3 24 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p2 (cons p7 (cons p16 (empty)))))))))))))) (by decide +kernel)
private lemma p240 : Nat.Prime 14348923 := 
  cert 14348923 17 24 _ (cons p0 (cons p1 (cons p3 (cons p157 (empty))))) (by decide +kernel)
private lemma p241 : Nat.Prime 15189299 := 
  cert 15189299 2 24 _ (cons p0 (cons p85 (cons p88 (empty)))) (by decide +kernel)
private lemma p242 : Nat.Prime 16777027 := 
  cert 16777027 13 24 _ (cons p0 (cons p1 (cons p1 (cons p3 (cons p14 (cons p87 (empty))))))) (by decide +kernel)
private lemma p243 : Nat.Prime 16777153 := 
  cert 16777153 5 24 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p3 (cons p7 (cons p20 (empty))))))))))))) (by decide +kernel)
private lemma p244 : Nat.Prime 16777907 := 
  cert 16777907 2 25 _ (cons p0 (cons p227 (empty))) (by decide +kernel)
private lemma p245 : Nat.Prime 17225867 := 
  cert 17225867 2 25 _ (cons p0 (cons p3 (cons p70 (cons p72 (empty))))) (by decide +kernel)
private lemma p246 : Nat.Prime 17654603 := 
  cert 17654603 5 25 _ (cons p0 (cons p3 (cons p3 (cons p6 (cons p115 (empty)))))) (by decide +kernel)
private lemma p247 : Nat.Prime 18504287 := 
  cert 18504287 5 25 _ (cons p0 (cons p229 (empty))) (by decide +kernel)
private lemma p248 : Nat.Prime 18588179 := 
  cert 18588179 6 25 _ (cons p0 (cons p3 (cons p59 (cons p81 (empty))))) (by decide +kernel)
private lemma p249 : Nat.Prime 19486741 := 
  cert 19486741 10 25 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p3 (cons p5 (cons p13 (cons p22 (empty))))))))) (by decide +kernel)
private lemma p250 : Nat.Prime 19488461 := 
  cert 19488461 2 25 _ (cons p0 (cons p0 (cons p2 (cons p6 (cons p10 (cons p13 (cons p13 (empty)))))))) (by decide +kernel)
private lemma p251 : Nat.Prime 20150131 := 
  cert 20150131 10 25 _ (cons p0 (cons p1 (cons p2 (cons p3 (cons p4 (cons p4 (cons p5 (cons p17 (empty))))))))) (by decide +kernel)
private lemma p252 : Nat.Prime 20151251 := 
  cert 20151251 2 25 _ (cons p0 (cons p2 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p14 (empty)))))))))) (by decide +kernel)
private lemma p253 : Nat.Prime 20509787 := 
  cert 20509787 2 25 _ (cons p0 (cons p4 (cons p6 (cons p9 (cons p10 (cons p17 (empty))))))) (by decide +kernel)
private lemma p254 : Nat.Prime 20511347 := 
  cert 20511347 2 25 _ (cons p0 (cons p232 (empty))) (by decide +kernel)
private lemma p255 : Nat.Prime 20909743 := 
  cert 20909743 5 25 _ (cons p0 (cons p1 (cons p3 (cons p165 (empty))))) (by decide +kernel)
private lemma p256 : Nat.Prime 24137213 := 
  cert 24137213 2 25 _ (cons p0 (cons p0 (cons p4 (cons p6 (cons p8 (cons p8 (cons p17 (empty)))))))) (by decide +kernel)
private lemma p257 : Nat.Prime 24138209 := 
  cert 24138209 3 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p7 (cons p9 (cons p11 (cons p11 (empty)))))))))) (by decide +kernel)
private lemma p258 : Nat.Prime 24413531 := 
  cert 24413531 2 25 _ (cons p0 (cons p2 (cons p6 (cons p141 (empty))))) (by decide +kernel)
private lemma p259 : Nat.Prime 24414233 := 
  cert 24414233 3 25 _ (cons p0 (cons p0 (cons p0 (cons p201 (empty))))) (by decide +kernel)
private lemma p260 : Nat.Prime 25410617 := 
  cert 25410617 3 25 _ (cons p0 (cons p0 (cons p0 (cons p3 (cons p3 (cons p4 (cons p19 (cons p22 (empty))))))))) (by decide +kernel)
private lemma p261 : Nat.Prime 25411697 := 
  cert 25411697 3 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p184 (empty)))))) (by decide +kernel)
private lemma p262 : Nat.Prime 28397401 := 
  cert 28397401 17 25 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (cons p7 (cons p14 (cons p15 (empty)))))))))) (by decide +kernel)
private lemma p263 : Nat.Prime 28398833 := 
  cert 28398833 3 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (cons p3 (cons p4 (cons p11 (cons p23 (empty)))))))))) (by decide +kernel)
private lemma p264 : Nat.Prime 28629121 := 
  cert 28629121 21 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p5 (cons p10 (cons p11 (empty))))))))))))) (by decide +kernel)
private lemma p265 : Nat.Prime 28629329 := 
  cert 28629329 3 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (cons p3 (cons p5 (cons p15 (cons p15 (empty)))))))))) (by decide +kernel)
private lemma p266 : Nat.Prime 30517457 := 
  cert 30517457 3 25 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p42 (cons p111 (empty))))))) (by decide +kernel)
private lemma p267 : Nat.Prime 30805199 := 
  cert 30805199 19 25 _ (cons p0 (cons p16 (cons p151 (empty)))) (by decide +kernel)
private lemma p268 : Nat.Prime 31374281 := 
  cert 31374281 3 25 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p3 (cons p23 (cons p73 (empty)))))))) (by decide +kernel)
private lemma p269 : Nat.Prime 33553417 := 
  cert 33553417 5 25 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p5 (cons p12 (cons p13 (cons p17 (empty))))))))) (by decide +kernel)
private lemma p270 : Nat.Prime 33553661 := 
  cert 33553661 2 25 _ (cons p0 (cons p0 (cons p2 (cons p3 (cons p17 (cons p97 (empty))))))) (by decide +kernel)
private lemma p271 : Nat.Prime 33554743 := 
  cert 33554743 6 26 _ (cons p0 (cons p1 (cons p5 (cons p19 (cons p20 (cons p22 (empty))))))) (by decide +kernel)
private lemma p272 : Nat.Prime 33554771 := 
  cert 33554771 2 26 _ (cons p0 (cons p2 (cons p6 (cons p148 (empty))))) (by decide +kernel)
private lemma p273 : Nat.Prime 35289547 := 
  cert 35289547 2 26 _ (cons p0 (cons p1 (cons p64 (cons p106 (empty))))) (by decide +kernel)
private lemma p274 : Nat.Prime 35309207 := 
  cert 35309207 5 26 _ (cons p0 (cons p246 (empty))) (by decide +kernel)
private lemma p275 : Nat.Prime 35309411 := 
  cert 35309411 2 26 _ (cons p0 (cons p2 (cons p7 (cons p7 (cons p114 (empty)))))) (by decide +kernel)
private lemma p276 : Nat.Prime 38950003 := 
  cert 38950003 3 26 _ (cons p0 (cons p1 (cons p1 (cons p3 (cons p3 (cons p5 (cons p13 (cons p21 (empty))))))))) (by decide +kernel)
private lemma p277 : Nat.Prime 38950739 := 
  cert 38950739 2 26 _ (cons p0 (cons p12 (cons p16 (cons p22 (cons p24 (empty)))))) (by decide +kernel)
private lemma p278 : Nat.Prime 40352581 := 
  cert 40352581 7 26 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p7 (cons p7 (cons p8 (empty)))))))))))) (by decide +kernel)
private lemma p279 : Nat.Prime 40354939 := 
  cert 40354939 2 26 _ (cons p0 (cons p1 (cons p1 (cons p5 (cons p11 (cons p16 (cons p21 (empty)))))))) (by decide +kernel)
private lemma p280 : Nat.Prime 43046401 := 
  cert 43046401 7 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (cons p7 (cons p16 (empty))))))))))))))) (by decide +kernel)
private lemma p281 : Nat.Prime 43048171 := 
  cert 43048171 2 26 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p4 (cons p4 (cons p16 (cons p18 (empty))))))))) (by decide +kernel)
private lemma p282 : Nat.Prime 44119499 := 
  cert 44119499 2 26 _ (cons p0 (cons p9 (cons p37 (cons p99 (empty))))) (by decide +kernel)
private lemma p283 : Nat.Prime 44264873 := 
  cert 44264873 3 26 _ (cons p0 (cons p0 (cons p0 (cons p6 (cons p156 (empty)))))) (by decide +kernel)
private lemma p284 : Nat.Prime 47044801 := 
  cert 47044801 7 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p4 (cons p4 (empty)))))))))))))))) (by decide +kernel)
private lemma p285 : Nat.Prime 47046061 := 
  cert 47046061 2 26 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p14 (cons p18 (cons p22 (empty))))))))) (by decide +kernel)
private lemma p286 : Nat.Prime 47457281 := 
  cert 47457281 3 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p5 (cons p8 (cons p10 (empty))))))))))))))) (by decide +kernel)
private lemma p287 : Nat.Prime 47458997 := 
  cert 47458997 2 26 _ (cons p0 (cons p0 (cons p5 (cons p24 (cons p24 (cons p24 (empty))))))) (by decide +kernel)
private lemma p288 : Nat.Prime 48827063 := 
  cert 48827063 5 26 _ (cons p0 (cons p258 (empty))) (by decide +kernel)
private lemma p289 : Nat.Prime 48828467 := 
  cert 48828467 2 26 _ (cons p0 (cons p259 (empty))) (by decide +kernel)
private lemma p290 : Nat.Prime 51292337 := 
  cert 51292337 3 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p42 (cons p119 (empty))))))) (by decide +kernel)
private lemma p291 : Nat.Prime 61610579 := 
  cert 61610579 2 26 _ (cons p0 (cons p7 (cons p10 (cons p129 (empty))))) (by decide +kernel)
private lemma p292 : Nat.Prime 62741801 := 
  cert 62741801 3 26 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p2 (cons p4 (cons p7 (cons p7 (cons p21 (empty)))))))))) (by decide +kernel)
private lemma p293 : Nat.Prime 62742809 := 
  cert 62742809 3 26 _ (cons p0 (cons p0 (cons p0 (cons p222 (empty))))) (by decide +kernel)
private lemma p294 : Nat.Prime 62747137 := 
  cert 62747137 10 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p6 (cons p23 (empty)))))))))))))))) (by decide +kernel)
private lemma p295 : Nat.Prime 62748563 := 
  cert 62748563 2 26 _ (cons p0 (cons p268 (empty))) (by decide +kernel)
private lemma p296 : Nat.Prime 65036239 := 
  cert 65036239 3 26 _ (cons p0 (cons p1 (cons p234 (empty)))) (by decide +kernel)
private lemma p297 : Nat.Prime 65539049 := 
  cert 65539049 3 26 _ (cons p0 (cons p0 (cons p0 (cons p77 (cons p102 (empty)))))) (by decide +kernel)
private lemma p298 : Nat.Prime 67107323 := 
  cert 67107323 2 26 _ (cons p0 (cons p270 (empty))) (by decide +kernel)
private lemma p299 : Nat.Prime 67108109 := 
  cert 67108109 2 26 _ (cons p0 (cons p0 (cons p242 (empty)))) (by decide +kernel)
private lemma p300 : Nat.Prime 67109167 := 
  cert 67109167 3 27 _ (cons p0 (cons p1 (cons p1 (cons p6 (cons p149 (empty)))))) (by decide +kernel)
private lemma p301 : Nat.Prime 67109543 := 
  cert 67109543 5 27 _ (cons p0 (cons p272 (empty))) (by decide +kernel)
private lemma p302 : Nat.Prime 69342701 := 
  cert 69342701 2 27 _ (cons p0 (cons p0 (cons p2 (cons p2 (cons p3 (cons p8 (cons p16 (cons p20 (empty))))))))) (by decide +kernel)
private lemma p303 : Nat.Prime 69344369 := 
  cert 69344369 3 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p206 (empty)))))) (by decide +kernel)
private lemma p304 : Nat.Prime 70578341 := 
  cert 70578341 3 27 _ (cons p0 (cons p0 (cons p2 (cons p3 (cons p47 (cons p78 (empty))))))) (by decide +kernel)
private lemma p305 : Nat.Prime 73503431 := 
  cert 73503431 7 27 _ (cons p0 (cons p2 (cons p3 (cons p3 (cons p4 (cons p5 (cons p69 (empty)))))))) (by decide +kernel)
private lemma p306 : Nat.Prime 73625089 := 
  cert 73625089 11 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p128 (empty)))))))))))) (by decide +kernel)
private lemma p307 : Nat.Prime 74018201 := 
  cert 74018201 3 27 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p2 (cons p160 (empty))))))) (by decide +kernel)
private lemma p308 : Nat.Prime 88068907 := 
  cert 88068907 2 27 _ (cons p0 (cons p1 (cons p1 (cons p214 (empty))))) (by decide +kernel)
private lemma p309 : Nat.Prime 88238999 := 
  cert 88238999 7 27 _ (cons p0 (cons p282 (empty))) (by decide +kernel)
private lemma p310 : Nat.Prime 88528021 := 
  cert 88528021 10 27 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p3 (cons p12 (cons p15 (cons p24 (empty))))))))) (by decide +kernel)
private lemma p311 : Nat.Prime 88529747 := 
  cert 88529747 2 27 _ (cons p0 (cons p283 (empty))) (by decide +kernel)
private lemma p312 : Nat.Prime 97224557 := 
  cert 97224557 2 27 _ (cons p0 (cons p0 (cons p4 (cons p5 (cons p10 (cons p103 (empty))))))) (by decide +kernel)
private lemma p313 : Nat.Prime 104059313 := 
  cert 104059313 3 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p3 (cons p6 (cons p10 (cons p12 (cons p13 (empty)))))))))) (by decide +kernel)
private lemma p314 : Nat.Prime 104061049 := 
  cert 104061049 41 27 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (cons p5 (cons p9 (cons p10 (cons p15 (empty)))))))))) (by decide +kernel)
private lemma p315 : Nat.Prime 112549457 := 
  cert 112549457 3 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p220 (empty)))))) (by decide +kernel)
private lemma p316 : Nat.Prime 112551013 := 
  cert 112551013 2 27 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p3 (cons p15 (cons p15 (cons p15 (empty)))))))))) (by decide +kernel)
private lemma p317 : Nat.Prime 114672671 := 
  cert 114672671 7 27 _ (cons p0 (cons p2 (cons p3 (cons p9 (cons p130 (empty)))))) (by decide +kernel)
private lemma p318 : Nat.Prime 115856161 := 
  cert 115856161 37 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p3 (cons p9 (cons p9 (cons p12 (empty)))))))))))) (by decide +kernel)
private lemma p319 : Nat.Prime 115856599 := 
  cert 115856599 3 27 _ (cons p0 (cons p1 (cons p4 (cons p5 (cons p5 (cons p5 (cons p6 (cons p14 (empty))))))))) (by decide +kernel)
private lemma p320 : Nat.Prime 129138833 := 
  cert 129138833 3 27 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p225 (empty)))))) (by decide +kernel)
private lemma p321 : Nat.Prime 129140269 := 
  cert 129140269 6 27 _ (cons p0 (cons p0 (cons p1 (cons p233 (empty))))) (by decide +kernel)
private lemma p322 : Nat.Prime 130071563 := 
  cert 130071563 2 27 _ (cons p0 (cons p48 (cons p146 (empty)))) (by decide +kernel)
private lemma p323 : Nat.Prime 131078099 := 
  cert 131078099 2 27 _ (cons p0 (cons p297 (empty))) (by decide +kernel)
private lemma p324 : Nat.Prime 131080951 := 
  cert 131080951 3 27 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p3 (cons p4 (cons p5 (cons p24 (empty))))))))))) (by decide +kernel)
private lemma p325 : Nat.Prime 134216219 := 
  cert 134216219 2 27 _ (cons p0 (cons p299 (empty))) (by decide +kernel)
private lemma p326 : Nat.Prime 134217131 := 
  cert 134217131 6 27 _ (cons p0 (cons p2 (cons p11 (cons p159 (empty))))) (by decide +kernel)
private lemma p327 : Nat.Prime 134217973 := 
  cert 134217973 6 28 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p3 (cons p8 (cons p10 (cons p22 (empty))))))))))) (by decide +kernel)
private lemma p328 : Nat.Prime 141156683 := 
  cert 141156683 2 28 _ (cons p0 (cons p304 (empty))) (by decide +kernel)
private lemma p329 : Nat.Prime 141158189 := 
  cert 141158189 2 28 _ (cons p0 (cons p0 (cons p273 (empty)))) (by decide +kernel)
private lemma p330 : Nat.Prime 147006863 := 
  cert 147006863 5 28 _ (cons p0 (cons p305 (empty))) (by decide +kernel)
private lemma p331 : Nat.Prime 147008951 := 
  cert 147008951 11 28 _ (cons p0 (cons p2 (cons p2 (cons p4 (cons p4 (cons p4 (cons p14 (cons p14 (empty))))))))) (by decide +kernel)
private lemma p332 : Nat.Prime 148034297 := 
  cert 148034297 3 28 _ (cons p0 (cons p0 (cons p0 (cons p247 (empty))))) (by decide +kernel)
private lemma p333 : Nat.Prime 148036403 := 
  cert 148036403 2 28 _ (cons p0 (cons p307 (empty))) (by decide +kernel)
private lemma p334 : Nat.Prime 151893337 := 
  cert 151893337 10 28 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (cons p3 (cons p15 (cons p83 (empty))))))))) (by decide +kernel)
private lemma p335 : Nat.Prime 163046423 := 
  cert 163046423 10 28 _ (cons p0 (cons p3 (cons p3 (cons p3 (cons p4 (cons p6 (cons p10 (cons p12 (empty))))))))) (by decide +kernel)
private lemma p336 : Nat.Prime 163047691 := 
  cert 163047691 2 28 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p5 (cons p8 (cons p20 (cons p22 (empty))))))))) (by decide +kernel)
private lemma p337 : Nat.Prime 186649763 := 
  cert 186649763 2 28 _ (cons p0 (cons p5 (cons p221 (empty)))) (by decide +kernel)
private lemma p338 : Nat.Prime 186650759 := 
  cert 186650759 7 28 _ (cons p0 (cons p3 (cons p51 (cons p126 (empty))))) (by decide +kernel)
private lemma p339 : Nat.Prime 193710431 := 
  cert 193710431 13 28 _ (cons p0 (cons p2 (cons p9 (cons p33 (cons p100 (empty)))))) (by decide +kernel)
private lemma p340 : Nat.Prime 205168643 := 
  cert 205168643 5 28 _ (cons p0 (cons p3 (cons p68 (cons p122 (empty))))) (by decide +kernel)
private lemma p341 : Nat.Prime 209097431 := 
  cert 209097431 14 28 _ (cons p0 (cons p2 (cons p255 (empty)))) (by decide +kernel)
private lemma p342 : Nat.Prime 211148689 := 
  cert 211148689 7 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p10 (cons p12 (cons p94 (empty))))))))) (by decide +kernel)
private lemma p343 : Nat.Prime 211149187 := 
  cert 211149187 2 28 _ (cons p0 (cons p1 (cons p25 (cons p158 (empty))))) (by decide +kernel)
private lemma p344 : Nat.Prime 214358761 := 
  cert 214358761 13 28 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p3 (cons p4 (cons p4 (cons p7 (cons p11 (empty)))))))))))) (by decide +kernel)
private lemma p345 : Nat.Prime 214359391 := 
  cert 214359391 12 28 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p3 (cons p16 (cons p20 (cons p21 (empty))))))))) (by decide +kernel)
private lemma p346 : Nat.Prime 223935967 := 
  cert 223935967 5 28 _ (cons p0 (cons p1 (cons p1 (cons p76 (cons p112 (empty)))))) (by decide +kernel)
private lemma p347 : Nat.Prime 229344961 := 
  cert 229344961 7 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p5 (cons p6 (cons p8 (cons p14 (empty))))))))))))) (by decide +kernel)
private lemma p348 : Nat.Prime 229345343 := 
  cert 229345343 5 28 _ (cons p0 (cons p317 (empty))) (by decide +kernel)
private lemma p349 : Nat.Prime 244139657 := 
  cert 244139657 3 28 _ (cons p0 (cons p0 (cons p0 (cons p266 (empty))))) (by decide +kernel)
private lemma p350 : Nat.Prime 244141717 := 
  cert 244141717 5 28 _ (cons p0 (cons p0 (cons p1 (cons p3 (cons p3 (cons p5 (cons p7 (cons p12 (cons p12 (empty)))))))))) (by decide +kernel)
private lemma p351 : Nat.Prime 246441593 := 
  cert 246441593 3 28 _ (cons p0 (cons p0 (cons p0 (cons p267 (empty))))) (by decide +kernel)
private lemma p352 : Nat.Prime 259942079 := 
  cert 259942079 19 28 _ (cons p0 (cons p4 (cons p7 (cons p172 (empty))))) (by decide +kernel)
private lemma p353 : Nat.Prime 259942913 := 
  cert 259942913 3 28 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p13 (cons p117 (empty)))))))))))) (by decide +kernel)
private lemma p354 : Nat.Prime 260143127 := 
  cert 260143127 5 28 _ (cons p0 (cons p322 (empty))) (by decide +kernel)
private lemma p355 : Nat.Prime 260144957 := 
  cert 260144957 2 28 _ (cons p0 (cons p0 (cons p296 (empty)))) (by decide +kernel)
private lemma p356 : Nat.Prime 268434263 := 
  cert 268434263 5 28 _ (cons p0 (cons p326 (empty))) (by decide +kernel)
private lemma p357 : Nat.Prime 268436669 := 
  cert 268436669 2 29 _ (cons p0 (cons p0 (cons p300 (empty)))) (by decide +kernel)
private lemma p358 : Nat.Prime 282473657 := 
  cert 282473657 3 29 _ (cons p0 (cons p0 (cons p0 (cons p274 (empty))))) (by decide +kernel)
private lemma p359 : Nat.Prime 282475289 := 
  cert 282475289 3 29 _ (cons p0 (cons p0 (cons p0 (cons p275 (empty))))) (by decide +kernel)
private lemma p360 : Nat.Prime 294499801 := 
  cert 294499801 11 29 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p2 (cons p3 (cons p3 (cons p3 (cons p15 (empty)))))))))))))) (by decide +kernel)
private lemma p361 : Nat.Prime 294500357 := 
  cert 294500357 2 29 _ (cons p0 (cons p0 (cons p306 (empty)))) (by decide +kernel)
private lemma p362 : Nat.Prime 297411749 := 
  cert 297411749 2 29 _ (cons p0 (cons p0 (cons p33 (cons p58 (cons p65 (empty)))))) (by decide +kernel)
private lemma p363 : Nat.Prime 303785981 := 
  cert 303785981 2 29 _ (cons p0 (cons p0 (cons p2 (cons p241 (empty))))) (by decide +kernel)
private lemma p364 : Nat.Prime 352274707 := 
  cert 352274707 2 29 _ (cons p0 (cons p1 (cons p1 (cons p3 (cons p7 (cons p11 (cons p12 (cons p24 (empty))))))))) (by decide +kernel)
private lemma p365 : Nat.Prime 352275629 := 
  cert 352275629 2 29 _ (cons p0 (cons p0 (cons p308 (empty)))) (by decide +kernel)
private lemma p366 : Nat.Prime 352955111 := 
  cert 352955111 11 29 _ (cons p0 (cons p2 (cons p16 (cons p171 (empty))))) (by decide +kernel)
private lemma p367 : Nat.Prime 357461519 := 
  cert 357461519 7 29 _ (cons p0 (cons p91 (cons p131 (empty)))) (by decide +kernel)
private lemma p368 : Nat.Prime 373299527 := 
  cert 373299527 5 29 _ (cons p0 (cons p337 (empty))) (by decide +kernel)
private lemma p369 : Nat.Prime 373301519 := 
  cert 373301519 13 29 _ (cons p0 (cons p338 (empty))) (by decide +kernel)
private lemma p370 : Nat.Prime 387419761 := 
  cert 387419761 17 29 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p3 (cons p5 (cons p20 (empty))))))))))))))) (by decide +kernel)
private lemma p371 : Nat.Prime 387420863 := 
  cert 387420863 5 29 _ (cons p0 (cons p339 (empty))) (by decide +kernel)
private lemma p372 : Nat.Prime 388897373 := 
  cert 388897373 2 29 _ (cons p0 (cons p0 (cons p6 (cons p215 (empty))))) (by decide +kernel)
private lemma p373 : Nat.Prime 410337287 := 
  cert 410337287 5 29 _ (cons p0 (cons p340 (empty))) (by decide +kernel)
private lemma p374 : Nat.Prime 410338697 := 
  cert 410338697 3 29 _ (cons p0 (cons p0 (cons p0 (cons p290 (empty))))) (by decide +kernel)
private lemma p375 : Nat.Prime 418194863 := 
  cert 418194863 5 29 _ (cons p0 (cons p341 (empty))) (by decide +kernel)
private lemma p376 : Nat.Prime 418195891 := 
  cert 418195891 10 29 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p3 (cons p3 (cons p3 (cons p7 (cons p8 (cons p10 (empty))))))))))) (by decide +kernel)
private lemma p377 : Nat.Prime 443751053 := 
  cert 443751053 2 29 _ (cons p0 (cons p0 (cons p8 (cons p209 (empty))))) (by decide +kernel)
private lemma p378 : Nat.Prime 443752223 := 
  cert 443752223 5 29 _ (cons p0 (cons p26 (cons p195 (empty)))) (by decide +kernel)
private lemma p379 : Nat.Prime 446935133 := 
  cert 446935133 2 29 _ (cons p0 (cons p0 (cons p3 (cons p74 (cons p118 (empty)))))) (by decide +kernel)
private lemma p380 : Nat.Prime 447872543 := 
  cert 447872543 5 29 _ (cons p0 (cons p5 (cons p245 (empty)))) (by decide +kernel)
private lemma p381 : Nat.Prime 492883187 := 
  cert 492883187 2 29 _ (cons p0 (cons p351 (empty))) (by decide +kernel)
private lemma p382 : Nat.Prime 492884633 := 
  cert 492884633 3 29 _ (cons p0 (cons p0 (cons p0 (cons p291 (empty))))) (by decide +kernel)
private lemma p383 : Nat.Prime 519884159 := 
  cert 519884159 7 29 _ (cons p0 (cons p352 (empty))) (by decide +kernel)
private lemma p384 : Nat.Prime 519885827 := 
  cert 519885827 2 29 _ (cons p0 (cons p353 (empty))) (by decide +kernel)
private lemma p385 : Nat.Prime 536870401 := 
  cert 536870401 17 29 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (cons p4 (cons p10 (cons p12 (empty)))))))))))))))) (by decide +kernel)
private lemma p386 : Nat.Prime 536871259 := 
  cert 536871259 2 30 _ (cons p0 (cons p1 (cons p1 (cons p3 (cons p4 (cons p7 (cons p7 (cons p9 (cons p11 (empty)))))))))) (by decide +kernel)
private lemma p387 : Nat.Prime 594821729 := 
  cert 594821729 3 30 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p248 (empty))))))) (by decide +kernel)
private lemma p388 : Nat.Prime 594823499 := 
  cert 594823499 2 30 _ (cons p0 (cons p362 (empty))) (by decide +kernel)
private lemma p389 : Nat.Prime 607571963 := 
  cert 607571963 2 30 _ (cons p0 (cons p363 (empty))) (by decide +kernel)
private lemma p390 : Nat.Prime 607573349 := 
  cert 607573349 2 30 _ (cons p0 (cons p0 (cons p334 (empty)))) (by decide +kernel)
private lemma p391 : Nat.Prime 705910223 := 
  cert 705910223 5 30 _ (cons p0 (cons p366 (empty))) (by decide +kernel)
private lemma p392 : Nat.Prime 705911993 := 
  cert 705911993 3 30 _ (cons p0 (cons p0 (cons p0 (cons p309 (empty))))) (by decide +kernel)
private lemma p393 : Nat.Prime 714923039 := 
  cert 714923039 17 30 _ (cons p0 (cons p367 (empty))) (by decide +kernel)
private lemma p394 : Nat.Prime 714925693 := 
  cert 714925693 2 30 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p5 (cons p7 (cons p11 (cons p12 (cons p15 (empty)))))))))) (by decide +kernel)
private lemma p395 : Nat.Prime 777794747 := 
  cert 777794747 2 30 _ (cons p0 (cons p372 (empty))) (by decide +kernel)
private lemma p396 : Nat.Prime 777796457 := 
  cert 777796457 3 30 _ (cons p0 (cons p0 (cons p0 (cons p312 (empty))))) (by decide +kernel)
private lemma p397 : Nat.Prime 815730697 := 
  cert 815730697 5 30 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p4 (cons p4 (cons p8 (cons p8 (cons p16 (empty)))))))))))) (by decide +kernel)
private lemma p398 : Nat.Prime 815732017 := 
  cert 815732017 10 30 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p4 (cons p7 (cons p10 (cons p13 (cons p17 (empty))))))))))) (by decide +kernel)
private lemma p399 : Nat.Prime 844594757 := 
  cert 844594757 2 30 _ (cons p0 (cons p0 (cons p342 (empty)))) (by decide +kernel)
private lemma p400 : Nat.Prime 844596749 := 
  cert 844596749 2 30 _ (cons p0 (cons p0 (cons p343 (empty)))) (by decide +kernel)
private lemma p401 : Nat.Prime 887502107 := 
  cert 887502107 2 30 _ (cons p0 (cons p377 (empty))) (by decide +kernel)
private lemma p402 : Nat.Prime 887504447 := 
  cert 887504447 5 30 _ (cons p0 (cons p378 (empty))) (by decide +kernel)
private lemma p403 : Nat.Prime 893870267 := 
  cert 893870267 2 30 _ (cons p0 (cons p379 (empty))) (by decide +kernel)
private lemma p404 : Nat.Prime 893872981 := 
  cert 893872981 17 30 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p3 (cons p4 (cons p4 (cons p4 (cons p5 (cons p12 (empty)))))))))))) (by decide +kernel)
private lemma p405 : Nat.Prime 895743869 := 
  cert 895743869 2 30 _ (cons p0 (cons p0 (cons p346 (empty)))) (by decide +kernel)
private lemma p406 : Nat.Prime 895745087 := 
  cert 895745087 5 30 _ (cons p0 (cons p380 (empty))) (by decide +kernel)

set_option maxHeartbeats 600000 in
private lemma group0 : ∀ i ∈ [117649, 130321, 131072, 161051, 177147, 262144, 279841], Good i :=
  add (verify 117649 p135 p136 [342, 48, 18, 10, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 130321 p137 p138 [360, 50, 18, 10, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 131072 p139 p140 [362, 50, 19, 10, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 161051 p142 p143 [401, 54, 20, 10, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 177147 p144 p145 [420, 56, 20, 11, 7, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 262144 p152 p153 [511, 63, 22, 12, 7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 279841 p154 p155 [528, 65, 22, 12, 8, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group7 : ∀ i ∈ [371293, 390625, 524288, 531441, 707281, 823543, 923521], Good i :=
  add (verify 371293 p161 p162 [609, 71, 24, 12, 8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 390625 p163 p164 [624, 73, 24, 13, 8, 6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 524288 p167 p168 [724, 80, 26, 13, 8, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 531441 p169 p170 [728, 80, 26, 13, 8, 6, 5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 707281 p173 p174 [840, 89, 28, 14, 9, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 823543 p175 p176 [907, 93, 30, 15, 9, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 923521 p177 p178 [960, 97, 30, 15, 9, 7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group14 : ∀ i ∈ [1048576, 1419857, 1594323, 1771561, 1874161, 1953125, 2097152], Good i :=
  add (verify 1048576 p179 p180 [1023, 101, 31, 15, 10, 7, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 1419857 p182 p183 [1191, 112, 34, 16, 10, 7, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 1594323 p185 p186 [1262, 116, 35, 17, 10, 7, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 1771561 p187 p188 [1330, 120, 36, 17, 10, 7, 6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 1874161 p189 p190 [1368, 123, 36, 17, 11, 7, 6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 1953125 p191 p192 [1397, 124, 37, 18, 11, 7, 6, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 2097152 p193 p194 [1448, 127, 38, 18, 11, 7, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group21 : ∀ i ∈ [2476099, 2825761, 3418801, 4194304, 4782969, 4826809, 4879681], Good i :=
  add (verify 2476099 p197 p198 [1573, 135, 39, 18, 11, 8, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 2825761 p199 p200 [1680, 141, 40, 19, 11, 8, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 3418801 p202 p203 [1848, 150, 42, 20, 12, 8, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 4194304 p204 p205 [2047, 161, 45, 21, 12, 8, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 4782969 p207 p208 [2186, 168, 46, 21, 12, 8, 6, 5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 4826809 p210 p211 [2196, 168, 46, 21, 12, 9, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 4879681 p212 p213 [2208, 169, 46, 21, 13, 9, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group28 : ∀ i ∈ [5764801, 6436343, 7890481, 8388608, 9765625, 12117361, 13845841], Good i :=
  add (verify 5764801 p216 p217 [2400, 179, 48, 22, 13, 9, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 6436343 p218 p219 [2536, 186, 50, 22, 13, 9, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 7890481 p223 p224 [2808, 199, 52, 23, 14, 9, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 8388608 p226 p228 [2896, 203, 53, 24, 14, 9, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 9765625 p230 p231 [3124, 213, 55, 24, 14, 9, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 12117361 p235 p236 [3480, 229, 58, 26, 15, 10, 7, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 13845841 p237 p238 [3720, 240, 60, 26, 15, 10, 7, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group35 : ∀ i ∈ [14348907, 16777216, 19487171, 20151121, 20511149, 24137569, 25411681], Good i :=
  add (verify 14348907 p239 p240 [3787, 242, 61, 26, 15, 10, 7, 6, 5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 16777216 p243 p244 [4095, 255, 63, 27, 15, 10, 7, 6, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 19487171 p249 p250 [4414, 269, 66, 28, 16, 10, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 20151121 p251 p252 [4488, 272, 66, 28, 16, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 20511149 p253 p254 [4528, 273, 67, 28, 16, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 24137569 p256 p257 [4912, 288, 70, 29, 16, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 25411681 p260 p261 [5040, 293, 70, 30, 17, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group42 : ∀ i ∈ [28398241, 28629151, 33554432, 38950081, 40353607, 43046721, 47045881], Good i :=
  add (verify 28398241 p262 p263 [5328, 305, 72, 30, 17, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 28629151 p264 p265 [5350, 305, 73, 30, 17, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 33554432 p269 p271 [5792, 322, 76, 31, 17, 11, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 38950081 p276 p277 [6240, 338, 78, 32, 18, 12, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 40353607 p278 p279 [6352, 342, 79, 33, 18, 12, 8, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 43046721 p280 p281 [6560, 350, 80, 33, 18, 12, 8, 7, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 47045881 p284 p285 [6858, 360, 82, 34, 18, 12, 9, 7, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group49 : ∀ i ∈ [47458321, 48828125, 62742241, 62748517, 67108864, 69343957, 88529281], Good i :=
  add (verify 47458321 p286 p287 [6888, 362, 82, 34, 19, 12, 9, 7, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 48828125 p288 p289 [6987, 365, 83, 34, 19, 12, 9, 7, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 62742241 p292 p293 [7920, 397, 88, 36, 19, 12, 9, 7, 6, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 62748517 p294 p295 [7921, 397, 89, 36, 19, 12, 9, 7, 6, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 67108864 p298 p301 [8191, 406, 90, 36, 20, 13, 9, 7, 6, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1] (by decide +kernel)) <|
  add (verify 69343957 p302 p303 [8327, 410, 91, 36, 20, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 88529281 p310 p311 [9408, 445, 96, 38, 21, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group56 : ∀ i ∈ [104060401, 112550881, 115856201, 129140163, 131079601, 134217728, 141158161], Good i :=
  add (verify 104060401 p313 p314 [10200, 470, 100, 40, 21, 13, 10, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 112550881 p315 p316 [10608, 482, 102, 40, 21, 14, 10, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 115856201 p318 p319 [10763, 487, 103, 40, 22, 14, 10, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 129140163 p320 p321 [11363, 505, 106, 41, 22, 14, 10, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 131079601 p323 p324 [11448, 507, 106, 42, 22, 14, 10, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 134217728 p325 p327 [11585, 511, 107, 42, 22, 14, 10, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1] (by decide +kernel)) <|
  add (verify 141158161 p328 p329 [11880, 520, 108, 42, 22, 14, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group63 : ∀ i ∈ [147008443, 148035889, 163047361, 214358881, 229345007, 244140625, 260144641], Good i :=
  add (verify 147008443 p330 p331 [12124, 527, 110, 42, 22, 14, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 148035889 p332 p333 [12166, 528, 110, 43, 22, 14, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 163047361 p335 p336 [12768, 546, 112, 43, 23, 14, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 214358881 p344 p345 [14640, 598, 120, 46, 24, 15, 10, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 229345007 p347 p348 [15144, 612, 123, 46, 24, 15, 11, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 244140625 p349 p350 [15624, 624, 124, 47, 24, 15, 11, 8, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 260144641 p354 p355 [16128, 638, 126, 48, 25, 15, 11, 8, 6, 5, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group70 : ∀ i ∈ [268435456, 282475249, 294499921, 352275361, 373301041, 387420489, 410338673], Good i :=
  add (verify 268435456 p356 p357 [16383, 645, 127, 48, 25, 15, 11, 8, 6, 5, 5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1] (by decide +kernel)) <|
  add (verify 282475249 p358 p359 [16806, 656, 129, 48, 25, 16, 11, 8, 6, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 294499921 p360 p361 [17160, 665, 130, 49, 25, 16, 11, 8, 7, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 352275361 p364 p365 [18768, 706, 136, 51, 26, 16, 11, 8, 7, 5, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 373301041 p368 p369 [19320, 720, 138, 51, 26, 16, 11, 8, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 387420489 p370 p371 [19682, 728, 140, 52, 26, 16, 11, 8, 7, 6, 5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 410338673 p373 p374 [20256, 743, 142, 52, 27, 16, 11, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group77 : ∀ i ∈ [418195493, 492884401, 519885601, 536870912, 594823321, 607573201, 705911761], Good i :=
  add (verify 418195493 p375 p376 [20449, 747, 143, 52, 27, 17, 11, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 492884401 p381 p382 [22200, 789, 148, 54, 28, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 519885601 p383 p384 [22800, 804, 150, 55, 28, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 536870912 p385 p386 [23170, 812, 152, 55, 28, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1] (by decide +kernel)) <|
  add (verify 594823321 p387 p388 [24388, 840, 156, 56, 28, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 607573201 p389 p390 [24648, 846, 156, 57, 29, 17, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 705911761 p391 p392 [26568, 890, 162, 58, 29, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  nil

set_option maxHeartbeats 600000 in
private lemma group84 : ∀ i ∈ [714924299, 777796321, 815730721, 844596301, 887503681, 893871739, 895745041], Good i :=
  add (verify 714924299 p393 p394 [26738, 894, 163, 58, 29, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 777796321 p395 p396 [27888, 919, 166, 60, 30, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 815730721 p397 p398 [28560, 934, 168, 60, 30, 18, 12, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 844596301 p399 p400 [29061, 945, 170, 60, 30, 18, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 887503681 p401 p402 [29790, 960, 172, 61, 30, 18, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 893871739 p403 p404 [29897, 963, 172, 61, 31, 18, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  add (verify 895745041 p405 p406 [29928, 963, 172, 61, 31, 19, 13, 9, 7, 6, 5, 4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide +kernel)) <|
  nil

end PowerWindows
open PowerWindows

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_OeisA80101_conjecture_R1_H2_R1_H2_R1.H2 := by
  refine complete _ (chain (chain (chain group0 (chain group7 group14)) (chain group21 (chain group28 group35))) (chain (chain group42 (chain group49 group56)) (chain (chain group63 group70) (chain group77 group84)))) ?_
  exact OMA.R_OeisA80101_conjecture_R1_H2_R1_H2_R1.covered2
