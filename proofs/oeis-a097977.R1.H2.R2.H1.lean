import OMAReductions.R_oeis_a097977_R1_H2_R2
import Mathlib

/-! Twenty-five prime and product certificates for A097977.
-- Credit: @kkvirani, Left to Solve Desk note 3105575 (choice of factors).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383019
-- Credit: @Antamansid (Lucas certificate lemmas).
The primes p need not be the least possible. Factors of p+n are
listed explicitly and distinguished from the Lucas data for p−1. -/

namespace ShiftProof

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


private def Good (l : List ℕ) := ∀ p ∈ l, Nat.Prime p

private lemma empty : Good [] := by simp [Good]

private lemma cons {p : ℕ} {l : List ℕ} (h : Nat.Prime p) (t : Good l) : Good (p::l) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|hm
  · exact h
  · exact t q hm

private lemma witness {n p : ℕ} {l : List ℕ} (hp : Nat.Prime p) (hl : Good l)
    (ok : l.prod = p+n ∧ l.Nodup ∧ l.length = n) :
    ∃ r : ℕ, r.Prime ∧ Squarefree (r+n) ∧ (r+n).primeFactors.card = n := by
  obtain ⟨prod,nd,len⟩ := ok
  have perm := Nat.primeFactorsList_unique prod hl
  have nn : p+n ≠ 0 := by have := hp.pos; omega
  refine ⟨p,hp,(Nat.squarefree_iff_nodup_primeFactorsList nn).mpr (perm.nodup nd),?_⟩
  rw [← Nat.toFinset_factors, List.toFinset_card_of_nodup (perm.nodup nd), ← perm.length_eq, len]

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
private lemma p25 : Nat.Prime 101 := by decide +kernel
private lemma p26 : Nat.Prime 103 := by decide +kernel
private lemma p27 : Nat.Prime 107 := by decide +kernel
private lemma p28 : Nat.Prime 109 := by decide +kernel
private lemma p29 : Nat.Prime 113 := by decide +kernel
private lemma p30 : Nat.Prime 127 := by decide +kernel
private lemma p31 : Nat.Prime 131 := by decide +kernel
private lemma p32 : Nat.Prime 137 := by decide +kernel
private lemma p33 : Nat.Prime 139 := by decide +kernel
private lemma p34 : Nat.Prime 151 := by decide +kernel
private lemma p35 : Nat.Prime 163 := by decide +kernel
private lemma p36 : Nat.Prime 173 := by decide +kernel
private lemma p37 : Nat.Prime 179 := by decide +kernel
private lemma p38 : Nat.Prime 181 := by decide +kernel
private lemma p39 : Nat.Prime 191 := by decide +kernel
private lemma p40 : Nat.Prime 193 := by decide +kernel
private lemma p41 : Nat.Prime 197 := by decide +kernel
private lemma p42 : Nat.Prime 199 := by decide +kernel
private lemma p43 : Nat.Prime 211 := by decide +kernel
private lemma p44 : Nat.Prime 227 := by decide +kernel
private lemma p45 : Nat.Prime 229 := by decide +kernel
private lemma p46 : Nat.Prime 233 := by decide +kernel
private lemma p47 : Nat.Prime 241 := by decide +kernel
private lemma p48 : Nat.Prime 251 := by decide +kernel
private lemma p49 : Nat.Prime 257 := by decide +kernel
private lemma p50 : Nat.Prime 263 := by decide +kernel
private lemma p51 : Nat.Prime 277 := by decide +kernel
private lemma p52 : Nat.Prime 281 := by decide +kernel
private lemma p53 : Nat.Prime 293 := by decide +kernel
private lemma p54 : Nat.Prime 307 := by decide +kernel
private lemma p55 : Nat.Prime 311 := by decide +kernel
private lemma p56 : Nat.Prime 313 := by decide +kernel
private lemma p57 : Nat.Prime 317 := by decide +kernel
private lemma p58 : Nat.Prime 331 := by decide +kernel
private lemma p59 : Nat.Prime 337 := by decide +kernel
private lemma p60 : Nat.Prime 349 := by decide +kernel
private lemma p61 : Nat.Prime 353 := by decide +kernel
private lemma p62 : Nat.Prime 367 := by decide +kernel
private lemma p63 : Nat.Prime 373 := by decide +kernel
private lemma p64 : Nat.Prime 379 := by decide +kernel
private lemma p65 : Nat.Prime 383 := by decide +kernel
private lemma p66 : Nat.Prime 409 := by decide +kernel
private lemma p67 : Nat.Prime 419 := by decide +kernel
private lemma p68 : Nat.Prime 431 := by decide +kernel
private lemma p69 : Nat.Prime 433 := by decide +kernel
private lemma p70 : Nat.Prime 439 := by decide +kernel
private lemma p71 : Nat.Prime 457 := by decide +kernel
private lemma p72 : Nat.Prime 463 := by decide +kernel
private lemma p73 : Nat.Prime 467 := by decide +kernel
private lemma p74 : Nat.Prime 491 := by decide +kernel
private lemma p75 : Nat.Prime 503 := 
  cert 503 5 9 _ (cons p0 (cons p48 (empty))) (by decide +kernel)
private lemma p76 : Nat.Prime 509 := 
  cert 509 2 9 _ (cons p0 (cons p0 (cons p30 (empty)))) (by decide +kernel)
private lemma p77 : Nat.Prime 541 := 
  cert 541 2 10 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (empty))))))) (by decide +kernel)
private lemma p78 : Nat.Prime 547 := 
  cert 547 2 10 _ (cons p0 (cons p1 (cons p3 (cons p5 (empty))))) (by decide +kernel)
private lemma p79 : Nat.Prime 587 := 
  cert 587 2 10 _ (cons p0 (cons p53 (empty))) (by decide +kernel)
private lemma p80 : Nat.Prime 607 := 
  cert 607 3 10 _ (cons p0 (cons p1 (cons p25 (empty)))) (by decide +kernel)
private lemma p81 : Nat.Prime 617 := 
  cert 617 3 10 _ (cons p0 (cons p0 (cons p0 (cons p3 (cons p4 (empty)))))) (by decide +kernel)
private lemma p82 : Nat.Prime 647 := 
  cert 647 5 10 _ (cons p0 (cons p6 (cons p7 (empty)))) (by decide +kernel)
private lemma p83 : Nat.Prime 661 := 
  cert 661 2 10 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p4 (empty)))))) (by decide +kernel)
private lemma p84 : Nat.Prime 673 := 
  cert 673 5 10 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (empty)))))))) (by decide +kernel)
private lemma p85 : Nat.Prime 691 := 
  cert 691 3 10 _ (cons p0 (cons p1 (cons p2 (cons p8 (empty))))) (by decide +kernel)
private lemma p86 : Nat.Prime 701 := 
  cert 701 2 10 _ (cons p0 (cons p0 (cons p2 (cons p2 (cons p3 (empty)))))) (by decide +kernel)
private lemma p87 : Nat.Prime 709 := 
  cert 709 2 10 _ (cons p0 (cons p0 (cons p1 (cons p16 (empty))))) (by decide +kernel)
private lemma p88 : Nat.Prime 743 := 
  cert 743 5 10 _ (cons p0 (cons p3 (cons p15 (empty)))) (by decide +kernel)
private lemma p89 : Nat.Prime 757 := 
  cert 757 2 10 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p3 (empty))))))) (by decide +kernel)
private lemma p90 : Nat.Prime 761 := 
  cert 761 6 10 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p7 (empty)))))) (by decide +kernel)
private lemma p91 : Nat.Prime 773 := 
  cert 773 2 10 _ (cons p0 (cons p0 (cons p40 (empty)))) (by decide +kernel)
private lemma p92 : Nat.Prime 811 := 
  cert 811 3 10 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (empty))))))) (by decide +kernel)
private lemma p93 : Nat.Prime 821 := 
  cert 821 2 10 _ (cons p0 (cons p0 (cons p2 (cons p12 (empty))))) (by decide +kernel)
private lemma p94 : Nat.Prime 827 := 
  cert 827 2 10 _ (cons p0 (cons p3 (cons p16 (empty)))) (by decide +kernel)
private lemma p95 : Nat.Prime 839 := 
  cert 839 11 10 _ (cons p0 (cons p67 (empty))) (by decide +kernel)
private lemma p96 : Nat.Prime 857 := 
  cert 857 3 10 _ (cons p0 (cons p0 (cons p0 (cons p27 (empty))))) (by decide +kernel)
private lemma p97 : Nat.Prime 863 := 
  cert 863 5 10 _ (cons p0 (cons p68 (empty))) (by decide +kernel)
private lemma p98 : Nat.Prime 881 := 
  cert 881 3 10 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p4 (empty))))))) (by decide +kernel)
private lemma p99 : Nat.Prime 1019 := 
  cert 1019 2 10 _ (cons p0 (cons p76 (empty))) (by decide +kernel)
private lemma p100 : Nat.Prime 1021 := 
  cert 1021 10 10 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p6 (empty)))))) (by decide +kernel)
private lemma p101 : Nat.Prime 1063 := 
  cert 1063 3 11 _ (cons p0 (cons p1 (cons p1 (cons p16 (empty))))) (by decide +kernel)
private lemma p102 : Nat.Prime 1117 := 
  cert 1117 2 11 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p10 (empty)))))) (by decide +kernel)
private lemma p103 : Nat.Prime 1171 := 
  cert 1171 2 11 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p5 (empty)))))) (by decide +kernel)
private lemma p104 : Nat.Prime 1223 := 
  cert 1223 5 11 _ (cons p0 (cons p5 (cons p14 (empty)))) (by decide +kernel)
private lemma p105 : Nat.Prime 1229 := 
  cert 1229 2 11 _ (cons p0 (cons p0 (cons p54 (empty)))) (by decide +kernel)
private lemma p106 : Nat.Prime 1279 := 
  cert 1279 3 11 _ (cons p0 (cons p1 (cons p1 (cons p19 (empty))))) (by decide +kernel)
private lemma p107 : Nat.Prime 1327 := 
  cert 1327 3 11 _ (cons p0 (cons p1 (cons p5 (cons p6 (empty))))) (by decide +kernel)
private lemma p108 : Nat.Prime 1381 := 
  cert 1381 2 11 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p8 (empty)))))) (by decide +kernel)
private lemma p109 : Nat.Prime 1409 := 
  cert 1409 3 11 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p4 (empty))))))))) (by decide +kernel)
private lemma p110 : Nat.Prime 1459 := 
  cert 1459 3 11 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (cons p1 (empty)))))))) (by decide +kernel)
private lemma p111 : Nat.Prime 1523 := 
  cert 1523 2 11 _ (cons p0 (cons p90 (empty))) (by decide +kernel)
private lemma p112 : Nat.Prime 1549 := 
  cert 1549 2 11 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p13 (empty)))))) (by decide +kernel)
private lemma p113 : Nat.Prime 1597 := 
  cert 1597 11 11 _ (cons p0 (cons p0 (cons p1 (cons p3 (cons p7 (empty)))))) (by decide +kernel)
private lemma p114 : Nat.Prime 1637 := 
  cert 1637 2 11 _ (cons p0 (cons p0 (cons p66 (empty)))) (by decide +kernel)
private lemma p115 : Nat.Prime 1667 := 
  cert 1667 2 11 _ (cons p0 (cons p3 (cons p3 (cons p6 (empty))))) (by decide +kernel)
private lemma p116 : Nat.Prime 1693 := 
  cert 1693 2 11 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p14 (empty)))))) (by decide +kernel)
private lemma p117 : Nat.Prime 1741 := 
  cert 1741 2 11 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p9 (empty)))))) (by decide +kernel)
private lemma p118 : Nat.Prime 1747 := 
  cert 1747 2 11 _ (cons p0 (cons p1 (cons p1 (cons p24 (empty))))) (by decide +kernel)
private lemma p119 : Nat.Prime 1847 := 
  cert 1847 5 11 _ (cons p0 (cons p5 (cons p19 (empty)))) (by decide +kernel)
private lemma p120 : Nat.Prime 1987 := 
  cert 1987 2 11 _ (cons p0 (cons p1 (cons p58 (empty)))) (by decide +kernel)
private lemma p121 : Nat.Prime 2029 := 
  cert 2029 2 11 _ (cons p0 (cons p0 (cons p1 (cons p5 (cons p5 (empty)))))) (by decide +kernel)
private lemma p122 : Nat.Prime 2039 := 
  cert 2039 7 11 _ (cons p0 (cons p99 (empty))) (by decide +kernel)
private lemma p123 : Nat.Prime 2053 := 
  cert 2053 2 12 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p7 (empty))))))) (by decide +kernel)
private lemma p124 : Nat.Prime 2069 := 
  cert 2069 2 12 _ (cons p0 (cons p0 (cons p4 (cons p14 (empty))))) (by decide +kernel)
private lemma p125 : Nat.Prime 2239 := 
  cert 2239 3 12 _ (cons p0 (cons p1 (cons p63 (empty)))) (by decide +kernel)
private lemma p126 : Nat.Prime 2251 := 
  cert 2251 7 12 _ (cons p0 (cons p1 (cons p1 (cons p2 (cons p2 (cons p2 (empty))))))) (by decide +kernel)
private lemma p127 : Nat.Prime 2269 := 
  cert 2269 2 12 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p3 (empty)))))))) (by decide +kernel)
private lemma p128 : Nat.Prime 2447 := 
  cert 2447 5 12 _ (cons p0 (cons p104 (empty))) (by decide +kernel)
private lemma p129 : Nat.Prime 2459 := 
  cert 2459 2 12 _ (cons p0 (cons p105 (empty))) (by decide +kernel)
private lemma p130 : Nat.Prime 2617 := 
  cert 2617 5 12 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p28 (empty)))))) (by decide +kernel)
private lemma p131 : Nat.Prime 2621 := 
  cert 2621 2 12 _ (cons p0 (cons p0 (cons p2 (cons p31 (empty))))) (by decide +kernel)
private lemma p132 : Nat.Prime 2671 := 
  cert 2671 7 12 _ (cons p0 (cons p1 (cons p2 (cons p23 (empty))))) (by decide +kernel)
private lemma p133 : Nat.Prime 2689 := 
  cert 2689 19 12 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (empty)))))))))) (by decide +kernel)
private lemma p134 : Nat.Prime 2789 := 
  cert 2789 2 12 _ (cons p0 (cons p0 (cons p6 (cons p12 (empty))))) (by decide +kernel)
private lemma p135 : Nat.Prime 3067 := 
  cert 3067 2 12 _ (cons p0 (cons p1 (cons p3 (cons p20 (empty))))) (by decide +kernel)
private lemma p136 : Nat.Prime 3089 := 
  cert 3089 3 12 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p40 (empty)))))) (by decide +kernel)
private lemma p137 : Nat.Prime 3109 := 
  cert 3109 6 12 _ (cons p0 (cons p0 (cons p1 (cons p3 (cons p11 (empty)))))) (by decide +kernel)
private lemma p138 : Nat.Prime 3121 := 
  cert 3121 7 12 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p5 (empty)))))))) (by decide +kernel)
private lemma p139 : Nat.Prime 3187 := 
  cert 3187 2 12 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p16 (empty)))))) (by decide +kernel)
private lemma p140 : Nat.Prime 3359 := 
  cert 3359 11 12 _ (cons p0 (cons p8 (cons p20 (empty)))) (by decide +kernel)
private lemma p141 : Nat.Prime 3407 := 
  cert 3407 5 12 _ (cons p0 (cons p5 (cons p31 (empty)))) (by decide +kernel)
private lemma p142 : Nat.Prime 3517 := 
  cert 3517 2 12 _ (cons p0 (cons p0 (cons p1 (cons p53 (empty))))) (by decide +kernel)
private lemma p143 : Nat.Prime 3617 := 
  cert 3617 3 12 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p29 (empty))))))) (by decide +kernel)
private lemma p144 : Nat.Prime 3733 := 
  cert 3733 2 12 _ (cons p0 (cons p0 (cons p1 (cons p55 (empty))))) (by decide +kernel)
private lemma p145 : Nat.Prime 4021 := 
  cert 4021 2 12 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p18 (empty)))))) (by decide +kernel)
private lemma p146 : Nat.Prime 4111 := 
  cert 4111 12 13 _ (cons p0 (cons p1 (cons p2 (cons p32 (empty))))) (by decide +kernel)
private lemma p147 : Nat.Prime 4253 := 
  cert 4253 2 13 _ (cons p0 (cons p0 (cons p101 (empty)))) (by decide +kernel)
private lemma p148 : Nat.Prime 4357 := 
  cert 4357 2 13 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p4 (cons p4 (empty))))))) (by decide +kernel)
private lemma p149 : Nat.Prime 4561 := 
  cert 4561 11 13 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p7 (empty)))))))) (by decide +kernel)
private lemma p150 : Nat.Prime 4801 := 
  cert 4801 7 13 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (empty)))))))))) (by decide +kernel)
private lemma p151 : Nat.Prime 4919 := 
  cert 4919 13 13 _ (cons p0 (cons p129 (empty))) (by decide +kernel)
private lemma p152 : Nat.Prime 4937 := 
  cert 4937 3 13 _ (cons p0 (cons p0 (cons p0 (cons p81 (empty))))) (by decide +kernel)
private lemma p153 : Nat.Prime 5039 := 
  cert 5039 11 13 _ (cons p0 (cons p4 (cons p45 (empty)))) (by decide +kernel)
private lemma p154 : Nat.Prime 5179 := 
  cert 5179 2 13 _ (cons p0 (cons p1 (cons p97 (empty)))) (by decide +kernel)
private lemma p155 : Nat.Prime 5477 := 
  cert 5477 2 13 _ (cons p0 (cons p0 (cons p11 (cons p11 (empty))))) (by decide +kernel)
private lemma p156 : Nat.Prime 5591 := 
  cert 5591 11 13 _ (cons p0 (cons p2 (cons p5 (cons p13 (empty))))) (by decide +kernel)
private lemma p157 : Nat.Prime 6007 := 
  cert 6007 3 13 _ (cons p0 (cons p1 (cons p3 (cons p4 (cons p5 (empty)))))) (by decide +kernel)
private lemma p158 : Nat.Prime 6577 := 
  cert 6577 5 13 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p32 (empty))))))) (by decide +kernel)
private lemma p159 : Nat.Prime 6703 := 
  cert 6703 5 13 _ (cons p0 (cons p1 (cons p102 (empty)))) (by decide +kernel)
private lemma p160 : Nat.Prime 6719 := 
  cert 6719 11 13 _ (cons p0 (cons p140 (empty))) (by decide +kernel)
private lemma p161 : Nat.Prime 7757 := 
  cert 7757 2 13 _ (cons p0 (cons p0 (cons p3 (cons p51 (empty))))) (by decide +kernel)
private lemma p162 : Nat.Prime 8713 := 
  cert 8713 5 14 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p4 (cons p4 (empty)))))))) (by decide +kernel)
private lemma p163 : Nat.Prime 8761 := 
  cert 8761 23 14 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p20 (empty))))))) (by decide +kernel)
private lemma p164 : Nat.Prime 8951 := 
  cert 8951 13 14 _ (cons p0 (cons p2 (cons p2 (cons p37 (empty))))) (by decide +kernel)
private lemma p165 : Nat.Prime 10069 := 
  cert 10069 2 14 _ (cons p0 (cons p0 (cons p1 (cons p95 (empty))))) (by decide +kernel)
private lemma p166 : Nat.Prime 10433 := 
  cert 10433 3 14 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p35 (empty)))))))) (by decide +kernel)
private lemma p167 : Nat.Prime 11057 := 
  cert 11057 3 14 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p85 (empty)))))) (by decide +kernel)
private lemma p168 : Nat.Prime 11257 := 
  cert 11257 10 14 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (cons p18 (empty))))))) (by decide +kernel)
private lemma p169 : Nat.Prime 11579 := 
  cert 11579 2 14 _ (cons p0 (cons p3 (cons p94 (empty)))) (by decide +kernel)
private lemma p170 : Nat.Prime 12401 := 
  cert 12401 3 14 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p2 (cons p10 (empty)))))))) (by decide +kernel)
private lemma p171 : Nat.Prime 12437 := 
  cert 12437 2 14 _ (cons p0 (cons p0 (cons p137 (empty)))) (by decide +kernel)
private lemma p172 : Nat.Prime 12893 := 
  cert 12893 3 14 _ (cons p0 (cons p0 (cons p4 (cons p53 (empty))))) (by decide +kernel)
private lemma p173 : Nat.Prime 13681 := 
  cert 13681 22 14 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p7 (empty))))))))) (by decide +kernel)
private lemma p174 : Nat.Prime 14153 := 
  cert 14153 3 14 _ (cons p0 (cons p0 (cons p0 (cons p9 (cons p17 (empty)))))) (by decide +kernel)
private lemma p175 : Nat.Prime 14723 := 
  cert 14723 2 14 _ (cons p0 (cons p6 (cons p69 (empty)))) (by decide +kernel)
private lemma p176 : Nat.Prime 14779 := 
  cert 14779 3 14 _ (cons p0 (cons p1 (cons p1 (cons p93 (empty))))) (by decide +kernel)
private lemma p177 : Nat.Prime 15739 := 
  cert 15739 2 14 _ (cons p0 (cons p1 (cons p13 (cons p17 (empty))))) (by decide +kernel)
private lemma p178 : Nat.Prime 17903 := 
  cert 17903 5 15 _ (cons p0 (cons p164 (empty))) (by decide +kernel)
private lemma p179 : Nat.Prime 18169 := 
  cert 18169 11 15 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p89 (empty)))))) (by decide +kernel)
private lemma p180 : Nat.Prime 18719 := 
  cert 18719 7 15 _ (cons p0 (cons p3 (cons p3 (cons p39 (empty))))) (by decide +kernel)
private lemma p181 : Nat.Prime 19717 := 
  cert 19717 2 15 _ (cons p0 (cons p0 (cons p1 (cons p10 (cons p15 (empty)))))) (by decide +kernel)
private lemma p182 : Nat.Prime 20177 := 
  cert 20177 3 15 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p5 (cons p24 (empty))))))) (by decide +kernel)
private lemma p183 : Nat.Prime 20717 := 
  cert 20717 2 15 _ (cons p0 (cons p0 (cons p154 (empty)))) (by decide +kernel)
private lemma p184 : Nat.Prime 24229 := 
  cert 24229 2 15 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p84 (empty)))))) (by decide +kernel)
private lemma p185 : Nat.Prime 25237 := 
  cert 25237 2 15 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p86 (empty)))))) (by decide +kernel)
private lemma p186 : Nat.Prime 25621 := 
  cert 25621 10 15 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p3 (cons p17 (empty))))))) (by decide +kernel)
private lemma p187 : Nat.Prime 25951 := 
  cert 25951 3 15 _ (cons p0 (cons p1 (cons p2 (cons p2 (cons p36 (empty)))))) (by decide +kernel)
private lemma p188 : Nat.Prime 27031 := 
  cert 27031 6 15 _ (cons p0 (cons p1 (cons p2 (cons p6 (cons p15 (empty)))))) (by decide +kernel)
private lemma p189 : Nat.Prime 27487 := 
  cert 27487 3 15 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p76 (empty)))))) (by decide +kernel)
private lemma p190 : Nat.Prime 28307 := 
  cert 28307 2 15 _ (cons p0 (cons p174 (empty))) (by decide +kernel)
private lemma p191 : Nat.Prime 30757 := 
  cert 30757 5 15 _ (cons p0 (cons p0 (cons p1 (cons p4 (cons p46 (empty)))))) (by decide +kernel)
private lemma p192 : Nat.Prime 31079 := 
  cert 31079 11 15 _ (cons p0 (cons p12 (cons p64 (empty)))) (by decide +kernel)
private lemma p193 : Nat.Prime 31541 := 
  cert 31541 3 15 _ (cons p0 (cons p0 (cons p2 (cons p7 (cons p22 (empty)))))) (by decide +kernel)
private lemma p194 : Nat.Prime 32173 := 
  cert 32173 5 15 _ (cons p0 (cons p0 (cons p1 (cons p3 (cons p65 (empty)))))) (by decide +kernel)
private lemma p195 : Nat.Prime 32939 := 
  cert 32939 2 16 _ (cons p0 (cons p13 (cons p65 (empty)))) (by decide +kernel)
private lemma p196 : Nat.Prime 33469 := 
  cert 33469 2 16 _ (cons p0 (cons p0 (cons p1 (cons p134 (empty))))) (by decide +kernel)
private lemma p197 : Nat.Prime 39199 := 
  cert 39199 17 16 _ (cons p0 (cons p1 (cons p14 (cons p33 (empty))))) (by decide +kernel)
private lemma p198 : Nat.Prime 40277 := 
  cert 40277 2 16 _ (cons p0 (cons p0 (cons p165 (empty)))) (by decide +kernel)
private lemma p199 : Nat.Prime 41611 := 
  cert 41611 2 16 _ (cons p0 (cons p1 (cons p2 (cons p7 (cons p20 (empty)))))) (by decide +kernel)
private lemma p200 : Nat.Prime 41903 := 
  cert 41903 5 16 _ (cons p0 (cons p3 (cons p12 (cons p20 (empty))))) (by decide +kernel)
private lemma p201 : Nat.Prime 52567 := 
  cert 52567 3 16 _ (cons p0 (cons p1 (cons p163 (empty)))) (by decide +kernel)
private lemma p202 : Nat.Prime 54037 := 
  cert 54037 2 16 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p7 (cons p21 (empty))))))) (by decide +kernel)
private lemma p203 : Nat.Prime 72719 := 
  cert 72719 11 17 _ (cons p0 (cons p26 (cons p61 (empty)))) (by decide +kernel)
private lemma p204 : Nat.Prime 88643 := 
  cert 88643 2 17 _ (cons p0 (cons p8 (cons p12 (cons p14 (empty))))) (by decide +kernel)
private lemma p205 : Nat.Prime 143137 := 
  cert 143137 5 18 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p3 (cons p19 (empty)))))))))) (by decide +kernel)
private lemma p206 : Nat.Prime 298841 := 
  cert 298841 3 19 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p10 (cons p47 (empty))))))) (by decide +kernel)
private lemma p207 : Nat.Prime 396833 := 
  cert 396833 3 19 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p170 (empty))))))) (by decide +kernel)
private lemma p208 : Nat.Prime 400321 := 
  cert 400321 7 19 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p2 (cons p33 (empty))))))))))) (by decide +kernel)
private lemma p209 : Nat.Prime 1248757 := 
  cert 1248757 2 21 _ (cons p0 (cons p0 (cons p1 (cons p7 (cons p155 (empty)))))) (by decide +kernel)
private lemma p210 : Nat.Prime 2260823 := 
  cert 2260823 5 22 _ (cons p0 (cons p12 (cons p21 (cons p60 (empty))))) (by decide +kernel)
private lemma p211 : Nat.Prime 6354077 := 
  cert 6354077 2 23 _ (cons p0 (cons p0 (cons p80 (cons p130 (empty))))) (by decide +kernel)
private lemma p212 : Nat.Prime 29970169 := 
  cert 29970169 7 25 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p209 (empty)))))) (by decide +kernel)
private lemma p213 : Nat.Prime 34797199 := 
  cert 34797199 3 26 _ (cons p0 (cons p1 (cons p6 (cons p24 (cons p142 (empty)))))) (by decide +kernel)
private lemma p214 : Nat.Prime 36016481 := 
  cert 36016481 3 26 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p35 (cons p108 (empty))))))))) (by decide +kernel)
private lemma p215 : Nat.Prime 45231293 := 
  cert 45231293 2 26 _ (cons p0 (cons p0 (cons p21 (cons p205 (empty))))) (by decide +kernel)
private lemma p216 : Nat.Prime 57826141 := 
  cert 57826141 10 26 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p8 (cons p200 (empty))))))) (by decide +kernel)
private lemma p217 : Nat.Prime 94689211 := 
  cert 94689211 2 27 _ (cons p0 (cons p1 (cons p2 (cons p3 (cons p4 (cons p37 (cons p45 (empty)))))))) (by decide +kernel)
private lemma p218 : Nat.Prime 361347821 := 
  cert 361347821 2 29 _ (cons p0 (cons p0 (cons p2 (cons p133 (cons p160 (empty)))))) (by decide +kernel)
private lemma p219 : Nat.Prime 384114257 := 
  cert 384114257 3 29 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p28 (cons p49 (cons p96 (empty)))))))) (by decide +kernel)
private lemma p220 : Nat.Prime 1168812637 := 
  cert 1168812637 2 31 _ (cons p0 (cons p0 (cons p1 (cons p9 (cons p20 (cons p33 (cons p58 (empty)))))))) (by decide +kernel)
private lemma p221 : Nat.Prime 1395372353 := 
  cert 1395372353 3 31 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p4 (cons p9 (cons p12 (cons p115 (empty))))))))))) (by decide +kernel)
private lemma p222 : Nat.Prime 1411621229 := 
  cert 1411621229 2 31 _ (cons p0 (cons p0 (cons p8 (cons p43 (cons p203 (empty)))))) (by decide +kernel)
private lemma p223 : Nat.Prime 2621050027 := 
  cert 2621050027 2 32 _ (cons p0 (cons p1 (cons p3 (cons p121 (cons p191 (empty)))))) (by decide +kernel)
private lemma p224 : Nat.Prime 2751478721 := 
  cert 2751478721 3 32 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p24 (cons p204 (empty)))))))))) (by decide +kernel)
private lemma p225 : Nat.Prime 14645691871 := 
  cert 14645691871 15 34 _ (cons p0 (cons p1 (cons p2 (cons p11 (cons p48 (cons p201 (empty))))))) (by decide +kernel)
private lemma p226 : Nat.Prime 26984698361 := 
  cert 26984698361 3 35 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p9 (cons p28 (cons p71 (cons p73 (empty))))))))) (by decide +kernel)
private lemma p227 : Nat.Prime 33878909497 := 
  cert 33878909497 5 35 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p222 (empty)))))) (by decide +kernel)
private lemma p228 : Nat.Prime 43766882377 := 
  cert 43766882377 15 36 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p3 (cons p12 (cons p211 (empty)))))))) (by decide +kernel)
private lemma p229 : Nat.Prime 175067529509 := 
  cert 175067529509 2 38 _ (cons p0 (cons p0 (cons p228 (empty)))) (by decide +kernel)
private lemma p230 : Nat.Prime 942634303601 := 
  cert 942634303601 3 40 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p2 (cons p4 (cons p11 (cons p36 (cons p196 (empty))))))))))) (by decide +kernel)
private lemma p231 : Nat.Prime 1675931193799 := 
  cert 1675931193799 6 41 _ (cons p0 (cons p1 (cons p91 (cons p218 (empty))))) (by decide +kernel)
private lemma p232 : Nat.Prime 22684573773161 := 
  cert 22684573773161 3 45 _ (cons p0 (cons p0 (cons p0 (cons p2 (cons p5 (cons p16 (cons p119 (cons p208 (empty))))))))) (by decide +kernel)
private lemma p233 : Nat.Prime 29117736612499 := 
  cert 29117736612499 2 45 _ (cons p0 (cons p1 (cons p21 (cons p26 (cons p34 (cons p43 (cons p180 (empty)))))))) (by decide +kernel)
private lemma p234 : Nat.Prime 84483873442721 := 
  cert 84483873442721 3 47 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p2 (cons p7 (cons p61 (cons p128 (cons p194 (empty))))))))))) (by decide +kernel)
private lemma p235 : Nat.Prime 119378869933031 := 
  cert 119378869933031 7 47 _ (cons p0 (cons p2 (cons p192 (cons p219 (empty))))) (by decide +kernel)
private lemma p236 : Nat.Prime 686426876479103 := 
  cert 686426876479103 5 50 _ (cons p0 (cons p4 (cons p19 (cons p20 (cons p36 (cons p213 (empty))))))) (by decide +kernel)
private lemma p237 : Nat.Prime 955030959464249 := 
  cert 955030959464249 3 50 _ (cons p0 (cons p0 (cons p0 (cons p235 (empty))))) (by decide +kernel)
private lemma p238 : Nat.Prime 1636217895446581 := 
  cert 1636217895446581 7 51 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p11 (cons p152 (cons p169 (cons p172 (empty))))))))) (by decide +kernel)
private lemma p239 : Nat.Prime 3814830227302697 := 
  cert 3814830227302697 3 52 _ (cons p0 (cons p0 (cons p0 (cons p3 (cons p15 (cons p30 (cons p52 (cons p214 (empty))))))))) (by decide +kernel)
private lemma p240 : Nat.Prime 11833736110992121 := 
  cert 11833736110992121 11 54 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p5 (cons p9 (cons p15 (cons p171 (cons p207 (empty))))))))))) (by decide +kernel)
private lemma p241 : Nat.Prime 25996521544042507 := 
  cert 25996521544042507 2 55 _ (cons p0 (cons p1 (cons p39 (cons p232 (empty))))) (by decide +kernel)
private lemma p242 : Nat.Prime 32808320083684133 := 
  cert 32808320083684133 2 55 _ (cons p0 (cons p0 (cons p5 (cons p26 (cons p44 (cons p226 (empty))))))) (by decide +kernel)
private lemma p243 : Nat.Prime 43185589945972501 := 
  cert 43185589945972501 2 56 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p2 (cons p2 (cons p2 (cons p5 (cons p176 (cons p212 (empty))))))))))) (by decide +kernel)
private lemma p244 : Nat.Prime 3516459349362451621 := 
  cert 3516459349362451621 2 62 _ (cons p0 (cons p0 (cons p1 (cons p2 (cons p53 (cons p100 (cons p124 (cons p217 (empty))))))))) (by decide +kernel)
private lemma p245 : Nat.Prime 128012349806587935961 := 
  cert 128012349806587935961 11 67 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p102 (cons p237 (empty)))))))) (by decide +kernel)
private lemma p246 : Nat.Prime 396918090814074379919 := 
  cert 396918090814074379919 13 69 _ (cons p0 (cons p11 (cons p26 (cons p54 (cons p92 (cons p143 (cons p216 (empty)))))))) (by decide +kernel)
private lemma p247 : Nat.Prime 497117892896709021923 := 
  cert 497117892896709021923 2 69 _ (cons p0 (cons p40 (cons p41 (cons p60 (cons p106 (cons p225 (empty))))))) (by decide +kernel)
private lemma p248 : Nat.Prime 1129902840508294552177 := 
  cert 1129902840508294552177 15 70 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p6 (cons p23 (cons p53 (cons p126 (cons p223 (empty))))))))))))) (by decide +kernel)
private lemma p249 : Nat.Prime 1439044852750898722997 := 
  cert 1439044852750898722997 2 71 _ (cons p0 (cons p0 (cons p7 (cons p27 (cons p55 (cons p74 (cons p186 (cons p215 (empty))))))))) (by decide +kernel)
private lemma p250 : Nat.Prime 2171070900036464560853 := 
  cert 2171070900036464560853 2 71 _ (cons p0 (cons p0 (cons p6 (cons p84 (cons p190 (cons p231 (empty))))))) (by decide +kernel)
private lemma p251 : Nat.Prime 3219719055954769360463 := 
  cert 3219719055954769360463 5 72 _ (cons p0 (cons p28 (cons p138 (cons p188 (cons p229 (empty)))))) (by decide +kernel)
private lemma p252 : Nat.Prime 16311832322494711212193 := 
  cert 16311832322494711212193 5 74 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p79 (cons p158 (cons p193 (cons p221 (empty))))))))))) (by decide +kernel)
private lemma p253 : Nat.Prime 21325994398300032388823 := 
  cert 21325994398300032388823 10 75 _ (cons p0 (cons p3 (cons p3 (cons p153 (cons p243 (empty)))))) (by decide +kernel)
private lemma p254 : Nat.Prime 27626075597027036314169 := 
  cert 27626075597027036314169 6 75 _ (cons p0 (cons p0 (cons p0 (cons p6 (cons p37 (cons p144 (cons p187 (cons p197 (cons p206 (empty)))))))))) (by decide +kernel)
private lemma p255 : Nat.Prime 58195365842624348412343 := 
  cert 58195365842624348412343 6 76 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p111 (cons p114 (cons p147 (cons p227 (empty)))))))))) (by decide +kernel)
private lemma p256 : Nat.Prime 416845612807001195683777 := 
  cert 416845612807001195683777 5 79 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p250 (empty))))))))) (by decide +kernel)
private lemma p257 : Nat.Prime 2981459845814116427788739 := 
  cert 2981459845814116427788739 2 82 _ (cons p0 (cons p72 (cons p251 (empty)))) (by decide +kernel)
private lemma p258 : Nat.Prime 6361957760687807241389779 := 
  cert 6361957760687807241389779 2 83 _ (cons p0 (cons p1 (cons p1 (cons p4 (cons p48 (cons p245 (empty))))))) (by decide +kernel)
private lemma p259 : Nat.Prime 92782704176988876896331253 := 
  cert 92782704176988876896331253 2 87 _ (cons p0 (cons p0 (cons p1 (cons p5 (cons p6 (cons p91 (cons p117 (cons p241 (empty))))))))) (by decide +kernel)
private lemma p260 : Nat.Prime 99491412756292744807229591 := 
  cert 99491412756292744807229591 7 87 _ (cons p0 (cons p2 (cons p62 (cons p75 (cons p195 (cons p238 (empty))))))) (by decide +kernel)
private lemma p261 : Nat.Prime 337644946373670968503859371 := 
  cert 337644946373670968503859371 2 89 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p1 (cons p2 (cons p256 (empty)))))))) (by decide +kernel)
private lemma p262 : Nat.Prime 2083743269361007419252353459 := 
  cert 2083743269361007419252353459 2 91 _ (cons p0 (cons p178 (cons p255 (empty)))) (by decide +kernel)
private lemma p263 : Nat.Prime 2378823402667932284320851577 := 
  cert 2378823402667932284320851577 5 91 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p7 (cons p59 (cons p112 (cons p116 (cons p120 (cons p127 (cons p184 (cons p202 (empty))))))))))))) (by decide +kernel)
private lemma p264 : Nat.Prime 1056775017283709694850765187149 := 
  cert 1056775017283709694850765187149 6 100 _ (cons p0 (cons p0 (cons p1 (cons p3 (cons p3 (cons p4 (cons p7 (cons p74 (cons p83 (cons p125 (cons p240 (empty)))))))))))) (by decide +kernel)
private lemma p265 : Nat.Prime 1773638104889763327019316783251 := 
  cert 1773638104889763327019316783251 7 101 _ (cons p0 (cons p1 (cons p2 (cons p2 (cons p2 (cons p3 (cons p3 (cons p78 (cons p136 (cons p199 (cons p236 (empty)))))))))))) (by decide +kernel)
private lemma p266 : Nat.Prime 35777453834843367771129979419307 := 
  cert 35777453834843367771129979419307 3 105 _ (cons p0 (cons p1 (cons p1 (cons p1 (cons p3 (cons p8 (cons p19 (cons p198 (cons p249 (empty)))))))))) (by decide +kernel)
private lemma p267 : Nat.Prime 93385399579678155420393623988409 := 
  cert 93385399579678155420393623988409 7 107 _ (cons p0 (cons p0 (cons p0 (cons p1 (cons p1 (cons p4 (cons p175 (cons p182 (cons p246 (empty)))))))))) (by decide +kernel)
private lemma p268 : Nat.Prime 1445027297089264096942056820713527 := 
  cert 1445027297089264096942056820713527 5 111 _ (cons p0 (cons p14 (cons p63 (cons p107 (cons p189 (cons p248 (empty))))))) (by decide +kernel)
private lemma p269 : Nat.Prime 2556603102805604825118446952584573 := 
  cert 2556603102805604825118446952584573 2 111 _ (cons p0 (cons p0 (cons p57 (cons p157 (cons p177 (cons p253 (empty))))))) (by decide +kernel)
private lemma p270 : Nat.Prime 4232804207075495580051505804690993 := 
  cert 4232804207075495580051505804690993 7 112 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p7 (cons p11 (cons p181 (cons p258 (empty)))))))))) (by decide +kernel)
private lemma p271 : Nat.Prime 7401212497798351067923101805850053 := 
  cert 7401212497798351067923101805850053 2 113 _ (cons p0 (cons p0 (cons p1 (cons p3 (cons p103 (cons p185 (cons p257 (empty)))))))) (by decide +kernel)
private lemma p272 : Nat.Prime 9251008501301594668723598448302347 := 
  cert 9251008501301594668723598448302347 3 113 _ (cons p0 (cons p1 (cons p110 (cons p264 (empty))))) (by decide +kernel)
private lemma p273 : Nat.Prime 29125681664226770161451436236090993 := 
  cert 29125681664226770161451436236090993 3 115 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p8 (cons p48 (cons p49 (cons p60 (cons p109 (cons p132 (cons p167 (cons p234 (empty))))))))))))) (by decide +kernel)
private lemma p274 : Nat.Prime 87995843957253953211410065289828689981 := 
  cert 87995843957253953211410065289828689981 6 127 _ (cons p0 (cons p0 (cons p1 (cons p1 (cons p1 (cons p2 (cons p25 (cons p50 (cons p179 (cons p261 (empty))))))))))) (by decide +kernel)
private lemma p275 : Nat.Prime 223297822619407911269953540549720779101 := 
  cert 223297822619407911269953540549720779101 2 128 _ (cons p0 (cons p0 (cons p2 (cons p2 (cons p5 (cons p150 (cons p266 (empty)))))))) (by decide +kernel)
private lemma p276 : Nat.Prime 217129178616385282522532271677576052759623 := 
  cert 217129178616385282522532271677576052759623 5 138 _ (cons p0 (cons p10 (cons p17 (cons p161 (cons p271 (empty)))))) (by decide +kernel)
private lemma p277 : Nat.Prime 5678071111293684552540816983561045289682879 := 
  cert 5678071111293684552540816983561045289682879 7 143 _ (cons p0 (cons p1 (cons p88 (cons p131 (cons p168 (cons p183 (cons p262 (empty)))))))) (by decide +kernel)
private lemma p278 : Nat.Prime 11160735654988467854723579634762057780978913 := 
  cert 11160735654988467854723579634762057780978913 5 144 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p13 (cons p50 (cons p145 (cons p269 (empty))))))))))) (by decide +kernel)
private lemma p279 : Nat.Prime 38215896443542316387632691165421958547082263 := 
  cert 38215896443542316387632691165421958547082263 5 145 _ (cons p0 (cons p3 (cons p151 (cons p166 (cons p173 (cons p200 (cons p259 (empty)))))))) (by decide +kernel)
private lemma p280 : Nat.Prime 87162258495207210448865424099866452287398417 := 
  cert 87162258495207210448865424099866452287398417 3 146 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p5 (cons p8 (cons p135 (cons p146 (cons p268 (empty)))))))))) (by decide +kernel)
private lemma p281 : Nat.Prime 32138178182902693024796329241971858666062148967 := 
  cert 32138178182902693024796329241971858666062148967 5 155 _ (cons p0 (cons p3 (cons p9 (cons p113 (cons p118 (cons p159 (cons p270 (empty)))))))) (by decide +kernel)
private lemma p282 : Nat.Prime 36946701033364119674034091348656341137577449681 := 
  cert 36946701033364119674034091348656341137577449681 14 155 _ (cons p0 (cons p0 (cons p0 (cons p0 (cons p1 (cons p2 (cons p87 (cons p276 (empty))))))))) (by decide +kernel)
private lemma p283 : Nat.Prime 13507012225451290159997981580211704912264408291989 := 
  cert 13507012225451290159997981580211704912264408291989 3 164 _ (cons p0 (cons p0 (cons p7 (cons p122 (cons p280 (empty)))))) (by decide +kernel)
private lemma p284 : Nat.Prime 1087376702517728167316385634917597993221473765611359 := 
  cert 1087376702517728167316385634917597993221473765611359 7 170 _ (cons p0 (cons p156 (cons p162 (cons p278 (empty))))) (by decide +kernel)
private lemma p285 : Nat.Prime 7536912821801819909278873721758131341043539826929863 := 
  cert 7536912821801819909278873721758131341043539826929863 3 173 _ (cons p0 (cons p1 (cons p1 (cons p10 (cons p283 (empty)))))) (by decide +kernel)

end ShiftProof
open ShiftProof

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a097977_R1_H2_R2.H1 := by
  intro n hn hi
  interval_cases n
  · exact witness p210 (cons p0 (cons p1 (cons p2 (cons p4 (cons p5 (cons p6 (cons p10 (empty)))))))) (by decide +kernel)
  · exact witness p220 (cons p1 (cons p2 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p47 (empty))))))))) (by decide +kernel)
  · exact witness p224 (cons p0 (cons p2 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p11 (empty)))))))))) (by decide +kernel)
  · exact witness p230 (cons p1 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p14 (empty))))))))))) (by decide +kernel)
  · exact witness p233 (cons p0 (cons p1 (cons p2 (cons p3 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p113 (empty)))))))))))) (by decide +kernel)
  · exact witness p242 (cons p2 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p82 (empty))))))))))))) (by decide +kernel)
  · exact witness p239 (cons p0 (cons p1 (cons p2 (cons p3 (cons p4 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p35 (empty)))))))))))))) (by decide +kernel)
  · exact witness p244 (cons p1 (cons p2 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p15 (cons p19 (empty))))))))))))))) (by decide +kernel)
  · exact witness p247 (cons p0 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p18 (cons p38 (empty)))))))))))))))) (by decide +kernel)
  · exact witness p254 (cons p1 (cons p2 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p16 (cons p111 (empty))))))))))))))))) (by decide +kernel)
  · exact witness p252 (cons p0 (cons p1 (cons p2 (cons p3 (cons p4 (cons p5 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p18 (cons p30 (empty)))))))))))))))))) (by decide +kernel)
  · exact witness p263 (cons p2 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p16 (cons p17 (cons p20 (cons p115 (empty))))))))))))))))))) (by decide +kernel)
  · exact witness p260 (cons p0 (cons p1 (cons p2 (cons p3 (cons p4 (cons p5 (cons p6 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p16 (cons p17 (cons p19 (cons p44 (empty)))))))))))))))))))) (by decide +kernel)
  · exact witness p265 (cons p1 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p16 (cons p17 (cons p18 (cons p19 (cons p22 (cons p65 (empty))))))))))))))))))))) (by decide +kernel)
  · exact witness p267 (cons p0 (cons p2 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p16 (cons p17 (cons p18 (cons p19 (cons p20 (cons p23 (cons p77 (empty)))))))))))))))))))))) (by decide +kernel)
  · exact witness p273 (cons p1 (cons p2 (cons p3 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p16 (cons p17 (cons p18 (cons p19 (cons p20 (cons p21 (cons p24 (cons p123 (empty))))))))))))))))))))))) (by decide +kernel)
  · exact witness p272 (cons p0 (cons p1 (cons p2 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p16 (cons p17 (cons p18 (cons p19 (cons p20 (cons p21 (cons p23 (cons p88 (empty)))))))))))))))))))))))) (by decide +kernel)
  · exact witness p274 (cons p2 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p16 (cons p17 (cons p18 (cons p19 (cons p20 (cons p21 (cons p22 (cons p23 (cons p24 (cons p45 (empty))))))))))))))))))))))))) (by decide +kernel)
  · exact witness p275 (cons p0 (cons p1 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p16 (cons p17 (cons p18 (cons p19 (cons p20 (cons p21 (cons p22 (cons p23 (cons p27 (cons p70 (empty)))))))))))))))))))))))))) (by decide +kernel)
  · exact witness p277 (cons p1 (cons p2 (cons p3 (cons p4 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p16 (cons p17 (cons p18 (cons p19 (cons p20 (cons p21 (cons p22 (cons p23 (cons p24 (cons p25 (cons p33 (cons p149 (empty))))))))))))))))))))))))))) (by decide +kernel)
  · exact witness p279 (cons p0 (cons p2 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p16 (cons p17 (cons p18 (cons p19 (cons p20 (cons p21 (cons p22 (cons p23 (cons p24 (cons p25 (cons p29 (cons p148 (empty)))))))))))))))))))))))))))) (by decide +kernel)
  · exact witness p281 (cons p1 (cons p2 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p16 (cons p17 (cons p18 (cons p19 (cons p20 (cons p21 (cons p22 (cons p23 (cons p24 (cons p25 (cons p26 (cons p27 (cons p42 (cons p98 (empty))))))))))))))))))))))))))))) (by decide +kernel)
  · exact witness p282 (cons p0 (cons p1 (cons p2 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p16 (cons p17 (cons p18 (cons p19 (cons p20 (cons p21 (cons p22 (cons p23 (cons p24 (cons p25 (cons p26 (cons p27 (cons p31 (cons p139 (empty)))))))))))))))))))))))))))))) (by decide +kernel)
  · exact witness p285 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p10 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p16 (cons p17 (cons p18 (cons p19 (cons p20 (cons p21 (cons p22 (cons p23 (cons p24 (cons p25 (cons p26 (cons p27 (cons p28 (cons p29 (cons p30 (cons p34 (cons p63 (empty))))))))))))))))))))))))))))))) (by decide +kernel)
  · exact witness p284 (cons p0 (cons p1 (cons p2 (cons p3 (cons p4 (cons p5 (cons p6 (cons p7 (cons p8 (cons p9 (cons p11 (cons p12 (cons p13 (cons p14 (cons p15 (cons p16 (cons p17 (cons p18 (cons p19 (cons p20 (cons p21 (cons p22 (cons p23 (cons p24 (cons p25 (cons p26 (cons p27 (cons p28 (cons p29 (cons p56 (cons p141 (empty)))))))))))))))))))))))))))))))) (by decide +kernel)
