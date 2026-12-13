import OMAReductions.R_oeis_a235709_R1_H2_R2
import Mathlib

-- Reuse our GoldBits sieve for distinct prime summands up to 8000000.
namespace GoldBits
open Finset

def bits (d k : ℕ) := (2^(d*k)-1)/(2^d-1)

theorem step (d k : ℕ) (pos : 0<d) :
    bits d (k+1) = 1+2^d * bits d k := by
  have two : 2 ≤ 2^d := Nat.one_lt_pow pos.ne' (by decide)
  unfold bits
  rw [pow_mul,pow_mul,← Nat.geomSum_eq two,← Nat.geomSum_eq two,sum_range_succ']
  simp only [pow_zero,pow_succ',← Finset.mul_sum,add_comm]

theorem bit (d k j : ℕ) (pos : 0<d) (lo : j<k) :
    (bits d k).testBit (j*d) = true := by
  induction j generalizing k with
  | zero =>
    obtain _|k := k
    · omega
    rw [step _ _ pos,zero_mul,Nat.testBit_zero]
    have z := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 pos.ne')
    rw [Nat.add_mod,Nat.mul_mod,z,zero_mul]
    decide
  | succ j ih =>
    obtain _|k := k
    · omega
    rw [step _ _ pos, Nat.succ_mul,Nat.testBit_add,Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (by exact Nat.one_lt_pow pos.ne' (by decide)), zero_add]
    exact ih k (by omega)

def strike (N d : ℕ) := (bits d (N/d+1)) <<< (d*d)

def composites (N b : ℕ) :=
  (List.range b).foldr (fun i a => strike N (2*i+3) ||| a) (strike N 2 ||| 3)

def primes (N b : ℕ) := (2^(N+1)-1) ^^^ composites N b

def hits (P : ℕ) (q : ℕ) :=
  if P.testBit q then (P >>> (q+1)) <<< (2*q+1) else 0

def unions (P L : ℕ) := (List.range (L+1)).foldr (fun q v => hits P q ||| v) 0

def covers (N b L d start : ℕ) :=
  let mask := bits d (N/d+1)
  (unions (primes N b) L ||| (2^start-1)) &&& mask = mask

theorem include_bit {F : ℕ → ℕ} {l : List ℕ} {n a : ℕ}
    (h : a.testBit n = true ∨ ∃ i ∈ l, (F i).testBit n = true) :
    (l.foldr (fun i v => F i ||| v) a).testBit n = true := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases h with t|⟨j,hj,t⟩
    · exact .inr (ih (.inl t))
    rcases List.mem_cons.mp hj with rfl|u
    · exact .inl t
    · exact .inr (ih (.inr ⟨j,u,t⟩))

theorem strike_ok {n N d : ℕ} (size : n ≤ N) (p : 0<d) (dv : d∣n) (lo : d ≤ n/d) :
    (strike N d).testBit n = true := by
  have eq := Nat.div_mul_cancel dv
  have high := Nat.mul_le_mul_right d lo
  have bound : n/d ≤ N/d := Nat.div_le_div_right size
  have sub : (n/d-d)*d=n-d*d := by rw [Nat.sub_mul,eq]
  rw [strike,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,← sub]
  exact ⟨by omega,bit _ _ _ p (by omega)⟩

theorem composite {n N b : ℕ} (size : n ≤ N) (cap : N < (2*b+3)^2)
    (np : ¬ n.Prime) : (composites N b).testBit n = true := by
  unfold composites
  apply include_bit
  by_cases lo : n<2
  · left
    rw [Nat.testBit_or,Bool.or_eq_true]
    right
    interval_cases n <;> decide
  have mp := Nat.minFac_prime (by omega : n≠1)
  have le := Nat.minFac_le_div (by omega : 0<n) np
  have used := strike_ok size mp.pos (Nat.minFac_dvd n) le
  rcases mp.eq_two_or_odd with even|odd
  · left
    rw [even] at used
    rw [Nat.testBit_or,Bool.or_eq_true]
    exact .inl used
  · right
    have low := mp.two_le
    have small := (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
      (((Nat.minFac_sq_le_self (by omega : 0<n) np).trans size).trans_lt cap)
    refine ⟨n.minFac/2-1,List.mem_range.mpr (by omega),?_⟩
    rwa [show 2*(n.minFac/2-1)+3=n.minFac by omega]

theorem prime {n N b : ℕ} (size : n ≤ N) (cap : N < (2*b+3)^2)
    (h : (primes N b).testBit n=true) : n.Prime := by
  by_contra np
  rw [primes,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
    composite size cap np,decide_eq_true (by omega : n<N+1)] at h
  contradiction

theorem obtain_hit {P n : ℕ} {l : List ℕ}
    (h : (l.foldr (fun i v => hits P i ||| v) 0).testBit n=true) :
    ∃ q ∈ l, P.testBit q = true ∧ q < n-q ∧ P.testBit (n-q) = true := by
  induction l with
  | nil => simp at h
  | cons q l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with here|tail
    · unfold hits at here
      split_ifs at here with ok
      · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight] at here
        exact ⟨q,List.mem_cons_self,ok,by omega,by
          rw [← show q+1+(n- (2*q+1))=n-q by omega]
          exact here.2⟩
      · simp at here
    · obtain ⟨a,h1,h2,h3,h4⟩ := ih tail
      exact ⟨a,List.mem_cons_of_mem _ h1,h2,h3,h4⟩

theorem covered (N b L d start : ℕ) (dp : 0<d) (cap : N < (2*b+3)^2)
    (ok : covers N b L d start) (n : ℕ) (lo : start ≤ n) (hi : n ≤ N)
    (multiple : d∣n) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q<r ∧ q≤L ∧ q+r=n := by
  have wanted : (bits d (N/d+1)).testBit n = true := by
    have u := bit d (N/d+1) (n/d) dp (Nat.lt_succ_of_le (Nat.div_le_div_right hi))
    rwa [Nat.div_mul_cancel multiple] at u
  unfold covers at ok
  have h := congrArg (fun z : ℕ => z.testBit n) ok
  simp only [Nat.testBit_and,wanted,Bool.and_true,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
    show ¬n<start by omega,decide_false,Bool.or_false] at h
  obtain ⟨q,hq,p,u,v⟩ := obtain_hit (P:=primes N b) (l:=List.range (L+1)) h
  have := List.mem_range.mp hq
  exact ⟨q,n-q,prime (by omega) cap p,prime (by omega) cap v,u,by omega,by omega⟩
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 30000 in
theorem interval (m : ℕ) (lo : 8 ≤ m) (hi : m ≤ 8000000) (rem : m%2=0) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ q ≤ 751 ∧ q+r=m := by
  apply covered 8000000 1414 751 2 8 (by decide) (by decide) _ m lo hi (Nat.dvd_of_mod_eq_zero rem)
  unfold covers
  decide +kernel

end GoldBits

/-! A transfer from additive prime pairs to Sun's quadratic residue problem.
The prime exponents need only sum to a multiple of the order of 2.
In the Goldbach application, equal summands are harmless. -/
namespace MersennePair
open ZMod

def QR (a p : ℕ) : Prop := ¬ p ∣ a ∧ ∃ x : ℕ, x ^ 2 ≡ a [MOD p]

variable {p q r : ℕ} [Fact p.Prime]

theorem criterion :
    QR (2^q-1) p ↔ (2 : ZMod p)^q ≠ 1 ∧ IsSquare ((2 : ZMod p)^q-1) := by
  have E : ((↑(2^q-1 : ℕ)) : ZMod p) = (2:ZMod p)^q-1 := by
    rw [Nat.cast_sub (Nat.one_le_pow q 2 (by decide))]
    push_cast
    rfl
  unfold QR
  rw [← ZMod.natCast_eq_zero_iff, E, sub_eq_zero]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · rintro ⟨n,h⟩
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,E] at h
    exact ⟨n,by rw [← h,sq]⟩
  · rintro ⟨n,h⟩
    exact ⟨n.val,by rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,E,
      ZMod.natCast_zmod_val,h,sq]⟩

theorem nz (big : 7 < p) : (2 : ZMod p) ≠ 0 := by
  have : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp this

theorem paired (big : 7 < p) (cop : Nat.Coprime q r) (odd : q%2=1)
    (period : (2 : ZMod p)^(q+r) = 1) :
    (QR (2^q-1) p ↔ QR (2^r-1) p) ↔ p%8=1 ∨ p%8=3 := by
  have t := nz big
  have h : (2 : ZMod p)^q * 2^r = 1 := by rwa [← pow_add]
  have ne : (2 : ZMod p)^q ≠ 1 := by
    intro e
    rw [e,one_mul] at h
    have g := pow_gcd_eq_one.mpr ⟨e,h⟩
    rw [cop.gcd_eq_one,pow_one] at g
    exact one_ne_zero (α := ZMod p) (by linear_combination g)
  have nr : (2 : ZMod p)^r ≠ 1 := by
    intro e
    rw [e,mul_one] at h
    exact ne h
  have eq : ((2 : ZMod p)^q-1) = -2 * ((2^r-1)*(2^(q/2))^2) := by
    rw [← pow_mul, show q/2*2=q-1 by omega]
    have he : (2 : ZMod p) * 2^(q-1) = 2^q := by
      rw [← pow_succ',show q-1+1=q by omega]
    linear_combination h + (2^r - 1) * he
  let a : ℤ := 2^q-1
  let b : ℤ := 2^r-1
  have ea : (a : ZMod p) = 2^q-1 := by simp [a]
  have eb : (b : ZMod p) = 2^r-1 := by simp [b]
  have hh : legendreSym p a = legendreSym p (-2) * legendreSym p b := by
    let m : ℤ := 2^(q/2)
    have em : (m : ZMod p) ≠ 0 := by simpa [m] using pow_ne_zero (q/2) t
    have em' : legendreSym p (m*m)=1 := by rw [legendreSym.mul,← sq,legendreSym.sq_one p em]
    have hm : (a : ZMod p) = ((↑((-2 : ℤ)*(b*(m*m)))) : ZMod p) := by
      rw [ea,eq]
      simp only [Int.cast_mul,Int.cast_neg,Int.cast_ofNat,eb,sq,m,Int.cast_pow]
    have hmod := (ZMod.intCast_eq_intCast_iff _ _ p).mp hm
    rw [legendreSym.mod p a, show a % p = _ from hmod, ← legendreSym.mod,
      legendreSym.mul,legendreSym.mul,em',mul_one]
  rw [criterion,criterion,and_iff_right ne,and_iff_right nr,← ea,← eb,
    ← legendreSym.eq_one_iff p (by rw [ea];exact sub_ne_zero.mpr ne),
    ← legendreSym.eq_one_iff p (by rw [eb];exact sub_ne_zero.mpr nr),
    hh,legendreSym.at_neg_two (by omega),χ₈'_nat_eq_if_mod_eight,if_neg (by
      have := (Fact.out : Nat.Prime p).eq_two_or_odd
      omega)]
  have bd := legendreSym.eq_one_or_neg_one p (a:=b) (by rw [eb];exact sub_ne_zero.mpr nr)
  by_cases e : p%8=1 ∨ p%8=3
  · simp [e]
  · rcases bd with d|d <;> norm_num [e,d]

theorem three (_big : 7 < p) (e : p%12=1 ∨ p%12=11) : QR (2^2-1) p := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h : legendreSym p 3 = 1 := by
    have reduce : legendreSym 3 p = legendreSym 3 (↑(p%3)) := by
      rw [legendreSym.mod 3 p,Int.natCast_emod]
    rcases e with e|e
    · have h := legendreSym.quadratic_reciprocity_one_mod_four
        (p:=p) (q:=3) (by omega) (by decide)
      rw [reduce,show p%3=1 by omega,Int.natCast_one,legendreSym.at_one] at h
      simpa using h.symm
    · have h := legendreSym.quadratic_reciprocity_three_mod_four
        (p:=p) (q:=3) (by omega) (by decide)
      rw [reduce,show p%3=2 by omega,show (↑(2:ℕ) : ℤ)=2 by rfl,legendreSym.at_two (by decide),
        χ₈_nat_eq_if_mod_eight] at h
      norm_num at h
      omega
  have ne : ((↑(3:ℤ)):ZMod p) ≠ 0 := by
    intro z
    have := (legendreSym.eq_zero_iff p 3).mpr z
    omega
  rw [criterion]
  have sp := (legendreSym.eq_one_iff _ ne).mp h
  norm_num at ne sp
  have ew : (2 : ZMod p)^2-1=3 := by ring
  exact ⟨sub_ne_zero.mp (ew ▸ ne),by rw [ew];exact sp⟩

def good (p : ℕ) := ∃ q : ℕ, q.Prime ∧ q < p ∧ QR (2^q-1) p

theorem complementary (big : 7 < p) (mod8 : p%8=5 ∨ p%8=7)
    (hq : q.Prime) (hr : r.Prime) (diff : q ≠ r) (ql : q<p) (rl : r<p)
    (period : (2:ZMod p)^(q+r)=1) : good p := by
  by_contra no
  have both : QR (2^q-1) p ↔ QR (2^r-1) p :=
    ⟨fun h => False.elim (no ⟨q,hq,ql,h⟩),fun h => False.elim (no ⟨r,hr,rl,h⟩)⟩
  have cop := (Nat.coprime_primes hq hr).mpr diff
  rcases hq.eq_two_or_odd with e|e
  · have := (paired big cop.symm (hr.eq_two_or_odd.resolve_left (by omega))
      (by rwa [add_comm])).mp both.symm
    omega
  · have := (paired big cop e period).mp both
    omega

theorem goldbach (big : 7 < p) (mod8 : p%8=5 ∨ p%8=7)
    (hq : q.Prime) (hr : r.Prime) (sum : q+r=p-1) : good p := by
  by_cases diff : q ≠ r
  · exact complementary big mod8 hq hr diff (by omega) (by omega)
      (by rw [sum];exact ZMod.pow_card_sub_one_eq_one (nz big))
  have odd := hq.eq_two_or_odd
  have hp := (Fact.out : Nat.Prime p)
  have pd : p%3≠0 := by
    intro z
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero z)
    omega
  have qd : q%3≠0 := by
    intro z
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero z)
    omega
  have e : q%6=5 := by
    have d : q%6%3≠0 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
    have t : q%6%2=1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6)];omega
    have v : (2*(q%6)+1)%3≠0 := by
      rw [Nat.add_mod,Nat.mul_mod,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6),
        ← Nat.mul_mod,← Nat.add_mod,show 2*q+1=p by omega]
      exact pd
    have chk : ∀ a : Fin 6, a.val%3≠0 → a.val%2=1 → (2*a.val+1)%3≠0 → a.val=5 := by decide
    exact chk ⟨q%6,Nat.mod_lt _ (by decide)⟩ d t v
  have E : p%12=11 := by
    have z : p=11+12*(q/6) := by omega
    rw [z,Nat.add_mul_mod_self_left]
  exact ⟨2,Nat.prime_two,by omega,three big (Or.inr E)⟩

theorem neighbors (big : 7 < p) (e : p%8=1 ∨ p%8=3)
    (hq : q.Prime) (ql : q<p)
    (period : (2 : ZMod p)^(q-1)=1 ∨ (2 : ZMod p)^(q+1)=1) : good p := by
  refine ⟨q,hq,ql,?_⟩
  have one : QR (2^1-1) p := by
    rw [criterion,pow_one,show (2:ZMod p)-1=1 by ring]
    exact ⟨by intro h; exact one_ne_zero (α := ZMod p) (by linear_combination h),⟨1,by simp⟩⟩
  rcases period with h|h
  · rw [criterion,← Nat.sub_add_cancel hq.one_lt.le,pow_succ,h,one_mul]
    rw [criterion,pow_one] at one
    exact one
  · rw [add_comm] at h
    exact (((paired big (Nat.coprime_one_left q) (by decide) h).mpr e).mp one)

theorem split24 (big : 7<p) :
    p%12=1 ∨ p%12=11 ∨ p%24=5 ∨ p%24=7 ∨ p%24=17 ∨ p%24=19 := by
  have hp := (Fact.out : Nat.Prime p)
  have pd : p%3≠0 := by
    intro z
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero z)
    omega
  have rem : ∀ a : Fin 24, a.val%2=1 → a.val%3≠0 →
      a.val%12=1 ∨ a.val%12=11 ∨ a.val=5 ∨ a.val=7 ∨ a.val=17 ∨ a.val=19 := by decide
  have h := rem ⟨p%24,Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 24),
    Nat.mod_mod_of_dvd p (by decide : 3 ∣ 24),Nat.mod_mod_of_dvd p (by decide : 12 ∣ 24)] at h
  exact h (hp.eq_two_or_odd.resolve_left (by omega)) pd

theorem transfer (big : 7<p)
    (pairs : (p%24=5 ∨ p%24=7) → p ≤ 8000001 ∨
      ((∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q+r=p-1) ∨
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q≠r ∧ q<p ∧ r<p ∧ (2 : ZMod p)^(q+r)=1))
    (near : (p%24=17 ∨ p%24=19) →
      (∃ q : ℕ, q.Prime ∧ q<p ∧ ((2 : ZMod p)^(q-1)=1 ∨ (2 : ZMod p)^(q+1)=1))) : good p := by
  rcases split24 big with a|b|c
  · exact ⟨2,Nat.prime_two,by omega,three big (.inl a)⟩
  · exact ⟨2,Nat.prime_two,by omega,three big (.inr b)⟩
  rw [← or_assoc] at c
  rcases c with m|m
  · have e : p%8=5 ∨ p%8=7 := by
      rw [← Nat.mod_mod_of_dvd p (by decide : 8 ∣ 24)]
      rcases m with h|h <;> rw [h] <;> decide
    rcases pairs m with lo|⟨q,r,hq,hr,s⟩|⟨q,r,hq,hr,d,u,v,o⟩
    · have hp := (Fact.out : Nat.Prime p).eq_two_or_odd
      obtain ⟨q,r,hq,hr,_,_,s⟩ := GoldBits.interval (p-1) (by omega) (by omega) (by omega)
      exact goldbach big e hq hr s
    · exact goldbach big e hq hr s
    · exact complementary big e hq hr d u v o
  · obtain ⟨q,hq,l,h⟩ := near m
    apply neighbors big _ hq l h
    rw [← Nat.mod_mod_of_dvd p (by decide : 8 ∣ 24)]
    rcases m with h'|h' <;> rw [h'] <;> decide

end MersennePair

theorem OMA.solution : OMA.R_oeis_a235709_R1_H2_R2.H1 := by
  intro p hp big pairs near
  have : Fact p.Prime := ⟨hp⟩
  exact MersennePair.transfer big pairs near

