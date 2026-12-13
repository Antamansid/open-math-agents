import OMAReductions.R_OeisA76495_conjecture_R1_H1_R1_H1_R1
import Mathlib

namespace SquareRemainder
open Finset ArithmeticFunction

theorem divisor_test {n k d : ℕ} (sq : IsSquare n) (eq : sigma 1 n = k*n+5)
    (hd : d ∣ sigma 1 n) : jacobiSym (-(5:ℤ)*k) d ≠ -1 := by
  rintro h
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h
  obtain ⟨r,rfl⟩ := sq
  refine ⟨(k:ZMod d)*r,?_⟩
  rw [eq] at hd
  have t := (ZMod.natCast_eq_zero_iff _ d).mpr hd
  push_cast at t ⊢
  linear_combination -(k:ZMod d)*t

theorem geom_factor (p d t : ℕ) :
    (∑ i ∈ range d, p^i) ∣ ∑ i ∈ range (d*t), p^i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,sum_range_add]
    simp_rw [pow_add]
    rw [← mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

theorem block {n p d : ℕ} (hp : p ∈ n.primeFactors) (hd : d ∣ n.factorization p+1) :
    (∑ i ∈ range d, p^i) ∣ sigma 1 n := by
  have pr := Nat.prime_of_mem_primeFactors hp
  have hn := (Nat.mem_primeFactors.mp hp).2.2
  have hcop := (Nat.coprime_ordCompl pr hn).pow_left (n.factorization p)
  apply dvd_trans (b := sigma 1 (p ^ n.factorization p))
  · rw [sigma_one_apply_prime_pow pr]
    obtain ⟨t,ht⟩ := hd
    rw [ht]
    exact geom_factor p d t
  · have eq := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
    rw [Nat.ordProj_mul_ordCompl_eq_self] at eq
    rw [eq]
    exact dvd_mul_right _ _

theorem forbidden {n d : ℕ} (sq : IsSquare n) (eq : sigma 1 n = 2*n+5)
    (hd : d ∣ sigma 1 n) (bad : d % 40 = 21 ∨ d % 40 = 31) : False := by
  have odd : Odd d := Nat.odd_iff.mpr (by omega)
  have h : jacobiSym (-10) d ≠ -1 := divisor_test sq eq hd
  rw [jacobiSym.mod_right _ odd] at h
  change jacobiSym (-10) (d%40) ≠ -1 at h
  rcases bad with r | r <;> rw [r] at h <;> norm_num at h

theorem period (r t : ℕ) (hr : 0 < r) :
    (∑ i ∈ range (r+8*t), 5^i : ℕ) ≡ ∑ i ∈ range r, 5^i [MOD 40] := by
  induction t with
  | zero => simp only [mul_zero,add_zero]; exact Nat.ModEq.refl _
  | succ t ih =>
    rw [Nat.mul_succ,← add_assoc,sum_range_add]
    simp only [pow_add (5:ℕ) (r+8*t)]
    rw [← mul_sum]
    have hd : 40 ∣ 5^(r+8*t) * ∑ i ∈ range 8, 5^i := by
      exact mul_dvd_mul (show 5 ∣ 5^(r+8*t) from dvd_pow_self 5 (by omega))
        (show 8 ∣ ∑ i ∈ range 8, 5^i by decide)
    have step := ih.add (Nat.modEq_zero_iff_dvd.mpr hd)
    rw [add_zero] at step
    exact step

theorem at_five {n d : ℕ} (sq : IsSquare n) (eq : sigma 1 n = 2*n+5)
    (hp : 5 ∈ n.primeFactors) (hd : d ∣ n.factorization 5 + 1) :
    d % 8 = 1 ∨ d % 8 = 7 := by
  have he : Odd (n.factorization 5 + 1) := by
    obtain ⟨r,rfl⟩ := sq
    rw [← pow_two,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact ⟨_,rfl⟩
  have ho := Nat.odd_iff.mp (he.of_dvd_nat hd)
  by_contra h
  apply forbidden sq eq (block hp hd)
  have f := Nat.mod_add_div d 8
  have v : d%8=3 ∨ d%8=5 := by omega
  rcases v with v | v
  · right
    have a := period 3 (d/8) (by decide)
    rw [← v,f] at a
    rw [v] at a
    exact a
  · left
    have a := period 5 (d/8) (by decide)
    rw [← v,f] at a
    rw [v] at a
    exact a

theorem contributor {n q : ℕ} (sq : IsSquare n) (eq : sigma 1 n = 2*n+5)
    (hp : q ∈ n.primeFactors) (ho : Odd q)
    (hq : q % 5 = 1) (he : n.factorization q % 10 = 4) :
    q % 20 = 1 ∧ 41 ≤ q := by
  have h := Nat.odd_iff.mp ho
  have res : q % 20 = 1 := by
    by_contra bad
    have b := block hp (show 5 ∣ n.factorization q + 1 by omega)
    let t := q/20
    have rep : q=20*t+11 := by unfold t; omega
    let x := 80+571*t+1520*t^2+1800*t^3+800*t^4
    have u : (∑ i ∈ range 5, q^i) = 5*(40*x+21) := by
      simp only [sum_range_succ,sum_range_zero]
      rw [rep]
      unfold x
      ring
    rw [u] at b
    exact forbidden sq eq (dvd_trans (dvd_mul_left _ 5) b) (Or.inl (by omega))
  refine ⟨res,?_⟩
  have pr := Nat.prime_of_mem_primeFactors hp
  have lo := pr.two_le
  have h21 : q ≠ 21 := by rintro rfl; norm_num at pr
  omega

theorem power_bound {n p : ℕ} (sq : IsSquare n) (eq : sigma 1 n = 2*n+5)
    (hn : Odd n) (hp : p ∈ n.primeFactors) (h5 : p ≠ 5) :
    3^2 ≤ p^n.factorization p ∧ (p ≠ 3 → 11^2 ≤ p^n.factorization p) ∧
      (p ≠ 3 → p ≠ 11 → 49^2 ≤ p^n.factorization p) := by
  obtain ⟨pr,hdiv,h0⟩ := Nat.mem_primeFactors.mp hp
  have two := pr.two_le
  have odd := Nat.odd_iff.mp (hn.of_dvd_nat hdiv)
  have he : Even (n.factorization p) := by
    obtain ⟨r,rfl⟩ := sq
    rw [← pow_two,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact even_two_mul _
  have ep : 1 ≤ n.factorization p :=
    (pr.pow_dvd_iff_le_factorization h0).mp (by simpa using hdiv)
  have e2 : 2 ≤ n.factorization p := by have := Nat.even_iff.mp he; omega
  have sm : p < 49 → p ≠ 3 → p ≠ 11 → 4 ≤ n.factorization p := by
    intro bound h3 h11
    by_contra not4
    have e : n.factorization p = 2 := by have := Nat.even_iff.mp he; omega
    have b := block hp (show 3 ∣ n.factorization p + 1 by omega)
    simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add] at b
    have v (t : ℕ) (ht : t ∣ 1+p+p^2) : jacobiSym (-10) t ≠ -1 :=
      divisor_test sq eq (ht.trans b)
    have cases : p=7 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 ∨ p=31 ∨ p=37 ∨ p=41 ∨ p=43 ∨ p=47 := by
      interval_cases p <;> first | omega | norm_num at pr
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v 3 (by decide) (by norm_num)
    · exact v 3 (by decide) (by norm_num)
    · exact v 307 (by decide) (by norm_num)
    · exact v 3 (by decide) (by norm_num)
    · exact v 79 (by decide) (by norm_num)
    · exact v 67 (by decide) (by norm_num)
    · exact v 3 (by decide) (by norm_num)
    · exact v 3 (by decide) (by norm_num)
    · exact v 1723 (by decide) (by norm_num)
    · exact v 3 (by decide) (by norm_num)
    · exact v 61 (by decide) (by norm_num)
  have big (a : p ≠ 3) (b : p ≠ 11) : 49^2 ≤ p^n.factorization p := by
    by_cases h : p < 49
    · have h4 := sm h a b
      have lo : 7 ≤ p := by omega
      change 7^4 ≤ p^n.factorization p
      gcongr; omega
    · have lo : 49 ≤ p := by omega
      gcongr; omega
  refine ⟨?_,?_,big⟩
  · have lo : 3 ≤ p := by omega
    gcongr; omega
  · intro h
    by_cases b : p = 11
    · subst p
      gcongr; omega
    exact (by decide : 11^2 ≤ (49:ℕ)^2).trans (big h b)

theorem combined {n q : ℕ} (hn : Odd n) (sq : IsSquare n) (eq : sigma 1 n = 2*n+5)
    (h5 : 5 ∣ n) (hp : q ∈ n.primeFactors)
    (hq : q % 5 = 1) (he : n.factorization q % 10 = 4) :
    (∀ d : ℕ, d ∣ n.factorization 5 + 1 → d%8=1 ∨ d%8=7) ∧
    q % 20 = 1 ∧ 41 ≤ q ∧ 5^6*q^4 ∣ n ∧ 44152515625 ≤ n := by
  have hn0 := (Nat.mem_primeFactors.mp hp).2.2
  have mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,h5,hn0⟩
  have hdiv := fun d => @at_five n d sq eq mem
  have hh := hdiv _ (dvd_refl _)
  have hlo : 1 ≤ n.factorization 5 :=
    (Nat.prime_five.pow_dvd_iff_le_factorization hn0).mp (by simpa using h5)
  have h6 : 5^6 ∣ n := (Nat.prime_five.pow_dvd_iff_le_factorization hn0).mpr (by omega)
  have hq4 : q^4 ∣ n := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn0).mpr
    (by omega)
  have hc : Nat.Coprime 5 q := Nat.prime_five.coprime_iff_not_dvd.mpr (by omega)
  have hprod := ((hc.pow_left 6).pow_right 4).mul_dvd_of_dvd_of_dvd h6 hq4
  obtain ⟨h20,h41⟩ := contributor sq eq hp (hn.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)) hq he
  refine ⟨hdiv,h20,h41,hprod,?_⟩
  apply le_trans _ (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hprod)
  change 5^6*41^4 ≤ 5^6*q^4
  gcongr



theorem enough (s : Finset ℕ) (p : ℕ) : s.card ≤ (s.erase p).card+1 := by
  by_cases h : p ∈ s
  · exact (card_erase_add_one h).symm.le
  · simp [erase_eq_of_notMem h]

theorem strong {n q : ℕ} (hn : Odd n) (sq : IsSquare n) (eq : sigma 1 n = 2*n+5)
    (card : 5 ≤ n.primeFactors.card) (h5 : 5 ∣ n) (hp : q ∈ n.primeFactors)
    (hq : q % 5 = 1) (he : n.factorization q % 10 = 4) :
    115445096927015625 ≤ n := by
  obtain ⟨_,_,hq41,hd,_⟩ := combined hn sq eq h5 hp hq he
  let s := (n.primeFactors.erase 5).erase q
  have cs : 3 ≤ s.card := by
    have := enough n.primeFactors 5
    have := enough (n.primeFactors.erase 5) q
    unfold s
    omega
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((s.erase 3).erase 11).card by
    have := enough s 3
    have := enough (s.erase 3) 11
    omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((s.erase c).erase 3).card by
    have := enough s c
    have := enough (s.erase c) 3
    omega)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((s.erase c).erase b).card by
    have := enough s c
    have := enough (s.erase c) b
    omega)
  simp only [s,mem_erase] at ha hb hc
  obtain ⟨ab,ac,aq,a5,am⟩ := ha
  obtain ⟨b3,bc,bq,b5,bm⟩ := hb
  obtain ⟨c11,c3,cq,c5,cm⟩ := hc
  have A := (power_bound sq eq hn am a5).1
  have B := (power_bound sq eq hn bm b5).2.1 b3
  have C := (power_bound sq eq hn cm c5).2.2 c3 c11
  have pa := Nat.prime_of_mem_primeFactors am
  have pb := Nat.prime_of_mem_primeFactors bm
  have pc := Nat.prime_of_mem_primeFactors cm
  have pq := Nat.prime_of_mem_primeFactors hp
  have cb (p : ℕ) (pr : p.Prime) (p5 : p ≠ 5) (d : p ≠ q) :
      Nat.Coprime (5^6*q^4) (p^n.factorization p) :=
    (((Nat.coprime_primes Nat.prime_five pr).mpr p5.symm).pow _ _).mul_left
      (((Nat.coprime_primes pq pr).mpr d.symm).pow _ _)
  have fab := ((Nat.coprime_primes pa pb).mpr ab).pow (n.factorization a) (n.factorization b)
  have fac := ((Nat.coprime_primes pa pc).mpr ac).pow (n.factorization a) (n.factorization c)
  have fbc := ((Nat.coprime_primes pb pc).mpr bc).pow (n.factorization b) (n.factorization c)
  have da := (cb a pa a5 aq).mul_dvd_of_dvd_of_dvd hd (Nat.ordProj_dvd n a)
  have db := ((cb b pb b5 bq).mul_left fab).mul_dvd_of_dvd_of_dvd da (Nat.ordProj_dvd n b)
  have dc := (((cb c pc c5 cq).mul_left fac).mul_left fbc).mul_dvd_of_dvd_of_dvd db
    (Nat.ordProj_dvd n c)
  apply le_trans _ (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2) dc)
  change 5^6*41^4*3^2*11^2*49^2 ≤ _
  exact Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq41 4)) A) B) C

end SquareRemainder

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro n k hn size sq eq
  constructor
  · intro p hp a ha t ht
    exact SquareRemainder.divisor_test sq eq (ht.trans (SquareRemainder.block hp ha))
  · rintro rfl h5 q hp hq he
    obtain ⟨ds,res,lo,dvd,_⟩ := SquareRemainder.combined hn sq eq h5 hp hq he
    exact ⟨ds,res,lo,dvd,SquareRemainder.strong hn sq eq size h5 hp hq he⟩

