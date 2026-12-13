import OMAReductions.R_mo_306760_R1_H2_R2
import Mathlib
/-! Multiplicative and parity restrictions for nonunitary perfect numbers. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b2932978eb761a65453e8e626dc4d79e4d92a58e/reductions/mo-306760.R1.H1.R1.lean#L3-L134 (via LTS Wiki)
/- Divisor-product bijection adapted from upstream
Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R2 at 95a11934fd. -/
namespace NonunitaryFormula

open Finset Nat
open scoped ArithmeticFunction.sigma

private lemma prod_primePow_dvd_self {n : ℕ} (hn : n ≠ 0) {T : Finset ℕ}
    (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ (n.factorization p)) * (∏ p ∈ n.primeFactors \ T, p ^ (n.factorization p)) = n := by
  have hpart : T ∪ (n.primeFactors \ T) = n.primeFactors := Finset.union_sdiff_of_subset hT
  have hdisj : Disjoint T (n.primeFactors \ T) := Finset.disjoint_sdiff
  rw [← Finset.prod_union hdisj, hpart]
  have hfac := Nat.prod_factorization_pow_eq_self hn
  simpa [Finsupp.prod, Nat.support_factorization] using hfac

private lemma prime_dvd_prod_primePow_iff {n : ℕ} {T : Finset ℕ}
    (hT : T ⊆ n.primeFactors) {q : ℕ} (hq : q.Prime) :
    q ∣ ∏ p ∈ T, p ^ (n.factorization p) ↔ q ∈ T := by
  constructor
  · intro hdvd
    obtain ⟨p, hpT, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
    have hq_dvd_p : q ∣ p := hq.dvd_of_dvd_pow hqp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hT hpT)
    have hEq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hq_dvd_p
    exact hEq ▸ hpT
  · intro hqT
    have hq_pos : 0 < n.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hq
        (Nat.mem_primeFactors.mp (hT hqT)).2.2
        (Nat.dvd_of_mem_primeFactors (hT hqT))
    exact dvd_trans (dvd_pow_self q hq_pos.ne') (Finset.dvd_prod_of_mem _ hqT)

private lemma unitary_divisors_sum_eq_prod {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ (n.factorization p)) := by
  classical
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p ^ (n.factorization p)) ?_ ?_ ?_ ?_
  · intro T hT
    have hTsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
    have hmul := prod_primePow_dvd_self hn.ne' hTsub
    set d := ∏ p ∈ T, p ^ (n.factorization p)
    set e := ∏ p ∈ n.primeFactors \ T, p ^ (n.factorization p)
    have hd_pos : 0 < d := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hTsub hp)).pos _
    have hd_dvd : d ∣ n := ⟨e, hmul.symm⟩
    have hd_le : d ≤ n := Nat.le_of_dvd hn hd_dvd
    have hdiv : n / d = e := by
      rw [← hmul, Nat.mul_div_cancel_left _ hd_pos]
    have hcop : d.Coprime (n / d) := by
      rw [hdiv]
      refine Nat.coprime_of_dvd fun q hq hqd hqe => ?_
      have hqT : q ∈ T := (prime_dvd_prod_primePow_iff hTsub hq).mp hqd
      have hqS : q ∈ n.primeFactors \ T :=
        (prime_dvd_prod_primePow_iff Finset.sdiff_subset hq).mp hqe
      exact (Finset.mem_sdiff.mp hqS).2 hqT
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_dvd, hcop⟩
  · intro T₁ hT₁ T₂ hT₂ hEq
    have hsub1 : T₁ ⊆ n.primeFactors := Finset.mem_powerset.mp hT₁
    have hsub2 : T₂ ⊆ n.primeFactors := Finset.mem_powerset.mp hT₂
    ext q
    constructor
    · intro hq1
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hsub1 hq1)
      have hdvd1 : q ∣ ∏ p ∈ T₁, p ^ (n.factorization p) :=
        (prime_dvd_prod_primePow_iff hsub1 hq_prime).mpr hq1
      rw [hEq] at hdvd1
      exact (prime_dvd_prod_primePow_iff hsub2 hq_prime).mp hdvd1
    · intro hq2
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hsub2 hq2)
      have hdvd2 : q ∣ ∏ p ∈ T₂, p ^ (n.factorization p) :=
        (prime_dvd_prod_primePow_iff hsub2 hq_prime).mpr hq2
      rw [← hEq] at hdvd2
      exact (prime_dvd_prod_primePow_iff hsub1 hq_prime).mp hdvd2
  · intro d hd
    obtain ⟨hdIcc, hd_dvd, hd_cop⟩ := Finset.mem_filter.mp hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hdIcc).1
    let T := n.primeFactors.filter (fun p => p ∣ d)
    refine ⟨T, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    have hd_fac := Nat.prod_factorization_pow_eq_self hd_pos.ne'
    have hpf_eq : d.primeFactors = T := by
      ext p
      simp only [T, Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpd, _⟩
        exact ⟨⟨hp, dvd_trans hpd hd_dvd, hn.ne'⟩, hpd⟩
      · rintro ⟨⟨hp, _, _⟩, hpd⟩
        exact ⟨hp, hpd, hd_pos.ne'⟩
    have hval_eq : ∀ p ∈ T, n.factorization p = d.factorization p := by
      intro p hpT
      obtain ⟨hpn, hpd⟩ := Finset.mem_filter.mp hpT
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpn
      have hnot : ¬ p ∣ n / d := fun hpq =>
        hp_prime.not_dvd_one (hd_cop.gcd_eq_one ▸ Nat.dvd_gcd hpd hpq)
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hq_ne : n / d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact hn.ne' hmul.symm
      rw [← hmul, Nat.factorization_mul hd_pos.ne' hq_ne, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
    rw [← hd_fac]
    simpa [Finsupp.prod, Nat.support_factorization, hpf_eq] using
      Finset.prod_congr rfl fun p hp => by rw [hval_eq p hp]
  · intro _ _; rfl

/-- Nonunitary perfection in terms of ordinary and unitary divisor products. -/
theorem product_identity {n : ℕ} (hn : 0 < n)
    (h : ∑ d ∈ n.divisors.filter (fun d => ¬ d.Coprime (n / d)), d = n) :
    ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i =
      n + ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d)) =
      (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdn, hcop⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hdn, Nat.divisor_le hdn⟩, Nat.dvd_of_mem_divisors hdn, hcop⟩
    · intro hd
      obtain ⟨_, hdiv, hcop⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hn.ne'⟩, hcop⟩
  have he := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d.Coprime (n / d)) id
  simp only [id_eq] at he
  rw [hset, unitary_divisors_sum_eq_prod hn, h] at he
  have hex := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (k:=1) hn.ne'
  rw [ArithmeticFunction.sigma_one_apply] at hex
  simp only [mul_one] at hex
  rw [← hex, ← he]
  exact Nat.add_comm _ _

end NonunitaryFormula

namespace NonunitaryParity
open Finset Nat
def D (n : ℕ) := n.divisors.filter (fun d => ¬ Nat.Coprime d (n / d))
def Good (n : ℕ) := ∑ d ∈ D n, d = n
def S (n : ℕ) := n.primeFactors.filter (fun p => Odd (n.factorization p))
def blockSum (p e : ℕ) := ∑ j ∈ range (e+1), p^j

theorem pair_sum (p t : ℕ) : blockSum p (2*t+1) =
    (p+1) * (∑ j ∈ range (t+1), (p^2)^j) := by
  induction t with
  | zero => simp [blockSum,sum_range_succ,add_comm]
  | succ t ih =>
    unfold blockSum at ih ⊢
    rw [show 2*(t+1)+1+1 = (2*t+1+1)+1+1 by omega,
      sum_range_succ,sum_range_succ,ih,sum_range_succ _ (t+1)]
    rw [pow_succ p (2*t+1+1),← pow_mul,show 2*(t+1)=2*t+1+1 by omega]
    ring

theorem budget {n : ℕ} (hn : 0 < n) (h : Good n) :
    (∏ p ∈ S n, (p+1)) ∣ n := by
  have eq := NonunitaryFormula.product_identity hn h
  have sub : S n ⊆ n.primeFactors := filter_subset _ _
  have g : (∏ p ∈ S n, (p+1)) ∣ (∏ p ∈ n.primeFactors, blockSum p (n.factorization p)) := by
    refine dvd_trans (prod_dvd_prod_of_dvd _ _ ?_) (prod_dvd_prod_of_subset _ _ _ sub)
    intro p hp
    obtain ⟨t,ht⟩ := (mem_filter.mp hp).2
    rw [ht,pair_sum]
    exact dvd_mul_right _ _
  have u : (∏ p ∈ S n, (p+1)) ∣ (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) := by
    refine dvd_trans (prod_dvd_prod_of_dvd _ _ ?_) (prod_dvd_prod_of_subset _ _ _ sub)
    intro p hp
    have d := (mem_filter.mp hp).2.add_dvd_pow_add_pow (p:ℤ) 1
    rw [one_pow] at d
    rw [add_comm 1]
    exact_mod_cast d
  exact (Nat.dvd_add_iff_left u).mpr (eq ▸ (show (∏ p ∈ S n, (p+1)) ∣
    ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p + 1), p^i from g))

theorem pair_factors {p q : ℕ} {f : ℕ → ℕ} {s : Finset ℕ}
    (hp : p ∈ s) (hq : q ∈ s) (ne : q ≠ p) :
    f p*f q ∣ ∏ a ∈ s, f a := by
  rw [← mul_prod_erase _ f hp]
  exact Nat.mul_dvd_mul (dvd_refl _) (dvd_prod_of_mem _ (mem_erase.mpr ⟨ne,hq⟩))

theorem lifts {m t d : ℕ} (ht : 0 < t) (hd : d ∈ D m) :
    d ∈ D (m*t) ∧ d*t ∈ D (m*t) := by
  obtain ⟨hd,hc⟩ := mem_filter.mp hd
  have pos := Nat.pos_of_mem_divisors hd
  obtain ⟨dvd,nz⟩ := Nat.mem_divisors.mp hd
  have e := Nat.mul_div_cancel' dvd
  have nn := Nat.mul_ne_zero nz ht.ne'
  constructor
  · refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left dvd _,nn⟩,?_⟩
    rw [show m*t/d=m/d*t by
      apply Nat.div_eq_of_eq_mul_right pos
      rw [← mul_assoc,e]]
    exact fun h => hc (h.of_dvd_right (dvd_mul_right _ _))
  · refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul dvd (dvd_refl _),nn⟩,?_⟩
    rw [show m*t/(d*t)=m/d by
      apply Nat.div_eq_of_eq_mul_right (Nat.mul_pos pos ht)
      rw [mul_right_comm d t,e]]
    exact fun h => hc (h.of_dvd_left (dvd_mul_right _ _))

theorem primitive {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (am : Good m) (an : Good n) (dvd : m ∣ n) : n=m := by
  obtain ⟨t,rfl⟩ := dvd
  have ht := Nat.pos_of_mul_pos_left hn
  by_cases one : t=1
  · simp [one]
  have ne : (D m).Nonempty := by
    by_contra! h
    unfold Good at am
    rw [h,sum_empty] at am
    omega
  let d := (D m).min' ne
  have dm : d ∈ D m := min'_mem _ _
  have dp := Nat.pos_of_mem_divisors (mem_filter.mp dm).1
  let f (z : ℕ) := z*t
  have inj : Function.Injective f := fun _ _ h => Nat.mul_right_cancel ht h
  have no : d ∉ (D m).image f := by
    intro h
    obtain ⟨z,hz,eq⟩ := mem_image.mp h
    have low : d ≤ z := min'_le _ z hz
    have big := Nat.mul_lt_mul_of_pos_left (show 1<t by omega) (dp.trans_le low)
    unfold f at eq
    omega
  have sub : insert d ((D m).image f) ⊆ D (m*t) := by
    intro z hz
    rcases mem_insert.mp hz with rfl|e
    · exact (lifts ht dm).1
    obtain ⟨v,hv,rfl⟩ := mem_image.mp e
    exact (lifts ht hv).2
  have le := sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  rw [sum_insert no,sum_image inj.injOn] at le
  unfold f at le
  unfold Good at am an
  rw [← sum_mul,am,an] at le
  omega

theorem contribution {n p : ℕ} (hn : 0 < n) (h : Good n) (hp : p ∈ S n) : p+1 ∣ n :=
  dvd_trans (dvd_prod_of_mem (fun q => q+1) hp) (budget hn h)

theorem odd_two {n : ℕ} (hn : 0 < n) (h : Good n) (he : Even n)
    (a : Odd (n.factorization 2)) : 3 ∣ n ∧ (n.factorization 2 = 1 ∨ n=24) := by
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even_iff_two_dvd.mp he,hn.ne'⟩
  have t : 3 ∣ n := contribution hn h (mem_filter.mpr ⟨two,a⟩)
  refine ⟨t,?_⟩
  by_cases one : n.factorization 2=1
  · exact .inl one
  right
  have e : 8 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=3) hn.ne').mpr
    (by obtain ⟨u,hu⟩ := a; omega)
  exact primitive (by decide : 0 < 24) hn (by unfold Good D; decide +kernel) h
    ((by decide : Coprime 8 3).mul_dvd_of_dvd_of_dvd e t)

theorem exists_any {n : ℕ} (hn : 0 < n) (h : Good n) (he : Even n)
    {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (h3 : r ∣ n) : ∃ q ∈ S n, q ≠ 2 := by
  have z := NonunitaryFormula.product_identity hn h
  have three := Nat.mem_primeFactors.mpr ⟨rp,h3,hn.ne'⟩
  have t : 2 ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) := by
    refine dvd_trans ?_ (dvd_prod_of_mem _ three)
    have := Nat.odd_iff.mp ((rp.odd_of_ne_two r2).pow (n:=n.factorization r))
    omega
  have g : 2 ∣ ∏ p ∈ n.primeFactors, blockSum p (n.factorization p) := by
    unfold blockSum
    rw [z]
    exact dvd_add (even_iff_two_dvd.mp he) t
  obtain ⟨q,hq,dv⟩ := ((Nat.prime_iff.mp Nat.prime_two).dvd_finsetProd_iff _).mp g
  have ne : q ≠ 2 := by
    rintro rfl
    unfold blockSum at dv
    rw [sum_range_succ'] at dv
    have d : 2 ∣ ∑ i ∈ range (n.factorization 2), 2^(i+1) :=
      dvd_sum fun i _ => dvd_pow_self 2 (by omega)
    rw [pow_zero] at dv
    omega
  have odd := (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two ne
  have u : blockSum q (n.factorization q) ≡ n.factorization q+1 [MOD 2] := by
    have w : q ≡ 1 [MOD 2] := Nat.odd_iff.mp odd
    have t := Nat.ModEq.sum (s:=range (n.factorization q+1)) (fun i _ => w.pow i)
    simpa [blockSum] using t
  have d := (u.dvd_iff (dvd_refl _)).mp dv
  exact ⟨q,mem_filter.mpr ⟨hq,Nat.odd_iff.mpr (by omega)⟩,ne⟩

theorem shape {n : ℕ} (hn : 0 < n) (h : Good n) (he : Even n)
    (a : n.factorization 2 = 1) :
    9 ∣ n ∧ ∃ q ∈ n.primeFactors, q%4=1 ∧ n.factorization q%4=1 ∧ q+1 ∣ n ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ q → Even (n.factorization p) := by
  have h4 : ¬4 ∣ n := fun u => by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hn.ne').mp u
    omega
  have t := (odd_two hn h he (by rw [a]; decide)).1
  have three := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,t,hn.ne'⟩
  have e3 : Even (n.factorization 3) := by
    by_contra x
    exact h4 (contribution (p:=3) hn h (mem_filter.mpr ⟨three,Nat.not_even_iff_odd.mp x⟩))
  have g3 : 1 ≤ n.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using t)
  have nine : 9 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k:=2) hn.ne').mpr
    (by rw [Nat.even_iff] at e3; omega)
  obtain ⟨q,hq,ne⟩ := exists_any hn h he Nat.prime_three (by decide) t
  obtain ⟨qm,qe⟩ := mem_filter.mp hq
  have qodd := (Nat.prime_of_mem_primeFactors qm).odd_of_ne_two ne
  have qdv := contribution hn h hq
  have q1 : q%4=1 := by
    have no : ¬4 ∣ q+1 := fun e => h4 (e.trans qdv)
    rw [Nat.odd_iff] at qodd
    omega
  have unique (p : ℕ) (pm : p ∈ n.primeFactors) (p2 : p ≠ 2) (pq : p ≠ q) :
      Even (n.factorization p) := by
    by_contra x
    have u := pair_factors (f:=fun a => a+1) hq
      (mem_filter.mpr ⟨pm,Nat.not_even_iff_odd.mp x⟩) pq
    have odd := (Nat.prime_of_mem_primeFactors pm).odd_of_ne_two p2
    exact h4 ((mul_dvd_mul (show 2 ∣ q+1 by omega)
      (show 2 ∣ p+1 by rw [Nat.odd_iff] at odd; omega)).trans (u.trans (budget hn h)))
  refine ⟨nine,q,qm,q1,?_,qdv,unique⟩
  have z := NonunitaryFormula.product_identity hn h
  have du : 4 ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) := by
    apply dvd_trans _ (pair_factors (f:=fun p => 1+p^n.factorization p) qm three (by omega))
    have v := Nat.odd_iff.mp (qodd.pow (n:=n.factorization q))
    have w := Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow (n:=n.factorization 3))
    exact mul_dvd_mul (show 2 ∣ 1+q^n.factorization q by omega)
      (show 2 ∣ 1+3^n.factorization 3 by omega)
  have f : q ≡ 1 [MOD 4] := q1
  have v := Nat.ModEq.sum (s:=range (n.factorization q+1)) (fun i _ => f.pow i)
  have r : blockSum q (n.factorization q) ≡ n.factorization q+1 [MOD 4] := by
    simpa [blockSum] using v
  by_contra bad
  have u : 4 ∣ n.factorization q+1 := by rw [Nat.odd_iff] at qe; omega
  apply h4
  apply (Nat.dvd_add_iff_left du).mpr
  rw [← z]
  exact ((r.dvd_iff (dvd_refl _)).mpr u).trans
    (dvd_prod_of_mem (fun p => blockSum p (n.factorization p)) qm)

theorem normal {n : ℕ} (hn : 0 < n) (h : Good n) (he : Even n)
    (a : n.factorization 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ q%4=1 ∧ n.factorization q%4=1 ∧ Odd r ∧
      n=18*q*r^2 ∧ q+1 ∣ 18*r^2 := by
  obtain ⟨nine,q,qm,q1,qe,dv,others⟩ := shape hn h he a
  have pq := Nat.prime_of_mem_primeFactors qm
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even_iff_two_dvd.mp he,hn.ne'⟩
  let T := (n.primeFactors.erase 2).erase q
  let s := ∏ p ∈ T, p^(n.factorization p/2)
  have rest : (∏ p ∈ T, p^n.factorization p) = s^2 := by
    unfold s
    rw [← prod_pow]
    apply prod_congr rfl
    intro p hp
    obtain ⟨np,hp⟩ := mem_erase.mp hp
    obtain ⟨n2,mp⟩ := mem_erase.mp hp
    have := Nat.even_iff.mp (others p mp n2 np)
    rw [← pow_mul,show n.factorization p/2*2=n.factorization p by omega]
  let w := q^(n.factorization q/2)*s
  have base : n=2*q*w^2 := by
    have f : (∏ p ∈ n.primeFactors, p^n.factorization p) = n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
    have m := mem_erase.mpr (show q ≠ 2 ∧ q ∈ n.primeFactors from ⟨by omega,qm⟩)
    rw [← mul_prod_erase _ _ two,← mul_prod_erase _ _ m,rest,a,pow_one] at f
    unfold w
    calc
      n = 2*(q^n.factorization q*s^2) := f.symm
      _ = 2*q*(q^(n.factorization q/2)*s)^2 := by
        rw [mul_pow,← pow_mul,show n.factorization q/2*2=n.factorization q-1 by omega]
        have v : q^n.factorization q=q*q^(n.factorization q-1) := by
          rw [← pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
        rw [v]
        ring
  have three : 3 ∣ w := by
    have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 9) nine
    rw [base] at h3
    have nd : ¬3 ∣ 2*q := by
      rw [Nat.prime_three.dvd_mul,Nat.dvd_prime pq]
      omega
    exact Nat.prime_three.dvd_of_dvd_pow ((Nat.prime_three.dvd_mul.mp h3).resolve_left nd)
  obtain ⟨r,er⟩ := three
  have nr : n=18*q*r^2 := by rw [base,er]; ring
  have ro : Odd r := by
    by_contra x
    have d := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp x)
    have z : 4 ∣ n := nr.symm ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd d 2) (18*q)
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=2) hn.ne').mp z
    omega
  have cp : Nat.Coprime (q+1) q := by simp
  refine ⟨q,r,pq,q1,qe,ro,nr,cp.dvd_of_dvd_mul_left ?_⟩
  rw [show q*(18*r^2)=n by rw [nr]; ring]
  exact dv

theorem capped {n : ℕ} (hn : 0 < n) (h : Good n) (he : Even n)
    (sq : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p * p ∣ n) :
    (∏ p ∈ S n, (p+1)) ∣ n ∧
    ((∃ q r : ℕ, q.Prime ∧ q%4=1 ∧ n.factorization q%4=1 ∧ Odd r ∧
        n=18*q*r^2 ∧ q+1 ∣ 18*r^2) ∨
      (Even (n.factorization 2) ∧ 2 ≤ n.factorization 2 ∧
       (n.factorization 2 = 2 ∨ ¬ 3 ∣ n) ∧
       1 ≤ (S n).card ∧ (S n).card ≤ n.factorization 2)) := by
  have b := budget hn h
  refine ⟨b,?_⟩
  have not24 : n ≠ 24 := by
    rintro rfl
    obtain ⟨p,hp,ne,d⟩ := sq
    have low := hp.two_le
    have le := Nat.le_of_dvd (by decide : 0<24) d
    have hi : p ≤ 4 := by nlinarith
    interval_cases p <;> contradiction
  rcases Nat.even_or_odd (n.factorization 2) with a|a
  · right
    have lo : 1 ≤ n.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using even_iff_two_dvd.mp he)
    have ev := Nat.even_iff.mp a
    refine ⟨a,by omega,?_,?_,?_⟩
    · by_cases eq : n.factorization 2 = 2
      · exact .inl eq
      right
      intro div
      have u : 8 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization (k:=3) hn.ne').mpr (by omega)
      exact not24 (primitive (by decide : 0 < 24) hn (by unfold Good D; decide +kernel) h
        ((by decide : Coprime 8 3).mul_dvd_of_dvd_of_dvd u div))
    · obtain ⟨p,pr,ne,d⟩ := sq
      obtain ⟨q,hq,_⟩ := exists_any hn h he pr ne ((dvd_mul_right _ _).trans d)
      exact Finset.card_pos.mpr ⟨q,hq⟩
    · apply (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp
      apply dvd_trans _ b
      rw [← Finset.prod_const]
      refine prod_dvd_prod_of_dvd _ _ ?_
      intro p hp
      obtain ⟨m,o⟩ := mem_filter.mp hp
      have ne : p ≠ 2 := by rintro rfl; exact Nat.not_even_iff_odd.mpr o a
      have := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors m).odd_of_ne_two ne)
      omega
  · exact .inl (normal hn h he ((odd_two hn h he a).2.resolve_right not24))

end NonunitaryParity

theorem OMA.solution : OMA.R_mo_306760_R1_H2_R2.H1 := by
  intro n hn he sq h
  exact NonunitaryParity.capped hn h he sq

