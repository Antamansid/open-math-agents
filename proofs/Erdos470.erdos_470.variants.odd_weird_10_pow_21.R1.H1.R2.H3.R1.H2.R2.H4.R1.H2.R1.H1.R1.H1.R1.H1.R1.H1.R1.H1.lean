import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
This leaf fixes the divisor base to 3^6 * 7 * 11 * 19 * 61 and appends two primes.
The size bound and primitive deficiency make both new exponents equal to one.
The proper divisors of the base contain all subset sums from 7 to 65052566.
Scaling this interval through the p and q layers covers every possible positive
excess except 6, which is excluded by an exact bounded divisibility check.
Fang's computational result and divisor-subset method: https://arxiv.org/abs/2207.12906 .
-/

namespace OddWeirdCertificate

open Finset

def Covers (D : Finset ℕ) (lo hi : ℕ) : Prop :=
  ∀ n : ℕ, lo ≤ n → n ≤ hi → ∃ t ⊆ D, ∑ x ∈ t, x = n

theorem extend_one {D : Finset ℕ} {a lo hi : ℕ} (h : Covers D lo hi)
    (ha : a ∉ D) (hgap : lo + a ≤ hi + 1) : Covers (insert a D) lo (hi+a) := by
  intro n hn hupper
  by_cases hsmall : n ≤ hi
  · obtain ⟨t,ht,hs⟩ := h n hn hsmall
    exact ⟨t,ht.trans (subset_insert _ _),hs⟩
  · obtain ⟨t,ht,hs⟩ := h (n-a) (by omega) (by omega)
    refine ⟨insert a t,insert_subset_insert _ ht,?_⟩
    rw [sum_insert (fun hmem => ha (ht hmem)),hs]
    omega

theorem extend_list (items : List ℕ) (D : Finset ℕ) (lo hi : ℕ) (head : Covers D lo hi)
    (hd : items.Nodup) (hdisj : Disjoint D items.toFinset)
    (gap : items.foldr (fun a rest top => decide (lo+a ≤ top+1) && rest (top+a)) (fun _ => true) hi = true) :
    Covers (D ∪ items.toFinset) lo (hi+items.sum) := by
  induction items generalizing D hi with
  | nil => simpa using head
  | cons a xs ih =>
    rcases List.nodup_cons.mp hd with ⟨hana,hxs⟩
    rw [List.toFinset_cons] at hdisj
    have hna : a ∉ D := fun hmem => disjoint_left.mp hdisj hmem (mem_insert_self _ _)
    have hdisj' : Disjoint (insert a D) xs.toFinset := by
      refine disjoint_left.mpr (fun z hz hzx => ?_)
      rcases mem_insert.mp hz with rfl | hz
      · exact hana (List.mem_toFinset.mp hzx)
      · exact disjoint_left.mp hdisj hz (mem_insert_of_mem hzx)
    simp only [List.foldr_cons, Bool.and_eq_true_iff, decide_eq_true_eq] at gap
    have claim := ih (insert a D) (hi+a) (extend_one head hna gap.1) hxs hdisj' gap.2
    simpa [List.toFinset_cons,insert_union,union_insert, Nat.add_assoc] using claim

/-- Adding a scaled consecutive block keeps the original lower endpoint if the ranges overlap. -/
theorem combine_weighted_intervals {lo hi lo' hi' w : ℕ} (hL : lo' ≤ hi')
    (hgap : lo + w ≤ hi + 1) {n : ℕ} (hn : lo+w*lo' ≤ n) (hu : n ≤ hi+w*hi') :
    ∃ a b : ℕ, lo ≤ a ∧ a ≤ hi ∧ lo' ≤ b ∧ b ≤ hi' ∧ a+w*b = n := by
  induction hi', hL using Nat.le_induction with
  | base => exact ⟨n-w*lo',lo',by omega,by omega,le_rfl,le_rfl,by omega⟩
  | succ k hk ih =>
    by_cases hsmall : n ≤ hi+w*k
    · obtain ⟨a,b,ha,hA,hb,hB,he⟩ := ih hsmall
      exact ⟨a,b,ha,hA,hb,hB.trans (Nat.le_succ _),he⟩
    · rw [Nat.mul_succ] at hu
      have hlo : lo + w*(k+1) ≤ n := by rw [Nat.mul_succ]; omega
      exact ⟨n-w*(k+1),k+1,by omega,by simpa [Nat.mul_succ] using Nat.sub_le_iff_le_add.mpr hu,
        hk.trans (Nat.le_succ _),le_rfl,by omega⟩

theorem add_scaled {D E : Finset ℕ} {lo hi lo' hi' w : ℕ}
    (h : Covers D lo hi) (h' : Covers E lo' hi') (hw : 0 < w) (hL : lo' ≤ hi')
    (hgap : lo + w ≤ hi+1) (hmerge : lo+w*lo' ≤ hi+1)
    (hdisj : Disjoint D (E.image (w*·))) : Covers (D ∪ E.image (w*·)) lo (hi+w*hi') := by
  intro n hn hu
  by_cases hsmall : n ≤ hi
  · obtain ⟨t,ht,hs⟩ := h n hn hsmall
    exact ⟨t,ht.trans subset_union_left,hs⟩
  · obtain ⟨a,b,ha,hA,hb,hB,hsum⟩ := combine_weighted_intervals hL hgap (by omega) hu
    obtain ⟨A,hAs,hAsum⟩ := h a ha hA
    obtain ⟨B,hBs,hBsum⟩ := h' b hb hB
    let C := B.image (w*·)
    have hc : C ⊆ E.image (w*·) := image_subset_image hBs
    have hA_C := hdisj.mono hAs hc
    have hcs : ∑ x ∈ C, x = w*b := by
      unfold C
      rw [sum_image (by intro x _ y _ he; exact Nat.eq_of_mul_eq_mul_left hw he), ← mul_sum,hBsum]
    refine ⟨A ∪ C,union_subset_union hAs hc,?_⟩
    rw [sum_union hA_C,hAsum,hcs,hsum]


end OddWeirdCertificate

namespace OddWeirdCertificate

open Finset

def baseHead : Finset ℕ := {1,3,7,9,11,19,21}

def baseTail : List ℕ := [
  27, 33, 57, 61, 63, 77, 81, 99, 133, 171,
  183, 189, 209, 231, 243, 297, 399, 427, 513, 549,
  567, 627, 671, 693, 729, 891, 1159, 1197, 1281, 1463,
  1539, 1647, 1701, 1881, 2013, 2079, 2673, 3477, 3591, 3843,
  4389, 4617, 4697, 4941, 5103, 5643, 6039, 6237, 8019, 8113,
  10431, 10773, 11529, 12749, 13167, 13851, 14091, 14823, 16929, 18117,
  18711, 24339, 31293, 32319, 34587, 38247, 39501, 42273, 44469, 50787,
  54351, 56133, 73017, 89243, 93879, 96957, 103761, 114741, 118503, 126819,
  152361, 163053, 219051, 267729, 281637, 311283, 344223, 355509, 380457, 489159,
  657153, 803187, 844911, 1032669, 1066527, 1141371, 1971459, 2409561, 3098007, 3424113,
  5914377, 7228683, 9294021, 21686049]

def baseDivisors : Finset ℕ := baseHead ∪ baseTail.toFinset

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem base_cover : Covers baseDivisors 7 65052566 := by
  have hprefix : ∀ n : Fin 65, 7 ≤ (n : ℕ) →
      ∃ s ∈ baseHead.powerset, ∑ x ∈ s, x = (n : ℕ) := by decide +kernel
  have hhead : Covers baseHead 7 64 := by
    intro n hlo hhi
    obtain ⟨s,hs,he⟩ := hprefix ⟨n,by omega⟩ hlo
    exact ⟨s,mem_powerset.mp hs,he⟩
  have h := extend_list baseTail baseHead 7 64 hhead (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem base_sound : ∀ d ∈ baseDivisors, 0 < d ∧ d < 65058147 ∧ d ∣ 65058147 := by
  decide +kernel


end OddWeirdCertificate

namespace OddWeirdCertificate

open ArithmeticFunction ArithmeticFunction.sigma Finset

private theorem small_coprime {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hlt : d < p) : p.Coprime d :=
  hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hd h))

theorem prime_base_coprime {p : ℕ} (hp : p.Prime) (hp0 : 24381 ≤ p) : p.Coprime 65058147 := by
  rw [show (65058147 : ℕ) = 3^6*7*11*19*61 by decide]
  have h (d : ℕ) (hd : 0 < d) (hlt : d < 24381) := small_coprime hp hd (hlt.trans_le hp0)
  exact (((((h 3 (by decide) (by decide)).pow_right 6).mul_right (h 7 (by decide) (by decide))).mul_right
    (h 11 (by decide) (by decide))).mul_right (h 19 (by decide) (by decide))).mul_right (h 61 (by decide) (by decide))

set_option maxHeartbeats 0 in
private theorem base_sigma : σ 1 65058147 = 130110720 := by
  rw [show (65058147 : ℕ) = 3^6*7*11*19*61 by decide]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : (3^6*7*11*19 : ℕ).Coprime 61),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (3^6*7*11 : ℕ).Coprime 19),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (3^6*7 : ℕ).Coprime 11),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (3^6 : ℕ).Coprime 7)]
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
    ← pow_one (7 : ℕ), sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
    ← pow_one (11 : ℕ), sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
    ← pow_one (19 : ℕ), sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
    ← pow_one (61 : ℕ), sigma_one_apply_prime_pow (by decide : Nat.Prime 61)]
  decide

theorem sigma_base_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp0 : 24381 ≤ p) (hpq : p < q) :
    σ 1 (65058147*p*q) = 130110720*(p+1)*(q+1) := by
  have hqp := (Nat.coprime_primes hq hp).2 hpq.ne.symm
  have hqprod := ((prime_base_coprime hq (hp0.trans hpq.le)).mul_right hqp).symm
  have hpval : σ 1 p = p+1 := by
    simpa [add_comm, sum_range_succ] using sigma_one_apply_prime_pow (i:=1) hp
  have hqval : σ 1 q = q+1 := by
    simpa [add_comm, sum_range_succ] using sigma_one_apply_prime_pow (i:=1) hq
  rw [isMultiplicative_sigma.map_mul_of_coprime hqprod,
    isMultiplicative_sigma.map_mul_of_coprime (prime_base_coprime hp hp0).symm,
    base_sigma,hpval,hqval]

private theorem small_continuation_abundant {p q : ℕ} (hp0 : 24381 ≤ p) (hpq : p < q)
    (hqB : q < 26000) (hs : σ 1 (65058147*p*q) = 130110720*(p+1)*(q+1)) :
    (65058147*p*q).Abundant := by
  apply Nat.abundant_iff_sum_divisors.mpr
  rw [← sigma_one_apply,hs]
  have htop : p*q ≤ 26000*26000 := Nat.mul_le_mul (hpq.le.trans hqB.le) hqB.le
  have hlow : 48763 ≤ p+q+1 := by omega
  nlinarith only [htop,hlow]

/-- A repeated continuation prime would force an already abundant proper divisor. -/
theorem continuation_exponents_one {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp0 : 24381 ≤ p) (hpq : p < q) (he : 0 < e) (hf : 0 < f)
    (hnB : 65058147*p^e*q^f < 10^21)
    (hprim : ∀ d ∈ (65058147*p^e*q^f).properDivisors, d.Deficient) : e=1 ∧ f=1 := by
  by_contra! hne
  have hcases : 2 ≤ e ∨ 2 ≤ f := by omega
  have hpE : p ≤ p^e := by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e by omega)
  have hqF : q ≤ q^f := by simpa using Nat.pow_le_pow_right hq.pos (show 1 ≤ f by omega)
  have hqB : q < 26000 := by
    by_contra! hqLarge
    have H : 65058147*24381^2*26000 ≤ 65058147*p^e*q^f := by
      rcases hcases with hE | hF
      · have ha := Nat.pow_le_pow_right hp.pos hE
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hp0 2).trans ha))
          (hqLarge.trans hqF)
      · have ha := Nat.pow_le_pow_right hq.pos hF
        have hs : 65058147*24381^2*26000 ≤ 65058147*24381*26000^2 := by decide
        exact hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hp0.trans hpE))
          ((Nat.pow_le_pow_left hqLarge 2).trans ha))
    norm_num at H hnB
    omega
  have hproper : 65058147*p*q ∈ (65058147*p^e*q^f).properDivisors := by
    apply Nat.mem_properDivisors.mpr
    refine ⟨Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (dvd_pow_self _ (by omega))) (dvd_pow_self _ (by omega)),?_⟩
    rcases hcases with hE | hF
    · have hpStrict : p < p^e := by
        have H : p^1 < p^e := Nat.pow_lt_pow_right (by have := hp.two_le; omega) (by omega)
        simpa using H
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hpStrict (by decide)) hq.pos |>.trans_le
        (Nat.mul_le_mul_left _ hqF)
    · have hqStrict : q < q^f := by
        have H : q^1 < q^f := Nat.pow_lt_pow_right (by have := hq.two_le; omega) (by omega)
        simpa using H
      exact (Nat.mul_lt_mul_of_pos_left hqStrict (Nat.mul_pos (by decide) hp.pos)).trans_le
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpE))
  have hab := small_continuation_abundant hp0 hpq hqB (sigma_base_two_primes hp hq hp0 hpq)
  exact (not_lt_of_ge (Nat.le_of_lt hab)) (hprim _ hproper)


end OddWeirdCertificate

namespace OddWeirdCertificate

private theorem excess_rearrange {p q Δ : ℕ}
    (h : 2*65058147*p*q+Δ = 130110720*(p+1)*(q+1)) :
    5574*p*q+Δ = 130110720*(p+q+1) := by nlinarith only [h]

set_option maxRecDepth 16384 in
private theorem abundant_prime_bounds {p q Δ : ℕ} (hp : 24381 ≤ p) (hpq : p < q)
    (hpos : 0 < Δ) (h : 5574*p*q+Δ = 130110720*(p+q+1)) : p ≤ 47000 ∧ q ≤ 548000 := by
  constructor
  · by_contra! hbig
    have H := Nat.zero_le ((p-47000) * (q-47000))
    have hp' : p - 47000 + 47000 = p := Nat.sub_add_cancel hbig.le
    have hq' : q - 47000 + 47000 = q := Nat.sub_add_cancel (hbig.le.trans hpq.le)
    rw [← hp',← hq'] at h
    nlinarith only [h,hpos,H,Nat.zero_le (p-47000),Nat.zero_le (q-47000)]
  · by_contra! hbig
    have H := Nat.zero_le ((p-24381) * (q-548001))
    have hp' : p - 24381 + 24381 = p := Nat.sub_add_cancel hp
    have hq' : q - 548001 + 548001 = q := by omega
    rw [← hp',← hq'] at h
    nlinarith only [h,hpos,H,Nat.zero_le (p-24381),Nat.zero_le (q-548001)]

set_option maxRecDepth 16384 in
private theorem excess_upper {p q Δ : ℕ} (hp : 24381 ≤ p) (hq : 24381 ≤ q)
    (h : 5574*p*q+Δ = 130110720*(p+q+1)) : Δ ≤ 65052566*(1+p+q) := by
  have hp' : p - 24381 + 24381 = p := Nat.sub_add_cancel hp
  have hq' : q - 24381 + 24381 = q := Nat.sub_add_cancel hq
  rw [← hp',← hq'] at h ⊢
  nlinarith only [h,Nat.zero_le (p-24381),Nat.zero_le (q-24381),
    Nat.zero_le ((p-24381) * (q-24381))]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem excess_six_table : ∀ i : Fin 23, ∀ j : Fin 1000,
    ¬ (929*(24381+1000*(i : ℕ)+(j : ℕ))-21685120) ∣ 470264574889951 := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem not_excess_six {p q : ℕ} (hp : 24381 ≤ p) (hpl : p ≤ 47000) (hq : 24381 ≤ q)
    (h : 5574*p*q+6 = 130110720*(p+q+1)) : False := by
  have hP : 21685120 ≤ 929*p := by omega
  have hQ : 21685120 ≤ 929*q := by omega
  have hZ : (5574:ℤ)*p*q+6 = 130110720*((p:ℤ)+q+1) := by exact_mod_cast h
  have hfZ : ((929*p-21685120 : ℕ) : ℤ) * ((929*q-21685120 : ℕ) : ℤ) = 470264574889951 := by
    push_cast [Nat.cast_sub hP,Nat.cast_sub hQ]
    nlinarith only [hZ]
  have hf : (929*p-21685120)*(929*q-21685120) = 470264574889951 := by exact_mod_cast hfZ
  let i : Fin 23 := ⟨(p-24381)/1000,by omega⟩
  let j : Fin 1000 := ⟨(p-24381)%1000,by omega⟩
  have heq : 24381+1000*(i : ℕ)+(j : ℕ) = p := by dsimp [i,j]; omega
  have hnd := excess_six_table i j
  rw [heq] at hnd
  exact hnd ⟨929*q-21685120,hf.symm⟩

set_option maxRecDepth 16384 in
theorem excess_bounds {p q Δ : ℕ} (hp : 24381 ≤ p) (hpq : p < q) (hpos : 0 < Δ)
    (h : 2*65058147*p*q+Δ = 130110720*(p+1)*(q+1)) :
    q ≤ 548000 ∧ 7 ≤ Δ ∧ Δ ≤ 65052566*(1+p+q) := by
  have hq := hp.trans hpq.le
  have h' := excess_rearrange h
  obtain ⟨hpB,hqB⟩ := abundant_prime_bounds hp hpq hpos h'
  have hupper := excess_upper hp hq h'
  have h6l : 6 ∣ 5574*p*q := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 6 ∣ 5574) p) q
  have h6r : 6 ∣ 130110720*(p+q+1) := dvd_mul_of_dvd_left (by decide : 6 ∣ 130110720) _
  have h6 : 6 ∣ Δ := by
    have hv := Nat.dvd_sub h6r h6l
    rw [← h',Nat.add_sub_cancel_left] at hv
    exact hv
  refine ⟨hqB,?_ ,hupper⟩
  by_contra! hsmall
  have heq : Δ = 6 := by omega
  exact not_excess_six hp hpB hq (heq ▸ h')


end OddWeirdCertificate

namespace OddWeirdCertificate

open ArithmeticFunction ArithmeticFunction.sigma Finset

theorem no_weird_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp0 : 24381 ≤ p) (hpq : p < q) : ¬ (65058147*p*q).Weird := by
  intro hW
  let n : ℕ := 65058147*p*q
  let Δ := σ 1 n - 2*n
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos
  have hab : 2*n < σ 1 n := (sigma_one_apply n).symm ▸ (Nat.abundant_iff_sum_divisors.mp hW.1)
  have hΔ : 0 < Δ := by unfold Δ; omega
  have hsum : 2*65058147*p*q+Δ = 130110720*(p+1)*(q+1) := by
    have H := sigma_base_two_primes hp hq hp0 hpq
    change σ 1 n = _ at H
    have hΔeq : 2*n+Δ = σ 1 n := by unfold Δ; omega
    calc
      2*65058147*p*q+Δ = 2*n+Δ := by unfold n; ring
      _ = σ 1 n := hΔeq
      _ = _ := H
  obtain ⟨hqB,hΔL,hΔU⟩ := excess_bounds hp0 hpq hΔ hsum
  have not_dvd_base {r : ℕ} (hr : r.Prime) (hrB : 24381 ≤ r) {d : ℕ} (hd : d ∈ baseDivisors) : ¬ r ∣ d :=
    fun hdv => (hr.coprime_iff_not_dvd.mp (prime_base_coprime hr hrB)) (hdv.trans (base_sound d hd).2.2)
  have hP : Disjoint baseDivisors (baseDivisors.image (p*·)) := by
    apply disjoint_left.mpr
    intro d hd hIm
    obtain ⟨t,_,rfl⟩ := mem_image.mp hIm
    exact not_dvd_base hp hp0 hd (dvd_mul_right _ _)
  have hQ : Disjoint (baseDivisors ∪ baseDivisors.image (p*·)) (baseDivisors.image (q*·)) := by
    apply disjoint_left.mpr
    intro d hd hIm
    obtain ⟨t,_,rfl⟩ := mem_image.mp hIm
    have hdv : q ∣ q*t := dvd_mul_right _ _
    rcases mem_union.mp hd with hd | hd
    · exact not_dvd_base hq (hp0.trans hpq.le) hd hdv
    · obtain ⟨x,hx,he⟩ := mem_image.mp hd
      rw [← he] at hdv
      rcases hq.dvd_mul.mp hdv with hqp | hqx
      · exact hpq.not_ge (Nat.le_of_dvd hp.pos hqp)
      · exact not_dvd_base hq (hp0.trans hpq.le) hx hqx
  have hC₁ := add_scaled base_cover base_cover hp.pos (by decide) (by omega) (by omega) hP
  have hC₂ := add_scaled hC₁ base_cover hq.pos (by decide) (by omega) (by omega) hQ
  have hdTotal : Δ ≤ 65052566+p*65052566+q*65052566 := by omega
  obtain ⟨T,hT,hTsum⟩ := hC₂ Δ hΔL hdTotal
  have hLayer {w : ℕ} (hw : 0 < w) (hwN : w*65058147 ∣ n) :
      baseDivisors.image (w*·) ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    have ⟨_,hXL,hXD⟩ := base_sound x hx
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mul_dvd_mul_left w hXD).trans hwN,
      (Nat.mul_lt_mul_of_pos_left hXL hw).trans_le (Nat.le_of_dvd hn hwN)⟩
  have hm : 65058147 ∣ n := ⟨p*q,by unfold n; ring⟩
  have hpM : p*65058147 ∣ n := ⟨q,by unfold n; ring⟩
  have hqM : q*65058147 ∣ n := ⟨p,by unfold n; ring⟩
  have hbaseN : baseDivisors ⊆ n.properDivisors := by
    simpa using hLayer (w:=1) (by decide) (by simpa using hm)
  have hTN : T ⊆ n.properDivisors := hT.trans
    (union_subset (union_subset hbaseN (hLayer hp.pos hpM)) (hLayer hq.pos hqM))
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=n)
  rw [← sigma_one_apply] at htot
  have hcomp := sum_sdiff (f:=id) hTN
  change (∑ x ∈ n.properDivisors \ T, x) + (∑ x ∈ T, x) = ∑ x ∈ n.properDivisors, x at hcomp
  apply hW.2
  refine ⟨hn,n.properDivisors \ T,sdiff_subset,?_⟩
  unfold Δ at hTsum
  omega


end OddWeirdCertificate

namespace OddWeirdCertificate

private theorem fixed_slots {slots : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (hfixed : ∀ s ∈ slots, s.2.2 = true)
    (hrel : List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs) :
    xs = slots.map (fun s => (s.1,s.2.1)) := by
  induction slots generalizing xs with
  | nil => exact List.forall₂_nil_left_iff.mp hrel
  | cons s sl ih =>
    obtain ⟨x,xt,hs,ht,rfl⟩ := List.forall₂_cons_left_iff.mp hrel
    have hEntry : x = (s.1,s.2.1) := Prod.ext hs.2.1.symm (hs.2.2.2 (hfixed s (by simp))).symm
    have hTail := ih (fun x hx => hfixed x (List.mem_cons_of_mem _ hx)) ht
    simp only [List.map_cons,hEntry,hTail]

end OddWeirdCertificate

open OddWeirdCertificate

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro xs ys hshape _hsorted
  obtain ⟨hslots,htail,hylen⟩ := hshape
  have hxs := fixed_slots (by decide) hslots
  obtain ⟨⟨p,e⟩,⟨q,f⟩,rfl⟩ := List.length_eq_two.mp hylen
  change 24381 ≤ p ∧ 2 < p ∧ p.Prime ∧ Odd p ∧ 0 < e ∧
    (p+2 ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < f ∧ True) at htail
  obtain ⟨hp0,_,hp,_,he,hpq,_,hq,_,hf,_⟩ := htail
  intro n hB hW hDef
  have hprod : n = 65058147*p^e*q^f := by
    change ((xs ++ [(p,e),(q,f)]).map (fun (a,b) => a ^ b)).prod = 65058147*p^e*q^f
    rw [hxs]
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,pow_one,mul_one]
    ring
  rw [hprod] at hB hW hDef
  have hpq' : p < q := by omega
  obtain ⟨rfl,rfl⟩ := continuation_exponents_one hp hq hp0 hpq' he hf hB hDef
  exact no_weird_two_primes hp hq hp0 hpq' (by simpa only [pow_one] using hW)
