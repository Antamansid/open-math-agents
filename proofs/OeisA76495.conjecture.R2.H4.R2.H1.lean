import OMAReductions.R_OeisA76495_conjecture_R2_H4_R2
import Mathlib

/-! Reconstruction of the entire largest prime power from its cofactor.
Write S=sigma(m), B=m-S%m. The strict bounds (p-1)*B < S < p*B
pin down p, and the next Euclidean remainder pins down p^e. -/
namespace SigmaRecover
open Finset ArithmeticFunction

theorem telescoping (f : ℕ → ℕ) (p : ℕ) (hp : 2 ≤ p) (S : Finset ℕ)
    (sub : ∀ q ∈ S, 2 ≤ q ∧ q < p) :
    (∏ q ∈ S, ∑ i ∈ range (f q+1), q^i) ≤ (p-1) * ∏ q ∈ S, q^f q := by
  induction p, hp using Nat.le_induction generalizing S with
  | base =>
    have eq : S = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun q h => by have := sub q h; omega
    simp [eq]
  | succ p hp ih =>
    rw [Nat.add_sub_cancel]
    by_cases h : p ∈ S
    · have r := ih (S.erase p) (by
        intro q hq
        obtain ⟨ne,m⟩ := mem_erase.mp hq
        have := sub q m
        omega)
      have bound : (∑ i ∈ range (f p+1), p^i)*(p-1) ≤ p*p^f p := by
        have t := geom_sum_mul_add (p-1) (f p+1)
        rw [Nat.sub_add_cancel (by omega),pow_succ'] at t
        omega
      rw [← mul_prod_erase _ _ h,← mul_prod_erase _ (fun q => q^f q) h]
      refine (Nat.mul_le_mul_left _ r).trans ?_
      rw [← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul_right _ bound
    have r := ih S (fun q hq => by
      have := sub q hq
      have ne : q ≠ p := by rintro rfl; contradiction
      omega)
    exact r.trans (Nat.mul_le_mul_right _ (by omega))

theorem ratio (m p : ℕ) (pos : 0 < m) (hp : 2 ≤ p)
    (small : ∀ q ∈ m.primeFactors, q < p) :
    sigma 1 m ≤ (p-1)*m := by
  have b := telescoping m.factorization p hp m.primeFactors
    (fun q h => ⟨(Nat.prime_of_mem_primeFactors h).two_le,small _ h⟩)
  rw [← Nat.prod_primeFactors_pow_factorization pos.ne'] at b
  rw [sigma_apply]
  simp only [pow_one]
  rw [Nat.sum_divisors pos.ne']
  exact b

theorem reconstruct (p e m S k : ℕ) (pr : 2 ≤ p) (exp : 2 ≤ e)
    (low : 5 < S) (upper : S ≤ (p-1)*m)
    (eq : S * (∑ i ∈ range (e+1), p^i) = p^e * (k*m)+5) :
    let B := m - S%m
    let a := S/B
    let c := S%B
    a+1 = p ∧ 0 < c ∧ c*p^e = S+5*a := by
  let T := ∑ i ∈ range e, p^i
  have gt : p ≤ T-1 := by
    have u := sum_le_sum_of_subset (f := fun i : ℕ => p^i) (range_mono exp)
    change _ ≤ T at u
    rw [sum_range_succ,sum_range_succ] at u
    simp only [sum_range_zero,pow_zero,pow_one] at u
    omega
  have geom : T*(p-1)+1 = p^e := by
    have h := geom_sum_mul_add (p-1) e
    rwa [Nat.sub_add_cancel (by omega)] at h
  rw [sum_range_succ] at eq
  change S * (T+p^e) = p^e * (k*m)+5 at eq
  have st : 5 < S*T := lt_of_lt_of_le low (Nat.le_mul_of_pos_right _ (by omega))
  have pos : 0 < p^e := Nat.pow_pos (by omega)
  have inc : S < k*m := by
    by_contra! h
    have := Nat.mul_le_mul_left (p^e) h
    nlinarith
  let B := k*m-S
  have b : S+B = k*m := Nat.add_sub_of_le inc.le
  have pay : S*T = p^e * B + 5 := by
    rw [← b] at eq
    nlinarith
  have next : (p^e)*S = (p^e)*((p-1)*B) + (S + 5*(p-1)) := by
    calc
      _ = (T*(p-1)+1)*S := by rw [geom]
      _ = (S*T)*(p-1)+S := by ring
      _ = _ := by rw [pay]; ring
  have L : (p-1)*B < S := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p^e))
    rw [next]
    omega
  have R : S < p*B := by
    by_contra! h
    have v := Nat.mul_le_mul (show 6 ≤ S by omega) gt
    have t : p*T = p^e + (T-1) := by
      rw [← geom,mul_comm p T]
      have := congrArg (fun z => T*z) (Nat.sub_add_cancel (by omega : 1 ≤ p))
      simp only [mul_add,mul_one] at this
      omega
    have exactT : S*p^e + S*(T-1) = p^e*(p*B) + 5*p := by
      calc
        _ = S*(p*T) := by rw [t]; ring
        _ = p*(S*T) := by ring
        _ = _ := by rw [pay]; ring
    have := Nat.mul_le_mul_left (p^e) h
    nlinarith
  have bm : B < m := by
    by_contra! v
    have := Nat.mul_le_mul_left (p-1) v
    omega
  have rem : S%m = m-B := by
    have kp : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at inc; omega)
    have z : k*m=(k-1)*m+m := by
      conv_lhs => lhs; rw [← Nat.sub_add_cancel kp]
      ring
    have form : S=m-B+(k-1)*m := by omega
    rw [form,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by unfold B; omega)]
  have bp : m-S%m=B := by omega
  have quo : S/B=p-1 := Nat.div_eq_of_lt_le L.le (by rwa [Nat.sub_add_cancel (by omega)])
  have decomposition := Nat.mod_add_div S B
  rw [quo,mul_comm B] at decomposition
  have identity : S%B*p^e=S+5*(p-1) := by
    have d := congrArg (fun x => p^e*x) decomposition
    nlinarith
  dsimp only
  rw [bp,quo]
  exact ⟨by omega,Nat.pos_of_ne_zero (by intro z; rw [z,zero_mul] at identity; omega),identity⟩

theorem power_bound (T t s p Q P : ℕ) (tp : 0 < T) (pos : 0 < s) (mt : 0<t)
    (tail : T ∣ s*Q+5) (qcap : Q ≤ 2*P)
    (data : let m := T*t
            let S := (2*T-1)*s
            let B := m-S%m
            let c := S%B
            S/B+1 = p ∧ 0 < c ∧ c*P = S+5*(S/B)) :
    T ≤ 16*s^2+5 := by
  let m := T*t
  let S := (2*T-1)*s
  let B := m-S%m
  let q := S/B
  let c := S%B
  obtain ⟨eq,hc,hit⟩ : q+1=p ∧ 0<c ∧ c*P=S+5*q := data
  by_contra! h
  have pm : 0 < m := Nat.mul_pos tp mt
  have sp : S+s=2*T*s := by
    unfold S
    rw [Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right s (show 1 ≤ 2*T by omega)
    simp only [one_mul] at this
    omega
  have st : T ∣ S+s := ⟨2*s,by rw [sp]; ring⟩
  have bs : T ∣ S+B := by
    have d := Nat.mod_add_div S m
    have := Nat.mod_lt S pm
    have e : S+B=m*(S/m+1) := by unfold B; rw [mul_add,mul_one]; omega
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_right T t) _
  have mod : B ≡ s [MOD T] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl S)
    ((Nat.modEq_zero_iff_dvd.mpr bs).trans (Nat.modEq_zero_iff_dvd.mpr st).symm)
  have lower : T ≤ B := by
    by_contra! b
    have sl : s < T := by nlinarith
    have bx : B=s := by
      unfold Nat.ModEq at mod
      rwa [Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt sl] at mod
    have dvd : B ∣ S := by rw [bx]; exact dvd_mul_left _ _
    exact (Nat.ne_of_gt hc) (Nat.mod_eq_zero_of_dvd dvd)
  have dec : c+B*q=S := Nat.mod_add_div _ _
  have qp : p ≤ 2*s := by
    have le := Nat.mul_le_mul_right q lower
    have u : T*q < T*(2*s) := by nlinarith
    have : q < 2*s := lt_of_mul_lt_mul_left u (Nat.zero_le _)
    omega
  have dv : T ∣ c+p*s := by
    have g := ((mod.mul_right q).add_left c).add_right s
    rw [dec] at g
    have qx : c+p*s=c+s*q+s := by rw [← eq]; ring
    rw [qx]
    exact (g.dvd_iff (dvd_refl _)).mp st
  have min := Nat.le_of_dvd (by omega : 0 < c+p*s) dv
  have cb : T ≤ 2*c := by nlinarith
  have bound : P ≤ 6*s := by
    have u := Nat.mul_le_mul_right P cb
    have v : 10*s ≤ T*s := Nat.mul_le_mul_right s (by nlinarith)
    have w : T*P ≤ T*(6*s) := by nlinarith
    exact Nat.le_of_mul_le_mul_left w tp
  have u := Nat.le_of_dvd (by omega : 0 < s*Q+5) tail
  nlinarith

theorem power_sigma (p e : ℕ) (pr : p.Prime) : sigma 1 (p^e) ≤ 2*p^e := by
  rw [sigma_one_apply_prime_pow pr,sum_range_succ]
  have h := geom_sum_mul_add (p-1) e
  have l := pr.two_le
  rw [Nat.sub_add_cancel (by omega)] at h
  have u := Nat.le_mul_of_pos_right (∑ i ∈ range e, p^i) (by omega : 0 < p-1)
  omega

theorem two_sigma (a : ℕ) : sigma 1 (2^a)=2*2^a-1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two,Nat.geomSum_eq (by decide),pow_succ']
  simp

theorem decompose (n : ℕ) (count : 3 ≤ n.primeFactors.card) (odd : Odd (sigma 1 n))
    (four : 4 ∣ n) :
    ∃ p e a u : ℕ, p.Prime ∧ 3 ≤ p ∧ 2 ≤ e ∧ Even e ∧ 2 ≤ a ∧ 3 ≤ u ∧ Odd u ∧
      n=p^e*(2^a*u^2) ∧ (∀ r ∈ (2^a*u^2).primeFactors, r < p) ∧
      sigma 1 n = sigma 1 (p^e) * ((2*2^a-1)*sigma 1 (u^2)) := by
  have nz : n ≠ 0 := by intro z; simp [z] at count
  have fs : n.primeFactors.Nonempty := card_pos.mp (by omega)
  let p := n.primeFactors.max' fs
  have mem : p ∈ n.primeFactors := max'_mem _ _
  have pr := Nat.prime_of_mem_primeFactors mem
  have top (q : ℕ) (hq : q ∈ n.primeFactors) : q ≤ p := le_max' _ q hq
  have p3 : 3 ≤ p := by
    by_contra! h
    have sub : n.primeFactors ⊆ {2} := by
      intro q hq
      have := (Nat.prime_of_mem_primeFactors hq).two_le
      have := top q hq
      exact mem_singleton.mpr (by omega)
    have := card_le_card sub
    simp at this
    omega
  let e := n.factorization p
  let m := n/p^e
  have mnz : 0 < m := Nat.ordCompl_pos p nz
  have rep : p^e*m=n := Nat.ordProj_mul_ordCompl_eq_self _ _
  have pm : p.Coprime m := Nat.coprime_ordCompl pr nz
  have no := pr.coprime_iff_not_dvd.mp pm
  have ep : 0 < e := by
    by_contra! z
    have : e=0 := by omega
    rw [this,pow_zero,one_mul] at rep
    exact no (rep.symm ▸ Nat.dvd_of_mem_primeFactors mem)
  have even : Even e := SigmaR2.factorizationEvenOfOddSigma odd p mem (by omega)
  have e2 : 2 ≤ e := by have := Nat.even_iff.mp even; omega
  have lt (q : ℕ) (hq : q ∈ m.primeFactors) : q < p := by
    have dvd := Nat.dvd_of_mem_primeFactors hq
    have hm : m ∣ n := ⟨p^e, by rw [mul_comm,rep]⟩
    have := top q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,dvd.trans hm,nz⟩)
    exact lt_of_le_of_ne this (fun eq => no (eq ▸ dvd))
  have fm : 4 ∣ m := by
    have co : Nat.Coprime 4 (p^e) :=
      (show Nat.Coprime 2 p from (Nat.coprime_primes Nat.prime_two pr).mpr
        (by omega)).pow 2 e
    exact co.dvd_of_dvd_mul_left (by rwa [rep])
  obtain ⟨a,t,ot,mt⟩ := Nat.exists_eq_two_pow_mul_odd mnz.ne'
  have a2 : 2 ≤ a := by
    have h := Nat.odd_iff.mp ot
    rw [mt] at fm
    by_contra! b
    interval_cases a <;> norm_num at fm <;> omega
  have sig : sigma 1 n = sigma 1 (p^e) * ((2*2^a-1)*sigma 1 t) := by
    rw [← rep,isMultiplicative_sigma.map_mul_of_coprime (pm.pow_left e),mt,
      isMultiplicative_sigma.map_mul_of_coprime ((Nat.coprime_two_left.mpr ot).pow_left a),
      two_sigma]
  have square : IsSquare t := by
    by_contra bad
    have h := SigmaFive.even_sigma_of_odd_nonsquare ot.pos.ne' ot bad
    rw [sig] at odd
    exact odd.not_two_dvd_nat (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right h.two_dvd _) _)
  obtain ⟨u,eu⟩ := square
  rw [← sq] at eu
  have ou : Odd u := by
    rw [eu,sq] at ot
    exact (Nat.odd_mul.mp ot).1
  have big : 3 ≤ u := by
    by_contra! h
    have := Nat.odd_iff.mp ou
    have eq : u=1 := by omega
    rw [eu,eq,one_pow,mul_one] at mt
    have eqn : n=p^e*2^a := by rw [← mt,rep]
    rw [eqn,Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_pow _ ep.ne',Nat.primeFactors_pow _ (by omega),
      pr.primeFactors,Nat.prime_two.primeFactors] at count
    have := card_union_le ({p} : Finset ℕ) {2}
    simp only [card_singleton] at this
    omega
  rw [eu] at mt sig
  rw [mt] at rep lt
  exact ⟨p,e,a,u,pr,p3,e2,even,a2,big,ou,rep.symm,lt,sig⟩

theorem unique_completion :
  ∀ n : ℕ, Even n → 3 ≤ n.primeFactors.card → Odd (sigma 1 n) → 4 ∣ n →
    sigma 1 n % n = 5 →
    ∃ a u e : ℕ, 2 ≤ a ∧ 3 ≤ u ∧ Odd u ∧ 2 ≤ e ∧ Even e ∧
      2^a ≤ 16*(sigma 1 (u^2))^2+5 ∧
      let m := 2^a*u^2
      let S := (2*2^a-1)*sigma 1 (u^2)
      let B := m-S%m
      let q := S/B
      let C := S%B
      2 ≤ q ∧ (q+1).Prime ∧ (∀ r ∈ m.primeFactors, r < q+1) ∧
      0 < C ∧ C*(q+1)^e = S+5*q ∧ n=(q+1)^e*m := by
  intro n _ev count odd four eq
  obtain ⟨p,e,a,u,pr,p3,e2,even,a2,hu,ou,rep,lt,sig⟩ := decompose n count odd four
  let T := 2^a
  let t := u^2
  let m := T*t
  let s := sigma 1 t
  let S := (2*T-1)*s
  let k := sigma 1 n / n
  let Q := sigma 1 (p^e)
  have st : sigma 1 m = S := by
    have ot : Odd t := ou.pow
    exact (isMultiplicative_sigma.map_mul_of_coprime
      ((Nat.coprime_two_left.mpr ot).pow_left a)).trans (by rw [two_sigma])
  have t9 : 9 ≤ t := Nat.pow_le_pow_left hu 2
  have pm : 0 < m := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have le (x : ℕ) (h : 0 < x) : x ≤ sigma 1 x := by
    rw [sigma_apply]
    simp only [pow_one]
    exact single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_refl x,h.ne'⟩)
  have sm : 5<S := by
    rw [← st]
    have := le m pm
    have ge : t ≤ m := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have upper : S ≤ (p-1)*m := by rw [← st]; exact ratio m p pm pr.two_le lt
  have exacteq : S*Q = p^e*(k*m)+5 := by
    have h := Nat.mod_add_div (sigma 1 n) n
    rw [eq] at h
    change 5+n*k=sigma 1 n at h
    rw [sig,rep] at h
    change 5+p^e*m*k=Q*S at h
    rw [mul_comm S,← h]
    ring
  have recover := reconstruct p e m S k pr.two_le e2 sm upper (by
    rw [← sigma_one_apply_prime_pow pr]
    exact exacteq)
  have tail : T ∣ s*Q+5 := by
    have z : 2*T*(s*Q)=p^e*(k*m)+(s*Q+5) := by
      change ((2*T-1)*s)*Q=_ at exacteq
      have h : (2*T-1)+1=2*T := Nat.sub_add_cancel (by have := Nat.two_pow_pos a; unfold T; omega)
      calc
        _ = ((2*T-1)+1)*(s*Q) := by rw [h]
        _ = ((2*T-1)*s)*Q+s*Q := by ring
        _ = _ := by rw [exacteq]; ring
    have d : T ∣ m := dvd_mul_right _ _
    apply (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right d k) (p^e))).mpr
    rw [← z]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have ps : 0 < s := lt_of_lt_of_le (by omega : 0 < t) (le t (by omega))
  have cap := power_bound T t s p Q (p^e) (Nat.two_pow_pos _) ps (by omega)
    tail (power_sigma p e pr) recover
  obtain ⟨pe,hc,hit⟩ := recover
  refine ⟨a,u,e,a2,hu,ou,e2,even,cap,?_⟩
  change 2 ≤ S/(m-S%m) ∧ (S/(m-S%m)+1).Prime ∧
    (∀ r ∈ m.primeFactors, r < S/(m-S%m)+1) ∧ 0 < S%(m-S%m) ∧
      S%(m-S%m)*(S/(m-S%m)+1)^e=S+5*(S/(m-S%m)) ∧ n=(S/(m-S%m)+1)^e*m
  rw [pe]
  exact ⟨by omega,pr,lt,hc,hit,rep⟩

end SigmaRecover

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R2.H1 := by
  exact SigmaRecover.unique_completion

