import OMAReductions.R_Kourovka_20_51_kourovka_20_51_R1_H1_R1_H2_R1
import Mathlib

namespace PowerConstraints

theorem half {p d r e j : ℕ} (hr : r.Prime) (hp : p.Prime) (lt : d<p)
    (eq : p*d+1=r^e) (hj : 2*j ≤ e) : r^j < p := by
  have sq : r^e < p*p := by
    have := Nat.mul_le_mul_left p (show d+1 ≤ p by omega)
    rw [mul_add,mul_one] at this
    have := hp.two_le
    omega
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,mul_comm j,pow_two p]
  exact (Nat.pow_le_pow_right hr.pos hj).trans_lt sq

theorem basic {p d r e : ℕ} (hr : r.Prime) (he : 3 ≤ e) (hp : p.Prime)
    (hd : 0<d) (lt : d<p) (eq : p*d+1=r^e) (ht : (p+d).Prime) :
    r < p ∧ Odd p ∧ Odd r ∧ Odd e := by
  have rp : r<p := by simpa using half hr hp lt eq (show 2*1≤e by omega)
  have rl := hr.two_le
  have op := hp.odd_of_ne_two (by omega)
  have ot := ht.odd_of_ne_two (by omega)
  have ro : Odd r := by
    by_contra no
    have ev := Nat.even_pow.mpr (show Even r ∧ e ≠ 0 from
      ⟨by rcases Nat.even_or_odd r with v|v;exact v;exact (no v).elim,by omega⟩)
    rw [← eq,Nat.even_iff] at ev
    rw [Nat.odd_iff] at op ot
    rw [Nat.add_mod,Nat.mul_mod,op] at ev
    omega
  refine ⟨rp,op,ro,?_⟩
  rcases Nat.even_or_odd e with ⟨u,hu⟩|o
  · have small := half hr hp lt eq (show 2*u ≤ e by omega)
    have ou : Odd (r^u) := ro.pow
    rw [Nat.odd_iff] at op ou
    have hi := Nat.one_lt_pow (by omega : u≠0) hr.one_lt
    rw [hu,pow_add] at eq
    have factor : (r^u-1)*(r^u+1)=p*d := by
      rw [Nat.sub_mul,one_mul,mul_add,mul_one]
      omega
    have dv : p ∣ (r^u-1)*(r^u+1) := by rw [factor]; exact dvd_mul_right _ _
    rcases hp.dvd_mul.mp dv with a|b
    · have := Nat.le_of_dvd (by omega : 0 < r^u-1) a
      omega
    · have := Nat.le_of_dvd (by omega : 0 < r^u+1) b
      omega
  · exact o

theorem twice {j e : ℕ} (lt : j<e) (div : j ∣ e) : 2*j ≤ e := by
  obtain ⟨k,rfl⟩ := div
  have big : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at lt
  rw [mul_comm]
  exact Nat.mul_le_mul_left j big

theorem ord {p d r e : ℕ} (hr : r.Prime) (he : 3 ≤ e) (hp : p.Prime)
    (lt : d<p) (eq : p*d+1=r^e) (pr : r<p) :
    orderOf (r : ZMod p) = e ∧ e ∣ p-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have nz : (r : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun dv => (Nat.not_le_of_lt pr) (Nat.le_of_dvd hr.pos dv)
  have exp : (r : ZMod p)^e = 1 := by
    rw [← Nat.cast_pow,← eq,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,Nat.cast_one]
  let j := orderOf (r : ZMod p)
  have dv : j ∣ e := orderOf_dvd_of_pow_eq_one exp
  have jpos : 0<j := by
    by_contra! h
    rw [show j=0 by omega,zero_dvd_iff] at dv
    omega
  have same : j=e := by
    by_contra ne
    have h := Nat.le_of_dvd (by omega : 0<e) dv
    have lo := half hr hp lt eq (twice (by omega : j<e) dv)
    have con : r^j ≡ 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one]
      exact pow_orderOf_eq_one _
    have := con.eq_of_lt_of_lt lo hp.one_lt
    exact (Nat.one_lt_pow jpos.ne' hr.one_lt).ne' this
  exact ⟨same,same ▸ (show j ∣ p-1 from orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))⟩

theorem avoid {p d r e j h : ℕ} (hr : r.Prime) (ht : (p+d).Prime)
    (rp : r<p) (ep : 0<e) (jp : 0<j) (eq : p*d+1=r^e)
    (dh : d=(r^j-1)*h) (hp : 0<h) : ¬r ∣ h^2-1 := by
  intro dv
  have two := hr.two_le
  have one : 1 ≤ h^2 := Nat.one_le_pow _ _ hp
  have oh : h*h ≡ 1 [MOD r] := by
    rw [← pow_two]
    exact ((Nat.modEq_iff_dvd' one).mpr dv).symm
  have nz : ¬r ∣ h := by
    intro w
    have := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left w h)).symm.trans oh
    exact hr.not_dvd_one (Nat.modEq_zero_iff_dvd.mp this.symm)
  have ah : d+h ≡ 0 [MOD r] := by
    rw [dh,Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left h (by positivity))]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self _ jp.ne') _)
  have ap : p*d+1 ≡ 0 [MOD r] := by
    rw [eq]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self _ ep.ne')
  have ph : p*h ≡ 1 [MOD r] := by
    have a := ah.mul_left p
    rw [mul_add,mul_zero] at a
    exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (p*d)) (a.trans ap.symm)
  have z : (p+d)*h ≡ 0 [MOD r] := by
    have a := ah.mul_right h
    rw [add_mul,zero_mul,add_comm (d*h)] at a
    rw [add_mul]
    exact ((ph.trans oh.symm).add_right _).trans a
  have t := (hr.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp z)).resolve_right nz
  have := ht.eq_one_or_self_of_dvd r t
  omega

theorem factors {p d r e : ℕ} (hr : r.Prime) (he : 3 ≤ e) (hp : p.Prime)
    (hd : 0<d) (lt : d<p) (eq : p*d+1=r^e) (ht : (p+d).Prime)
    (ro : Odd r) (eo : Odd e) (rp : r<p)
    (j : ℕ) (jp : 0<j) (jl : j<e) (je : j ∣ e) :
    ∃ h : ℕ, 3 ≤ h ∧ Odd h ∧ d = (r^j-1)*h ∧ ¬ r ∣ h^2-1 := by
  have bound := half hr hp lt eq (twice jl je)
  have x := Nat.one_lt_pow jp.ne' hr.one_lt
  have cp : (r^j-1).Coprime p := (hp.coprime_iff_not_dvd.mpr (fun bad => by
    have := Nat.le_of_dvd (by omega : 0<r^j-1) bad
    omega)).symm
  have u := Nat.pow_sub_one_dvd_pow_sub_one r je
  rw [← eq,Nat.add_sub_cancel] at u
  obtain ⟨h,dh⟩ := cp.dvd_of_dvd_mul_left u
  have hh : 0<h := Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at dh;omega)
  have av := avoid hr ht rp (by omega) jp eq dh hh
  have oh : Odd h := by
    obtain ⟨k,hk⟩ := je
    have ko : Odd k := eo.of_dvd_nat (by rw [hk];exact dvd_mul_left _ _)
    have a := geom_sum_mul_add (r^j-1) k
    rw [Nat.sub_add_cancel (by omega : 1≤r^j),← pow_mul,← hk,← eq,dh] at a
    have matchSum : (∑ i ∈ Finset.range k, (r^j)^i) = p*h := by
      apply Nat.eq_of_mul_eq_mul_right (show 0<r^j-1 by omega)
      rw [mul_right_comm p h,mul_assoc]
      omega
    have o : r^j ≡ 1 [MOD 2] := Nat.odd_iff.mp ro.pow
    have m : (∑ i ∈ Finset.range k, (r^j)^i) ≡ ∑ _i ∈ Finset.range k, 1 [MOD 2] :=
      Nat.ModEq.sum (fun i _ => by simpa only [one_pow] using o.pow i)
    simp only [matchSum,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] at m
    have q : Odd (p*h) := Nat.odd_iff.mpr (m.trans (show k ≡ 1 [MOD 2] from Nat.odd_iff.mp ko))
    exact q.of_dvd_nat (dvd_mul_left _ _)
  refine ⟨h,?_,oh,dh,av⟩
  have ne : h≠1 := by rintro rfl; exact av (by simp)
  rw [Nat.odd_iff] at oh
  omega

theorem sieve (r e p d : ℕ) (hr : r.Prime) (he : 3 ≤ e) (hp : p.Prime)
    (hd : 0<d) (lt : d<p) (eq : p*d+1=r^e) (ht : (p+d).Prime) :
    Odd r ∧ Odd e ∧ 2*e ∣ p-1 ∧ orderOf (r : ZMod p) = e ∧
      ∀ j : ℕ, 0 < j → j < e → j ∣ e →
        ∃ h : ℕ, 3 ≤ h ∧ Odd h ∧ d = (r^j-1)*h ∧ ¬ r ∣ h^2-1 := by
  obtain ⟨rp,po,ro,eo⟩ := basic hr he hp hd lt eq ht
  obtain ⟨same,dv⟩ := ord hr he hp lt eq rp
  have two : 2 ∣ p-1 := by rw [Nat.odd_iff] at po; omega
  exact ⟨ro,eo,(Nat.coprime_two_left.mpr eo).mul_dvd_of_dvd_of_dvd two dv,
    same,factors hr he hp hd lt eq ht ro eo rp⟩

end PowerConstraints

theorem OMA.solution : OMA.R_Kourovka_20_51_kourovka_20_51_R1_H1_R1_H2_R1.H1 := by
  exact PowerConstraints.sieve

