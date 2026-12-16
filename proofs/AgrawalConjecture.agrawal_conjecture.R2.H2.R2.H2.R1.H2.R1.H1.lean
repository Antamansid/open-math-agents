import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H2_R1

/-! The two conditions are equivalent to divisibility of a single integer by
p^4, or even by p^3. The trace is given by a second-order linear recurrence. -/

open Zsqrtd
namespace PellGate

lemma norm_one (p : ℕ) (ho : Odd p) :
    let z := (1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ (p+1)
    z.re^2 - 2*z.im^2 = 1 := by
  intro z
  have hn : (1 + Zsqrtd.sqrtd : Zsqrtd 2).norm = -1 := by norm_num [norm_def]
  have h : z.norm = (-1:ℤ)^(p+1) := by
    change Zsqrtd.normMonoidHom ((1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ (p+1)) = _
    rw [map_pow]
    exact congrArg (fun x : ℤ => x^(p+1)) hn
  rw [norm_def,pow_succ,ho.neg_one_pow] at h
  linear_combination h

lemma frob {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    let z := (1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ (p+1)
    (z.re : ZMod p) = 1+2*2^(p/2) ∧ (z.im : ZMod p) = 1+2^(p/2) := by
  intro z
  obtain ⟨r,hr⟩ := exists_add_pow_prime_eq hp (1 : Zsqrtd 2) Zsqrtd.sqrtd
  have hpow : (Zsqrtd.sqrtd : Zsqrtd 2)^p =
      ((2^(p/2):ℕ):Zsqrtd 2)*Zsqrtd.sqrtd := by
    have e : p = 2*(p/2)+1 := by obtain ⟨k,hk⟩ := ho; omega
    nth_rw 1 [e]
    rw [pow_succ,pow_mul,sq,Zsqrtd.dmuld]
    push_cast
    rfl
  unfold z
  rw [pow_succ,hr,one_pow,hpow]
  simp only [re_mul, im_mul, re_add, im_add, re_one, im_one, re_sqrtd, im_sqrtd,
    re_natCast, im_natCast]
  push_cast
  simp

lemma lift_sign {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    {t : ℤ} (hs : (t:ZMod p) = -1) (hd : (p:ℤ)^2 ∣ t^2-1) :
    (p:ℤ)^2 ∣ t+1 := by
  have hprime := Nat.prime_iff_prime_int.mp hp
  have hn : ¬ (p:ℤ) ∣ t-1 := by
    intro h
    have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
    rw [Int.cast_sub,Int.cast_one,hs] at ht
    have h2 : (2:ZMod p) = 0 := by linear_combination -ht
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp2) hdiv
  apply hprime.pow_dvd_of_dvd_mul_right 2 hn
  rwa [show (t+1)*(t-1)=t^2-1 by ring]

lemma no_square {p : ℕ} [Fact p.Prime] (h8 : p%8=3 ∨ p%8=5) :
    ¬ IsSquare (2:ZMod p) := by
  rw [ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)]
  omega

lemma residual {p : ℕ} (hp : p.Prime) (h8 : p%8=3 ∨ p%8=5)
    (x y : ℤ) (h : (p:ℤ) ∣ x^2-2*y^2) : (p:ℤ) ∣ x ∧ (p:ℤ) ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
  push_cast at he
  have hy : (y:ZMod p) = 0 := by
    by_contra hn
    apply no_square h8
    refine ⟨(x:ZMod p)/y,?_⟩
    rw [← sq,div_pow,sub_eq_zero.mp he,mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  rw [hy,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at he
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp (by simpa using he),
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hy⟩

lemma norm_iff {p : ℕ} (hp : p.Prime) (h8 : p%8=3 ∨ p%8=5) (x y : ℤ) :
    (p:ℤ)^4 ∣ x^2-2*y^2 ↔ (p:ℤ)^2 ∣ x ∧ (p:ℤ)^2 ∣ y := by
  constructor
  · intro h
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := residual hp h8 x y
      ((dvd_pow_self _ (by decide : 4 ≠ 0)).trans h)
    have h2 : (p:ℤ)^2 ∣ a^2-2*b^2 := by
      apply (mul_dvd_mul_iff_left (by have := hp.pos; positivity : (p:ℤ)^2 ≠ 0)).mp
      rwa [show (p:ℤ)^2*(p:ℤ)^2=(p:ℤ)^4 by ring,
        show (p:ℤ)^2*(a^2-2*b^2) = (p*a)^2-2*(p*b)^2 by ring]
    obtain ⟨ha,hb⟩ := residual hp h8 a b ((dvd_pow_self _ two_ne_zero).trans h2)
    rw [sq]
    exact ⟨mul_dvd_mul_left _ ha,mul_dvd_mul_left _ hb⟩
  · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    exact ⟨a^2-2*b^2,by ring⟩

lemma trace {p : ℕ} (ho : Odd p) :
    let z := (1 + Zsqrtd.sqrtd : Zsqrtd 2) ^ (p+1)
    (2:ℤ)^(p-1)+1-((2+Zsqrtd.sqrtd : Zsqrtd 2)^(p+1)).re =
      ((2:ℤ)^(p/2) - z.re)^2 - 2*z.im^2 := by
  intro z
  have he : p+1 = 2*(p/2+1) := by obtain ⟨k,hk⟩ := ho; omega
  have hs : (Zsqrtd.sqrtd : Zsqrtd 2)^(p+1) = ((2^(p/2+1):ℤ) : Zsqrtd 2) := by
    rw [he,pow_mul,sq,Zsqrtd.dmuld,Int.cast_pow]
  have hw : (2 + Zsqrtd.sqrtd : Zsqrtd 2)^(p+1) = ((2^(p/2+1):ℤ) : Zsqrtd 2)*z := by
    rw [show (2 + Zsqrtd.sqrtd : Zsqrtd 2) = Zsqrtd.sqrtd*(1+Zsqrtd.sqrtd) by
      rw [mul_add,mul_one,Zsqrtd.dmuld]; norm_num; ring,mul_pow,hs]
  rw [hw,Zsqrtd.re_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,pow_succ,
    show p-1=p/2*2 by omega, pow_mul]
  have h : z.re^2 - 2*z.im^2 = 1 := norm_one p ho
  linear_combination -h

theorem simultaneous {p : ℕ} (hp : p.Prime) (h8 : p%8=3 ∨ p%8=5) :
    (p:ℤ)^4 ∣ (2:ℤ)^(p-1)+1-((2+Zsqrtd.sqrtd : Zsqrtd 2)^(p+1)).re ↔
      2^(p-1) ≡ 1 [MOD p^2] ∧ (p:ℤ)^2 ∣ ((1+Zsqrtd.sqrtd : Zsqrtd 2)^(p+1)).im := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 < p := by omega
  have ho := hp.odd_of_ne_two (by omega)
  let z := (1 + Zsqrtd.sqrtd : Zsqrtd 2)^(p+1)
  let X := (2:ℤ)^(p/2)
  have he : (2:ℤ)^(p-1) = X^2 := by
    unfold X
    rw [← pow_mul,show p/2*2=p-1 by omega]
  have hw : 2^(p-1) ≡ 1 [MOD p^2] ↔ (p:ℤ)^2 ∣ X^2-1 := by
    rw [← Int.natCast_modEq_iff,Int.modEq_comm,Int.modEq_iff_dvd]
    push_cast
    rw [he]
  have hn : z.re^2 - 2*z.im^2 = 1 := norm_one p ho
  have htrace : (2:ℤ)^(p-1)+1-((2+Zsqrtd.sqrtd : Zsqrtd 2)^(p+1)).re =
      (X-z.re)^2-2*z.im^2 := trace ho
  rw [htrace,norm_iff hp h8,hw]
  change ((p:ℤ)^2 ∣ X-z.re ∧ (p:ℤ)^2 ∣ z.im) ↔ _
  constructor
  · rintro ⟨hd,hi⟩
    refine ⟨?_,hi⟩
    have h1 := dvd_mul_of_dvd_left hd (X+z.re)
    have h2 := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hi z.im) (2:ℤ)
    rw [show X^2-1 = (X-z.re)*(X+z.re)+2*(z.im*z.im) by linear_combination hn]
    exact dvd_add h1 h2
  · rintro ⟨h,hi⟩
    have hx : (X:ZMod p) = -1 := by
      have hu : (2:ZMod p) ≠ 0 := by
        intro hu
        exact (Nat.not_dvd_of_pos_of_lt (by decide) hp2)
          ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hu))
      unfold X
      push_cast
      exact (ZMod.pow_div_two_eq_neg_one_or_one p hu).resolve_left
        (fun h => no_square h8 ((ZMod.euler_criterion p hu).mpr h))
    have hr : (z.re:ZMod p) = -1 := by
      have he1 : (z.re:ZMod p) = 1+2*2^(p/2) := (frob hp ho).1
      unfold X at hx
      push_cast at hx
      rw [he1,hx]; ring
    have hz : (p:ℤ)^2 ∣ z.re^2-1 := by
      rw [show z.re^2-1 = 2*(z.im*z.im) by linear_combination hn]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hi z.im) _
    refine ⟨?_,hi⟩
    have hh := dvd_sub (lift_sign hp hp2 hx h) (lift_sign hp hp2 hr hz)
    simpa using hh
end PellGate

namespace PellGate

def T (n : ℕ) := ((2 + Zsqrtd.sqrtd : Zsqrtd 2)^n).re

theorem initial : T 0=1 ∧ T 1=2 := by decide +kernel

theorem recursion (n : ℕ) : T (n+2) = 4*T (n+1) - 2*T n := by
  unfold T
  rw [pow_succ,pow_succ]
  simp only [re_mul, im_mul]
  have hr : (2 + Zsqrtd.sqrtd : Zsqrtd 2).re = 2 := by decide
  have hi : (2 + Zsqrtd.sqrtd : Zsqrtd 2).im = 1 := by decide
  rw [hr,hi]
  ring

lemma odd_lift {p : ℕ} (hp : p.Prime) (h8 : p%8=3 ∨ p%8=5) (x y : ℤ)
    (h : (p:ℤ)^3 ∣ x^2-2*y^2) : (p:ℤ)^4 ∣ x^2-2*y^2 := by
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := residual hp h8 x y
    ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans h)
  have h1 : (p:ℤ) ∣ a^2-2*b^2 := by
    apply (mul_dvd_mul_iff_left (by have := hp.pos; positivity : (p:ℤ)^2 ≠ 0)).mp
    rwa [show (p:ℤ)^2*(p:ℤ)=(p:ℤ)^3 by ring,
      show (p:ℤ)^2*(a^2-2*b^2) = (p*a)^2-2*(p*b)^2 by ring]
  obtain ⟨ha,hb⟩ := residual hp h8 a b h1
  apply (norm_iff hp h8 _ _).mpr
  rw [sq]
  exact ⟨mul_dvd_mul_left _ ha,mul_dvd_mul_left _ hb⟩

theorem cube_iff {p : ℕ} (hp : p.Prime) (h8 : p%8=3 ∨ p%8=5) :
    (p:ℤ)^3 ∣ (2:ℤ)^(p-1)+1-T (p+1) ↔
      2^(p-1) ≡ 1 [MOD p^2] ∧ (p:ℤ)^2 ∣ ((1+Zsqrtd.sqrtd : Zsqrtd 2)^(p+1)).im := by
  rw [← simultaneous hp h8]
  have ho := hp.odd_of_ne_two (by omega)
  have e := trace ho
  dsimp only at e
  unfold T
  rw [e]
  exact ⟨odd_lift hp h8 _ _, fun h => (pow_dvd_pow _ (by decide : 3 ≤ 4)).trans h⟩
end PellGate

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H2_R1.H1 := fun _ hp h8 => PellGate.simultaneous hp h8
