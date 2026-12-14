import OMAReductions.R_Erdos409_erdos_409_parts_ii_R1_H2_R2
import Mathlib
open scoped Nat
namespace InverseTotient

open scoped Nat

theorem growth {q f : ℕ} (hq : 2 ≤ q) (hf : 2 ≤ f) :
    f*(q-1)*q ≤ 2*(q^f-1) := by
  induction f, hf using Nat.le_induction with
  | base => nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ q),
      Nat.sub_add_cancel (by nlinarith : 1 ≤ q^2)]
  | succ f hf ih =>
    have hpow := Nat.pow_le_pow_right (by omega : 0 < q) (by omega : 1 ≤ f)
    rw [pow_one] at hpow
    have hh := Nat.mul_le_mul_right (q-1) hpow
    rw [pow_succ]
    have h1 : q-1+1=q := by omega
    have h2 : q^f-1+1=q^f := by omega
    have h3 : q^f*q-1+1=q^f*q := by
      have := Nat.mul_pos (by omega : 0 < q^f) (by omega : 0 < q)
      omega
    nlinarith [congrArg (fun z => q^f*z) h1]

theorem descend {p q a f : ℕ} (hp : p.Prime) (hop : Odd p)
    (hq : q.Prime) (hoq : Odd q) (ha : 1 ≤ a) (hf : 2 ≤ f)
    (he : q^f = p^a*(p-1)+1) : q < p ∧ q-1 ∣ p-1 ∧ a+1 < f := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpow : 0 < p^a := pow_pos hp.pos _
  have sub : q^f-1 = p^a*(p-1) := by omega
  have dd := Nat.sub_dvd_pow_sub_pow q 1 f
  rw [one_pow,sub] at dd
  have nod : ¬ p ∣ q-1 := by
    intro hd
    have hlt : p < q := by have := Nat.le_of_dvd (by omega) hd; omega
    have hn : ¬ p ∣ q := fun h => hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
    have hval := padicValNat.pow_sub_pow hop (by omega : 1 < q) hd hn (by omega : f ≠ 0)
    rw [one_pow,← padicValNat.mul (by omega : q-1 ≠ 0) (by omega : f ≠ 0)] at hval
    have hdq : 0 < q-1 := by omega
    have hdp : 0 < p-1 := by omega
    have hdf : 0 < f := by omega
    have hdiv : p^a ∣ (q-1)*f := by
      apply (padicValNat_dvd_iff_le (by positivity : (q-1)*f ≠ 0)).mpr
      rw [← hval]
      apply (padicValNat_dvd_iff_le (by rw [sub]; positivity : q^f-1 ≠ 0)).mp
      rw [sub]
      exact dvd_mul_right _ _
    have ht : 2 ∣ q-1 := by have := Nat.odd_iff.mp hoq; omega
    have hm := (((Nat.coprime_two_right.mpr hop).pow_left a).mul_dvd_of_dvd_of_dvd
      hdiv (dvd_mul_of_dvd_left ht f))
    have low := Nat.le_of_dvd (by positivity : 0 < (q-1)*f) hm
    have ub := growth hq2 hf
    rw [sub] at ub
    have low' := Nat.mul_le_mul_right q low
    have hh : 2*p^a*q ≤ 2*p^a*(p-1) := by nlinarith
    have := Nat.le_of_mul_le_mul_left hh (by positivity)
    omega
  have nd := ((hp.coprime_iff_not_dvd.mpr nod).symm.pow_right a).dvd_of_dvd_mul_left dd
  have hle := Nat.le_of_dvd (by omega : 0 < p-1) nd
  have hne : q ≠ p := by
    rintro rfl
    have hd := dvd_pow_self q (show f ≠ 0 by omega)
    rw [he] at hd
    have hq' := dvd_mul_of_dvd_left (dvd_pow_self q (show a ≠ 0 by omega)) (q-1)
    exact hq.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right hq').mpr hd))
  have hqp : q < p := by omega
  refine ⟨hqp,nd,?_⟩
  by_contra! hfe
  have h1 := Nat.pow_le_pow_right hq.pos hfe
  have h2 := Nat.mul_le_mul (Nat.pow_le_pow_left hqp.le a) (by omega : q ≤ p-1)
  rw [pow_succ] at h1
  omega

theorem power_shape {x : ℕ} (h : IsPrimePow x) (ho : Odd x) (hn : ¬ x.Prime) :
    ∃ p a : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ a ∧ x = p^(a+1) := by
  obtain ⟨p,_|a,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
  · omega
  have ha : 1 ≤ a := by
    by_contra! h
    have e : a=0 := by omega
    exact hn (by simpa [e] using hp)
  exact ⟨p,a,hp,ho.of_dvd_nat (dvd_pow_self _ (by omega)),ha,rfl⟩

theorem run (b : ℕ → ℕ) (l : ℕ)
    (ht : ∀ i < l, Odd (b (i+1)) ∧ b i < b (i+1) ∧ φ (b (i+1))+1 = b i)
    (hpow : ∀ i < l, IsPrimePow (b (i+1))) (h0 : 1 < b 0) : 3^l ≤ b 0 := by
  have shape (i : ℕ) (hi : i < l) :
      ∃ p a : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ a ∧ b (i+1) = p^(a+1) := by
    obtain ⟨ho,hl,he⟩ := ht i hi
    apply power_shape (hpow i hi) ho
    intro hp
    rw [Nat.totient_prime hp] at he
    omega
  have ind (i : ℕ) (hi : i < l) : ∀ p a : ℕ, p.Prime → Odd p → 1 ≤ a →
      b (i+1) = p^(a+1) → i+a ≤ (b 1).factorization ((b 1).minFac) - 1 := by
    induction i with
    | zero =>
      intro p a hp _ _ he
      simp only [zero_add] at he ⊢
      rw [he,Nat.pow_minFac (by omega),hp.minFac_eq,Nat.factorization_pow,
        Finsupp.smul_apply,smul_eq_mul,hp.factorization_self]
      omega
    | succ i ih =>
      intro p a hp ho ha he
      obtain ⟨q,f,hq,hqo,hf,hqeq⟩ := shape i (by omega)
      have hd := (ht (i+1) hi).2.2
      rw [he,hqeq,Nat.totient_prime_pow_succ hp] at hd
      have hh := (descend hp ho hq hqo ha (by omega : 2 ≤ f+1) hd.symm).2.2
      have := ih (by omega) q f hq hqo hf hqeq
      omega
  by_cases hl : l = 0
  · subst l; simp; omega
  obtain ⟨q,f,hq,hqo,hf,hqeq⟩ := shape (l-1) (by omega)
  have he := ind _ (by omega : l-1 < l) q f hq hqo hf hqeq
  obtain ⟨p,a,hp,hpo,ha,hpeq⟩ := shape 0 (by omega)
  have hh := (ht 0 (by omega)).2.2
  rw [hpeq,Nat.totient_prime_pow_succ hp] at hh
  rw [hpeq,Nat.pow_minFac (by omega),hp.minFac_eq,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul,hp.factorization_self] at he
  have h3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hpo; omega
  have he' : l ≤ a := by omega
  have hle := (Nat.pow_le_pow_right (by decide : 0 < 3) he').trans
    (Nat.pow_le_pow_left h3 a)
  exact hle.trans ((Nat.le_mul_of_pos_right (p^a) (by omega : 0 < p-1)).trans
    (by omega))

end InverseTotient

theorem OMA.solution : OMA.R_Erdos409_erdos_409_parts_ii_R1_H2_R2.H1 := by
  intro b l h0 ht hpow
  exact InverseTotient.run b l ht hpow h0
