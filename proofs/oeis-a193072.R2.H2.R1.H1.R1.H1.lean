import OMAReductions.R_oeis_a193072_R2_H2_R1_H1_R1


open ArithmeticFunction Finset OMA.S_oeis_a193072 OMA.R_oeis_a193072_R2_H2_R1
namespace Incoming
-- Geometric sum and support techniques adapted from the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/de30dcb3a5c2dcb6ba54257cde43e042988111b0/reductions/oeis-a193072.R2.H2.R1.lean#L370-L432 (via LTS Wiki)

/-- The arithmetic obstruction at a prime receiving no nontrivial order. -/
def H1 : Prop :=
  ∀ a b c u v i j : ℕ, a.Prime → b.Prime → c.Prime → b < c →
    3 ≤ u → 3 ≤ v → 0 < i → i ≤ v → 0 < j → j ≤ u → (i < v ∨ j < u) →
    orderOf (b : ZMod c) = u → orderOf (c : ZMod b) = v →
    ((∑ k ∈ range u, b^k) = c^i ∨
      (u=a ∧ b%a=1 ∧ a<c ∧ (∑ k ∈ range u, b^k) = a*c^i)) →
    ((∑ k ∈ range v, c^k) = b^j ∨
      (v=a ∧ c%a=1 ∧ a<b ∧ (∑ k ∈ range v, c^k) = a*b^j)) →
    False

lemma res_one {b u : ℕ} (hu : 0 < u) :
    ((∑ k ∈ range u, b^k : ℕ) : ZMod b) = 1 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  rw [sum_range_succ']
  push_cast
  simp

lemma forced {b c u v i : ℕ} (hu : 0 < u) (hi : 0 < i) (hiv : i ≤ v)
    (ho : orderOf (c:ZMod b) = v) (he : (∑ k ∈ range u, b^k) = c^i) : i = v := by
  have hm := res_one (b:=b) hu
  rw [he,Nat.cast_pow] at hm
  exact le_antisymm hiv (Nat.le_of_dvd hi (ho ▸ orderOf_dvd_iff_pow_eq_one.mpr hm))

lemma lower {x m u : ℕ} (h : m < u) :
    x^m ≤ ∑ i ∈ range u, x^i :=
  single_le_sum (f:=fun i => x^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr h)

lemma back_edge {b c u v j a : ℕ} (hb : b.Prime) (hu : 3 ≤ u)
    (he : (∑ k ∈ range u, b^k) = c^v)
    (hg : (∑ k ∈ range v, c^k) = a*b^j) : j ≤ 1 := by
  by_contra! h
  have d : b^2 ∣ c^v - 1 := by
    have d1 : b^2 ∣ ∑ k ∈ range v, c^k := by
      rw [hg]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    by_cases hc : c = 0
    · subst c
      cases v <;> simp
    rw [← geom_sum_mul_of_one_le (Nat.one_le_iff_ne_zero.mpr hc)]
    exact dvd_mul_of_dvd_left d1 _
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ u)
  rw [he.symm,ht,add_comm 2, sum_range_succ',pow_zero,Nat.add_sub_cancel,
    sum_range_succ'] at d
  simp only [pow_succ, pow_zero, one_mul, ← Finset.sum_mul] at d
  rw [← add_one_mul] at d
  rw [Nat.mul_dvd_mul_iff_right hb.pos] at d
  exact hb.not_dvd_one ((Nat.dvd_add_right (dvd_mul_left ..)).mp d)

lemma small_base {a b c j : ℕ} (ha : a.Prime) (_hb : b.Prime) (hc : c.Prime)
    (hab : a < b) (hbc : b < c) (hja : j ≤ a)
    (ho : orderOf (b:ZMod c) = a) (he : (∑ k ∈ range a, c^k) = a*b^j) :
    False := by
  have hj : a ≤ j+1 := by
    by_contra! h
    have low := lower (x:=c) h
    rw [he,pow_succ] at low
    have := Nat.mul_lt_mul_of_le_of_lt (Nat.pow_le_pow_left hbc.le j)
      (hab.trans hbc) (Nat.pow_pos hc.pos)
    rw [mul_comm a] at low
    omega
  have hl := res_one (b:=c) ha.pos
  rw [he,Nat.cast_mul,Nat.cast_pow] at hl
  have hx : (b:ZMod c)^a = 1 := ho ▸ pow_orderOf_eq_one _
  have bad (w : ℕ) (hw : a < w) (hwc : w ≤ c) (e : (a:ZMod c) = (w:ZMod c)) : False := by
    have h := (ZMod.natCast_eq_natCast_iff ..).mp e
    change a % c = w % c at h
    rw [Nat.mod_eq_of_lt (hab.trans hbc)] at h
    rcases hwc.eq_or_lt with h'|h'
    · rw [h',Nat.mod_self] at h
      exact ha.ne_zero h
    · rw [Nat.mod_eq_of_lt h'] at h
      omega
  rcases hja.eq_or_lt with rfl|hs
  · rw [hx,mul_one] at hl
    have heq : (j:ZMod c) = ((1:ℕ):ZMod c) := by simpa using hl
    have h := (ZMod.natCast_eq_natCast_iff ..).mp heq
    change j%c=1%c at h
    rw [Nat.mod_eq_of_lt (hab.trans hbc),Nat.mod_eq_of_lt hc.one_lt] at h
    exact ha.ne_one h
  · have hs' : a = j+1 := by omega
    rw [hs',pow_succ] at hx
    apply bad b hab hbc.le
    calc
      _ = (a:ZMod c) * ((b:ZMod c)^j*b) := by rw [hx,mul_one]
      _ = _ := by rw [← mul_assoc,hl,one_mul]

theorem obstruction : H1 := by
  intro a b c u v i j ha hb hc hbc hu hv hi hiv hj hju hov hbo hco he hg
  have hau := ha.one_lt
  let : Fact a.Prime := ⟨ha⟩
  let : Fact c.Prime := ⟨hc⟩
  rcases he with he | ⟨rfl,hba,hac,he⟩
  · have hi' := forced (by omega) hi hiv hco he
    subst i
    rcases hg with hg|⟨rfl,_,hab,hg⟩
    · have hj' := forced (by omega) hj hju hbo hg
      omega
    · have := back_edge hb hu he hg
      rw [show j=1 by omega, pow_one] at hg
      have hh := lower (x:=c) (by omega : 2 < v)
      rw [hg,sq] at hh
      exact (Nat.not_lt_of_ge hh) (Nat.mul_lt_mul_of_lt_of_lt (hab.trans hbc) hbc)
  · rcases hg with hg|⟨hv',_,hab,hg⟩
    · have hj' := forced (by omega) hj hju hbo hg
      have hz : (b:ZMod c) ≠ 0 := by
        intro h
        rw [h,orderOf_zero] at hbo
        omega
      have hd : u ∣ c-1 := hbo ▸ ZMod.orderOf_dvd_card_sub_one hz
      have hc1 : (c:ZMod u) = 1 := by
        rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
        exact ((Nat.modEq_iff_dvd' hc.one_lt.le).mpr hd).symm
      have hb1 : (b:ZMod u) = 1 := by
        rw [← Nat.cast_one,ZMod.natCast_eq_natCast_iff]
        change b%u=1%u
        rw [hba,Nat.mod_eq_of_lt hau]
      have hvm : (v:ZMod u) = 1 := by
        have hcast := congrArg (fun x : ℕ => (x:ZMod u)) hg
        simpa [hc1,hb1] using hcast
      have hvu : u < v := by
        rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hvm
        change v%u=1%u at hvm
        rw [Nat.mod_eq_of_lt hau] at hvm
        by_contra! hh
        rcases hh.eq_or_lt with h|h
        · rw [h,Nat.mod_self] at hvm
          omega
        · rw [Nat.mod_eq_of_lt h] at hvm
          omega
      have hle := lower (x:=c) hvu
      rw [hg,hj'] at hle
      exact (Nat.not_lt_of_ge hle) (Nat.pow_lt_pow_left hbc (by omega))
    · rw [hv'] at hg
      exact small_base ha hb hc hab hbc hju hbo hg


lemma sf {N b : ℕ} (hn : N ≠ 0) (hb : b ∈ N.primeFactors) :
    (∑ i ∈ range (2*N.factorization b+1), b^i) ∣ sigma 1 (N^2) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
    Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_one]
  exact dvd_prod_of_mem _ hb

lemma length_ge {N b : ℕ} (hn : N ≠ 0) (hb : b ∈ N.primeFactors) :
    3 ≤ 2*N.factorization b+1 := by
  have := (Nat.prime_of_mem_primeFactors hb).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors hb)
  omega

lemma quota {N : ℕ} (hN : IsTerm N) (b : ℕ) :
    (sigma 1 (N^2)).factorization b ≤ 2*N.factorization b+1 ∧
    ((sigma 1 (N^2)).factorization b = 2*N.factorization b+1 →
    sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2) = b) := by
  have hn : N ≠ 0 := by obtain ⟨i,hi⟩ := hN.1; omega
  have ht := reduced_numerator_factorization hn b
  have hp := hN.2.1
  by_cases he : sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2) = b
  · have hh := hp.factorization_self
    rw [he] at hh
    rw [he] at ht
    omega
  · have hd : ¬ b ∣ sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2) ∨ b=1 := by
      by_cases h : b ∣ sigma 1 (N^2) / (sigma 1 (N^2)).gcd (N^2)
      · exact Or.inr ((hp.eq_one_or_self_of_dvd b h).resolve_right (Ne.symm he))
      · exact Or.inl h
    rcases hd with hd|rfl
    · rw [Nat.factorization_eq_zero_of_not_dvd hd] at ht
      omega
    · simp

lemma once {a b : ℕ} (ha : a.Prime) (hao : Odd a) (hb : b.Prime) (hab : a ≠ b)
    (hba : b%a=1) :
    (∑ k ∈ range a, b^k).factorization a = 1 := by
  let : Fact a.Prime := ⟨ha⟩
  have hdiv : a ∣ b-1 := by
    apply (Nat.modEq_iff_dvd' hb.one_lt.le).mp
    show 1%a = b%a
    rw [hba,Nat.mod_eq_of_lt ha.one_lt]
  have hnd := mt (Nat.prime_dvd_prime_iff_eq ha hb).mp hab
  have ht := padicValNat.pow_sub_pow hao hb.one_lt hdiv hnd ha.ne_zero
  rw [one_pow, ← geom_sum_mul_of_one_le hb.one_lt.le,
    show padicValNat a a = 1 by simpa only [pow_one] using padicValNat.prime_pow (p:=a) 1] at ht
  have hn0 : (∑ k ∈ range a, b^k) ≠ 0 := by
    have := lower (x:=b) ha.pos
    rw [pow_zero] at this
    omega
  rw [← Nat.factorization_def _ ha, Nat.factorization_mul hn0
    (Nat.sub_pos_of_lt hb.one_lt).ne', Finsupp.add_apply,Nat.factorization_def (b-1) ha] at ht
  omega


lemma row {N a b c : ℕ} (hN : IsTerm N)
    (closed : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (ha : a ∈ N.primeFactors) (hb : b ∈ N.primeFactors) (hc : c ∈ N.primeFactors)
    (hab : a ≠ b) (hac : a ≠ c) (hs : ∀ r ∈ N.primeFactors, r=a ∨ r=b ∨ r=c)
    (hno : ∀ x ∈ N.primeFactors, 1 < orderOf (x:ZMod a) →
      ¬ orderOf (x:ZMod a) ∣ 2*N.factorization x+1) :
    let u := 2*N.factorization b+1
    orderOf (b:ZMod c) = u ∧
    ∃ i : ℕ, 0 < i ∧ i ≤ (sigma 1 (N^2)).factorization c ∧
      ((∑ k ∈ range u, b^k) = c^i ∨
      (u=a ∧ b%a=1 ∧ a<c ∧ (∑ k ∈ range u, b^k) = a*c^i)) := by
  intro u
  have hn : N ≠ 0 := by obtain ⟨i,hi⟩ := hN.1; omega
  have ap := Nat.prime_of_mem_primeFactors ha
  have bp := Nat.prime_of_mem_primeFactors hb
  have cp := Nat.prime_of_mem_primeFactors hc
  let : Fact a.Prime := ⟨ap⟩
  let : Fact b.Prime := ⟨bp⟩
  let : Fact c.Prime := ⟨cp⟩
  have hu : 3 ≤ u := length_ge hn hb
  have aux (d : ℕ) (hd : 1 < d) (hd' : d ∣ u) : orderOf (b:ZMod c) = d := by
    obtain ⟨r,hr,ho⟩ := closed_has_exact_order_for_length_divisor hn hN.1 closed hb hd hd'
    rcases hs r hr with rfl|rfl|rfl
    · exact (hno b hb (by rw [ho]; exact hd) (by rw [ho]; exact hd')).elim
    · rw [ZMod.natCast_self,orderOf_zero] at ho
      omega
    · exact ho
  have ho := aux u (by omega) dvd_rfl
  have up : u.Prime := by
    rw [Nat.prime_def_lt]
    refine ⟨by omega,fun d hdu hd => ?_⟩
    have := Nat.pos_of_dvd_of_pos hd (by omega : 0 < u)
    by_contra! h
    have := aux d (by omega) hd
    omega
  let S := ∑ k ∈ range u, b^k
  have hS : S ∣ sigma 1 (N^2) := sf hn hb
  have h0 : S ≠ 0 := by
    have hr := res_one (b:=b) up.pos
    change (S:ZMod b) = 1 at hr
    intro hz
    simp [hz] at hr
  have hcd : c ∣ S :=
    PrimitiveDivisors.prime_dvd_geometric_sum_of_exact_order up.one_lt cp ho dvd_rfl
  have hsub : S.primeFactors ⊆ {a,c} := by
    intro r hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have rd := Nat.dvd_of_mem_primeFactors hr
    have hrn := Nat.mem_primeFactors.mpr ⟨rp,rp.dvd_of_dvd_pow
      (closed r rp (rd.trans hS)), hn⟩
    rw [mem_insert,mem_singleton]
    rcases hs r hrn with h|h|h
    · exact .inl h
    · subst r
      have hh := (ZMod.natCast_eq_zero_iff ..).mpr rd
      exact one_ne_zero ((res_one (b:=b) up.pos).symm.trans hh) |>.elim
    · exact .inr h
  have hprod : S = a^(S.factorization a) * c^(S.factorization c) := by
    calc
      S = ∏ r ∈ S.primeFactors, r ^ S.factorization r :=
        Nat.prod_primeFactors_pow_factorization h0
      _ = ∏ r ∈ ({a,c}:Finset ℕ), r ^ S.factorization r := by
        apply prod_subset hsub
        intro r hr hnot
        have hprime : r.Prime := by
          simp only [mem_insert,mem_singleton] at hr
          rcases hr with rfl|rfl <;> assumption
        have hnd : ¬r ∣ S := fun h => hnot (Nat.mem_primeFactors.mpr ⟨hprime,h,h0⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hnd,pow_zero]
      _ = _ := by simp [hac]
  have hle := (Nat.factorization_le_iff_dvd h0 (by have := hN.2.2.1; omega)).mpr hS c
  refine ⟨ho,S.factorization c,cp.factorization_pos_of_dvd h0 hcd,hle,?_⟩
  by_cases had : a ∣ S
  · right
    rcases (prime_dvd_geometric_sum_iff ap).mp had with ⟨hba,hd⟩|⟨hba,hd⟩
    · have hEq := (Nat.prime_dvd_prime_iff_eq ap up).mp hd
      have hh : S.factorization a = 1 := by
        unfold S
        rw [← hEq]
        exact once ap (hN.1.of_dvd_nat (Nat.dvd_of_mem_primeFactors ha)) bp hab hba
      have hnz : (b:ZMod c) ≠ 0 := by
        intro h
        rw [h,orderOf_zero] at ho
        omega
      have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt cp.one_lt)
        (ZMod.orderOf_dvd_card_sub_one hnz)
      exact ⟨hEq.symm,hba,by omega,by rw [hh,pow_one] at hprod; exact hprod⟩
    · have ho1 : 0 < orderOf (b:ZMod a) := Nat.pos_of_dvd_of_pos hd up.pos
      have hle1 : orderOf (b:ZMod a) ≤ 1 := le_of_not_gt (fun h => hno b hb h hd)
      have hh := orderOf_eq_one_iff.mp (by omega : orderOf (b:ZMod a) = 1)
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hh
      change b%a = 1%a at hh
      rw [Nat.mod_eq_of_lt ap.one_lt] at hh
      contradiction
  · left
    rw [Nat.factorization_eq_zero_of_not_dvd had,pow_zero,one_mul] at hprod
    exact hprod

theorem incoming : ∀ N : ℕ, IsTerm N → N.primeFactors.card = 3 →
    (∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2) →
    ∀ a ∈ N.primeFactors, ∃ b ∈ N.primeFactors,
      1 < orderOf (b:ZMod a) ∧ orderOf (b:ZMod a) ∣ 2*N.factorization b+1 := by
  intro N hN hcard closed a ha
  by_contra! hno
  have hn : N ≠ 0 := by obtain ⟨i,hi⟩ := hN.1; omega
  have h2 : (N.primeFactors.erase a).card = 2 := by rw [card_erase_of_mem ha,hcard]
  obtain ⟨x,y,hxy,hpair⟩ := card_eq_two.mp h2
  obtain ⟨b,c,hbc,hpair'⟩ : ∃ b c, b < c ∧ N.primeFactors.erase a = {b,c} := by
    rcases lt_or_gt_of_ne hxy with ht|ht
    · exact ⟨x,y,ht,hpair⟩
    · exact ⟨y,x,ht,by rw [hpair,pair_comm]⟩
  obtain ⟨hba,hb⟩ := mem_erase.mp (show b ∈ N.primeFactors.erase a by simp [hpair'])
  obtain ⟨hca,hc⟩ := mem_erase.mp (show c ∈ N.primeFactors.erase a by simp [hpair'])
  have hs : ∀ r ∈ N.primeFactors, r=a ∨ r=b ∨ r=c := by
    intro r hr
    by_cases h : r = a
    · exact .inl h
    · have h' := mem_erase.mpr ⟨h,hr⟩
      simp only [hpair',mem_insert,mem_singleton] at h'
      exact .inr h'
  obtain ⟨ho,i,hi,hiv,he⟩ := row hN closed ha hb hc hba.symm hca.symm hs hno
  obtain ⟨ho',j,hj,hju,hg⟩ := row hN closed ha hc hb hca.symm hba.symm
    (by intro r hr; specialize hs r hr; tauto) hno
  obtain ⟨hu,hu'⟩ := quota hN b
  obtain ⟨hv,hv'⟩ := quota hN c
  apply obstruction a b c _ _ i j (Nat.prime_of_mem_primeFactors ha)
    (Nat.prime_of_mem_primeFactors hb) (Nat.prime_of_mem_primeFactors hc) hbc
    (length_ge hn hb) (length_ge hn hc) hi (hiv.trans hv) hj (hju.trans hu) _ ho ho' he hg
  by_contra! h
  exact hbc.ne ((hu' (by omega)).symm.trans (hv' (by omega)))

end Incoming

namespace Incoming

/-- An outside prime is guaranteed if even one of the three support primes
is one greater than a power of two. No length-count assumption is needed. -/
theorem fermat {N : ℕ} (hN : IsTerm N) (hc : N.primeFactors.card = 3)
    {a t : ℕ} (ha : a ∈ N.primeFactors) (ht : a = 2^t+1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ sigma 1 (N^2) ∧ ¬ r ∣ N^2 := by
  by_contra! hclosed
  obtain ⟨b,_,hgt,hd⟩ := incoming N hN hc hclosed a ha
  have ap := Nat.prime_of_mem_primeFactors ha
  let : Fact a.Prime := ⟨ap⟩
  have hne : (b:ZMod a) ≠ 0 := by
    intro he
    rw [he,orderOf_zero] at hgt
    omega
  have he := ZMod.orderOf_dvd_card_sub_one hne
  rw [show a-1=2^t by rw [ht,Nat.add_sub_cancel]] at he
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp he
  have ho : Odd (orderOf (b:ZMod a)) :=
    (show Odd (2*N.factorization b+1) from ⟨_,rfl⟩).of_dvd_nat hd
  rw [hk] at ho hgt
  cases k with
  | zero => simp at hgt
  | succ k =>
    rw [pow_succ] at ho
    obtain ⟨i,hi⟩ := ho
    omega

end Incoming

theorem OMA.solution : OMA.R_oeis_a193072_R2_H2_R1_H1_R1.H1 := Incoming.incoming
