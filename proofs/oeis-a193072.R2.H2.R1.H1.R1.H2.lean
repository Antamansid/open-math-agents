import OMAReductions.R_oeis_a193072_R2_H2_R1_H1_R1


open ArithmeticFunction Finset OMA.S_oeis_a193072 OMA.R_oeis_a193072_R2_H2_R1
namespace Directed
-- Geometric sum and support techniques adapted from the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/de30dcb3a5c2dcb6ba54257cde43e042988111b0/reductions/oeis-a193072.R2.H2.R1.lean#L370-L432 (via LTS Wiki)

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



def Full (N x y : ℕ) := orderOf (x:ZMod y) = 2*N.factorization x+1
def Edge (N x y : ℕ) := 1 < orderOf (x:ZMod y) ∧ orderOf (x:ZMod y) ∣ 2*N.factorization x+1
def G (N x : ℕ) := ∑ k ∈ range (2*N.factorization x+1), x^k

lemma not_self (N x : ℕ) (hx : x.Prime) : ¬ Edge N x x := by
  let : Fact x.Prime := ⟨hx⟩
  intro h
  have hh := h.1
  rw [ZMod.natCast_self,orderOf_zero] at hh
  omega

lemma toEdge {N x y : ℕ} (hn : N ≠ 0) (hx : x ∈ N.primeFactors)
    (e : Full N x y) : Edge N x y := by
  have h := length_ge hn hx
  unfold Edge
  rw [show orderOf (x:ZMod y) = 2*N.factorization x+1 from e]
  exact ⟨by omega,dvd_rfl⟩

lemma closes {N a b c : ℕ} (hN : IsTerm N)
    (cl : ∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2)
    (hin : ∀ x ∈ N.primeFactors, ∃ y ∈ N.primeFactors, Edge N y x)
    (hs : N.primeFactors = {a,b,c}) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (eab : Full N a b) (eba : Full N b a) (eca : Full N c a) :
    Edge N b c := by
  have hn : N ≠ 0 := by obtain ⟨i,hi⟩ := hN.1; omega
  have ha : a ∈ N.primeFactors := by simp [hs]
  have hb : b ∈ N.primeFactors := by simp [hs]
  have hc : c ∈ N.primeFactors := by simp [hs]
  have ap := Nat.prime_of_mem_primeFactors ha
  have bp := Nat.prime_of_mem_primeFactors hb
  have cp := Nat.prime_of_mem_primeFactors hc
  let : Fact a.Prime := ⟨ap⟩
  let : Fact b.Prime := ⟨bp⟩
  let : Fact c.Prime := ⟨cp⟩
  have e1 := toEdge hn hb eba
  have e2 := toEdge hn hc eca
  have da : a ∣ G N b := PrimitiveDivisors.prime_dvd_geometric_sum_of_exact_order
    e1.1 ap rfl e1.2
  have dc : a ∣ G N c := PrimitiveDivisors.prime_dvd_geometric_sum_of_exact_order
    e2.1 ap rfl e2.2
  by_contra no
  have avoid : ¬ c ∣ G N b := by
    intro hd
    rcases (prime_dvd_geometric_sum_iff cp).mp hd with ⟨hbc',hlen⟩|⟨hbc',hlen⟩
    · have hba : (b:ZMod a) ≠ 0 := by
        intro hz
        have h := e1.1
        rw [hz,orderOf_zero] at h
        omega
      have hca1 : c ∣ a-1 := hlen.trans (by
        rw [← show orderOf (b:ZMod a) = _ from eba]
        exact ZMod.orderOf_dvd_card_sub_one hba)
      have ha1 : (a:ZMod c) = 1 := by
        rw [← Nat.cast_one,ZMod.natCast_eq_natCast_iff]
        exact ((Nat.modEq_iff_dvd' ap.one_lt.le).mpr hca1).symm
      have hb1 : (b:ZMod c) = 1 := by
        rw [← Nat.cast_one,ZMod.natCast_eq_natCast_iff]
        change b%c = 1%c
        rw [hbc',Nat.mod_eq_of_lt cp.one_lt]
      obtain ⟨z,hz,hez⟩ := hin c hc
      have h := hez.1
      simp only [hs,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl
      · simp [ha1] at h
      · simp [hb1] at h
      · exact not_self N _ cp hez
    · have hpos := Nat.pos_of_dvd_of_pos hlen (by omega)
      have hgt : 1 < orderOf (b:ZMod c) := by
        by_contra! h
        have hz := orderOf_eq_one_iff.mp (by omega : orderOf (b:ZMod c) = 1)
        rw [← Nat.cast_one,ZMod.natCast_eq_natCast_iff] at hz
        change b%c = 1%c at hz
        rw [Nat.mod_eq_of_lt cp.one_lt] at hz
        exact hbc' hz
      exact no ⟨hgt,hlen⟩
  have hres : (G N b : ZMod b) = 1 := res_one (by omega)
  have nonzero : G N b ≠ 0 := by intro h; simp [h] at hres
  have fac : (G N b).factorization = Finsupp.single a ((G N b).factorization a) := by
    ext r
    rw [Finsupp.single_apply]
    split
    · rename_i h
      rw [h]
    · rename_i h
      by_cases hr : r.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hd
        have hm := Nat.mem_primeFactors.mpr ⟨hr,hr.dvd_of_dvd_pow
          (cl r hr (hd.trans (sf hn hb))),hn⟩
        simp only [hs,mem_insert,mem_singleton] at hm
        rcases hm with he|he|he
        · exact h he.symm
        · subst r
          exact one_ne_zero (hres.symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr hd))
        · subst r
          exact avoid hd
      · exact Nat.factorization_eq_zero_of_not_prime _ hr
  have hp := Nat.eq_pow_of_factorization_eq_single nonzero fac
  have hv := ap.factorization_pos_of_dvd nonzero da
  have hle : 2*N.factorization a+1 ≤ (G N b).factorization a :=
    le_of_eq_of_le (Eq.refl _) (by
      rw [← show orderOf (a:ZMod b) = _ from eab]
      rw [hp,Nat.cast_pow] at hres
      exact Nat.le_of_dvd hv (orderOf_dvd_iff_pow_eq_one.mpr hres))
  have hsigma : sigma 1 (N^2) = G N a * (G N b * G N c) := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (pow_ne_zero _ hn),
      Nat.primeFactors_pow _ (by decide : (2:ℕ) ≠ 0),hs]
    simp [G,Nat.factorization_pow,hab,Ne.symm hca,hbc]
  have hd : a^((2*N.factorization a+1)+1) ∣ sigma 1 (N^2) := by
    rw [hsigma,pow_succ]
    apply dvd_mul_of_dvd_right
    exact Nat.mul_dvd_mul ((ap.pow_dvd_iff_le_factorization nonzero).mpr hle) dc
  have hh := (ap.pow_dvd_iff_le_factorization (by have := hN.2.2.1; omega)).mp hd
  exact (Nat.not_lt_of_ge (quota hN a).1) hh

theorem cyclic :
    ∀ N : ℕ, IsTerm N → N.primeFactors.card = 3 →
    (∀ r : ℕ, r.Prime → r ∣ sigma 1 (N^2) → r ∣ N^2) →
    (∀ a ∈ N.primeFactors, ∃ b ∈ N.primeFactors,
      1 < orderOf (b:ZMod a) ∧ orderOf (b:ZMod a) ∣ 2*N.factorization b+1) →
    ∃ a b c : ℕ, N.primeFactors = {a,b,c} ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      orderOf (a:ZMod b) = 2*N.factorization a+1 ∧
      1 < orderOf (b:ZMod c) ∧ orderOf (b:ZMod c) ∣ 2*N.factorization b+1 ∧
      orderOf (c:ZMod a) = 2*N.factorization c+1 := by
  intro N hN hcard cl hin
  have hn : N ≠ 0 := by obtain ⟨i,hi⟩ := hN.1; omega
  obtain ⟨a,b,c,hab,hac,hbc,hs⟩ := card_eq_three.mp hcard
  have ha : a ∈ N.primeFactors := by simp [hs]
  have hb : b ∈ N.primeFactors := by simp [hs]
  have hc : c ∈ N.primeFactors := by simp [hs]
  have outgoing (x y z : ℕ) (hx : x ∈ N.primeFactors)
      (hs' : N.primeFactors = {x,y,z}) : Full N x y ∨ Full N x z := by
    obtain ⟨w,hw,ho⟩ := closed_has_exact_order_for_length_divisor hn hN.1 cl hx
      (show 1 < 2*N.factorization x+1 by have := length_ge hn hx; omega) dvd_rfl
    simp only [hs',mem_insert,mem_singleton] at hw
    rcases hw with e|e|e
    · subst w
      exact (not_self N x (Nat.prime_of_mem_primeFactors hx) (toEdge hn hx ho)).elim
    · subst w; exact Or.inl ho
    · subst w; exact Or.inr ho
  have h1 := outgoing a b c ha hs
  have h2 := outgoing b a c hb (by rw [hs]; ext; simp; tauto)
  have h3 := outgoing c a b hc (by rw [hs]; ext; simp; tauto)
  suffices ∃ x y z, N.primeFactors = {x,y,z} ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
      Full N x y ∧ Edge N y z ∧ Full N z x by
    obtain ⟨x,y,z,hxyz,hxy,hyz,hzx,e1,e2,e3⟩ := this
    exact ⟨x,y,z,hxyz,hxy,hyz,hzx,e1,e2.1,e2.2,e3⟩
  have star (x y z : ℕ) (hxyz : N.primeFactors = {x,y,z}) (hxy : x ≠ y)
      (hyz : y ≠ z) (hzx : z ≠ x) (e1 : Full N x y) (e2 : Full N y x) (e3 : Full N z x) :
      ∃ x y z, N.primeFactors = {x,y,z} ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
        Full N x y ∧ Edge N y z ∧ Full N z x :=
    ⟨x,y,z,hxyz,hxy,hyz,hzx,e1,closes hN cl hin hxyz hxy hyz hzx e1 e2 e3,e3⟩
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases h3 with h3|h3
  · exact star a b c hs hab hbc hac.symm h1 h2 h3
  · exact star b a c (by rw [hs]; ext; simp; tauto) hab.symm hac hbc.symm h2 h1 h3
  · exact ⟨a,b,c,hs,hab,hbc,hac.symm,h1,toEdge hn hb h2,h3⟩
  · exact star b c a (by rw [hs]; ext; simp; tauto) hbc hac.symm hab h2 h3 h1
  · exact star a c b (by rw [hs]; ext; simp; tauto) hac hbc.symm hab.symm h1 h3 h2
  · exact ⟨a,c,b,by rw [hs]; ext; simp; tauto,hac,hbc.symm,hab.symm,h1,toEdge hn hc h3,h2⟩
  · exact star c a b (by rw [hs]; ext; simp; tauto) hac.symm hab hbc h3 h1 h2
  · exact star c b a (by rw [hs]; ext; simp; tauto) hbc.symm hab.symm hac h3 h2 h1

end Directed

theorem OMA.solution : OMA.R_oeis_a193072_R2_H2_R1_H1_R1.H2 := Directed.cyclic
