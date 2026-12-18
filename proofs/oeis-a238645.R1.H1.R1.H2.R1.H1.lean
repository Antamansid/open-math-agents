import OMAReductions.R_oeis_a238645_R1_H1_R1_H2_R1

/-! Count squarefree integers by a hyperbola split in the square divisor.
The unsplit identity and its two auxiliary lemmas are credited below. -/
open Finset OMA.S_oeis_a238645
namespace SunHyperbola

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/065cef9880299f75edcfe1ad9c0417001c842b74/proofs/oeis-a070548.R1.H1.lean#L46-L68 (via LTS Wiki)
lemma sq_dvd_iff {a b d : ℕ} (ha : Squarefree a) (hd : 0 < d) :
    d * d ∣ b * b * a ↔ d ∣ b := by
  constructor
  · intro h
    obtain ⟨d', b', hcop, hd', hb'⟩ := Nat.exists_coprime d b
    have hg : 0 < Nat.gcd d b := Nat.gcd_pos_of_pos_left _ hd
    have h1 : d' * d' * (Nat.gcd d b * Nat.gcd d b) ∣ b' * b' * a * (Nat.gcd d b * Nat.gcd d b) := by
      have e1 : d' * d' * (Nat.gcd d b * Nat.gcd d b) = d * d := by
        conv_rhs => rw [hd']
        ring
      have e2 : b' * b' * a * (Nat.gcd d b * Nat.gcd d b) = b * b * a := by
        conv_rhs => rw [hb']
        ring
      rw [e1, e2]
      exact h
    have h2 : d' * d' ∣ b' * b' * a := Nat.dvd_of_mul_dvd_mul_right (Nat.mul_pos hg hg) h1
    have hcop2 : Nat.Coprime (d' * d') (b' * b') := Nat.Coprime.mul_left (Nat.Coprime.mul_right hcop hcop) (Nat.Coprime.mul_right hcop hcop)
    have h3 : d' * d' ∣ a := hcop2.dvd_of_dvd_mul_left h2
    have h4 : d' = 1 := Nat.isUnit_iff.mp (ha d' h3)
    rw [hd', h4, one_mul]
    exact Nat.gcd_dvd_right d b
  · intro h
    exact Dvd.dvd.mul_right (Nat.mul_dvd_mul h h) a
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/065cef9880299f75edcfe1ad9c0417001c842b74/proofs/oeis-a070548.R1.H1.lean#L72-L122 (via LTS Wiki)
lemma sum_moebius_sq_dvd {k N : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => d * d ∣ k), ArithmeticFunction.moebius d =
      if Squarefree k then 1 else 0 := by
  obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree k
  have hk' : k = b * b * a := by
    rw [← hab]
    ring
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h] at hk'
      simp at hk'
      omega
    · exact h
  have hapos : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h] at hk'
      simp at hk'
      omega
    · exact h
  have hbk : b ≤ k := by
    calc b ≤ b * b := Nat.le_mul_self b
      _ ≤ b * b * a := Nat.le_mul_of_pos_right _ hapos
      _ = k := hk'.symm
  have hset : (Finset.Icc 1 N).filter (fun d => d * d ∣ k) = b.divisors := by
    ext d
    rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, -⟩, hdk⟩
      rw [hk'] at hdk
      exact ⟨(sq_dvd_iff ha (by omega)).mp hdk, hb.ne'⟩
    · rintro ⟨hdb, -⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdb hb
      have hdle : d ≤ b := Nat.le_of_dvd hb hdb
      refine ⟨⟨hd1, by omega⟩, ?_⟩
      rw [hk']
      exact (sq_dvd_iff ha (by omega)).mpr hdb
  rw [hset]
  have hsum : ∑ d ∈ b.divisors, ArithmeticFunction.moebius d = if b = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f b)
      ArithmeticFunction.moebius_mul_coe_zeta
    simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
    exact h
  rw [hsum]
  have hiff : b = 1 ↔ Squarefree k := by
    constructor
    · intro h1
      rw [hk', h1]
      simpa using ha
    · intro hsq
      exact Nat.isUnit_iff.mp (hsq b ⟨a, hk'⟩)
  simp only [hiff]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/065cef9880299f75edcfe1ad9c0417001c842b74/proofs/oeis-a070548.R1.H1.lean#L125-L147 (via LTS Wiki)
lemma card_squarefree (n : ℕ) :
    (((Finset.Icc 1 n).filter (fun k => Squarefree k)).card : ℤ) =
      ∑ d ∈ Finset.Icc 1 n, ArithmeticFunction.moebius d * ((n / (d * d) : ℕ) : ℤ) := by
  classical
  rw [Finset.card_filter]
  push_cast
  have h1 : ∀ k ∈ Finset.Icc 1 n, (if Squarefree k then (1 : ℤ) else 0) =
      ∑ d ∈ Finset.Icc 1 n, if d * d ∣ k then ArithmeticFunction.moebius d else 0 := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    rw [← sum_moebius_sq_dvd hk1 hkn, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hIcc : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have h := Nat.Ioc_filter_dvd_card_eq_div n (d * d)
  rw [hIcc]
  exact_mod_cast h

lemma tailTerm {x t d : ℕ} (ht : t < d) :
    ArithmeticFunction.moebius d * ((x / (d*d) : ℕ) : ℤ) =
    ∑ i ∈ Icc 1 (x/((t+1)*(t+1))), if d ≤ Nat.sqrt (x/i) then ArithmeticFunction.moebius d else 0 := by
  have hd : 0 < d*d := Nat.mul_pos (by omega) (by omega)
  have bound : x / (d*d) ≤ x / ((t+1)*(t+1)) :=
    Nat.div_le_div_left (Nat.mul_le_mul ht ht) (by positivity)
  have he : (Icc 1 (x/((t+1)*(t+1)))).filter (fun i => d ≤ Nat.sqrt (x/i)) =
      Icc 1 (x/(d*d)) := by
    ext i
    rw [mem_filter, mem_Icc, mem_Icc, Nat.le_sqrt]
    by_cases hi : 0 < i
    · rw [Nat.le_div_iff_mul_le hi, mul_comm (d*d) i, ← Nat.le_div_iff_mul_le hd]
      omega
    · omega
  rw [← sum_filter, he, sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_comm]

lemma rankIdentity (x t : ℕ) (ht : t ≤ x) :
    (Q x : ℤ) =
    (∑ d ∈ Icc 1 t, ArithmeticFunction.moebius d * ((x / (d*d) : ℕ) : ℤ)) +
    ∑ i ∈ Icc 1 (x/((t+1)*(t+1))), ∑ d ∈ Ioc t (Nat.sqrt (x/i)), ArithmeticFunction.moebius d := by
  unfold Q
  rw [card_squarefree]
  have hs : Icc 1 x = Icc 1 t ∪ Ioc t x := by
    ext d
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 t) (Ioc t x) :=
    disjoint_left.mpr fun _ h h' => (not_lt_of_ge (mem_Icc.mp h).2) (mem_Ioc.mp h').1
  rw [hs, sum_union hd]
  apply congrArg (_ + ·)
  have he := fun d (h : d ∈ Ioc t x) => tailTerm (x := x) (mem_Ioc.mp h).1
  rw [sum_congr rfl he, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hi : Nat.sqrt (x/i) ≤ x := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  have hc : (Ioc t x).filter (fun d => d ≤ Nat.sqrt (x/i)) = Ioc t (Nat.sqrt (x/i)) := by
    ext d
    simp only [mem_filter,mem_Ioc]
    omega
  rw [← sum_filter, hc]

lemma hyperbola (x t : ℕ) (ht : t ≤ x) :
    (Q x : ℤ) =
    (∑ d ∈ Icc 1 t, ArithmeticFunction.moebius d * ((x / (d*d) : ℕ) : ℤ)) +
    ∑ i ∈ Icc 1 (x/((t+1)*(t+1))),
      ((∑ d ∈ Icc 1 (Nat.sqrt (x/i)), ArithmeticFunction.moebius d) -
       ∑ d ∈ Icc 1 t, ArithmeticFunction.moebius d) := by
  rw [rankIdentity x t ht]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have he : t+1 ≤ Nat.sqrt (x/i) := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega : 0 < i), mul_comm]
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < (t+1)*(t+1))).mp hu
  have hs : Icc 1 (Nat.sqrt (x/i)) = Icc 1 t ∪ Ioc t (Nat.sqrt (x/i)) := by
    ext d
    simp only [mem_Icc, mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Icc 1 t) (Ioc t (Nat.sqrt (x/i))) :=
    disjoint_left.mpr fun _ h h' => (not_lt_of_ge (mem_Icc.mp h).2) (mem_Ioc.mp h').1
  rw [hs, sum_union hd, add_sub_cancel_left]

end SunHyperbola

theorem OMA.solution : OMA.R_oeis_a238645_R1_H1_R1_H2_R1.H1 := SunHyperbola.hyperbola
