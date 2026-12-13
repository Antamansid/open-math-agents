import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R3
import Mathlib

/-!
A mod-30 sieve for the repeated-prime tail in Erdős 1052.
The earlier odd square bound of @ubuwaits in the ancestor R2 motivates
the new integer rank argument. Successive permitted residues increase
the rank by at least 14. The affine offset is tight at 11 modulo 30.
The final step applies the ancestor R2 divisor-sum formula, credited
there to @adammcarter.
-/

namespace UnitaryCuts

/-- A rank is allowed to jump over intervals with no possible prime base. -/
theorem rankTail (T : Finset ℕ) (X L : ℕ → ℕ) (d k : ℕ)
    (hstep : ∀ p ∈ T, L p * (L p + d + 1) ≤ d * X p)
    (hgap : ∀ p ∈ T, ∀ q ∈ T, p < q → L p + d ≤ L q)
    (hl : ∀ p ∈ T, k ≤ L p) (hx : ∀ p ∈ T, 0 < X p) :
    k * (∏ p ∈ T, (1 + X p)) < (k + 1) * (∏ p ∈ T, X p) := by
  induction T using Finset.strongInduction generalizing k with
  | H T ih =>
    by_cases h : T.Nonempty
    · let p := T.min' h
      have hp : p ∈ T := Finset.min'_mem _ _
      have ht := Finset.erase_subset p T
      have hi := ih _ (Finset.erase_ssubset hp) (L p + d)
        (fun i a => hstep i (ht a)) (fun i a j b => hgap i (ht a) j (ht b))
        (fun i a => hgap p hp i (ht a) (lt_of_le_of_ne (Finset.min'_le T i (ht a))
          (Finset.mem_erase.mp a).1.symm)) (fun i a => hx i (ht a))
      let A := ∏ i ∈ T.erase p, X i
      let B := ∏ i ∈ T.erase p, (1 + X i)
      change (L p + d) * B < (L p + d + 1) * A at hi
      have hA : 0 < A := Finset.prod_pos fun i a => hx i (ht a)
      have hX := hx p hp
      rw [← Finset.prod_erase_mul _ _ hp, ← Finset.prod_erase_mul T X hp]
      change k * (B * (1 + X p)) < (k + 1) * (A * X p)
      by_cases hz : k = 0
      · rw [hz, zero_mul]
        positivity
      have hk := hl p hp
      have ha : k * (L p + d + 1) ≤ d * X p :=
        (Nat.mul_le_mul_right _ hk).trans (hstep p hp)
      have hb : k * (L p + d + 1) * (1 + X p) ≤ (k + 1) * (L p + d) * X p := by
        nlinarith [Nat.mul_le_mul_right (X p) hk]
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le (L p + d))
      calc
        _ = k * ((L p + d) * B) * (1 + X p) := by ring
        _ < k * ((L p + d + 1) * A) * (1 + X p) :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hi (by omega)) (by omega)
        _ = k * (L p + d + 1) * (1 + X p) * A := by ring
        _ ≤ _ := (Nat.mul_le_mul_right A hb).trans_eq (by ring)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]

def slot (r : ℕ) : ℕ :=
  if r ≤ 1 then 0 else if r ≤ 7 then 1 else if r ≤ 11 then 2 else
  if r ≤ 13 then 3 else if r ≤ 17 then 4 else if r ≤ 19 then 5 else
  if r ≤ 23 then 6 else 7

def rank30 (p : ℕ) := 112 * (p / 30) + 14 * slot (p % 30) - 7

theorem slotFacts {p : ℕ} (hp : p.Prime) (ha : 7 ≤ p) :
    112 * p ≤ 30 * rank30 p + 602 ∧
    30 * rank30 p + 225 ≤ 112 * p ∧
    7 ≤ 112 * (p / 30) + 14 * slot (p % 30) ∧
    p % 30 = [1,7,11,13,17,19,23,29].getD (slot (p % 30)) 0 := by
  have h2 := mt (Nat.dvd_prime hp).mp (by omega : ¬ (2 = 1 ∨ 2 = p))
  have h3 := mt (Nat.dvd_prime hp).mp (by omega : ¬ (3 = 1 ∨ 3 = p))
  have h5 := mt (Nat.dvd_prime hp).mp (by omega : ¬ (5 = 1 ∨ 5 = p))
  have h : p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 13 ∨
      p % 30 = 17 ∨ p % 30 = 19 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
    have H : ∀ a : Fin 30, ¬ 2 ∣ a.val → ¬ 3 ∣ a.val → ¬ 5 ∣ a.val →
        a.val = 1 ∨ a.val = 7 ∨ a.val = 11 ∨ a.val = 13 ∨ a.val = 17 ∨
        a.val = 19 ∨ a.val = 23 ∨ a.val = 29 := by decide
    apply H ⟨p % 30, Nat.mod_lt p (by decide)⟩
    · exact mt (Nat.dvd_mod_iff (show 2 ∣ 30 by decide)).mp h2
    · exact mt (Nat.dvd_mod_iff (show 3 ∣ 30 by decide)).mp h3
    · exact mt (Nat.dvd_mod_iff (show 5 ∣ 30 by decide)).mp h5
  unfold rank30
  rcases h with h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num [slot, List.getD] <;> omega

theorem gap30 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ha : 7 ≤ p) (h : p < q) :
    rank30 p + 14 ≤ rank30 q := by
  obtain ⟨_, _, h1, a⟩ := slotFacts hp ha
  obtain ⟨_, _, h2, b⟩ := slotFacts hq (by omega)
  have bd (r : ℕ) : slot r ≤ 7 := by unfold slot; split_ifs <;> decide
  unfold rank30
  by_cases h0 : p / 30 = q / 30
  · have hm : p % 30 < q % 30 := by omega
    have hs : slot (p % 30) ≤ slot (q % 30) := by
      have hh : ∀ a b : Fin 30, a.val < b.val → slot a.val ≤ slot b.val := by decide
      exact hh ⟨_, Nat.mod_lt p (by decide)⟩ ⟨_, Nat.mod_lt q (by decide)⟩ hm
    have hn : slot (p % 30) ≠ slot (q % 30) := by
      intro he
      rw [he, ← b] at a
      omega
    omega
  · have hb := bd (p % 30)
    omega

theorem step30 {p x : ℕ} (hp : p.Prime) (ha : 7 ≤ p) (hx : p ^ 2 ≤ x) :
    rank30 p * (rank30 p + 14 + 1) ≤ 14 * x := by
  have hh := (slotFacts hp ha).2.1
  have hsq := Nat.pow_le_pow_left hh 2
  nlinarith [Nat.zero_le (p^2)]

theorem reducedCut {A B X Y k u : ℕ} (a : 0 < A) (ab : A < B)
    (ht : k * B < (k + 1) * A) (hb : B * Y = A * X)
    (hu : u ∣ B) (hc : Nat.Coprime u A) :
    ∃ D g : ℕ, D ∣ A ∧ D ∣ Y ∧ D + g ∣ X ∧ u ∣ D + g ∧
      0 < g ∧ k * g < D ∧ B * D = A * (D + g) ∧ Nat.Coprime D g := by
  obtain ⟨D, C, hdc, hA, hB⟩ := Nat.exists_coprime A B
  have hd : 0 < A.gcd B := Nat.gcd_pos_of_pos_left B a
  have hlt : D < C := by
    exact lt_of_mul_lt_mul_right (by rw [← hA, ← hB]; exact ab) hd.le
  have hbal : C * Y = D * X := by
    apply Nat.eq_of_mul_eq_mul_right hd
    calc
      _ = C * A.gcd B * Y := by ring
      _ = D * A.gcd B * X := by rw [← hB, ← hA, hb]
      _ = _ := by ring
  refine ⟨D, C-D, ⟨_, hA⟩, hdc.dvd_of_dvd_mul_left (by rw [hbal]; exact dvd_mul_right D X), ?_⟩
  rw [Nat.add_sub_of_le hlt.le]
  have hw : u ∣ C := by
    apply (hc.of_dvd_right (Nat.gcd_dvd_left A B)).dvd_of_dvd_mul_right
    rwa [← hB]
  refine ⟨hdc.symm.dvd_of_dvd_mul_left (by rw [← hbal]; exact dvd_mul_right _ _),
    hw, by omega, ?_, ?_, ?_⟩
  · have hh : k * C < (k + 1) * D := by
      apply lt_of_mul_lt_mul_right _ hd.le
      rwa [mul_assoc, mul_assoc (k+1), ← hA, ← hB]
    have hD : 0 < D := Nat.pos_of_ne_zero (fun hz => by rw [hz, zero_mul] at hA; omega)
    rw [Nat.mul_sub_left_distrib]
    rw [add_mul, one_mul] at hh
    omega
  · calc
      _ = C * A.gcd B * D := by rw [← hB]
      _ = D * A.gcd B * C := by ring
      _ = _ := by rw [← hA]
  · have hh : Nat.Coprime D (D + (C - D)) := by rwa [Nat.add_sub_of_le hlt.le]
    simpa using hh

/-- For any block of repeated large prime components the reduced ratio has
a very small *integer* excess over one. Both its numerator and denominator
are constrained by the factors left outside the block. -/
theorem wheelCut {T : Finset ℕ} (ht : T.Nonempty) (e : ℕ → ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ 7 ≤ p ∧ 2 ≤ e p) (X Y : ℕ)
    (hb : (∏ p ∈ T, (1 + p ^ e p)) * Y = (∏ p ∈ T, p ^ e p) * X) :
    let A := ∏ p ∈ T, p ^ e p
    let B := ∏ p ∈ T, (1 + p ^ e p)
    ∃ D g : ℕ, D ∣ A ∧ D ∣ Y ∧ D + g ∣ X ∧ 2 ^ T.card ∣ D + g ∧
      0 < g ∧ (112 * T.min' ht - 602) * g < 30 * D ∧
      B * D = A * (D + g) ∧ Nat.Coprime D g := by
  intro A B
  have hx (p) (h : p ∈ T) := pow_pos (hp p h).1.pos (e p)
  let m := T.min' ht
  have hm : m ∈ T := Finset.min'_mem _ _
  have gap (p) (a : p ∈ T) (q) (b : q ∈ T) :=
    gap30 (hp p a).1 (hp q b).1 (hp p a).2.1
  have hl (p) (a : p ∈ T) : rank30 m ≤ rank30 p := by
    rcases (Finset.min'_le T p a).eq_or_lt with he|he
    · exact le_of_eq (congrArg rank30 he)
    · exact le_trans (Nat.le_add_right _ _) (gap _ hm p a he)
  have htail := rankTail T (fun i => i ^ e i) rank30 14 (rank30 m)
    (fun p a => step30 (hp p a).1 (hp p a).2.1
      (Nat.pow_le_pow_right (hp p a).1.pos (hp p a).2.2)) gap hl hx
  have hu : 2 ^ T.card ∣ B := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p a
    have ho := Nat.odd_iff.mp (((hp p a).1.odd_of_ne_two
      (by have := (hp p a).2.1; omega)).pow (n := e p))
    omega
  have hc : Nat.Coprime (2 ^ T.card) A := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.prod_right
    intro p a
    apply Nat.Coprime.pow_right
    rw [Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_prime (hp p a).1]
    have := (hp p a).2.1
    omega
  have hab : A < B := Finset.prod_lt_prod_of_nonempty hx (fun i _ => by omega) ht
  obtain ⟨D,g,ha,hy,hd,hu,hg,hk,he,hc⟩ :=
    reducedCut (Finset.prod_pos hx) hab htail hb hu hc
  refine ⟨D,g,ha,hy,hd,hu,hg,?_,he,hc⟩
  have h1 := (slotFacts (hp m hm).1 (hp m hm).2.1).1
  have h2 : 112 * m - 602 ≤ 30 * rank30 m := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_right g h2) (by rw [mul_assoc]; omega)

end UnitaryCuts

open OMA.R_Erdos1052_erdos_1052_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R3.H1 := by
  intro n hn R T ht hR h7 A B X Y
  have hs : T ⊆ n.primeFactors := fun p a => (Finset.mem_filter.mp (hR a)).1
  have hp (p) (a : p ∈ T) : p.Prime ∧ 7 ≤ p ∧ 2 ≤ n.factorization p := by
    have hu := Nat.prime_of_mem_primeFactors (hs a)
    have h1 := (Finset.mem_filter.mp (hR a)).2.2
    have h2 := hu.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (hs a))
    exact ⟨hu, h7 p a, by omega⟩
  apply UnitaryCuts.wheelCut ht (fun i => n.factorization i) hp X Y
  obtain ⟨hn0, he⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hn0.ne'] at he
  unfold X Y
  rw [mul_comm, Finset.prod_sdiff hs, he, mul_comm _ (2 * _), mul_assoc,
    Finset.prod_sdiff hs, prod_primeFactors_pow_self hn0.ne']
