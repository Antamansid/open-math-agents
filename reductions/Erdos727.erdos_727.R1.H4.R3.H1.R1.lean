import OMAReductions.R_Erdos727_erdos_727_R1_H4_R3

/-!
Width four along a sextic. The polynomial is
  (x²-19)(2x²-17)(2x²-5)/405 - 1,   x = 1732 + 810 y.
Source for the family: @LautaroPetaccio, LTS desk note on
Erdos727.erdos_727.R1.H4, 2026-12-10. The seed and cutoffs are new choices.
The other three shifts, multiplied by 405, have quadratic triples
  (x²-10, 2x²+6x-11, 2x²-6x-11),
  (x²-1, 2x²-23, 2x²-35),
  (x²-16, 2x²+6x-5, 2x²-6x-5).
This separates a square-divisor estimate for fixed quadratics from a
lower bound on parameters with one additional carry for each large prime.
No equidistribution estimate is assumed to be available.
-/

namespace OMA.R_Erdos727_erdos_727_R1_H4_R3_H1_R1

open Finset
open scoped Classical

private theorem firstCarry (n p : ℕ) (hp : p.Prime) (h : 8 < p)
    (hd : p ∣ (n+1)*(n+2)*(n+3)*(n+4)) : p ≤ 2*(n % p) := by
  have aux (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 4) (e : p ∣ n+i) : p ≤ 2*(n%p) := by
    have d : p ∣ n%p + i := Nat.dvd_of_mod_eq_zero (by
      rw [Nat.mod_add_mod,Nat.mod_eq_zero_of_dvd e])
    have := Nat.le_of_dvd (by omega) d
    omega
  simp only [hp.dvd_mul,or_assoc] at hd
  rcases hd with h1|h2|h3|h4
  · exact aux 1 (by decide) (by decide) h1
  · exact aux 2 (by decide) (by decide) h2
  · exact aux 3 (by decide) (by decide) h3
  · exact aux 4 (by decide) (by decide) h4

private theorem largePrime (n p : ℕ) (hp : p.Prime) (h : 8 < p)
    (hd : p ∣ (n+1)*(n+2)*(n+3)*(n+4)) (hs : ¬ p^2 ∣ (n+1)*(n+2)*(n+3)*(n+4))
    (extra : ∃ j : ℕ, 2 ≤ j ∧ p^j ≤ 2*(n % p^j)) :
    2 * ((n+1)*(n+2)*(n+3)*(n+4)).factorization p ≤
      ((Ico 1 (Nat.log p (2*n) + 1)).filter fun j => p^j ≤ 2*(n % p^j)).card := by
  have small : ((n+1)*(n+2)*(n+3)*(n+4)).factorization p < 2 := by
    exact lt_of_not_ge (mt (hp.pow_dvd_iff_le_factorization (by positivity)).mpr hs)
  have carry (j : ℕ) (lo : 1 ≤ j) (good : p^j ≤ 2*(n%p^j)) :
      j ∈ (Ico 1 (Nat.log p (2*n) + 1)).filter (fun j => p^j ≤ 2*(n % p^j)) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨lo,Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt
      (good.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))))⟩,good⟩
  obtain ⟨j,hj,hc⟩ := extra
  have two := Finset.one_lt_card.mpr
    ⟨1,carry 1 le_rfl (by simpa using firstCarry n p hp h hd),j,
      carry j (by omega) hc,by omega⟩
  omega

/-- Only 31 low digits of the seed are needed at any fixed prime. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → p ∣ (n+1)*(n+2)*(n+3)*(n+4) →
    n ≡ 266617069739736572 [MOD p^31] →
    2 * ((n+1)*(n+2)*(n+3)*(n+4)).factorization p ≤
      ((Ico 1 (Nat.log p (2*n) + 1)).filter fun j => p^j ≤ 2*(n % p^j)).card

/-- Uniform cutoff for the upper density of parameters with a large square divisor.
The starting index of the estimate may depend on the dilation. -/
def H2 : Prop :=
  ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    1000 * ((range N).filter fun t =>
      let y := M*t
      let n := 266617069739736572 + y * (748131223098240144 +
        874693860817645620*y + 545422205045376000*y^2 +
        191307408420240000*y^3 + 35787321970560000*y^4 + 2789427520800000*y^5)
      ∃ p : ℕ, p.Prime ∧ 2000000 < p ∧ p^2 ∣ (n+1)*(n+2)*(n+3)*(n+4)).card ≤ N

/-- Positive upper density with one carry above the units digit. -/
def H3 : Prop :=
  ∃ M : ℕ, 0 < M ∧ (∀ p : ℕ, p.Prime → p ≤ 2000000 → p^31 ∣ M) ∧
    ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
      2*N < 1000 * ((range N).filter fun t =>
        let y := M*t
        let n := 266617069739736572 + y * (748131223098240144 +
        874693860817645620*y + 545422205045376000*y^2 +
        191307408420240000*y^3 + 35787321970560000*y^4 + 2789427520800000*y^5)
        ∀ p : ℕ, p.Prime → 2000000 < p → p ∣ (n+1)*(n+2)*(n+3)*(n+4) →
          ∃ j : ℕ, 2 ≤ j ∧ p^j ≤ 2*(n % p^j)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos727_erdos_727_R1_H4_R3.H1 := by
  classical
  rintro h1 h2 ⟨M,hm,hM,hgood⟩
  obtain ⟨N₀,hbad⟩ := h2 M hm
  let f (t : ℕ) :=
    let y := M*t
    266617069739736572 + y * (748131223098240144 +
        874693860817645620*y + 545422205045376000*y^2 +
        191307408420240000*y^3 + 35787321970560000*y^4 + 2789427520800000*y^5)
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨N,hN,g⟩ := hgood (N₀+1000*(L+1))
  let G := (range N).filter fun t => ∀ p : ℕ, p.Prime → 2000000 < p →
    p ∣ (f t+1)*(f t+2)*(f t+3)*(f t+4) → ∃ j : ℕ, 2 ≤ j ∧ p^j ≤ 2*(f t % p^j)
  let D := (range N).filter fun t => ∃ p : ℕ, p.Prime ∧ 2000000 < p ∧
    p^2 ∣ (f t+1)*(f t+2)*(f t+3)*(f t+4)
  change 2*N < 1000 * G.card at g
  have b : 1000 * D.card ≤ N := hbad N (by omega)
  have ex : ∃ t ∈ G, t ∉ D ∪ range (L+1) := by
    by_contra! h
    have hh := (card_le_card (show G ⊆ D ∪ range (L+1) from h)).trans (card_union_le _ _)
    rw [card_range] at hh
    omega
  obtain ⟨t,ht,ht'⟩ := ex
  have htD : t ∉ D := fun he => ht' (mem_union_left _ he)
  have hl : L < t := by
    by_contra! h
    exact ht' (mem_union_right _ (mem_range.mpr (by omega)))
  let n := f t
  have grow : t ≤ n := by
    apply le_trans (Nat.le_mul_of_pos_left t hm)
    unfold n f
    dsimp only
    exact le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.le_add_left _ _)
  refine ⟨n,?_,by omega⟩
  apply OMA.R_Erdos727_erdos_727_R1.dvd_of_carries 4 n
  have eq : ∏ i ∈ Icc 1 4, (n+i) = (n+1)*(n+2)*(n+3)*(n+4) := by
    rw [show Icc 1 4 = ({1,2,3,4} : Finset ℕ) by decide]
    simp [mul_assoc]
  rw [eq]
  intro p h
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  by_cases cut : p ≤ 2000000
  · apply h1 n p hp hd
    exact (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hM p hp cut) t) _)).add_left
        266617069739736572 |>.trans (by simp [Nat.ModEq])
  have hsq : ¬ p^2 ∣ (n+1)*(n+2)*(n+3)*(n+4) := fun e =>
    htD (mem_filter.mpr ⟨(mem_filter.mp ht).1,p,hp,by omega,e⟩)
  exact largePrime n p hp (by omega) hd hsq ((mem_filter.mp ht).2 p hp (by omega) hd)

end OMA.R_Erdos727_erdos_727_R1_H4_R3_H1_R1

