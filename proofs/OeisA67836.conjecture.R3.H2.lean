import OMAReductions.R_OeisA67836_conjecture_R3

import Mathlib

namespace PrimeLoss
open Finset OeisA67836
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2a049d5549431df3463c6182d81f771d19862291/reductions/OeisA67836.conjecture.R2.lean#L23-L65 (via LTS Wiki)
private theorem product_succ (stage : ℕ) : (state (stage + 1)).product =
    (state stage).product * a (stage + 1) := rfl

private theorem gap_two (stage : ℕ) : 2 ≤ a (stage + 1) := by
  change 2 ≤ leastPrimeAbove ((state stage).product + 1) - (state stage).product
  have := (leastPrimeAbove_spec ((state stage).product + 1)).1
  omega

private theorem sum_eq (stage : ℕ) : (state stage).product + a (stage + 1) =
    leastPrimeAbove ((state stage).product + 1) := by
  change (state stage).product + (leastPrimeAbove ((state stage).product + 1) - (state stage).product) = _
  have := (leastPrimeAbove_spec ((state stage).product + 1)).1
  omega

private theorem sum_prime (stage : ℕ) : ((state stage).product + a (stage + 1)).Prime := by
  rw [sum_eq]; exact (leastPrimeAbove_spec _).2

private theorem product_pos (stage : ℕ) : 0 < (state stage).product := by
  induction stage with
  | zero => decide
  | succ stage previous =>
    rw [product_succ]
    exact Nat.mul_pos previous (by have := gap_two stage; omega)

private theorem product_dvd {first last : ℕ} (ordered : first ≤ last) :
    (state first).product ∣ (state last).product := by
  obtain ⟨distance, rfl⟩ := Nat.exists_eq_add_of_le ordered
  clear ordered
  induction distance with
  | zero => simp
  | succ distance previous =>
    rw [Nat.add_succ, product_succ]
    exact dvd_mul_of_dvd_left previous _

private theorem gap_dvd_product (stage : ℕ) : a (stage + 1) ∣ (state (stage + 1)).product := by
  rw [product_succ]; exact dvd_mul_left _ _

theorem fresh_factor {stage prime : ℕ} (primality : prime.Prime) (factor : prime ∣ a (stage + 1)) :
    ¬ prime ∣ (state stage).product := by
  intro divides
  have equal := (Nat.prime_dvd_prime_iff_eq primality (sum_prime stage)).mp (Nat.dvd_add divides factor)
  have small := Nat.le_of_dvd (product_pos stage) divides
  have growth := gap_two stage
  omega
def key (i : ℕ) := (a (i+1)).minFac

theorem kprime (i : ℕ) : (key i).Prime :=
  Nat.minFac_prime (by have := gap_two i; omega)

theorem kinj : Function.Injective key := by
  have aux (i j : ℕ) (h : i < j) : key i ≠ key j := by
    intro he
    have d : key j ∣ a (i+1) := by rw [← he]; exact Nat.minFac_dvd _
    exact fresh_factor (kprime j) (Nat.minFac_dvd _) <|
      d.trans ((gap_dvd_product i).trans (product_dvd h))
  intro i j h
  exact le_antisymm (le_of_not_gt fun hj => aux j i hj h.symm) (le_of_not_gt fun hi => aux i j hi h)

def f (q : ℕ) : ℚ := 1/(q:ℚ)^2

theorem charge (g p : ℕ) (hg : 2 ≤ g) (hm : g ≠ p) :
    f g ≤ f g.minFac - (if g.minFac=p then 3/(4*(p:ℚ)^2) else 0) := by
  have hp := (Nat.minFac_prime (show g ≠ 1 by omega)).two_le
  have pos : 0 < (g.minFac:ℚ) := by exact_mod_cast (show 0 < g.minFac by omega)
  have gp : 0 < (g:ℚ) := by exact_mod_cast (show 0 < g by omega)
  unfold f
  split
  next h =>
    subst p
    have hd := Nat.minFac_dvd g
    have le : 2*g.minFac ≤ g := by
      obtain ⟨b,hb⟩ := hd
      have hb' : 2 ≤ b := by
        by_contra! h
        interval_cases b
        · rw [mul_zero] at hb; omega
        · rw [mul_one] at hb; contradiction
      exact (Nat.mul_le_mul_right _ hb').trans (by rw [mul_comm];exact hb.ge)
    have l : 2*(g.minFac:ℚ) ≤ g := by exact_mod_cast le
    rw [show 1/(g.minFac:ℚ)^2 - 3/(4*(g.minFac:ℚ)^2) = 1/(2*(g.minFac:ℚ))^2 by ring]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) l 2)
  next =>
    rw [sub_zero]
    have l : (g.minFac:ℚ) ≤ g := by
      exact_mod_cast Nat.le_of_dvd (show 0 < g by omega) (Nat.minFac_dvd g)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ pos.le l 2)
theorem tail (B : ℕ) (hb : 0 < B) (S : Finset ℕ) (hS : ∀ q ∈ S, B < q) :
    ∑ q ∈ S, f q ≤ 1/(B:ℚ) := by
  let M := max B (S.sup id)
  have sub : S ⊆ Ico (B+1) (M+1) := by
    intro q hq
    have := Finset.le_sup (f := id) hq
    exact mem_Ico.mpr ⟨hS q hq,Nat.lt_succ_of_le (le_max_of_le_right this)⟩
  let F : ℕ → ℚ := fun t => -(1/((t-1:ℕ):ℚ))
  calc
    _ ≤ ∑ q ∈ Ico (B+1) (M+1), f q :=
      sum_le_sum_of_subset_of_nonneg sub (by intros;unfold f;positivity)
    _ ≤ ∑ q ∈ Ico (B+1) (M+1), (F (q+1) - F q) := by
      apply sum_le_sum
      intro q hq
      have := (mem_Ico.mp hq).1
      have l : 1 < (q:ℚ) := by exact_mod_cast (show 1 < q by omega)
      have p : 0 < (q:ℚ)-1 := by linarith
      dsimp [F,f]
      rw [Nat.cast_sub (show 1 ≤ q by omega),Nat.cast_one]
      calc
        _ ≤ 1/((q:ℚ)*(q-1)) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
        _ = _ := by field_simp; ring
    _ ≤ _ := by
      rw [sum_Ico_sub F (Nat.succ_le_succ (le_max_left _ _))]
      change -(1/(M:ℚ)) - -(1/(B:ℚ)) ≤ 1/(B:ℚ)
      have h : 0 ≤ 1/(M:ℚ) := by positivity
      linarith

theorem finite_majorant (B : ℕ) (hb : 0 < B) (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q) :
    ∑ q ∈ S, f q ≤ (∑ q ∈ (range (B+1)).filter Nat.Prime, f q) + 1/(B:ℚ) := by
  rw [← sum_filter_add_sum_filter_not S (fun q => q ≤ B)]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      obtain ⟨hs,le⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hS q hs⟩
    · intros; unfold f; positivity
  · exact tail B hb _ fun _ h => lt_of_not_ge (mem_filter.mp h).2
theorem loss : ∀ B k p : ℕ, p.Prime → p ≤ B → (∀ i < k, a (i+1) ≠ p) →
    (∑ i ∈ range k, 1 / (a (i+1) : ℚ)^2) + 3 / (4 * (p:ℚ)^2) ≤
      (∑ q ∈ (range (B+1)).filter Nat.Prime, 1 / (q:ℚ)^2) + 1 / (B:ℚ) := by
  intro B k p hp le missing
  let T := (range k).image key
  let S := insert p T
  have sp : p ∈ S := mem_insert_self _ _
  have sub : T ⊆ S := subset_insert _ _
  have primes : ∀ q ∈ S, Nat.Prime q := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hm
    · exact hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hm
    exact kprime i
  let cost := 3/(4*(p:ℚ)^2)
  let c := fun q => f q - if q=p then cost else 0
  have h : (∑ i ∈ range k, f (a (i+1))) ≤ ∑ q ∈ S, c q := by
    calc
      _ ≤ ∑ q ∈ T, c q := by
        rw [show T = (range k).image key by rfl,sum_image kinj.injOn]
        exact sum_le_sum fun i hi => charge _ _ (gap_two i) (missing i (mem_range.mp hi))
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg sub
        intro q _ _
        dsimp [c,f]
        split
        next hq =>
          subst q
          dsimp [cost]
          have := hp.pos
          field_simp
          norm_num
        next => rw [sub_zero]; positivity
  have ht := finite_majorant B (hp.pos.trans_le le) S primes
  dsimp only [c] at h
  rw [sum_sub_distrib,sum_ite_eq' S p (fun _ => cost),if_pos sp] at h
  exact (le_sub_iff_add_le.mp h).trans ht

end PrimeLoss

theorem OMA.solution : OMA.R_OeisA67836_conjecture_R3.H2 := PrimeLoss.loss
