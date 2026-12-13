import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Chen and Korsky, arXiv:2607.26450v2, §2, use midpoint counting to obtain
a cubic obstruction size. H1 is a uniform version for multiples, with an
arbitrary exponent loss. It does not need criticality, large prime support,
the interval offset restriction or a choice of prime factors.

H2 only concerns δ ≤ 1/3 and obstructions with at least n^(3δ-ε) divisors.
A positive saving ε depending on δ suffices. For δ > 1/3 the asserted
lower bound exceeds n, precluding even a single obstruction.
-/

namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Filter Finset

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    let q := ⌊(n:ℝ)^δ⌋₊
    ∀ (r : ℕ) (V : Finset ℕ), V.Nonempty →
      (∀ d ∈ V, 1 ≤ d ∧ d ≤ n) →
      ((Icc (r+1) (r+n*q)).filter (fun y => ∃ d ∈ V, d ∣ y)).card ≤ V.card →
      (n:ℝ)^(3*δ-ε) ≤ V.card

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1/3 → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
    let q := ⌊(n:ℝ)^δ⌋₊
    let b := q/2
    let c := q/4
    ∀ r : ℕ, n^2 < r → r < (Icc 1 n).lcm id →
      let I := Icc (r+1) (r+n*q)
      let N := fun W : Finset ℕ => I.filter fun y => ∃ d ∈ W, d ∣ y
      ∀ V : Finset ℕ,
        (∀ d ∈ V, 1 ≤ d ∧ d ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ Nat.sqrt n < p) →
        (∃ y ∈ I, q < (V.filter (· ∣ y)).card) →
        (∀ C ⊆ I, C.card ≤ ⌊(n:ℝ)^(δ/4)⌋₊ → ∃ d ∈ V, ∀ x ∈ C, ¬ d ∣ x) →
        b*(4*b+1) < V.card →
        (n:ℝ)^(3*δ-ε) ≤ V.card →
        (N V).card + 1 = V.card →
        (∀ W ⊂ V, W.card ≤ (N W).card) →
        (∀ d ∈ V, N (V.erase d) = N V) →
        ∀ f : ℕ → ℕ,
          (∀ d ∈ V, (f d).Prime ∧ Nat.sqrt n < f d ∧ f d ∣ d) →
          (∀ p ∈ V.image f, (V.filter (fun d => f d = p)).card ≤ c*(4*c+1)) →
          2*(V.card+1) ≤ q*(V.image f).card*((V.image f).card-1) → False

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hc hsmall δ hd hu
  by_cases h : δ ≤ 1/3
  · obtain ⟨ε,he,hs⟩ := hsmall δ hd h
    filter_upwards [hc δ hd hu ε he, hs] with n hn hm
    intro q b c r hr hr' I N V hv hq ht hb hnV
    have hne : V.Nonempty := card_pos.mp (by omega)
    exact hm r hr hr' V hv hq ht hb (hn r V hne
      (fun d hd' => ⟨(hv d hd').1,(hv d hd').2.1⟩) (by change (N V).card ≤ V.card; omega)) hnV
  · let ε := (3*δ-1)/2
    have he : 0 < ε := by unfold ε; linarith
    filter_upwards [hc δ hd hu ε he, eventually_gt_atTop 1] with n hn h1
    intro q b c r _ _ I N V hv _ _ hb hnV
    have hne : V.Nonempty := card_pos.mp (by omega)
    have hV : V ⊆ Icc 1 n := fun d a => mem_Icc.mpr ⟨(hv d a).1,(hv d a).2.1⟩
    have hcard : V.card ≤ n := by simpa using card_le_card hV
    have hl := hn r V hne (fun d a => mem_Icc.mp (hV a)) (by change (N V).card ≤ V.card; omega)
    have ht : (n:ℝ) < (n:ℝ)^(3*δ-ε) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < n by exact_mod_cast h1)
        (show 1 < 3*δ-ε by unfold ε; linarith)
    exact False.elim (ht.not_ge (hl.trans (by exact_mod_cast hcard)))

end OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
