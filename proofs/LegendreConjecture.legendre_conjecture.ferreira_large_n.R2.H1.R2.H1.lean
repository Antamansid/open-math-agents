import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2_H1_R2
import Mathlib

/-! Disjoint groups of short intervals detecting deficient mass between squares. -/
namespace SquareWindows
open Filter Finset ArithmeticFunction

def deficit (w : ℕ → ℝ) (x h : ℕ) : ℝ :=
  (max 0 ((h:ℝ) - ∑ m ∈ Ioc x (x+h), w m))^4

def starts (H n : ℕ) := Ico (n^2) (n^2+2*H)

theorem one {w : ℕ → ℝ} (pos : ∀ i, 0 ≤ w i) {H n : ℕ}
    (lo : 2*H ≤ n) (bad : (∑ m ∈ Ioo (n^2) ((n+1)^2), w m) ≤ (H:ℝ)/2) :
    (H:ℝ)^6/8 ≤ ∑ x ∈ starts H n, ∑ h ∈ Ico H (2*H), deficit w x h := by
  have bound (x) (hx : x ∈ starts H n) (h) (hh : h ∈ Ico H (2*H)) :
      ((H:ℝ)/2)^4 ≤ deficit w x h := by
    obtain ⟨hx1,hx2⟩ := mem_Ico.mp hx
    obtain ⟨hh1,hh2⟩ := mem_Ico.mp hh
    have sub : Ioc x (x+h) ⊆ Ioo (n^2) ((n+1)^2) := by
      intro m hm
      obtain ⟨l,r⟩ := mem_Ioc.mp hm
      apply mem_Ioo.mpr
      exact ⟨lt_of_le_of_lt hx1 l,by nlinarith⟩
    have small := (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => pos i)).trans bad
    have hh' : (H:ℝ) ≤ h := by exact_mod_cast hh1
    unfold deficit
    exact pow_le_pow_left₀ (by positivity) (le_max_of_le_right (by linarith)) _
  calc
    _ = ∑ _x ∈ starts H n, ∑ _h ∈ Ico H (2*H), ((H:ℝ)/2)^4 := by
      simp only [starts,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left,
        show 2*H-H=H by omega]
      push_cast
      ring
    _ ≤ _ := sum_le_sum fun x hx => sum_le_sum (bound x hx)

theorem many (w : ℕ → ℝ) (pos : ∀ i, 0 ≤ w i) (H : ℕ) (s : Finset ℕ)
    (bounds : ∀ n ∈ s, 2*H ≤ n ∧ n < 4*H)
    (bad : ∀ n ∈ s, (∑ m ∈ Ioo (n^2) ((n+1)^2), w m) ≤ (H:ℝ)/2) :
    (s.card:ℝ) * ((H:ℝ)^6/8) ≤
      ∑ x ∈ Ico (4*H^2) (16*H^2), ∑ h ∈ Ico H (2*H), deficit w x h := by
  have sep (a b : ℕ) (ha : a ∈ s) (hab : a < b) : a^2 + 2*H ≤ b^2 := by
    have l := (bounds a ha).1
    have u : (a+1)^2 ≤ b^2 := Nat.pow_le_pow_left hab 2
    nlinarith
  have pair : (s : Set ℕ).PairwiseDisjoint (starts H) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro x xa xb
    obtain ⟨la,ra⟩ := mem_Ico.mp xa
    obtain ⟨lb,rb⟩ := mem_Ico.mp xb
    rcases lt_or_gt_of_ne ne with u | u
    · exact (not_lt_of_ge ((sep a b ha u).trans lb)) ra
    · exact (not_lt_of_ge ((sep b a hb u).trans la)) rb
  have sub : s.biUnion (starts H) ⊆ Ico (4*H^2) (16*H^2) := by
    intro x hx
    obtain ⟨n,hn,hx⟩ := mem_biUnion.mp hx
    obtain ⟨l,r⟩ := mem_Ico.mp hx
    obtain ⟨lo,hi⟩ := bounds n hn
    have L := Nat.pow_le_pow_left lo 2
    have U := Nat.pow_le_pow_left (show n+1 ≤ 4*H from hi) 2
    exact mem_Ico.mpr ⟨by nlinarith,by nlinarith⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (fun x _ _ => sum_nonneg fun h _ => by unfold deficit; positivity))
  rw [sum_biUnion pair,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun n hn => one pos (bounds n hn).1 (bad n hn)

theorem price (j : ℕ) (hj : 10 ≤ j) :
    6 * (j+2)^2 < 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    nlinarith

theorem cutoff {j n : ℕ} (hj : 10 ≤ j) (hn : n < 4*2^j) :
    (Nat.log 2 ((n+1)^2) : ℝ) * Real.log (((n+1)^2 : ℕ) : ℝ) ≤
      ((2^j : ℕ):ℝ)/2 := by
  have sm : (n+1)^2 ≤ 2^((j+2)*2) := by
    rw [pow_mul,pow_add]
    apply Nat.pow_le_pow_left
    simpa [mul_comm] using (show n+1 ≤ 4*2^j from hn)
  have disc := Nat.log_mono_right (b := 2) sm
  rw [Nat.log_pow (by decide)] at disc
  have D : (Nat.log 2 ((n+1)^2) : ℝ) ≤ (((j+2)*2:ℕ):ℝ) := by exact_mod_cast disc
  have C : Real.log (((n+1)^2 : ℕ) : ℝ) ≤ (((j+2)*2:ℕ):ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast sm)
  have L : 0 ≤ Real.log (((n+1)^2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 0 < (n+1)^2 by positivity))
  have U := mul_le_mul D C L (by positivity)
  have A : 6 * ((j:ℝ)+2)^2 < ((2^j:ℕ):ℝ) := by exact_mod_cast price j hj
  apply U.trans
  have B : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
  push_cast at A ⊢
  nlinarith [mul_le_mul_of_nonneg_left B (sq_nonneg ((j:ℝ)+2))]

theorem count : ∀ j : ℕ, 10 ≤ j →
    let H : ℕ := 2^j
    ∀ s : Finset ℕ, (∀ n ∈ s, 2*H ≤ n ∧ n < 4*H) →
      (∀ n ∈ s, (∑ m ∈ Ioo (n^2) ((n+1)^2), vonMangoldt m) ≤
        (Nat.log 2 ((n+1)^2) : ℝ) * Real.log (((n+1)^2 : ℕ) : ℝ)) →
      (s.card:ℝ) * ((H:ℝ)^6/8) ≤
      ∑ x ∈ Ico (4*H^2) (16*H^2), ∑ h ∈ Ico H (2*H),
      (max 0 ((h:ℝ) - ∑ m ∈ Ioc x (x+h), vonMangoldt m))^4 := by
  intro j hj H s bounds bad
  exact many vonMangoldt (fun _ => vonMangoldt_nonneg) H s bounds
    (fun n hn => (bad n hn).trans (cutoff hj (bounds n hn).2))

end SquareWindows

theorem OMA.solution : OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R2_H1_R2.H1 := by
  exact SquareWindows.count

