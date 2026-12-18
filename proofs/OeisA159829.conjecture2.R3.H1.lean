import OMAReductions.R_OeisA159829_conjecture2_R3

/-! Counting proper powers with high exponent in Krug's shifted sums.

At each fixed n, the second input is determined by the base and exponent.
An exponent above twice the degree forces the base into a square-root
interval. The exponent itself is at most the binary logarithmic height. -/

open Finset
open OMA.R_OeisA159829_conjecture2_R3
open scoped Classical

theorem OMA.solution : OMA.R_OeisA159829_conjecture2_R3.H1 := by
  intro k hk j n hn
  let s := (Icc 1 (2^(2*j) : ℕ)).filter (fun m => ∃ a e : ℕ, 2 ≤ a ∧ 2*k < e ∧
        a^e = n^k + m^k + 1)
  have pick : ∀ m ∈ s, ∃ a e : ℕ, 2 ≤ a ∧ 2*k < e ∧ a^e = n^k + m^k + 1 :=
    fun m h => (mem_filter.mp h).2
  choose! a e hw using pick
  let pairs := Icc 1 (2^(j+1) : ℕ) ×ˢ Icc 1 ((2*j+2)*k)
  have hc : s.card ≤ pairs.card := by
    apply Finset.card_le_card_of_injOn (fun m => (a m,e m))
    · intro m hm
      obtain ⟨hl,he,hv⟩ := hw m hm
      have hub : (a m)^(e m) ≤ 2^((2*j+2)*k) := by
        rw [hv]
        exact height hk hn (mem_Icc.mp (mem_filter.mp hm).1).2
      have he' : e m ≤ (2*j+2)*k :=
        (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
          ((Nat.pow_le_pow_left hl _).trans hub)
      have ha : a m ≤ 2^(j+1) := by
        apply (Nat.pow_le_pow_iff_left (by omega : 2*k ≠ 0)).mp
        rw [← pow_mul,show (j+1)*(2*k)=(2*j+2)*k by ring]
        exact (Nat.pow_le_pow_right (by omega) he.le).trans hub
      change (a m, e m) ∈ pairs
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.le_trans (by decide : 1 ≤ 2) hl,ha⟩,
        mem_Icc.mpr ⟨Nat.le_trans (by omega : 1 ≤ 2*k) he.le,he'⟩⟩
    · intro m hm r hr equ
      have h₁ := (hw m hm).2.2
      have h₂ := (hw r hr).2.2
      obtain ⟨ha, he⟩ := Prod.mk.inj equ
      rw [ha,he,h₂] at h₁
      apply Nat.pow_left_injective (by omega : k ≠ 0)
      exact (Nat.add_left_cancel (Nat.add_right_cancel h₁)).symm
  have count : pairs.card = 4*k*(j+1)*2^j := by
    simp only [pairs,card_product,Nat.card_Icc,Nat.add_sub_cancel,pow_succ]
    ring
  exact hc.trans_eq count
