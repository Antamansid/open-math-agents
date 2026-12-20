import OMAReductions.R_OeisA229969_conjecture_3b_R3

/-! Higher powers split into a short list of exponents and a small-base rectangle. -/
open OMA.R_OeisA229969_conjecture_3b_R3 Finset
open scoped Classical

theorem OMA.solution : OMA.R_OeisA229969_conjecture_3b_R3.H2 := by
  intro x s t hx hx' ht hs
  let S := (Icc 1 (s/2)).filter (fun y => ∃ a e : ℕ, 2 ≤ a ∧ 3 ≤ e ∧
    a^e = 2*x*y*(s-y)+1)
  have pick : ∀ y ∈ S, ∃ a e : ℕ, 2 ≤ a ∧ 3 ≤ e ∧ a^e = 2*x*y*(s-y)+1 :=
    fun y hy => (mem_filter.mp hy).2
  choose! a e hw using pick
  let U := Icc 1 (2*t^2) ×ˢ Icc 3 5
  let V := Icc 1 (2*t) ×ˢ Icc 1 (9*t)
  have bound : 8*t^6 ≤ 2^(9*t) := by
    calc
      _ ≤ 8*(2^t)^6 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2)).le 6)
      _ = 2^(3+t*6) := by rw [pow_add,pow_mul]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : S.card ≤ (U ∪ V).card := by
    apply card_le_card_of_injOn (fun y => (a y,e y))
    · intro y hy
      obtain ⟨hl,he,hv⟩ := hw y hy
      have hub : (a y)^(e y) ≤ 8*t^6 :=
        hv.trans_le (cap hx' ht hs (mem_Icc.mp (mem_filter.mp hy).1).2)
      have hp : 1 ≤ a y := by omega
      change (a y,e y) ∈ U ∪ V
      rw [mem_union]
      by_cases h : e y ≤ 5
      · have ha : a y ≤ 2*t^2 := by
          apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
          rw [mul_pow,← pow_mul]
          exact (Nat.pow_le_pow_right (by omega) he).trans hub
        exact Or.inl (mem_product.mpr ⟨mem_Icc.mpr ⟨hp,ha⟩,mem_Icc.mpr ⟨he,h⟩⟩)
      · have ha : a y ≤ 2*t := by
          apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
          rw [mul_pow]
          exact (Nat.pow_le_pow_right (by omega) (by omega : 6 ≤ e y)).trans
            (hub.trans (Nat.mul_le_mul_right _ (by decide)))
        have he' : e y ≤ 9*t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
          ((Nat.pow_le_pow_left hl _).trans (hub.trans bound))
        have he1 : 1 ≤ e y := by omega
        exact Or.inr (mem_product.mpr ⟨mem_Icc.mpr ⟨hp,ha⟩,mem_Icc.mpr ⟨he1,he'⟩⟩)
    · intro y hy z hz h
      have h₁ := (hw y hy).2.2
      have h₂ := (hw z hz).2.2
      obtain ⟨ha, he⟩ := Prod.mk.inj h
      rw [ha,he,h₂] at h₁
      rcases lt_trichotomy y z with h|h|h
      · exact ((inc hx h (mem_Icc.mp (mem_filter.mp hz).1).2).ne h₁.symm).elim
      · exact h
      · exact ((inc hx h (mem_Icc.mp (mem_filter.mp hy).1).2).ne h₁).elim
  apply (hc.trans (card_union_le _ _)).trans
  simp only [U,V,card_product,Nat.card_Icc,Nat.add_sub_cancel]
  norm_num
  nlinarith
