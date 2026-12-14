import OMAReductions.R_Erdos409_erdos_409_parts_ii_R1_H2_R2
import Mathlib
/-! Local descent and reconstruction for the compressed inverse tree. -/
open scoped Nat

theorem OMA.solution : OMA.R_Erdos409_erdos_409_parts_ii_R1_H2_R2.H3 := by
  classical
  intro S hs serial
  let f : ℕ → ℕ := fun t => φ t + 1
  let U := {x : ℕ | 1 < x ∧ ∃ y ∈ S, ∃ i : ℕ, f^[i] y = x}
  have large (y : ℕ) (hy : y ∈ S) (i : ℕ) : 1 < f^[i] y := by
    induction i with
    | zero => exact lt_trans (by decide : 1 < 2) (serial y hy).1
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      change 1 < φ (f^[i] y) + 1
      have := Nat.totient_pos.mpr (by omega : 0 < f^[i] y)
      omega
  have step (x : U) : ∃ w : U, x.val < w.val ∧ f w.val = x.val := by
    obtain ⟨_,y,hy,i,hi⟩ := x.property
    have ex : ∃ z ∈ S, z ≠ x.val ∧ ∃ j : ℕ, f^[j] z = x.val := by
      by_cases he : y = x.val
      · obtain ⟨z,hz,hlt,hj⟩ := (serial y hy).2
        rw [← he]
        exact ⟨z,hz,hlt.ne',hj⟩
      exact ⟨y,hy,he,i,hi⟩
    obtain ⟨z,hz,hne,hj⟩ := ex
    have hpos : 0 < Nat.find hj := Nat.pos_of_ne_zero (by
      intro he
      have := Nat.find_spec hj
      rw [he,Function.iterate_zero_apply] at this
      exact hne this)
    let j := Nat.find hj - 1
    let w := f^[j] z
    have hw : w ∈ U := ⟨large z hz j,z,hz,j,rfl⟩
    have hstep : f w = x.val := by
      change f (f^[j] z) = _
      rw [← Function.iterate_succ_apply' f j z,show j.succ = Nat.find hj by dsimp [j]; omega]
      exact Nat.find_spec hj
    have hne' : w ≠ x.val := Nat.find_min hj (show j < Nat.find hj by dsimp [j]; omega)
    have hle := Nat.totient_lt w hw.1
    refine ⟨⟨w,hw⟩,?_,hstep⟩
    change x.val < w
    change φ w + 1 = x.val at hstep
    omega
  choose g hg using step
  obtain ⟨z,hz⟩ := hs
  obtain ⟨j,hp⟩ := Erdos409.erdos_409.variants.termination z
    (by have := (serial z hz).1; omega)
  let root : U := ⟨f^[j] z,large z hz j,z,hz,j,rfl⟩
  refine ⟨fun i => (g^[i] root).val,hp,?_⟩
  intro k
  dsimp only
  rw [Function.iterate_succ_apply' g k root]
  exact hg (g^[k] root)
