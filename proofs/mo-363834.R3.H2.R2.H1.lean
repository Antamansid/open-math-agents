import OMAReductions.R_mo_363834_R3_H2_R2
import Mathlib

/-! Arrange repeated translates column by column. The quotient sum
recovers the row edge. Inside that edge the ordinary columns give
doubles, and at the seam they give adjacent sums in the fiber. -/
namespace CircularGrid

theorem advance {m n : ℕ} (c : Fin m) (b : Fin n) :
    finRotate (m*n) (finProdFinEquiv (c,b)) =
      finProdFinEquiv ((if b.val+1<n then c else finRotate m c),finRotate n b) := by
  apply Fin.ext
  rw [CircularSums.rotate_value,finProdFinEquiv_apply_val,finProdFinEquiv_apply_val]
  dsimp only
  by_cases hb : b.val+1 < n
  · have step := Nat.mul_le_mul_left n (show c.val+1 ≤ m from c.isLt)
    rw [mul_add,mul_one,mul_comm n m] at step
    rw [if_pos hb,CircularSums.rotate_value,if_pos hb,if_pos (by omega)]
    omega
  · have last : b.val+1=n := by omega
    rw [if_neg hb,CircularSums.rotate_value,if_neg hb,CircularSums.rotate_value]
    by_cases hc : c.val+1 < m
    · have step := Nat.mul_lt_mul_of_pos_left hc (show 0<n by omega)
      rw [mul_add,mul_one,mul_comm n m] at step
      rw [if_pos hc,if_pos (by omega),mul_add,mul_one]
      omega
    · have lastc : m=c.val+1 := by omega
      have prod : m*n=n*c.val+n := by
        rw [mul_comm m n]
        simpa only [mul_add,mul_one] using congrArg (n*·) lastc
      rw [if_neg hc,if_neg (by omega),mul_zero,add_zero]

theorem assemble {G Q : Type} [AddCommGroup G] [Fintype G] [AddCommGroup Q]
    (odd : Odd (Fintype.card G)) (A : Finset G) (π : G →+ Q)
    (B : Finset Q) (C : Finset G) (r : B → G) (e : B × C ≃ A)
    (hr : ∀ b, π (r b) = b.val) (hz : ∀ c ∈ C, π c = 0)
    (he : ∀ b c, (e (b,c) : G) = r b + c.val)
    (p : Fin B.card ≃ B) (q : Fin C.card ≃ C)
    (hp : Function.Injective (fun i => (p i : Q)+(p (finRotate _ i) : Q)))
    (hq : Function.Injective (fun j => (q j : G)+(q (finRotate _ j) : G))) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G)+(f (finRotate _ i) : G)) := by
  let t : Fin (C.card*B.card) ≃ A := finProdFinEquiv.symm.trans
    ((Equiv.prodComm _ _).trans ((Equiv.prodCongr p q).trans e))
  have point (c : Fin C.card) (b : Fin B.card) :
      (t (finProdFinEquiv (c,b)) : G) = r (p b) + (q c : G) := by
    simp only [t,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact he _ _
  have ok : Function.Injective (fun i => (t i : G)+(t (finRotate _ i) : G)) := by
    intro i j h
    obtain ⟨⟨c,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨d,a⟩,rfl⟩ := finProdFinEquiv.surjective j
    dsimp only at h
    rw [advance,advance,point,point,point,point] at h
    have eq : b=a := by
      have u := congrArg π h
      simp only [map_add,hr,hz _ (Subtype.property _),add_zero] at u
      exact hp u
    subst a
    have eqc : c=d := by
      by_cases last : b.val+1 < B.card
      · rw [if_pos last,if_pos last] at h
        apply q.injective
        apply Subtype.ext
        apply CircularSums.double_injective odd
        simp only [two_smul]
        linear_combination (norm := abel) h
      · rw [if_neg last,if_neg last] at h
        apply hq
        dsimp only
        linear_combination (norm := abel) h
    rw [eqc]
  have size : A.card = C.card*B.card := by
    simpa using (Fintype.card_congr t).symm
  refine ⟨(finCongr size).trans t,?_⟩
  intro i j h
  apply (finCongr size).injective
  apply ok
  simpa only [Equiv.trans_apply,CircularSums.rotate_transport size] using h

end CircularGrid

theorem OMA.solution : OMA.R_mo_363834_R3_H2_R2.H1 := by
  rintro G _ _ odd A Q _ π B C r e hr hz he ⟨p,hp⟩ ⟨q,hq⟩
  exact CircularGrid.assemble odd A π B C r e hr hz he p q hp hq

