import OMAReductions.R_oeis_a126241_R2
import Mathlib

/-! Cut a shortest paradoxical orbit at an interior minimum.
A repeated preterminal value would also repeat the endpoint earlier. -/

open OMA.S_oeis_a126241 OMA.R_oeis_a126241_R2 Finset Function

namespace TerrasCut

private lemma split_count (n i l : ℕ) :
    oddSteps n (l+i) = oddSteps n i + oddSteps (T^[i] n) l := by
  induction l with
  | zero => simp [oddSteps]
  | succ l ih =>
    rw [Nat.succ_add, count, count (T^[i] n), ih, iterate_add_apply, Nat.add_assoc]

private lemma cross {n d i : ℕ} (h : IsCoefTime n d) (hi : i < d) :
    3^oddSteps (T^[i] n) (d-i) < 2^(d-i) := by
  have terminal := h.1
  have eq := split_count n i (d-i)
  rw [Nat.sub_add_cancel hi.le] at eq
  rw [eq, pow_add] at terminal
  by_contra! hle
  have b := Nat.mul_le_mul (h.2 i hi) hle
  rw [← pow_add, Nat.add_sub_of_le hi.le] at b
  exact terminal.not_ge b

private lemma distinct {n d : ℕ}
    (low : ∀ i : ℕ, 0 < i → i < d → T^[d] n < T^[i] n) :
    Set.InjOn (fun i : ℕ => T^[i] n) (Set.Iio d) := by
  have separate (i j : ℕ) (hij : i < j) (hj : j < d) (e : T^[i] n = T^[j] n) : False := by
    have shorter := low (d-j+i) (by omega) (by omega)
    rw [iterate_add_apply, e, ← iterate_add_apply, Nat.sub_add_cancel hj.le] at shorter
    exact (lt_irrefl _) shorter
  intro i hi j hj eq
  exact le_antisymm (le_of_not_gt fun h => separate j i h hi eq.symm)
    (le_of_not_gt fun h => separate i j h hj eq)

end TerrasCut

theorem OMA.solution : OMA.R_oeis_a126241_R2.H1 := by
  intro d shorter n hn first stay
  have low (i : ℕ) (ip : 0 < i) (hi : i < d) : T^[d] n < T^[i] n := by
    by_contra! hle
    obtain ⟨a,ha,least⟩ := exists_min_image (Ioo 0 d) (fun j => T^[j] n)
      ⟨i,mem_Ioo.mpr ⟨ip,hi⟩⟩
    obtain ⟨ap,ad⟩ := mem_Ioo.mp ha
    have lower := hn.trans (prior n a (first.2 a ad))
    obtain ⟨j,hj,drop⟩ := shorter (d-a) (by omega) (T^[a] n) lower (TerrasCut.cross first ad)
    rw [← iterate_add_apply] at drop
    rcases lt_or_eq_of_le (show j+a ≤ d by omega) with lt|eq
    · exact drop.not_ge (least _ (mem_Ioo.mpr ⟨by omega,lt⟩))
    · rw [eq] at drop
      exact drop.not_ge ((least i (mem_Ioo.mpr ⟨ip,hi⟩)).trans hle)
  exact ⟨low,TerrasCut.distinct low⟩
