import OMAReductions.R_oeis_a353313_R1_H2_R1_H1_R1

import Mathlib
open OMA.S_oeis_a353313
namespace TripleStep
open Filter Function
theorem recurrent (n : ℕ) (h : ¬ Tendsto (fun j : ℕ => step^[j] n) atTop atTop) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  have hn : ¬ Injective (fun j : ℕ => step^[j] n) := fun hi => h hi.nat_tendsto_atTop
  unfold Injective at hn
  push Not at hn
  obtain ⟨i,j,e,ne⟩ := hn
  obtain ⟨u,v,lt,eq⟩ : ∃ u v : ℕ, u < v ∧ step^[u] n = step^[v] n := by
    rcases ne.lt_or_gt with l|l
    · exact ⟨i,j,l,e⟩
    · exact ⟨j,i,l,e.symm⟩
  let x := step^[u] n
  let p := v-u
  have hp : 0 < p := by unfold p; omega
  have back : step^[p] x = x := by
    unfold x
    rw [← iterate_add_apply,show p+u=v by unfold p; omega,← eq]
  have div : ∃ k : ℕ, 3 ∣ step^[k] x := by
    by_contra! hdiv
    have grow : StrictMono (fun k : ℕ => step^[k] x) := by
      apply strictMono_nat_of_lt_succ
      intro k
      simp only [iterate_succ_apply']
      have h₃ := hdiv k
      rw [Nat.dvd_iff_mod_eq_zero] at h₃
      unfold step at *
      dsimp only at *
      split <;> omega
    exact (ne_of_lt (grow hp)) back.symm
  obtain ⟨k,hk⟩ := div
  refine ⟨k+u,p,hp,?_,?_⟩
  · rw [iterate_add_apply]
    exact hk
  · rw [iterate_add_apply]
    change step^[p] (step^[k] x) = step^[k] x
    rw [← iterate_add_apply,add_comm,iterate_add_apply,back]
end TripleStep

theorem OMA.solution : OMA.R_oeis_a353313_R1_H2_R1_H1_R1.H1 := TripleStep.recurrent
