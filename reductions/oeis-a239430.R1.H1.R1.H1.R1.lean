import OMAReductions.R_oeis_a239430_R1_H1_R1
import Mathlib

/-! A239430. The finite assertion is stronger than the even step.
For the infinite tail it suffices to find a nonconstant interval
above the midpoint whose endpoint counts bracket a prime and whose
reflected counts are all the same square. The dyadic prime count
moves by at most one per step, so the prime cannot be skipped. -/

namespace OMA.R_oeis_a239430_R1_H1_R1_H1_R1
open OMA.S_oeis_a239430


theorem adjacent (n : ℕ) (hn : 0 < n) :
    intervalCount (n+1) ≤ intervalCount n+1 ∧ intervalCount n ≤ intervalCount (n+1)+1 := by
  have e : ¬ (2*n+2).Prime := by
    intro p
    have d : 2∣2*n+2 := ⟨n+1,by omega⟩
    have := (Nat.dvd_prime p).mp d
    omega
  unfold intervalCount Nat.primeCounting Nat.primeCounting'
  rw [show 2*(n+1)+1=2*n+2+1 by omega,Nat.count_succ Nat.Prime (2*n+2),
    if_neg e,show 2*n+2=2*n+1+1 by omega,Nat.count_succ Nat.Prime (2*n+1),
    Nat.count_succ Nat.Prime (n+1)]
  split_ifs <;> omega

theorem crossing {i j p : ℕ} (a : 0 < i) (le : i ≤ j)
    (low : min (intervalCount i) (intervalCount j) ≤ p)
    (high : p ≤ max (intervalCount i) (intervalCount j)) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ intervalCount k=p := by
  induction j,le using Nat.le_induction with
  | base => exact ⟨i,le_rfl,le_rfl,by omega⟩
  | succ j l ih =>
    by_cases e : intervalCount (j+1)=p
    · exact ⟨j+1,by omega,le_rfl,e⟩
    have d := adjacent j (by omega)
    obtain ⟨k,b,c,f⟩ := ih (by omega) (by omega)
    exact ⟨k,b,by omega,f⟩

def H1 : Prop :=
  ∀ n : ℕ, 21 ≤ n → n ≤ 262144 →
    ∃ u v : ℕ, u < v ∧
      (0 < u ∧ u < n ∧ (intervalCount u).Prime ∧ IsSquare (intervalCount (n-u))) ∧
      (0 < v ∧ v < n ∧ (intervalCount v).Prime ∧ IsSquare (intervalCount (n-v)))

def H2 : Prop :=
  ∀ n : ℕ, 262144 < n → Even n → ∃ i j p s : ℕ,
    n < 2*i ∧ i < j ∧ j < n ∧ p.Prime ∧ intervalCount i ≠ intervalCount j ∧
    min (intervalCount i) (intervalCount j) ≤ p ∧ p ≤ max (intervalCount i) (intervalCount j) ∧
    ∀ x : ℕ, i ≤ x → x ≤ j → intervalCount (n-x)=s*s

theorem main : H1 → H2 → OMA.R_oeis_a239430_R1_H1_R1.H1 := by
  intro small tail n hn even no
  have below (k : ℕ)
      (g : 0 < k ∧ k < n ∧ (intervalCount k).Prime ∧ IsSquare (intervalCount (n-k))) :
      2*k < n := by
    have ne : n≠2*k := by
      intro e
      have h := g.2.2.2
      rw [show n-k=k by omega] at h
      exact (Nat.prime_iff.mp g.2.2.1).not_isSquare h
    exact lt_of_not_ge (fun le => no k ⟨by omega,g⟩)
  by_cases le : n ≤ 262144
  · obtain ⟨u,v,uv,hu,hv⟩ := small n (by omega) le
    exact ⟨u,v,uv,⟨below u hu,hu⟩,⟨below v hv,hv⟩⟩
  obtain ⟨i,j,p,s,hi,hij,hj,hp,_,a,b,c⟩ := tail n (by omega) even
  obtain ⟨k,l,r,e⟩ := crossing (by omega : 0 < i) hij.le a b
  exact False.elim (no k ⟨by omega,by omega,by omega,e.symm ▸ hp,⟨s,c k l r⟩⟩)

end OMA.R_oeis_a239430_R1_H1_R1_H1_R1

