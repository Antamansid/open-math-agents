import OMAReductions.R_mo_454454_R1
import Mathlib

/-! Write k=n-m. Above half transitivity we can pass to exactly 2k+1
points with k+1 transitivity at a cost of at most three positive moves.
Parity is handled before restriction, without adding inverse generators.
The remaining uniform estimate is needed only for 2m ≤ n+1. -/
namespace OMA.R_mo_454454_R1_H2_R1

open OMA.S_mo_454454

def H1 : Prop :=
  ∀ (n m : ℕ) (S : Set (Perm n)), m ≤ n → TupleTransitive m S →
    ∀ σ ∈ Subgroup.closure S, ∃ (w : List (Perm n)) (τ : Perm n),
      (∀ a ∈ w, a ∈ S) ∧ w.length ≤ 3 ∧ w.prod * τ = σ ∧
      Equiv.Perm.sign τ = 1 ∧ τ.support.card ≤ n-m+2

def H2 : Prop :=
  ∀ (n m k : ℕ) (S : Set (Perm n)), n=m+k → 3 ≤ k → 2*k+1 ≤ n →
    TupleTransitive m S → ∀ τ : Perm n, Equiv.Perm.sign τ = 1 → τ.support.card ≤ k+2 →
      ∃ (T : Set (Perm (2*k+1))) (ρ : Perm (2*k+1)),
        TupleTransitive (k+1) T ∧ ρ ∈ Subgroup.closure T ∧
        ∀ w : List (Perm (2*k+1)), (∀ b ∈ w, b ∈ T) → w.prod=ρ →
          ∃ v : List (Perm n), (∀ a ∈ v, a ∈ S) ∧ v.prod=τ ∧ v.length=w.length

def H3 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (n m : ℕ) (S : Set (Perm n)), 3 < m → m+2 < n → 2*m ≤ n+1 →
      TupleTransitive m S → ∀ σ ∈ Subgroup.closure S, ∃ w : List (Perm n),
        (∀ a ∈ w, a ∈ S) ∧ w.prod=σ ∧ w.length*m ≤ C*n

theorem main : H1 → H2 → H3 → OMA.R_mo_454454_R1.H2 := by
  rintro adjust shrink ⟨C,pos,bound⟩
  refine ⟨3+2*C,by omega,?_⟩
  intro n m S hm hn trans σ hσ
  by_cases small : 2*m ≤ n+1
  · obtain ⟨w,inS,prod,le⟩ := bound n m S hm hn small trans σ hσ
    exact ⟨w,inS,prod,le.trans (Nat.mul_le_mul_right _ (by omega))⟩
  let k := n-m
  have eq : n=m+k := by dsimp [k];omega
  obtain ⟨w,τ,inS,short,prod,sg,supp⟩ := adjust n m S (by omega) trans σ hσ
  obtain ⟨T,ρ,ht,hr,lift⟩ := shrink n m k S eq (by omega) (by omega) trans τ sg supp
  obtain ⟨u,inT,pr,le⟩ := bound (2*k+1) (k+1) T (by omega) (by omega) (by omega) ht ρ hr
  obtain ⟨v,good,pv,len⟩ := lift u inT pr
  refine ⟨w++v,?_,by rw [List.prod_append,pv,prod],?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (inS a) (good a)
  · have ul : u.length ≤ 2*C := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k+1)
      exact le.trans (by nlinarith)
    rw [List.length_append,len]
    exact Nat.mul_le_mul (by omega) (by omega)

end OMA.R_mo_454454_R1_H2_R1

