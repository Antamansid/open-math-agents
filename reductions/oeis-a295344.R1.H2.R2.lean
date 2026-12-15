import OMAReductions.R_oeis_a295344_R1
import Mathlib

/-!
Test whether the center with both coordinates half-integral is extremal.
After translation and doubling, a competitor has offsets a,b in [-1,1].
Only points in an annulus can change status. It suffices that infinitely
often every such offset loses at least as many sites as it gains.
-/
namespace OMA.R_oeis_a295344_R1_H2_R2
open Finset
open scoped Classical

def H1 : Prop := ∀ n : ℕ, 0 < n →
    let B := (Icc (0:ℤ) (2*(n:ℤ))).product (Icc (0:ℤ) (2*(n:ℤ)))
    let X : ℤ → ℤ := fun i => 2*i-(2*(n:ℤ)-1)
    let D : ℤ × ℤ → ℤ := fun p => (X p.1)^2 + (X p.2)^2 - (2*(n:ℤ))^2
    4 ∣ (B.filter (fun p => D p ≤ 0)).card

def H2 : Prop := ∀ n : ℕ, ∀ s : Finset (ℤ × ℤ),
    (∀ t ⊆ s, t.card ≤ 3 → ∃ w : ℝ × ℝ, ∀ p ∈ t,
      ((p.1:ℝ)-w.1)^2+((p.2:ℝ)-w.2)^2 ≤ (n:ℝ)^2) →
    let B := (Icc (0:ℤ) (2*(n:ℤ))).product (Icc (0:ℤ) (2*(n:ℤ)))
    let X : ℤ → ℤ := fun i => 2*i-(2*(n:ℤ)-1)
    let D : ℤ × ℤ → ℤ := fun p => (X p.1)^2 + (X p.2)^2 - (2*(n:ℤ))^2
    let shift := fun (a b : ℝ) (p : ℤ × ℤ) =>
      (D p:ℝ) ≤ 2*(a*(X p.1:ℝ)+b*(X p.2:ℝ))-a^2-b^2
    ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ s.card ≤ (B.filter (shift a b)).card

def H3 : Prop := ∀ n : ℕ,
    let B := (Icc (0:ℤ) (2*(n:ℤ))).product (Icc (0:ℤ) (2*(n:ℤ)))
    let X : ℤ → ℤ := fun i => 2*i-(2*(n:ℤ)-1)
    let D : ℤ × ℤ → ℤ := fun p => (X p.1)^2 + (X p.2)^2 - (2*(n:ℤ))^2
    let shift := fun (a b : ℝ) (p : ℤ × ℤ) =>
      (D p:ℝ) ≤ 2*(a*(X p.1:ℝ)+b*(X p.2:ℝ))-a^2-b^2
    let ann := B.filter (fun p => |D p| ≤ 8*(n:ℤ)+6)
    let gain := fun a b => ann.filter (fun p => 0 < D p ∧ shift a b p)
    let loss := fun a b => ann.filter (fun p => D p ≤ 0 ∧ ¬ shift a b p)
    ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 →
      (B.filter (shift a b)).card + (loss a b).card =
      (B.filter (fun p => D p ≤ 0)).card + (gain a b).card

def H4 : Prop := Set.Infinite {n : ℕ |
    let B := (Icc (0:ℤ) (2*(n:ℤ))).product (Icc (0:ℤ) (2*(n:ℤ)))
    let X : ℤ → ℤ := fun i => 2*i-(2*(n:ℤ)-1)
    let D : ℤ × ℤ → ℤ := fun p => (X p.1)^2 + (X p.2)^2 - (2*(n:ℤ))^2
    let shift := fun (a b : ℝ) (p : ℤ × ℤ) =>
      (D p:ℝ) ≤ 2*(a*(X p.1:ℝ)+b*(X p.2:ℝ))-a^2-b^2
    let ann := B.filter (fun p => |D p| ≤ 8*(n:ℤ)+6)
    let gain := fun a b => ann.filter (fun p => 0 < D p ∧ shift a b p)
    let loss := fun a b => ann.filter (fun p => D p ≤ 0 ∧ ¬ shift a b p)
    ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → (gain a b).card ≤ (loss a b).card}

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a295344_R1.H2 := by
  intro four normalize compare often
  apply (often.sdiff (Set.finite_singleton 0)).mono
  intro n hn
  obtain ⟨hit,nz⟩ := hn
  have pos : 0 < n := Nat.pos_of_ne_zero nz
  let B := (Icc (0:ℤ) (2*(n:ℤ))).product (Icc (0:ℤ) (2*(n:ℤ)))
  let X : ℤ → ℤ := fun i => 2*i-(2*(n:ℤ)-1)
  let D : ℤ × ℤ → ℤ := fun p => (X p.1)^2 + (X p.2)^2 - (2*(n:ℤ))^2
  let shift := fun (a b : ℝ) (p : ℤ × ℤ) =>
    (D p:ℝ) ≤ 2*(a*(X p.1:ℝ)+b*(X p.2:ℝ))-a^2-b^2
  let ann := B.filter (fun p => |D p| ≤ 8*(n:ℤ)+6)
  let gain := fun a b => ann.filter (fun p => 0 < D p ∧ shift a b p)
  let loss := fun a b => ann.filter (fun p => D p ≤ 0 ∧ ¬ shift a b p)
  let S := B.filter (fun p => D p ≤ 0)
  let A (t : Finset (ℤ × ℤ)) : Prop := ∃ d : ℕ, 1 ≤ d ∧ d ≤ 16*n^2+2 ∧
      ∃ u v : ℕ, u ≤ 2*n*d ∧ v ≤ 2*n*d ∧ ∀ p ∈ t,
        ((d:ℤ)*p.1-u)^2 + ((d:ℤ)*p.2-v)^2 ≤ ((n:ℤ)*d)^2
  let F := B.powerset.filter (fun s => ∀ t ∈ s.powerset, t.card ≤ 3 → A t)
  change 4 ∣ F.sup card
  have low : S.card ≤ F.sup card := by
    apply le_sup (f := card)
    refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),?_⟩
    intro t ht _
    refine ⟨2,by decide,by omega,2*n-1,2*n-1,by omega,by omega,?_⟩
    intro p hp
    have H := (mem_filter.mp ((mem_powerset.mp ht) hp : p ∈ S)).2
    change D p ≤ 0 at H
    unfold D X at H
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    push_cast
    nlinarith
  have up : F.sup card ≤ S.card := by
    apply Finset.sup_le
    intro s hs
    have cert := (mem_filter.mp hs).2
    have real (t) (ht : t ⊆ s) (h : t.card ≤ 3) : ∃ w : ℝ × ℝ, ∀ p ∈ t,
        ((p.1:ℝ)-w.1)^2+((p.2:ℝ)-w.2)^2 ≤ (n:ℝ)^2 := by
      obtain ⟨d,hd,_,u,v,_,_,hp⟩ := cert t (mem_powerset.mpr ht) h
      refine ⟨((u:ℝ)/d,(v:ℝ)/d),fun p hin => ?_⟩
      have hh := hp p hin
      have hr : ((d:ℝ)*p.1-u)^2 + ((d:ℝ)*p.2-v)^2 ≤ ((n:ℝ)*d)^2 := by
        exact_mod_cast hh
      have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      change ((p.1:ℝ)-u/d)^2 + ((p.2:ℝ)-v/d)^2 ≤ (n:ℝ)^2
      field_simp
      nlinarith only [hr]
    obtain ⟨a,b,ha,hb,c⟩ := normalize n s real
    change s.card ≤ (B.filter (shift a b)).card at c
    have eq : (B.filter (shift a b)).card + (loss a b).card =
        S.card + (gain a b).card := compare n a b ha hb
    have le : (gain a b).card ≤ (loss a b).card := hit a b ha hb
    omega
  rw [le_antisymm up low]
  exact four n pos

end OMA.R_oeis_a295344_R1_H2_R2
