import OMAReductions.R_Erdos409_erdos_409_parts_ii_R1
import Mathlib

/-!
Compress every run of prime powers between two odd numbers with at
least two distinct prime factors. H1 bounds a skipped run by log₃ x
using descent of prime-power exponents. H2 bounds the next retained
node by (2x²)!. H3 lifts a serial set of forward-orbit ancestors.
Only H4 asks for arbitrarily many retained steps from one fixed point.
-/
namespace OMA.R_Erdos409_erdos_409_parts_ii_R1_H2_R2
open scoped Nat
open Finset

def H1 : Prop :=
  ∀ (b : ℕ → ℕ) (l : ℕ), 1 < b 0 →
    (∀ i < l, Odd (b (i+1)) ∧ b i < b (i+1) ∧ φ (b (i+1))+1 = b i) →
    (∀ i < l, IsPrimePow (b (i+1))) → 3^l ≤ b 0

def H2 : Prop :=
  (∀ y : ℕ, 0 < y → y ∣ Nat.factorial (2*φ y)) ∧
  ∀ (b : ℕ → ℕ) (l : ℕ),
    (∀ i < l, Odd (b (i+1)) ∧ b i < b (i+1) ∧ φ (b (i+1))+1 = b i) →
    (∀ i < l, IsPrimePow (b (i+1))) → b l ≤ 3^l*b 0

def H3 : Prop :=
  ∀ S : Set ℕ, S.Nonempty →
    (∀ x ∈ S, 2 < x ∧ ∃ y ∈ S, x < y ∧ ∃ j : ℕ, (φ · + 1)^[j] y = x) →
    ∃ a : ℕ → ℕ, (a 0).Prime ∧ ∀ k, a k < a (k+1) ∧ φ (a (k+1))+1 = a k

def H4 : Prop :=
  let edge := fun x y : ℕ => ∃ (b : ℕ → ℕ) (l : ℕ), b 0 = x ∧ b (l+1) = y ∧
      (∀ i ≤ l, Odd (b (i+1)) ∧ b i < b (i+1) ∧ φ (b (i+1))+1 = b i) ∧
      (∀ i < l, IsPrimePow (b (i+1)))
  let good := fun x : ℕ => 2 < x ∧ Odd x ∧ ¬ IsPrimePow x
  let alive : ℕ → ℕ → Prop := Nat.rec (motive := fun _ => ℕ → Prop) good
    (fun _ prev x => good x ∧ ∃ y, edge x y ∧ prev y)
  ∃ x : ℕ, ∀ d : ℕ, alive d x

private theorem choose_all (A : ℕ → ℕ → Prop) (B : ℕ)
    (h : ∀ n : ℕ, ∃ y ≤ B, ∀ d ≤ n, A d y) :
    ∃ y, ∀ d, A d y := by
  classical
  by_contra! hbad
  choose t ht using hbad
  obtain ⟨y,hy,hgood⟩ := h (∑ i ∈ range (B+1),t i)
  exact ht y (hgood (t y) (single_le_sum (f := t) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega))))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos409_erdos_409_parts_ii_R1.H2 := by
  rintro runs ⟨fact,cap⟩ liftS ⟨root,hr⟩
  let edge := fun x y : ℕ => ∃ (b : ℕ → ℕ) (l : ℕ), b 0 = x ∧ b (l+1) = y ∧
      (∀ i ≤ l, Odd (b (i+1)) ∧ b i < b (i+1) ∧ φ (b (i+1))+1 = b i) ∧
      (∀ i < l, IsPrimePow (b (i+1)))
  let good := fun x : ℕ => 2 < x ∧ Odd x ∧ ¬ IsPrimePow x
  let alive : ℕ → ℕ → Prop := Nat.rec (motive := fun _ => ℕ → Prop) good
    (fun _ prev x => good x ∧ ∃ y, edge x y ∧ prev y)
  have down (d x : ℕ) (h : alive (d+1) x) : alive d x := by
    induction d generalizing x with
    | zero => exact h.1
    | succ d ih =>
      obtain ⟨hg,y,hxy,hy⟩ := h
      exact ⟨hg,y,hxy,ih y hy⟩
  let S := {x : ℕ | ∀ d : ℕ, alive d x}
  have step (x : ℕ) (hx : x ∈ S) :
      2 < x ∧ ∃ y ∈ S, x < y ∧ ∃ j : ℕ, (φ · + 1)^[j] y = x := by
    have hg : good x := hx 0
    have hl := hg.1
    have finite (n : ℕ) : ∃ y ≤ Nat.factorial (2*(x*x)), ∀ d ≤ n, edge x y ∧ alive d y := by
      obtain ⟨_,y,he,ha⟩ := hx (n+1)
      refine ⟨y,?_,?_⟩
      · obtain ⟨b,l,hb,hy,ht,hpow⟩ := he
        have hpre := fun i (h : i < l) => ht i h.le
        have hrun := runs b l (by omega) hpre hpow
        have hcap := (cap b l hpre hpow).trans (Nat.mul_le_mul_right _ hrun)
        have hlast := ht l le_rfl
        have hpos : 0 < y := by have := hlast.2.1; omega
        have hphi : φ y ≤ x*x := by
          rw [hb] at hcap
          rw [hy] at hlast
          have := hlast.2.2
          omega
        exact (Nat.le_of_dvd (Nat.factorial_pos _) (fact y hpos)).trans
          (Nat.factorial_le (Nat.mul_le_mul_left 2 hphi))
      · intro d hd
        exact ⟨he,Nat.decreasingInduction (motive := fun i _ => alive i y)
          (fun i _ h => down i y h) ha hd⟩
    obtain ⟨y,hall⟩ := choose_all (fun d y => edge x y ∧ alive d y) _ finite
    obtain ⟨b,l,hx0,hy,ht,_⟩ := (hall 0).1
    have path (i : ℕ) (hi : i ≤ l+1) : x ≤ b i ∧ (φ · + 1)^[i] (b i) = x := by
      induction i with
      | zero => simp [hx0]
      | succ i ih =>
        obtain ⟨hl',he⟩ := ih (by omega)
        obtain ⟨_,hlt,htot⟩ := ht i (by omega)
        exact ⟨hl'.trans hlt.le,by rw [Function.iterate_succ_apply,htot,he]⟩
    have hlt := (path l (by omega)).1.trans_lt (ht l le_rfl).2.1
    exact ⟨hl,y,fun d => (hall d).2,hy ▸ hlt,l+1,hy ▸ (path _ le_rfl).2⟩
  obtain ⟨a,hp,hstep⟩ := liftS S ⟨root,hr⟩ step
  exact ⟨a,hp,(hstep 0).1,fun k => (hstep k).2⟩

end OMA.R_Erdos409_erdos_409_parts_ii_R1_H2_R2
