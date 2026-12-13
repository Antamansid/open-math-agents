import OMAReductions.R_mo_363834_R3
import Mathlib

/-! Any smallest odd counterexample to Sun's circular sum conjecture is
aperiodic and cannot be assembled from translated copies of a common
fiber over a smaller quotient set. H1 threads the rows through one
another. H2 supplies the decomposition from a nonzero translation.
Only H3 retains the original ordering problem. -/
namespace OMA.R_mo_363834_R3_H2_R2

def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ (A : Finset G) (Q : Type) [AddCommGroup Q] (π : G →+ Q)
      (B : Finset Q) (C : Finset G) (r : B → G) (e : B × C ≃ A),
      (∀ b, π (r b) = b.val) → (∀ c ∈ C, π c = 0) →
      (∀ b c, (e (b,c) : G) = r b + c.val) →
      (∃ f : Fin B.card ≃ B, Function.Injective (fun i => (f i : Q) + (f (finRotate _ i) : Q))) →
      (∃ f : Fin C.card ≃ C, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))) →
      ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ (A : Finset G) (g : G), g ≠ 0 → (∀ a ∈ A, a + g ∈ A) →
      ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Fintype Q), Odd (Fintype.card Q) ∧
        ∃ (π : G →+ Q) (B : Finset Q) (C : Finset G) (r : B → G) (e : B × C ≃ A),
          3 ≤ C.card ∧ (∃ f : Fin C.card ≃ C, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))) ∧
          (∀ b, π (r b) = b.val) ∧ (∀ c ∈ C, π c = 0) ∧
          (∀ b c, (e (b,c) : G) = r b + c.val)

def H3 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
    ∀ A : Finset G, 9 ≤ A.card → Odd A.card →
      (¬ ∃ (M : ℕ) (e : Fin A.card ≃ A), Odd M ∧ A.card ≤ M ∧
        ∀ i j k l : Fin A.card, (e i : G)+(e j : G)=(e k : G)+(e l : G) →
          i.val+j.val ≡ k.val+l.val [MOD M]) →
      (∀ g : G, (∀ a ∈ A, a + g ∈ A) → g = 0) →
      (¬ ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Fintype Q), Odd (Fintype.card Q) ∧
        ∃ (π : G →+ Q) (B : Finset Q) (C : Finset G) (r : B → G) (e : B × C ≃ A),
          3 ≤ B.card ∧ 3 ≤ C.card ∧
          (∀ b, π (r b) = b.val) ∧ (∀ c ∈ C, π c = 0) ∧
          (∀ b c, (e (b,c) : G) = r b + c.val)) →
      ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_363834_R3.H2 := by
  intro lift period primitive
  suffices all : ∀ n : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) →
      ∀ A : Finset G, A.card = n → Odd A.card →
      ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) by
    intro G _ _ odd A big od no
    exact all A.card G odd A rfl od
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ odd A size od
    have pos := od.pos
    by_cases one : A.card ≤ 1
    · exact ⟨A.equivFin.symm,fun _ _ _ => (Fin.subsingleton_iff_le_one.mpr one).allEq _ _⟩
    have lo : 2 < A.card := by obtain ⟨k,hk⟩ := od; omega
    by_cases small : A.card ≤ 8
    · exact CircularSums.through_eight odd A lo small
    by_cases model : ∃ (M : ℕ) (e : Fin A.card ≃ A), Odd M ∧ A.card ≤ M ∧
        ∀ i j k l : Fin A.card, (e i : G)+(e j : G)=(e k : G)+(e l : G) →
          i.val+j.val ≡ k.val+l.val [MOD M]
    · exact CircularSums.interval_model A odd lo model
    have descend (Q : Type) [AddCommGroup Q] [Fintype Q] (oq : Odd (Fintype.card Q))
        (B : Finset Q) (C : Finset G) (e : B × C ≃ A) (hc : 3 ≤ C.card) :
        (∃ f : Fin B.card ≃ B, Function.Injective (fun i => (f i : Q) + (f (finRotate _ i) : Q))) ∧
        (3 ≤ B.card → ∃ f : Fin C.card ≃ C, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))) := by
      have prod : B.card * C.card = A.card := by
        simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_congr e
      have both := Nat.odd_mul.mp (show Odd (B.card * C.card) by rw [prod]; exact od)
      constructor
      · have lt := Nat.mul_lt_mul_of_pos_left (show 1 < C.card by omega) both.1.pos
        rw [mul_one,prod] at lt
        exact ih B.card (by omega) Q oq B rfl both.1
      · intro hb
        have lt := Nat.mul_lt_mul_of_pos_right (show 1 < B.card by omega) both.2.pos
        rw [one_mul,prod] at lt
        exact ih C.card (by omega) G odd C rfl both.2
    by_cases per : ∃ g : G, g ≠ 0 ∧ ∀ a ∈ A, a + g ∈ A
    · obtain ⟨g,ne,h⟩ := per
      obtain ⟨Q,q,t,oq,π,B,C,r,e,hc,cyc,hr,hz,he⟩ := period G odd A g ne h
      exact lift G odd A Q π B C r e hr hz he (descend Q oq B C e hc).1 cyc
    by_contra fail
    apply fail
    apply primitive G odd A (by omega) od model
    · exact fun g h => Classical.byContradiction fun ne => per ⟨g,ne,h⟩
    rintro ⟨Q,q,t,oq,π,B,C,r,e,hb,hc,hr,hz,he⟩
    obtain ⟨p,u⟩ := descend Q oq B C e hc
    exact fail (lift G odd A Q π B C r e hr hz he p (u hb))

end OMA.R_mo_363834_R3_H2_R2

