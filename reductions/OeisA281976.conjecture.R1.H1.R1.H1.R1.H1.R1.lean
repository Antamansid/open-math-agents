import OMAReductions.R_OeisA281976_conjecture_R1_H1_R1_H1_R1
import Mathlib

/-! For the 1 modulo 12 branch, compress the finite certificate by
residue classes and use six compatible offsets in the infinite tail.
The separation argument adapts the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52ba5a3269a1058fb896e91d8707e83dd76780d8/reductions/OeisA281976.conjecture.R1.H1.R1.H1.R1.lean
-/
namespace OMA.R_OeisA281976_conjecture_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 331776 < n → n ≤ 50331648 → n%12=1 →
  ∃ a t : ℕ, 6∣t*(a+t) ∧ let y := t*(a+t)/6
    a^4+y^2 ≤ n ∧ ∀ q∈(n-(a^4+y^2)).primeFactors,
      q%4=3 → Even (padicValNat q (n-(a^4+y^2)))

def H2 : Prop :=
  ∀ n : ℕ, 50331648<n → n%4=1 → n%3=1 →
  (∀ p : ℕ, p.Prime → ¬p^4∣n) →
  (∀ i : ℕ, i≤2 → ∃ q∈(n-i).primeFactors, q%4=3 ∧ ¬Even (padicValNat q (n-i))) →
  (∃ f : Fin 3 × Bool → ℕ, Function.Injective f ∧ ∀ i b,
    let q := f (i,b)
    let R := n-(6*2^(i:ℕ))^4
    (q∈R.primeFactors ∧ q%4=3 ∧ ¬Even (padicValNat q R)) ∧ 3<q ∧ ¬q∣n) →
  (∃ f : Fin 6 × Bool → ℕ, Function.Injective f ∧ ∀ i b,
    let q := f (i,b)
    let X : Fin 6 → ℕ := ![9216,20736,23040,33696,46656,116640]
    let R := n-X i
    (q∈R.primeFactors ∧ q%4=3 ∧ ¬Even (padicValNat q R)) ∧ 3<q ∧ ¬q∣n) →
  ∃ a t : ℕ, 6∣t*(a+t) ∧ let y := t*(a+t)/6
    a^4+y^2 ≤ n ∧ ∀ q∈(n-(a^4+y^2)).primeFactors,
      q%4=3 → Even (padicValNat q (n-(a^4+y^2)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 15000 in
theorem main : H1 → H2 → OMA.R_OeisA281976_conjecture_R1_H1_R1_H1_R1.H1 := by
  intro smallCase tail n lo one tr free old cert
  by_cases cap : n ≤ 50331648
  · exact smallCase n lo cap (show n%12=1 by omega)
  by_contra miss
  apply miss
  apply tail n (by omega) one tr free old cert
  let X : Fin 6 → ℕ := ![9216,20736,23040,33696,46656,116640]
  let A : Fin 6 → ℕ := ![0,12,12,6,0,18]
  let T : Fin 6 → ℕ := ![24,0,12,30,36,18]
  have values : ∀ i, 6 ∣ T i*(A i+T i) ∧ (A i)^4 + (T i*(A i+T i)/6)^2 = X i := by
    decide +kernel
  have spec : ∀ i, 0<X i ∧ X i≤331776 ∧ X i%12=0 ∧
      (∀ p∈(X i).primeFactors, p%4=3 → p=3) ∧
      ∀ j, i<j → X i<X j ∧ ∀ p∈(X j-X i).primeFactors, p%4=3 → p=3 := by
    decide +kernel
  have small (i) : X i<n := (spec i).2.1.trans_lt lo
  have Rone (i) : (n-X i)%4=1 := by
    have := (spec i).2.2.1
    have := small i
    omega
  have no3 (i) : ¬3∣n-X i := by
    have := (spec i).2.2.1
    have := small i
    omega
  have bad (i) : ¬∀ q∈(n-X i).primeFactors, q%4=3 → Even (padicValNat q (n-X i)) := by
    intro ok
    apply miss
    refine ⟨A i,T i,(values i).1,?_⟩
    dsimp only
    rw [(values i).2]
    exact ⟨(small i).le,ok⟩
  let badPrime := fun q v : ℕ => q∈v.primeFactors ∧ q%4=3 ∧ ¬Even (padicValNat q v)
  have separate (i j : Fin 6) (hij : i<j) (q : ℕ)
      (hqi : badPrime q (n-X i)) (hqj : badPrime q (n-X j)) : False := by
    obtain ⟨pi,qi,_⟩ := Nat.mem_primeFactors.mp hqi.1
    have same := (Nat.modEq_of_dvd' (small i).le qi).trans
      (Nat.modEq_of_dvd' (small j).le (Nat.dvd_of_mem_primeFactors hqj.1)).symm
    obtain ⟨lt,ob⟩ := (spec i).2.2.2.2 j hij
    have dq := (Nat.modEq_iff_dvd' lt.le).mp same
    exact no3 i ((ob q (Nat.mem_primeFactors.mpr ⟨pi,dq,by dsimp [X] at *; omega⟩) hqi.2.1) ▸ qi)
  choose p r diff pp rr using fun i => OMA.R_OeisA281976_conjecture_R1_H1_R1_H1_R1.inert_pair (n-X i) (Rone i) (bad i)
  let f : Fin 6 × Bool → ℕ := fun (i,b) => if b then r i else p i
  have fb (i : Fin 6) (b : Bool) : badPrime (f (i,b)) (n-X i) := by
    cases b <;> first | exact pp i | exact rr i
  refine ⟨f,?_,?_⟩
  · intro ⟨i,b⟩ ⟨j,c⟩ he
    rcases lt_trichotomy i j with h|h|h
    · exact (separate i j h _ (fb i b) (he ▸ fb j c)).elim
    · subst j
      cases b <;> cases c
      · rfl
      · exact ((diff i) he).elim
      · exact ((diff i) he.symm).elim
      · rfl
    · exact (separate j i h _ (fb j c) (he ▸ fb i b)).elim
  · intro i b
    have hq := fb i b
    obtain ⟨qp,dvd,_⟩ := Nat.mem_primeFactors.mp hq.1
    have ne : f (i,b) ≠ 3 := by intro e; exact no3 i (e ▸ dvd)
    refine ⟨hq,(by have := hq.2.1; omega),?_⟩
    intro dn
    have eq := Nat.modEq_of_dvd' (small i).le dvd
    have dx := (eq.dvd_iff (dvd_refl _)).mpr dn
    have xn : X i≠0 := (spec i).1.ne'
    exact ne ((spec i).2.2.2.1 _ (Nat.mem_primeFactors.mpr ⟨qp,dx,xn⟩) hq.2.1)

end OMA.R_OeisA281976_conjecture_R1_H1_R1_H1_R1_H1_R1

