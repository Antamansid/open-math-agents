import OMAReductions.R_oeis_a083557_R1
import Mathlib

/-! Separate escape from return via the product D(j) of the discarded
cofactors. For a simple path of odd states the count of j with D(j) at
least 3^j is O(N^(1/3)). For cycles the minimum is bounded in terms of
the primitive period, so each fixed length in H3 has a finite search.
Uses: #1354614 (cofactor product for cycles). -/
namespace OMA.R_oeis_a083557_R1_H2_R2
open Finset OMA.S_oeis_a083557
open OMA.R_oeis_a083557_R1 (orbit_add)

private theorem facts (m i : ℕ) :
    (orbit m (i+1)).Prime ∧ orbit m (i+1) ∣ 3*orbit m i+2 := by
  let t := 3*orbit m i+2
  have ne : t.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by unfold t; omega)
  have f : orbit m (i+1) ∈ t.primeFactors := by
    change t.primeFactors.sup id ∈ t.primeFactors
    simpa using sup_mem_of_nonempty (f := id) ne
  exact ⟨Nat.prime_of_mem_primeFactors f,Nat.dvd_of_mem_primeFactors f⟩

private theorem simple (p k : ℕ) (ret : orbit p k=p)
    (least : ∀ i : ℕ, 0 < i → orbit p i=p → k ≤ i) :
    Set.InjOn (orbit p) ↑(range k) := by
  have avoid (i j : ℕ) (h : i < j) (l : j < k) (eq : orbit p i=orbit p j) : False := by
    have r : orbit p (i+(k-j)) = p := by
      rw [orbit_add,eq,← orbit_add,Nat.add_sub_of_le l.le,ret]
    have := least _ (by omega) r
    omega
  intro i hi j hj eq
  rcases lt_trichotomy i j with l|e|g
  · exact (avoid i j l (mem_range.mp hj) eq).elim
  · exact e
  · exact (avoid j i g (mem_range.mp hi) eq.symm).elim

def H1 : Prop :=
  ∀ (x d : ℕ → ℕ) (b : ℕ), 3 ≤ b →
    (∀ i, b ≤ x i ∧ Odd (x i)) → (∀ i, d i * x (i+1) = 3*x i+2) →
    ∀ N : ℕ, Set.InjOn x ↑(range N) →
    ((range N).filter (fun j => 3^j ≤ ∏ i ∈ range j, d i)).card^3 * (b-1) ≤
      (x 0)^3*(b-1+2*N) ∧
    (0 < N → x N = x 0 → 3*(b-1) ≤ N*3^N)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10000 ≤ p → ∀ A : ℕ, ∃ N : ℕ,
    A*(N+1) < ((range N).filter fun j =>
      3^j ≤ ∏ i ∈ range j, (3*orbit p i+2)/orbit p (i+1)).card^3

def H3 : Prop :=
  ∀ L p : ℕ, 8 ≤ L → 10000 ≤ p → 3*(p-1) ≤ L*3^L →
    p.Prime → orbit p L=p → Set.InjOn (orbit p) ↑(range L) →
    ∃ j < L, orbit p j < p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a083557_R1.H2 := by
  classical
  intro estimate abundance cycles m hm
  by_contra! h
  let p := orbit m 1
  have pr : p.Prime := (facts m 0).1
  have large (j : ℕ) : 10000 ≤ orbit p j := by
    have pos := (facts m j).1.pos
    have le := h (j+1) pos
    change 10000 ≤ orbit (orbit m 1) j
    rw [← orbit_add,add_comm]
    omega
  have first : 10000 ≤ p := large 0
  have prime (j : ℕ) : (orbit p j).Prime := by
    rw [show orbit p j=orbit m (j+1) by rw [add_comm,orbit_add]]
    exact (facts m j).1
  let d (q i : ℕ) := (3*orbit q i+2)/orbit q (i+1)
  have rel (q i : ℕ) : d q i*orbit q (i+1) = 3*orbit q i+2 :=
    Nat.div_mul_cancel (facts q i).2
  have repeatPoint : ∃ q : ℕ, ∃ i j : ℕ, i < j ∧ orbit p i=q ∧ orbit p j=q := by
    by_contra! no
    obtain ⟨N,high⟩ := abundance p pr first (p^3*10000)
    have inj : Set.InjOn (orbit p) ↑(range N) := by
      intro i _ j _ eq
      rcases lt_trichotomy i j with l|e|g
      · exact (no _ i j l rfl eq.symm).elim
      · exact e
      · exact (no _ j i g rfl eq).elim
    have u := (estimate (orbit p) (d p) 10000 (by decide)
      (fun i => ⟨large i,(prime i).odd_of_ne_two (by have := large i; omega)⟩) (rel p) N inj).1
    let C := ((range N).filter fun j => 3^j ≤ ∏ i ∈ range j, d p i).card
    change C^3*(10000-1) ≤ p^3*(10000-1+2*N) at u
    change p^3*10000*(N+1) < C^3 at high
    nlinarith [Nat.mul_le_mul_left (p^3) (by omega : 10000-1+2*N ≤ 10000*(N+1))]
  let q := Nat.find repeatPoint
  obtain ⟨i,j,l,eq,eq'⟩ := Nat.find_spec repeatPoint
  change orbit p i=q at eq
  change orbit p j=q at eq'
  have all (r : ℕ) : orbit p (i+r) = orbit q r ∧ orbit p (j+r) = orbit q r := by
    rw [orbit_add,orbit_add p j,eq,eq']
    exact ⟨rfl,rfl⟩
  have floor (r : ℕ) : q ≤ orbit q r :=
    Nat.find_min' repeatPoint ⟨i+r,j+r,by omega,all r⟩
  have lo : 10000 ≤ q := eq ▸ large i
  have ret : ∃ k : ℕ, 0 < k ∧ orbit q k=q :=
    ⟨j-i,by omega,by rw [← (all _).1,Nat.add_sub_of_le l.le,eq']⟩
  let L := Nat.find ret
  obtain ⟨pos,closed⟩ := Nat.find_spec ret
  have inj := simple q L closed (fun k a b => Nat.find_min' ret ⟨a,b⟩)
  have good (r : ℕ) : q ≤ orbit q r ∧ Odd (orbit q r) := by
    refine ⟨floor _,?_⟩
    rw [← (all r).1]
    exact (prime _).odd_of_ne_two (by have := large (i+r); omega)
  have bound := (estimate (orbit q) (d q) q (by omega) good (rel q) L inj).2 pos closed
  have eight : 8 ≤ L := by
    by_contra! short
    have v := Nat.mul_le_mul (by omega : L ≤ 7)
      (Nat.pow_le_pow_right (by decide : 0<3) (by omega : L ≤ 7))
    omega
  obtain ⟨r,_,below⟩ := cycles L q eight lo bound (eq ▸ prime i) closed inj
  exact below.not_ge (floor r)

end OMA.R_oeis_a083557_R1_H2_R2

