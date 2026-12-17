import OMAReductions.R_mo_209664_R1_H2_R1
import Mathlib

/-! A finite pattern criterion. In each finite test the center is allowed
to move, and different positions may use different signs and iterates.
Compactness gives one exact multiplicative orbit in the union of the two
closed doubling orbits. The rational point form of Furstenberg's theorem
then applies to the maximal invariant subset inside that union. -/

namespace OMA.R_mo_209664_R1_H2_R1_H1_R1

open Set Filter Topology

/-- Rational point form of the topological two-multiplier theorem. -/
def H1 : Prop :=
  ∀ (a b : ℕ), 1 < a → 1 < b → a.Coprime b →
    ∀ K : Set ℝ, IsClosed K → (∀ x ∈ K, ∀ z : ℤ, x-z ∈ K) →
    (∀ x ∈ K, (a : ℝ)*x ∈ K) → (∀ x ∈ K, (b : ℝ)*x ∈ K) →
    K.Nonempty → ∃ q : ℚ, (q:ℝ) ∈ K

/-- A fixed odd multiplier with arbitrarily long approximate patterns.
The centers need not be rational or agree between different lengths. -/
def H2 : Prop :=
  ∃ b : ℕ, 1 < b ∧ Nat.Coprime 2 b ∧
    ∀ k : ℕ, ∃ t ∈ Icc (0:ℝ) 1, ∀ j : ℕ, j ≤ k →
      ∃ (x : ℝ) (n : ℕ) (z : ℤ),
        (x = Real.sqrt 3 - Real.sqrt 2 ∨ x = Real.sqrt 3 + Real.sqrt 2) ∧
        |(2:ℝ)^n*x - z - (b:ℝ)^j*t| < 1 / ((k:ℝ)+1)

theorem pattern_limit (b : ℕ) (S : Set ℝ)
    (h : ∀ k : ℕ, ∃ t ∈ Icc (0:ℝ) 1, ∀ j : ℕ, j ≤ k →
      ∃ u ∈ S, |u-(b:ℝ)^j*t| < 1/((k:ℝ)+1)) :
    ∃ t : ℝ, ∀ j : ℕ, (b:ℝ)^j*t ∈ closure S := by
  choose x hx ha using h
  obtain ⟨t,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hx
  refine ⟨t, fun j => Metric.mem_closure_iff.mpr ?_⟩
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt (by linarith : 0 < ε/2)
  have lim := ht.const_mul ((b:ℝ)^j)
  obtain ⟨L,hL⟩ := Metric.tendsto_atTop.mp lim (ε/2) (by linarith)
  let k := N+L+j
  have large : k ≤ φ k := hφ.id_le k
  obtain ⟨u,hu,hte⟩ := ha (φ k) j (by unfold k at *; omega)
  have hn : (N:ℝ) ≤ φ k := by exact_mod_cast (by unfold k at *; omega : N ≤ φ k)
  have near : dist u ((b:ℝ)^j*x (φ k)) < ε/2 := by
    rw [Real.dist_eq]
    exact hte.trans_le ((one_div_le_one_div_of_le (by positivity)
      (add_le_add_left hn 1)).trans hN.le)
  refine ⟨u,hu,?_⟩
  rw [dist_comm]
  exact (dist_triangle _ _ _).trans_lt
    (by simpa only [add_halves,Function.comp_apply] using add_lt_add near (hL k (by unfold k; omega)))

theorem invariant_core (h : H1) {b : ℕ} (hb : 1 < b) (hc : Nat.Coprime 2 b)
    {S : Set ℝ} (ht : ∀ z : ℤ, MapsTo (fun y : ℝ => y-z) S S)
    (hd : MapsTo (fun y : ℝ => 2*y) S S)
    (hn : ∃ t : ℝ, ∀ j : ℕ, (b:ℝ)^j*t ∈ closure S) :
    ∃ q : ℚ, (q:ℝ) ∈ closure S := by
  let K := {t : ℝ | ∀ j : ℕ, (b:ℝ)^j*t ∈ closure S}
  have closed : IsClosed K := by
    have e : K = ⋂ j : ℕ, {t : ℝ | (b:ℝ)^j*t ∈ closure S} := by ext; simp [K]
    rw [e]
    exact isClosed_iInter fun _ => isClosed_closure.preimage (continuous_const.mul continuous_id)
  have shifts : ∀ x ∈ K, ∀ z : ℤ, x-z ∈ K := by
    intro x hx z j
    have he := ((ht ((b:ℤ)^j*z)).closure (by fun_prop)) (hx j)
    dsimp only at he
    push_cast at he
    rwa [mul_sub]
  have two : ∀ x ∈ K, ((2:ℕ):ℝ)*x ∈ K := by
    intro x hx j
    rw [Nat.cast_ofNat, mul_left_comm]
    exact (hd.closure (by fun_prop)) (hx j)
  have other : ∀ x ∈ K, (b:ℝ)*x ∈ K := by
    intro x hx j
    rw [← mul_assoc, ← pow_succ]
    exact hx _
  obtain ⟨q,hq⟩ := h 2 b (by decide) hb hc K closed shifts two other hn
  exact ⟨q,by simpa using hq 0⟩

theorem main : H1 → H2 → OMA.R_mo_209664_R1_H2_R1.H1 := by
  rintro h ⟨b,hb,hc,pat⟩
  let O := fun x : ℝ => {y : ℝ | ∃ (n : ℕ) (z : ℤ), (2:ℝ)^n*x-z=y}
  let l := Real.sqrt 3 - Real.sqrt 2
  let r := Real.sqrt 3 + Real.sqrt 2
  have shift (z : ℤ) (x : ℝ) : MapsTo (fun y : ℝ => y-z) (O x) (O x) := by
    rintro y ⟨n,k,rfl⟩
    exact ⟨n,k+z,by push_cast; ring⟩
  have double (x : ℝ) : MapsTo (fun y : ℝ => 2*y) (O x) (O x) := by
    rintro y ⟨n,k,rfl⟩
    exact ⟨n+1,2*k,by push_cast; ring⟩
  have pattern : ∃ t : ℝ, ∀ j : ℕ, (b:ℝ)^j*t ∈ closure (O l ∪ O r) := by
    apply pattern_limit
    intro k
    obtain ⟨t,ht,ht'⟩ := pat k
    refine ⟨t,ht,fun j hj => ?_⟩
    obtain ⟨x,n,z,hs,hh⟩ := ht' j hj
    refine ⟨_,?_,hh⟩
    rcases hs with rfl|rfl
    · exact Or.inl ⟨n,z,rfl⟩
    · exact Or.inr ⟨n,z,rfl⟩
  obtain ⟨q,hq⟩ := invariant_core h hb hc
    (fun z => (shift z l).union_union (shift z r))
    ((double l).union_union (double r)) pattern
  rw [closure_union] at hq
  have near (x : ℝ) (hx : (q:ℝ) ∈ closure (O x)) :
      ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (z : ℤ), |(2:ℝ)^n*x-z-q| < ε := by
    intro ε he
    obtain ⟨_,⟨n,z,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp hx ε he
    rw [dist_comm, Real.dist_eq] at hd
    exact ⟨n,z,hd⟩
  rcases hq with hq|hq
  · exact ⟨l,q,.inl rfl,near l hq⟩
  · exact ⟨r,q,.inr rfl,near r hq⟩

end OMA.R_mo_209664_R1_H2_R1_H1_R1
