import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2

/-! Conditional weighted sieve for the last dyadic prime interval.
Freeze the classes at primes up to x/2 before choosing the weights.
A single certificate must then work for all choices above x/2,
including mixtures with a common denominator. The asymptotic
certificate condition is sufficient and could be stronger than the target. -/

namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H2_R1
open Finset Filter

/-- Dual obstruction to any common-multiplicity covering with one class budget per prime. -/
def H1 : Prop :=
  ∀ (S P : Finset ℕ) (w c : ℕ → ℕ),
    (∀ p ∈ P, 0 < p) →
    (∑ p ∈ P, c p) < ∑ m ∈ S, w m →
    (∀ p ∈ P, ∀ b < p, (∑ m ∈ S, if m % p = b then w m else 0) ≤ c p) →
    ∀ d : ℕ, 0 < d → ∀ μ : ℕ → ℕ → ℕ,
    (∀ p ∈ P, (∑ b ∈ range p, μ p b) ≤ d) →
    ∃ m ∈ S, (∑ p ∈ P, μ p (m % p)) < d

/-- Find a nonnegative integer weighting after the small primes are fixed.
The sum of the maximal class weights over the final prime interval must be
strictly below the total weight. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ∀ a : ℕ → ℕ,
    let y := ⌊(x : ℝ) * Real.log x ^ (2 + ε)⌋₊ + 1
    let S := (Icc 1 y).filter fun m => ∀ p ≤ x/2, p.Prime → ¬ (m ≡ a p [MOD p])
    let P := (Ioc (x/2) x).filter Nat.Prime
    ∃ w c : ℕ → ℕ, (∑ p ∈ P, c p) < ∑ m ∈ S, w m ∧
      ∀ p ∈ P, ∀ b < p, (∑ m ∈ S, if m % p = b then w m else 0) ≤ c p

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2.H2 := by
  intro dual cert ε pos
  filter_upwards [cert ε pos] with x h
  intro a
  dsimp only
  intro U f hn hu him hmulti hclass
  by_contra! hle
  let y := ⌊(x : ℝ) * Real.log x ^ (2 + ε)⌋₊ + 1
  obtain ⟨b,hb⟩ :=
    (OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2.cover_iff_packing_budget
      (y := y) (min_le_left x y.sqrt)).mpr ⟨a,Or.inr ⟨U,f,hn,hu,him,hmulti,hclass,hle⟩⟩
  let S := (Icc 1 y).filter fun m => ∀ p ≤ x/2, p.Prime → ¬ (m ≡ b p [MOD p])
  let P := (Ioc (x/2) x).filter Nat.Prime
  obtain ⟨w,c,mass,cap⟩ := h b
  let μ := fun p r : ℕ => if r = b p % p then 1 else 0
  have pp : ∀ p ∈ P, 0 < p := fun p hp => (mem_filter.mp hp).2.pos
  have budget (p : ℕ) (hp : p ∈ P) : (∑ r ∈ range p, μ p r) ≤ 1 := by
    simp [μ, Nat.mod_lt _ (pp _ hp)]
  obtain ⟨m,hm,miss⟩ := dual S P w c pp mass cap 1 (by decide) μ budget
  obtain ⟨interval,early⟩ := mem_filter.mp hm
  obtain ⟨p,hpx,prime,cong⟩ := hb m interval
  have large : x/2 < p := lt_of_not_ge (fun e => early p e prime cong)
  have mem : p ∈ P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨large,hpx⟩,prime⟩
  have le := single_le_sum (f:=fun i => μ i (m%i)) (fun _ _ => Nat.zero_le _) mem
  have one : μ p (m%p)=1 := if_pos (show m%p=b p%p from cong)
  omega

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H2_R1

