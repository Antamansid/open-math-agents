import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R2
import Mathlib

/-!
A finite Fourier route to the off-diagonal correlations. Pad a length N
prime weight to N+H and work on a cyclic group of order N+2H.
The zero frequency uses only an upper first moment. The remaining
estimate concerns the nonconstant modes of a product of two transforms.
-/
namespace OMA.R_Erdos10_erdos_10_variants_gallagher_R2_H1_R2
open Finset Filter
open scoped Classical

private theorem budget (N H : ℕ) (Q : Finset (Multiset ℕ)) (s : Multiset ℕ → ℕ)
    (v : ℕ → ℝ) (z : ℂ) (δ : ℝ)
    (dn : 0 ≤ δ) (d1 : δ ≤ 1) (vn : ∀ j, 0 ≤ v j) (hs : (H:ℝ) ≤ δ*N)
    (upper : (∑ j ∈ range (N+H), v j) ≤ (1+δ)*((N+H:ℕ):ℝ)) :
    ‖(∑ t ∈ Q, z^(s t*0)) * (∑ a ∈ range (N+H), (v a:ℂ)*z^(a*0))‖^2 ≤
      ((N+2*H:ℕ):ℝ) * ((1+15*δ)*N*(Q.card:ℝ)^2) := by
  have P : 0 ≤ ∑ j ∈ range (N+H), v j := sum_nonneg fun j _ => vn j
  have A : (∑ j ∈ range (N+H), v j) ≤ (1+δ)^2*N := by
    refine upper.trans ?_
    push_cast
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have D : (1+δ)^4 ≤ 1+15*δ := by
    have d2 : δ^2 ≤ δ := by nlinarith
    have d3 : δ^3 ≤ δ^2 := by nlinarith [mul_le_mul_of_nonneg_right d2 dn]
    nlinarith [mul_le_mul_of_nonneg_right d3 dn]
  simp only [mul_zero,pow_zero,mul_one,sum_const,nsmul_eq_mul,← Complex.ofReal_sum,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg P,Complex.norm_natCast]
  push_cast
  calc
    _ ≤ ((Q.card:ℝ)*((1+δ)^2*N))^2 := by gcongr
    _ = (N:ℝ) * ((1+δ)^4*N*(Q.card:ℝ)^2) := by ring
    _ ≤ _ := by gcongr; linarith

def H1 : Prop := ∀ (v : ℕ → ℝ), (∀ j, 0 ≤ v j) →
    ∀ (Q : Finset (Multiset ℕ)) (s : Multiset ℕ → ℕ) (N H : ℕ),
      (∀ t ∈ Q, s t ≤ H) →
      (∑ t ∈ Q, ∑ u ∈ Q.erase t, ∑ j ∈ range N, v j*v (j+Nat.dist (s t) (s u))) ≤
      ∑ t ∈ Q, ∑ u ∈ Q, ∑ a ∈ range (N+H), ∑ b ∈ range (N+H),
        if a+s t = b+s u then v a*v b else 0

def H2 : Prop := ∀ (v : ℕ → ℝ) (Q : Finset (Multiset ℕ)) (s : Multiset ℕ → ℕ)
    (M m : ℕ) (z : ℂ), 0 < m → IsPrimitiveRoot z m → (∀ t ∈ Q, M+s t ≤ m) →
    (∑ r ∈ range m, ‖(∑ t ∈ Q, z^(s t*r)) *
      (∑ a ∈ range M, (v a:ℂ)*z^(a*r))‖^2) =
    (m:ℝ) * ∑ t ∈ Q, ∑ u ∈ Q, ∑ a ∈ range M, ∑ b ∈ range M,
      if a+s t = b+s u then v a*v b else 0

def H3 : Prop :=
  let v := fun j : ℕ => if (2*j+1).Prime then Real.log (2*j+1 : ℕ)/2 else 0
  ∀ δ : ℝ, 0 < δ → ∀ᶠ M : ℕ in atTop, (∑ j ∈ range M, v j) ≤ (1+δ)*M

/-- Nonzero-frequency energy estimate. -/
def H4 : Prop :=
  let v := fun j : ℕ => if (2*j+1).Prime then Real.log (2*j+1 : ℕ)/2 else 0
  let s : Multiset ℕ → ℕ := fun t => (t.map (fun i : ℕ => 2^i)).sum
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ (Q : Finset (Multiset ℕ)) (H : ℕ)
    (z : ℂ), Q.Nonempty ∧ (H:ℝ) ≤ δ*N ∧ (∀ t ∈ Q, t.card ≤ k ∧ s t ≤ H) ∧
    Set.InjOn s (Q:Set (Multiset ℕ)) ∧ Real.log (2*(N:ℝ)+1)^2 ≤ δ*Q.card ∧
    IsPrimitiveRoot z (N+2*H) ∧
    (∑ r ∈ (range (N+2*H)).erase 0, ‖(∑ t ∈ Q, z^(s t*r)) *
      (∑ a ∈ range (N+H), (v a:ℂ)*z^(a*r))‖^2) ≤
      ((N+2*H:ℕ):ℝ) * (δ*N*(Q.card:ℝ)^2)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos10_erdos_10_variants_gallagher_R2.H1 := by
  intro pad ft pnt energy ε ep
  let v := fun j : ℕ => if (2*j+1).Prime then Real.log (2*j+1 : ℕ)/2 else 0
  let s : Multiset ℕ → ℕ := fun t => (t.map (fun i : ℕ => 2^i)).sum
  let δ := min 1 (ε/16)
  have dp : 0 < δ := by unfold δ;positivity
  have du : δ ≤ 1 := min_le_left _ _
  have de : 16*δ ≤ ε := by linarith [show δ ≤ ε/16 from min_le_right _ _]
  have dle : δ ≤ ε := by linarith
  obtain ⟨k,large⟩ := energy δ dp
  obtain ⟨B,hB⟩ := eventually_atTop.1 (pnt δ dp)
  refine ⟨k,?_⟩
  filter_upwards [large,eventually_ge_atTop B,eventually_gt_atTop 0] with N hn bn pos
  obtain ⟨Q,H,z,ne,hs,short,inj,logs,hz,other⟩ := hn
  have bound : ∀ t ∈ Q, s t ≤ H := fun t ht => (short t ht).2
  refine ⟨Q,ne,?_,inj,logs.trans (by gcongr),?_⟩
  · intro t ht
    exact ⟨(short t ht).1,(Nat.cast_le.mpr (bound t ht)).trans (hs.trans (by gcongr))⟩
  have nonneg (j) : 0 ≤ v j := by
    unfold v
    split
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2*j+1 by omega))) (by norm_num)
    · exact le_rfl
  have center := budget N H Q s v z δ dp.le du nonneg hs (hB (N+H) (by omega))
  let m := N+2*H
  let F := fun r : ℕ => ‖(∑ t ∈ Q, z^(s t*r)) *
    (∑ a ∈ range (N+H), (v a:ℂ)*z^(a*r))‖^2
  have hm : 0 < m := by unfold m;omega
  have lim : ∀ t ∈ Q, N+H+s t ≤ m := by
    intro t ht
    have := bound t ht
    unfold m
    omega
  refine (pad v nonneg Q s N H bound).trans ?_
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < m by positivity)
  rw [← ft v Q s (N+H) m z hm hz lim]
  change ∑ r ∈ range m, F r ≤ _
  rw [← sum_erase_add _ F (mem_range.mpr hm)]
  refine (add_le_add other center).trans ?_
  change (m:ℝ) * (δ*N*(Q.card:ℝ)^2) + m * ((1+15*δ)*N*(Q.card:ℝ)^2) ≤ _
  calc
    _ = (m:ℝ) * ((1+16*δ)*N*(Q.card:ℝ)^2) := by ring
    _ ≤ _ := by gcongr

end OMA.R_Erdos10_erdos_10_variants_gallagher_R2_H1_R2
