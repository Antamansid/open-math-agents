import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1
import Mathlib

/-!
For bounded scaled excess A, an exact expansion forces 2^N ≤ z^(32A)
for all sufficiently large N. Each prime in (N/4,4N/5] must divide
either a missing early denominator or a denominator past 8N. The
combined number of these exceptions is at most 8A. H4 retains only
reciprocal deficits with exponentially large final denominator.
-/
namespace OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R3
open Filter Finset

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 32*144403552893600 < p →
    ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) →
    (∑ x ∈ S, (1:ℚ)/x) = 1 → (∃ x ∈ S, p ∣ x) →
    ∃ x ∈ S, p ∣ x ∧ 32*p < x

def H2 : Prop :=
  ∀ (S : Finset ℕ) (N A : ℕ), 12*A < N →
    (∀ x ∈ S, N ≤ x) → (∑ x ∈ S, (1:ℚ)/x) = 1 →
    (N:ℚ) * ((∑ x ∈ Ico N (N+S.card), (1:ℚ)/x) - 1) ≤ A →
    N ≤ S.card ∧ ∃ W : Finset ℕ, W.card ≤ 8*A ∧
      (∀ x ∈ W, 0 < x ∧ (5*x ≤ 8*N ∨ x ∈ S)) ∧
      (∀ x : ℕ, N ≤ x → 5*x ≤ 8*N → x ∉ S → x ∈ W) ∧
      (∀ x ∈ S, 8*N ≤ x → x ∈ W)

def H3 : Prop :=
  ∀ N A z : ℕ, 100000000 ≤ N → 1 ≤ z →
    ∀ W : Finset ℕ, W.card ≤ 8*A → (∀ x ∈ W, 0 < x ∧ x ≤ z) →
    (∀ p : ℕ, p.Prime → N/4 < p → p ≤ 4*N/5 → ∃ x ∈ W, p ∣ x) →
    2^N ≤ z^(32*A)

def H4 : Prop :=
  ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (T : Finset ℕ) (z : ℕ),
    N ≤ z → (∀ x ∈ T, N ≤ x ∧ x < z) →
    (N:ℚ) * ((∑ x ∈ Ico N (N+(T.card+1)), (1:ℚ)/x) - 1) ≤ A →
    2^N ≤ z^(32*A) →
    1 - ∑ x ∈ T, (1:ℚ)/x ≠ 1/(z:ℚ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos295_erdos_295_R1_H2_R1.H2 := by
  intro mult exchange price residual A
  have force_tail
      (S : Finset ℕ) (N A z : ℕ) (hn : 12*A < N) (hn' : 100000000 ≤ N)
      (hn'' : 32*144403552893600 ≤ N/4)
      (hbase : ∀ x ∈ S, N ≤ x) (hmax : ∀ x ∈ S, x ≤ z)
      (hs : (∑ x ∈ S, (1:ℚ)/x) = 1)
      (hgap : (N:ℚ) * ((∑ x ∈ Ico N (N+S.card), (1:ℚ)/x) - 1) ≤ A) :
      2^N ≤ z^(32*A) := by
    obtain ⟨hl,W,hcard,hw,hhole,hlate⟩ := exchange S N A hn hbase hs hgap
    have sub : S ⊆ Icc N z := fun x hx => mem_Icc.mpr ⟨hbase x hx,hmax x hx⟩
    have hc := card_le_card sub
    rw [Nat.card_Icc] at hc
    refine price N A z hn' (by omega) W hcard ?_ ?_
    · intro x hx
      obtain ⟨hp,hx'⟩ := hw x hx
      exact ⟨hp,hx'.elim (fun h => by omega) (hmax x)⟩
    intro p hp hlo hup
    have ex : ∃ x : ℕ, N ≤ x ∧ 5*x ≤ 8*N ∧ p ∣ x := by
      by_cases h : N ≤ 2*p
      · exact ⟨2*p,h,by omega,dvd_mul_left _ _⟩
      by_cases h3 : N ≤ 3*p
      · exact ⟨3*p,h3,by omega,dvd_mul_left _ _⟩
      exact ⟨4*p,by omega,by omega,dvd_mul_left _ _⟩
    obtain ⟨x,hx,hx',hpx⟩ := ex
    by_cases hin : x ∈ S
    · obtain ⟨y,hy,hpy,hy'⟩ := mult p hp (hn''.trans_lt hlo) S
        (fun i hi => by have := hbase i hi; omega) hs ⟨x,hin,hpx⟩
      exact ⟨y,hlate y hy (by omega),hpy⟩
    · exact ⟨x,hhole x hx hx' hin,hpx⟩
  filter_upwards [residual A,eventually_ge_atTop (12*A+1),
    eventually_ge_atTop 100000000,eventually_ge_atTop ((32*144403552893600)*4)]
      with N hres hn hN hbig
  intro m a hmono hbase hgap
  dsimp only
  intro _ q z hq ha hz he
  let T := insert q (univ.image a)
  let S := insert z T
  have hq' : q ∉ univ.image a := by
    rintro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (ha i).false
  have ht (x : ℕ) (hx : x ∈ T) : N ≤ x ∧ x < z := by
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨hq,hz⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨hbase i,(ha i).trans hz⟩
  have hzt : z ∉ T := fun h => (ht z h).2.false
  have hc : T.card = m+1 := by
    unfold T
    rw [card_insert_of_notMem hq', card_image_of_injective _ hmono.injective,
      card_univ,Fintype.card_fin]
  have hsc : S.card = m+2 := by
    unfold S
    rw [card_insert_of_notMem hzt,hc]
  have heq : 1 - ∑ x ∈ T, (1:ℚ)/x = 1/(z:ℚ) := by
    unfold T
    rw [sum_insert hq',sum_image hmono.injective.injOn]
    linarith
  have hs : (∑ x ∈ S, (1:ℚ)/x) = 1 := by
    unfold S
    rw [sum_insert hzt]
    linarith
  have hg : (N:ℚ)*((∑ x ∈ Ico N (N+S.card), (1:ℚ)/x)-1) ≤ A := by
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,hsc]
    rw [Fin.sum_univ_eq_sum_range (fun i => (1:ℚ)/((N+i : ℕ):ℚ))] at hgap
    exact hgap
  have hw (x : ℕ) (hx : x ∈ S) : N ≤ x ∧ x ≤ z := by
    rcases mem_insert.mp hx with rfl|hx
    · omega
    exact ⟨(ht x hx).1,(ht x hx).2.le⟩
  have htail := force_tail S N A z (by omega) hN
    ((Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr hbig)
    (fun x hx => (hw x hx).1) (fun x hx => (hw x hx).2) hs hg
  exact hres T z (by omega) ht (by rw [hc,← hsc]; exact hg) htail heq

end OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R3
