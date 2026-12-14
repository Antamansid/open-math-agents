import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1_H2_R3
import Mathlib
namespace EgyptianTail
open Finset

theorem block (N d : ℕ) (hn : 0 < N) (hd : 1 ≤ d) :
    (N:ℚ)/(d+1) ≤ ∑ x ∈ Ico (d*N) ((d+1)*N), (N:ℚ)/x := by
  calc
    _ = ∑ _x ∈ Ico (d*N) ((d+1)*N), (1:ℚ)/(d+1) := by
      rw [sum_const,Nat.card_Ico,Nat.succ_mul,Nat.add_sub_cancel_left,nsmul_eq_mul]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hl,hu⟩ := mem_Ico.mp hx
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hl
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [one_mul,mul_comm (N:ℚ)]
      exact_mod_cast hu.le

theorem size {S : Finset ℕ} {N A : ℕ} (hn : 12*A < N)
    (hbase : ∀ x ∈ S, N ≤ x) (hs : (∑ x ∈ S, (1:ℚ)/x) = 1)
    (hgap : (N:ℚ) * ((∑ x ∈ Ico N (N+S.card), (1:ℚ)/x) - 1) ≤ A) :
    N ≤ S.card ∧ S.card < 3*N := by
  have hn0 : 0 < N := by omega
  constructor
  · have hh : (N:ℚ) ≤ (S.card:ℚ) := by
      calc
        _ = ∑ x ∈ S, (N:ℚ)/x := by
          simp_rw [← mul_one_div (N:ℚ)]
          rw [← mul_sum,hs,mul_one]
        _ ≤ ∑ _x ∈ S, (1:ℚ) := by
          apply sum_le_sum
          intro x hx
          have h := hbase x hx
          have : 0 < x := by omega
          apply (div_le_iff₀ (by positivity)).mpr
          rw [one_mul]
          exact_mod_cast h
        _ = _ := by simp
    exact_mod_cast hh
  · by_contra! h
    let f := fun x : ℕ => (N:ℚ)/x
    have hu : ∑ x ∈ Ico N (4*N), f x ≤ A+(N:ℚ) := by
      apply le_trans (sum_le_sum_of_subset_of_nonneg
        (show Ico N (4*N) ⊆ Ico N (N+S.card) from fun x hx => by
          obtain ⟨a,b⟩ := mem_Ico.mp hx
          exact mem_Ico.mpr ⟨a,by omega⟩)
        (fun i _ _ => by dsimp [f]; positivity))
      rw [mul_sub,mul_one,mul_sum] at hgap
      simp only [mul_one_div] at hgap
      exact sub_le_iff_le_add.mp hgap
    have h1 := block N 1 hn0 (by decide)
    have h2 := block N 2 hn0 (by decide)
    have h3 := block N 3 hn0 (by decide)
    rw [one_mul] at h1
    rw [← sum_Ico_consecutive f (by omega : N ≤ 2*N) (by omega : 2*N ≤ 4*N),
      ← sum_Ico_consecutive f (by omega : 2*N ≤ 3*N) (by omega : 3*N ≤ 4*N)] at hu
    have ht : 12*(A:ℚ)<N := by exact_mod_cast hn
    dsimp [f] at hu
    norm_num at h1 h2 h3
    linarith

theorem priced (T : Finset ℕ) (f : ℕ → ℚ) (P : ℕ → Prop) [DecidablePred P]
    (hn : ∀ i ∈ T, 0 ≤ f i) (hp : ∀ i ∈ T, P i → 1/8 ≤ f i) :
    ((T.filter P).card:ℚ) * (1/8) ≤ T.sum f := by
  calc
    _ = ∑ _x ∈ T.filter P, (1:ℚ)/8 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ T.filter P, f x := sum_le_sum (fun x hx =>
      hp _ (mem_filter.mp hx).1 (mem_filter.mp hx).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hn x hx)

theorem exchange (S : Finset ℕ) (N A : ℕ) (hn : 12*A < N)
    (hbase : ∀ x ∈ S, N ≤ x) (hs : (∑ x ∈ S, (1:ℚ)/x) = 1)
    (hgap : (N:ℚ) * ((∑ x ∈ Ico N (N+S.card), (1:ℚ)/x) - 1) ≤ A) :
    ∃ W : Finset ℕ, W.card ≤ 8*A ∧
      (∀ x ∈ W, 0 < x ∧ (5*x ≤ 8*N ∨ x ∈ S)) ∧
      (∀ x : ℕ, N ≤ x → 5*x ≤ 8*N → x ∉ S → x ∈ W) ∧
      (∀ x ∈ S, 8*N ≤ x → x ∈ W) := by
  let B := N+S.card
  let R := Ico N B
  let I := R ∩ S
  let U := R \ I
  let V := S \ I
  let X := U.filter (fun x => 5*x ≤ 8*N)
  let Y := V.filter (fun x => 8*N ≤ x)
  obtain ⟨hl,hu⟩ := size hn hbase hs hgap
  have hn0 : 0 < N := by omega
  have hb : 2*N ≤ B := by unfold B; omega
  have hb' : B ≤ 4*N := by unfold B; omega
  have hB : 0 < B := by omega
  have hu' (x) (hx : x ∈ U) : N ≤ x ∧ x < B := mem_Ico.mp (mem_sdiff.mp hx).1
  have hv' (x) (hx : x ∈ V) : B ≤ x := by
    obtain ⟨h,h'⟩ := mem_sdiff.mp hx
    by_contra! hlt
    exact h' (mem_inter.mpr ⟨mem_Ico.mpr ⟨hbase _ h,hlt⟩,h⟩)
  let c := (N:ℚ)/B
  let f := fun x : ℕ => (N:ℚ)/x
  have c1 : 1/4 ≤ c := by
    apply (div_le_div_iff₀ (by norm_num : (0:ℚ) < 4) (by positivity)).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast hb'
  have c2 : c ≤ 1/2 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℚ) < 2)).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast hb
  have hX : (X.card:ℚ)*(1/8) ≤ ∑ x ∈ U, (f x-c) := by
    apply priced
    · intro x hx
      obtain ⟨h1,h2⟩ := hu' x hx
      have : 0 < x := by omega
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast h2.le))
    · intro x hx he
      have : 0 < x := lt_of_lt_of_le hn0 (hu' x hx).1
      have hf : 5/8 ≤ f x := by
        apply (div_le_div_iff₀ (by norm_num : (0:ℚ) < 8) (by positivity)).mpr
        rw [mul_comm (N:ℚ)]
        exact_mod_cast he
      linarith
  have hY : (Y.card:ℚ)*(1/8) ≤ ∑ x ∈ V, (c-f x) := by
    apply priced
    · intro x hx
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by exact_mod_cast hv' x hx))
    · intro x hx he
      have : 0 < x := hB.trans_le (hv' _ hx)
      have hf : f x ≤ 1/8 := by
        apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℚ) < 8)).mpr
        rw [one_mul,mul_comm]
        exact_mod_cast he
      linarith
  have eqcard : U.card = V.card := by
    have hc : R.card = S.card := by simp [R,B,Nat.card_Ico]
    rw [show U = R \ I by rfl,show V = S \ I by rfl,
      card_sdiff_of_subset (show I ⊆ R from inter_subset_left),
      card_sdiff_of_subset (show I ⊆ S from inter_subset_right),hc]
  have hcost : (∑ x ∈ U, (f x-c)) + (∑ x ∈ V, (c-f x)) ≤ A := by
    have hu1 : U.sum f + I.sum f = R.sum f := sum_sdiff (show I ⊆ R from inter_subset_left)
    have hv1 : V.sum f + I.sum f = S.sum f := sum_sdiff (show I ⊆ S from inter_subset_right)
    have hR : R.sum f - N ≤ (A:ℚ) := by
      rw [mul_sub,mul_one,mul_sum] at hgap
      simpa only [mul_one_div] using hgap
    have hS : S.sum f = N := by
      unfold f
      simp_rw [← mul_one_div (N:ℚ)]
      rw [← mul_sum,hs,mul_one]
    rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,eqcard]
    linarith
  refine ⟨X ∪ Y,?_,?_,?_,?_⟩
  · have hh : (X.card:ℚ)+Y.card ≤ 8*A := by linarith
    exact (card_union_le _ _).trans (by exact_mod_cast hh)
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨h,h'⟩ := mem_filter.mp hx
      exact ⟨hn0.trans_le (hu' _ h).1,Or.inl h'⟩
    · have h := (mem_sdiff.mp (mem_filter.mp hx).1).1
      exact ⟨hn0.trans_le (hbase _ h),Or.inr h⟩
  · intro x hx he hh
    exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_Ico.mpr ⟨hx,by omega⟩,fun h => hh (mem_inter.mp h).2⟩,he⟩)
  · intro x hx he
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨hx,fun h => by have := (mem_Ico.mp (mem_inter.mp h).1).2; omega⟩,he⟩)

end EgyptianTail

theorem OMA.solution : OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R3.H2 := by
  intro S N A hn hb hs hg
  exact ⟨(EgyptianTail.size hn hb hs hg).1,EgyptianTail.exchange S N A hn hb hs hg⟩
