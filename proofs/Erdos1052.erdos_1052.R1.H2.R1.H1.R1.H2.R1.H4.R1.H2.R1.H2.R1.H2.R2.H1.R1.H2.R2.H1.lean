import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2
import Mathlib

/-!
Forcing the three extra primes by refining the path weights.
Adapted from the Graham method of @adammcarter and @sanchan in
Erdos1052.erdos_1052.R1.H2.R1.H1.R1 and
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.
-/

namespace ForceThree
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti one_add_le_B zleaf_form zleaf_bound fiber_bound
  prime_dvd_prime_pow facts master_gen mersenne_bound two_pow_of_no_odd_prime
  five_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1 (two_mul_dvd_of_odd z11_61_31)


def wt (p : ℕ) : ℚ :=
  if p = 3 then 8/5
  else if p = 5 then 6/5
  else if p = 61 then 62/61
  else if p = 31 then 64/61
  else if p = 7 then 8/7 * (224/223 * (1784/1782))
  else if p = 223 then 224/223 * (1784/1782)
  else if p = 307 then 308/307 * (614/613 * (4904/4902))
  else if p = 613 then 614/613 * (4904/4902)
  else if p = 43 then 44/43 * (3182/3180)
  else if p = 127 then 128/127 * (7620/7618)
  else if p = 241 then 242/241 * (1446/1444)
  else ((p : ℚ)+1)/((p : ℚ)-1)

set_option maxHeartbeats 800000 in
theorem w_range (p : ℕ) (h : 2 ≤ p) :
    1+1/(p:ℚ) ≤ wt p ∧ wt p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  unfold wt
  split_ifs <;> first | subst p; norm_num | exact ⟨one_add_le_B h,le_rfl⟩

theorem w_le {a p : ℕ} (ha : 2 ≤ a) (h : a ≤ p) :
    wt p ≤ ((a:ℚ)+1)/((a:ℚ)-1) := (w_range p (ha.trans h)).2.trans (B_anti ha h)

set_option maxRecDepth 4096 in
theorem lower7 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : 7 ∣ p+1)
    (ht : p ≠ 13) (h3 : ¬ 3 ∣ p+1) (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 49 ∣ p+1)
    (h13 : ¬ 13 ∣ p+1) : p = 223 ∨ p = 307 ∨ 405 ≤ p := by
  obtain ⟨k,hk⟩ := two_mul_dvd_of_odd hp hp2 (by decide) hd
  have H : ∀ i : Fin 29, let t := 14*(i:ℕ)-1
    t ≠ 13 → ¬ 3 ∣ t+1 → ¬ 5 ∣ t+1 → ¬ 49 ∣ t+1 → ¬ 13 ∣ t+1 → t.Prime →
    t=223 ∨ t=307 := by decide +kernel
  by_cases hb : k < 29
  · have hh := H ⟨k,hb⟩
    dsimp only at hh
    rw [show 14*k-1=p by omega] at hh
    exact (hh ht h3 h5 h7 h13 hp).imp_right Or.inl
  · omega

set_option maxRecDepth 4096 in
theorem lower43 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : 43 ∣ p+1)
    (ht : p ≠ 13) (h3 : ¬ 3 ∣ p+1) (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 7 ∣ p+1)
    (h13 : ¬ 13 ∣ p+1) : 3181 ≤ p := by
  obtain ⟨k,hk⟩ := two_mul_dvd_of_odd hp hp2 (by decide) hd
  have H : ∀ i : Fin 37, let t := 86*(i:ℕ)-1
    t ≠ 13 → ¬ 3 ∣ t+1 → ¬ 5 ∣ t+1 → ¬ 7 ∣ t+1 → ¬ 13 ∣ t+1 → t.Prime →
    False := by decide +kernel
  by_cases hb : k < 37
  · have hh := H ⟨k,hb⟩
    dsimp only at hh
    rw [show 86*k-1=p by omega] at hh
    exact (hh ht h3 h5 h7 h13 hp).elim
  · omega

set_option maxRecDepth 4096 in
theorem lower127 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : 127 ∣ p+1)
    (ht : p ≠ 13) (h3 : ¬ 3 ∣ p+1) (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 7 ∣ p+1)
    (h13 : ¬ 13 ∣ p+1) : 7619 ≤ p := by
  obtain ⟨k,hk⟩ := two_mul_dvd_of_odd hp hp2 (by decide) hd
  have H : ∀ i : Fin 30, let t := 254*(i:ℕ)-1
    t ≠ 13 → ¬ 3 ∣ t+1 → ¬ 5 ∣ t+1 → ¬ 7 ∣ t+1 → ¬ 13 ∣ t+1 → t.Prime →
    False := by decide +kernel
  by_cases hb : k < 30
  · have hh := H ⟨k,hb⟩
    dsimp only at hh
    rw [show 254*k-1=p by omega] at hh
    exact (hh ht h3 h5 h7 h13 hp).elim
  · omega

set_option maxRecDepth 4096 in
theorem lower223 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : 223 ∣ p+1)
    (ht : p ≠ 13) (h3 : ¬ 3 ∣ p+1) (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 7 ∣ p+1)
    (h13 : ¬ 13 ∣ p+1) : 1783 ≤ p := by
  obtain ⟨k,hk⟩ := two_mul_dvd_of_odd hp hp2 (by decide) hd
  have H : ∀ i : Fin 4, let t := 446*(i:ℕ)-1
    t ≠ 13 → ¬ 3 ∣ t+1 → ¬ 5 ∣ t+1 → ¬ 7 ∣ t+1 → ¬ 13 ∣ t+1 → t.Prime →
    False := by decide +kernel
  by_cases hb : k < 4
  · have hh := H ⟨k,hb⟩
    dsimp only at hh
    rw [show 446*k-1=p by omega] at hh
    exact (hh ht h3 h5 h7 h13 hp).elim
  · omega

set_option maxRecDepth 4096 in
theorem lower613 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : 613 ∣ p+1)
    (ht : p ≠ 13) (h3 : ¬ 3 ∣ p+1) (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 7 ∣ p+1)
    (h13 : ¬ 13 ∣ p+1) : 4903 ≤ p := by
  obtain ⟨k,hk⟩ := two_mul_dvd_of_odd hp hp2 (by decide) hd
  have H : ∀ i : Fin 4, let t := 1226*(i:ℕ)-1
    t ≠ 13 → ¬ 3 ∣ t+1 → ¬ 5 ∣ t+1 → ¬ 7 ∣ t+1 → ¬ 13 ∣ t+1 → t.Prime →
    False := by decide +kernel
  by_cases hb : k < 4
  · have hh := H ⟨k,hb⟩
    dsimp only at hh
    rw [show 1226*k-1=p by omega] at hh
    exact (hh ht h3 h5 h7 h13 hp).elim
  · omega

set_option maxRecDepth 4096 in
theorem lower241 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : 241 ∣ p+1)
    (ht : p ≠ 13) (h3 : ¬ 3 ∣ p+1) (h5 : ¬ 5 ∣ p+1) (h7 : ¬ 7 ∣ p+1)
    (h13 : ¬ 13 ∣ p+1) : 1445 ≤ p := by
  obtain ⟨k,hk⟩ := two_mul_dvd_of_odd hp hp2 (by decide) hd
  have H : ∀ i : Fin 3, let t := 482*(i:ℕ)-1
    t ≠ 13 → ¬ 3 ∣ t+1 → ¬ 5 ∣ t+1 → ¬ 7 ∣ t+1 → ¬ 13 ∣ t+1 → t.Prime →
    False := by decide +kernel
  by_cases hb : k < 3
  · have hh := H ⟨k,hb⟩
    dsimp only at hh
    rw [show 482*k-1=p by omega] at hh
    exact (hh ht h3 h5 h7 h13 hp).elim
  · omega


def special : Finset ℕ := {43,241,967,5323}

theorem bigLeaf {q k j : ℕ} (hq : q.Prime) (hk : 1 ≤ k)
    (he : q+1 = 2^k*11^j) (hne : q ∉ special) :
    (j = 1 → 10 ≤ k) ∧ (j = 2 → 7 ≤ k) ∧ (j = 3 → 3 ≤ k) := by
  simp only [special,mem_insert,mem_singleton,not_or] at hne
  refine ⟨?_,?_,?_⟩
  · intro hj
    subst j
    by_contra! hlt
    have H : q = 2^k*11^1-1 := by omega
    interval_cases k <;> subst q <;> norm_num at hne <;> norm_num at hq
  · intro hj
    subst j
    by_contra! hlt
    have H : q = 2^k*11^2-1 := by omega
    interval_cases k <;> subst q <;> norm_num at hne <;> norm_num at hq
  · intro hj
    subst j
    by_contra! hlt
    have H : q = 2^k*11^3-1 := by omega
    interval_cases k
    · subst q; norm_num at hq
    · subst q; norm_num at hne

theorem capFiber {L : Finset ℕ} {β : ℕ → ℚ} {u : ℕ}
    (hB : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (hu : 3 ≤ u) (hf : ∀ q ∈ L, ∃ k, 1 ≤ k ∧ q+1=2^k*u) :
    ∏ q ∈ L, β q ≤ (u:ℚ)/((u:ℚ)-2) :=
  (prod_le_prod (fun p h => (hB p h).1.le) (fun p h => (hB p h).2)).trans
    (fiber_bound hu L hf)

set_option maxHeartbeats 1200000 in
theorem capLeaves {L : Finset ℕ} {β : ℕ → ℚ}
    (hLp : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hL11 : ∀ q ∈ L, 11 ∣ q + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 11)
    (hB : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q:ℚ)+1)/((q:ℚ)-1))
    (h1 : ∀ q, 1 ≤ β q) (h967 : β 967 ≤ 968/966) (h5323 : β 5323 ≤ 5324/5322) :
    ∏ q ∈ L, β q ≤ (β 43 * (β 241 * (968/966 * (5324/5322)))) *
      (5632/5630 * (7744/7742 * (5324/5322 * (14641/14638)))) := by
  have pos (q : ℕ) : 0 ≤ β q := zero_le_one.trans (h1 q)
  have nn (T : Finset ℕ) : 0 ≤ ∏ q ∈ T, β q := prod_nonneg (fun q _ => pos q)
  rw [← prod_filter_mul_prod_filter_not L (fun q => q ∈ special)]
  have hs : ∏ q ∈ L.filter (fun q => q ∈ special), β q ≤
      β 43 * (β 241 * (968/966 * (5324/5322))) := by
    refine (prod_le_prod_of_subset_of_one_le (f := β) (s := L.filter (fun q => q ∈ special))
      (show L.filter (fun q => q ∈ special) ⊆ special from fun q h => (mem_filter.mp h).2)
      (fun q _ => pos q) (fun q _ _ => h1 q)).trans ?_
    rw [special,prod_insert (by decide),prod_insert (by decide),prod_insert (by decide),prod_singleton]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul h967 h5323 (pos _) (by norm_num)) (pos _)) (pos _)
  refine mul_le_mul hs ?_ (nn _) (by have := pos 43; have := pos 241; positivity)
  let T := L.filter (fun q => q ∉ special)
  have forms : ∀ q ∈ T, ∃ k j : ℕ, 1 ≤ k ∧ 1 ≤ j ∧ q+1=2^k*11^j := by
    intro q hq
    have h := (mem_filter.mp hq).1
    apply zleaf_form (by decide : Nat.Prime 11) (by decide) (hLp q h).1 (hLp q h).2
    · exact fun c hc hc2 hd => mem_singleton.mpr ((hL11 q h).2 c hc hc2 hd)
    · rintro ⟨k,hk⟩
      have hd := (hL11 q h).1
      rw [hk] at hd
      exact (by decide : ¬ 11 ∣ 2) ((by decide : Nat.Prime 11).dvd_of_dvd_pow hd)
  choose! K J H using forms
  have big (q : ℕ) (h : q ∈ T) := bigLeaf (hLp q (mem_filter.mp h).1).1
    (H q h).1 (H q h).2.2 (mem_filter.mp h).2
  have aux (S : Finset ℕ) (sub : S ⊆ T) (q : ℕ) (hq : q ∈ S) :=
    hB q (mem_filter.mp (sub hq)).1
  let A := T.filter (fun q => ¬ J q = 1)
  let B := A.filter (fun q => ¬ J q = 2)
  let C := B.filter (fun q => ¬ J q = 3)
  have ha : A ⊆ T := filter_subset _ _
  have hb : B ⊆ T := (filter_subset _ _).trans ha
  have hc : C ⊆ T := (filter_subset _ _).trans hb
  have hf1 : ∏ q ∈ T.filter (fun q => J q = 1), β q ≤ 5632/5630 := by
    refine (capFiber (u := 5632) (aux _ (filter_subset (fun q => J q = 1) T)) (by decide) ?_).trans (by norm_num)
    intro q hq
    obtain ⟨h,hj⟩ := mem_filter.mp hq
    have := (big q h).1 hj
    refine ⟨K q-9,by omega,?_⟩
    rw [(H q h).2.2,hj,show 5632 = 2^9*11^1 by decide,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
  have hf2 : ∏ q ∈ A.filter (fun q => J q = 2), β q ≤ 7744/7742 := by
    refine (capFiber (u := 7744) (aux _ ((filter_subset (fun q => J q = 2) A).trans ha)) (by decide) ?_).trans (by norm_num)
    intro q hq
    obtain ⟨h,hj⟩ := mem_filter.mp hq
    have := (big q (ha h)).2.1 hj
    refine ⟨K q-6,by omega,?_⟩
    rw [(H q (ha h)).2.2,hj,show 7744 = 2^6*11^2 by decide,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
  have hf3 : ∏ q ∈ B.filter (fun q => J q = 3), β q ≤ 5324/5322 := by
    refine (capFiber (u := 5324) (aux _ ((filter_subset (fun q => J q = 3) B).trans hb)) (by decide) ?_).trans (by norm_num)
    intro q hq
    obtain ⟨h,hj⟩ := mem_filter.mp hq
    have := (big q (hb h)).2.2 hj
    refine ⟨K q-2,by omega,?_⟩
    rw [(H q (hb h)).2.2,hj,show 5324 = 2^2*11^3 by decide,← mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
  have hf4 : ∏ q ∈ C, β q ≤ 14641/14638 := by
    refine (prod_le_prod (fun q _ => pos q) (fun q h => (aux C hc q h).2)).trans ?_
    refine (zleaf_bound (z := 11) (by decide) 4 (by decide) C ?_).trans (by norm_num)
    intro q hq
    obtain ⟨hk,hj,he⟩ := H q (hc hq)
    simp only [C,B,A,mem_filter] at hq
    exact ⟨K q,J q,hk,by omega,he⟩
  change ∏ q ∈ T, β q ≤ _
  rw [← prod_filter_mul_prod_filter_not T (fun q => J q = 1)]
  refine mul_le_mul hf1 ?_ (nn _) (by norm_num)
  change ∏ q ∈ A, β q ≤ _
  rw [← prod_filter_mul_prod_filter_not A (fun q => J q = 2)]
  refine mul_le_mul hf2 ?_ (nn _) (by norm_num)
  change ∏ q ∈ B, β q ≤ _
  rw [← prod_filter_mul_prod_filter_not B (fun q => J q = 3)]
  exact mul_le_mul hf3 hf4 (nn _) (by norm_num)

theorem refined_contra {m e z : ℕ} {P : Finset ℕ} {zB : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hm : 20 ≤ m) (he : 6 ≤ e)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hzL : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2) →
        (∀ q ∈ L, z ∣ q + 1 ∧ ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = z) →
        (∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)) → ∏ q ∈ L, β q ≤ zB)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (z : ℚ) ^ 6) *
        ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047) * zB) < 2) :
    False := by
  have hK := prime_dvd_prime_pow (e := e) hz
  have hK0 : 0 < z ^ e := pow_pos hz.pos e
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK hK0 E β hB h4
  have hLpos : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq => by
    have hb := hB q (hLP hq)
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    exact ⟨by linarith [hb.1], hb.2⟩
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ¬ z ∣ q + 1)] at hmain
  have hM : ∏ q ∈ L.filter (fun q => ¬ z ∣ q + 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => two_pow_of_no_odd_prime (fun c hc hc2 hcd => by
        obtain ⟨hqL, hnd⟩ := Finset.mem_filter.mp hq
        have hcz : c = z := Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd)
        exact hnd (hcz ▸ hcd)))
      (fun q hq => hLpos q (Finset.mem_filter.mp hq).1) h1
  have hZ : ∏ q ∈ L.filter (fun q => ¬ ¬ z ∣ q + 1), β q ≤ zB := by
    refine hzL _ (fun q hq => hP q (hLP (Finset.mem_filter.mp hq).1))
      (fun q hq => by
        obtain ⟨hqL, hd⟩ := Finset.mem_filter.mp hq
        push Not at hd
        exact ⟨hd, fun c hc hc2 hcd => Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd)⟩)
      (fun q hq => hLpos q (Finset.mem_filter.mp hq).1)
  have hprod : (∏ q ∈ L.filter (fun q => ¬ z ∣ q + 1), β q) *
      (∏ q ∈ L.filter (fun q => ¬ ¬ z ∣ q + 1), β q) ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) * zB :=
    mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hLpos q (Finset.mem_filter.mp hq).1).1.le)
      (by have := h1.1; have := h1.2.1; have := h1.2.2.1; have := h1.2.2.2; positivity)
  have h2m : (1 + 1 / (2 : ℚ) ^ m) ≤ 1 + 1 / (2 : ℚ) ^ 20 := by
    have hpow : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have := one_div_le_one_div_of_le (by positivity : (0 : ℚ) < (2 : ℚ) ^ 20) hpow
    linarith
  have hze : ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) ≤ 1 + 1 / (z : ℚ) ^ 6 := by
    have hz1 : (1 : ℚ) ≤ z := by exact_mod_cast hz.one_le
    have hpow : (z : ℚ) ^ 6 ≤ (z : ℚ) ^ e := pow_le_pow_right₀ hz1 he
    have hpos : (0 : ℚ) < (z : ℚ) ^ 6 := by positivity
    have hpos2 : (0 : ℚ) < (z : ℚ) ^ e := by positivity
    have hdiv := one_div_le_one_div_of_le hpos hpow
    push_cast
    rw [add_div, div_self hpos2.ne']
    linarith
  have hfac : (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤
      (1 + 1 / (2 : ℚ) ^ 20) * (1 + 1 / (z : ℚ) ^ 6) :=
    mul_le_mul h2m hze (by positivity) (by positivity)
  have htot := mul_le_mul hfac hprod
    (mul_nonneg (Finset.prod_nonneg fun q hq => (hLpos q (Finset.mem_filter.mp hq).1).1.le)
      (Finset.prod_nonneg fun q hq => (hLpos q (Finset.mem_filter.mp hq).1).1.le))
    (by positivity)
  linarith


def beta (P : Finset ℕ) (p : ℕ) : ℚ :=
  if p ∉ P ∧ (p < 2 ∨ p = 43 ∨ p = 127 ∨ p = 241) then 1 else wt p

theorem onP {P : Finset ℕ} {p : ℕ} (h : p ∈ P) : beta P p = wt p :=
  if_neg (fun e => e.1 h)

theorem betaPos (P : Finset ℕ) (q : ℕ) (h : 2 ≤ q) : 1 ≤ beta P q := by
  unfold beta
  split
  · exact le_rfl
  · exact (le_add_of_nonneg_right (by positivity)).trans (w_range q h).1

def leaves (P : Finset ℕ) : ℚ :=
  (beta P 43 * (beta P 241 * (968/966 * (5324/5322)))) *
    (5632/5630 * (7744/7742 * (5324/5322 * (14641/14638))))

set_option maxHeartbeats 1500000 in
theorem small (P : Finset ℕ) (h : ¬ (43 ∈ P ∧ 127 ∈ P ∧ 241 ∈ P)) :
    (1+1/(2:ℚ)^20) * (1+1/(11:ℚ)^6) *
      ((beta P 3 * beta P 7 * beta P 31 * beta P 127) * (2048/2047) * leaves P) < 2 := by
  by_cases a : 43 ∈ P <;> by_cases b : 127 ∈ P <;> by_cases c : 241 ∈ P
  · exact (h ⟨a,b,c⟩).elim
  all_goals norm_num [leaves,beta,wt,a,b,c]

set_option maxHeartbeats 2500000 in
theorem force (m e : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 20 ≤ m) (hm2 : m%4=2) (he6 : 6 ≤ e) (he : e%4=2) (h13 : 13 ∉ P)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(m+1)*11^e*∏ p ∈ P,p) :
    43 ∈ P ∧ 127 ∈ P ∧ 241 ∈ P := by
  by_contra hn
  have hK := prime_dvd_prime_pow (e := e) (z := 11) (by decide)
  obtain ⟨S1,S2,S3,S4,_,S6,_,S8⟩ := facts hP hK E
  obtain ⟨h61d,h61P,_⟩ := z11_61_31 hP he E
  have h5m := five_dvd_two_pow_add_one hm2
  have h5P := S2 5 (by decide) (by decide) (by decide) h5m
  refine refined_contra (z := 11) (zB := leaves P) hP (by decide) hm he6 E
    (beta P) ?_ ?_ ?_ ?_ (small P hn)
  · intro p hp
    rw [onP hp]
    exact w_range p (hP p hp).1.two_le
  · intro p hp c hc hd hmin hne
    rw [onP hp,onP hc]
    rw [onP hc] at hne
    have hh := (hP p hp).1
    have ho := (hP p hp).2
    have h13p : p ≠ 13 := by rintro rfl; contradiction
    have h13d : ¬ 13 ∣ p+1 := fun h =>
      h13 (S1 13 (by decide) (by decide) (by decide) p hp h)
    have h5d := S4 5 (by decide) (by decide) (by decide) h5m p hp
    have h3d (h : 3 < c) : ¬ 3 ∣ p+1 :=
      fun h3 => h.not_ge (hmin 3 (by decide) (by decide) (by decide) h3)
    have h7d (h : 7 < c) : ¬ 7 ∣ p+1 :=
      fun h7 => h.not_ge (hmin 7 (by decide) (by decide) (by decide) h7)
    unfold wt at hne
    split_ifs at hne with c3 c5 c61 c31 c7 c223 c307 c613 c43 c127 c241
    · subst c
      have ep := S3 3 (by decide) (by decide) (by decide) p hp 5 h5P hd (by decide)
      subst p
      norm_num [wt]
    · subst c
      exact (h5d hd).elim
    · subst c
      exact (S8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    · subst c
      have ep := S3 31 (by decide) (by decide) (by decide) p hp 61 h61P hd (by decide)
      subst p
      norm_num [wt]
    · subst c
      have h49 := S6 7 (by decide) (by decide) (by decide) p hp
      rcases lower7 p hh ho hd h13p (h3d (by decide)) h5d h49 h13d with rfl|rfl|hl
      · norm_num [wt]
      · norm_num [wt]
      refine (mul_le_mul_of_nonneg_left (w_le (by decide) hl) (by positivity)).trans ?_
      norm_num [wt]
    · subst c
      have hl := lower223 p hh ho hd h13p (h3d (by decide)) h5d (h7d (by decide)) h13d
      refine (mul_le_mul_of_nonneg_left (w_le (by decide) hl) (by positivity)).trans ?_
      norm_num [wt]
    · subst c
      obtain ⟨k,hk⟩ := two_mul_dvd_of_odd hh ho (by decide) hd
      by_cases ep : p = 613
      · subst p
        norm_num [wt]
      have hl : 1227 ≤ p := by omega
      refine (mul_le_mul_of_nonneg_left (w_le (by decide) hl) (by positivity)).trans ?_
      norm_num [wt]
    · subst c
      have hl := lower613 p hh ho hd h13p (h3d (by decide)) h5d (h7d (by decide)) h13d
      refine (mul_le_mul_of_nonneg_left (w_le (by decide) hl) (by positivity)).trans ?_
      norm_num [wt]
    · subst c
      have hl := lower43 p hh ho hd h13p (h3d (by decide)) h5d (h7d (by decide)) h13d
      refine (mul_le_mul_of_nonneg_left (w_le (by decide) hl) (by positivity)).trans ?_
      norm_num [wt]
    · subst c
      have hl := lower127 p hh ho hd h13p (h3d (by decide)) h5d (h7d (by decide)) h13d
      refine (mul_le_mul_of_nonneg_left (w_le (by decide) hl) (by positivity)).trans ?_
      norm_num [wt]
    · subst c
      have hl := lower241 p hh ho hd h13p (h3d (by decide)) h5d (h7d (by decide)) h13d
      refine (mul_le_mul_of_nonneg_left (w_le (by decide) hl) (by positivity)).trans ?_
      norm_num [wt]
    · exact (hne rfl).elim
  · exact ⟨betaPos _ _ (by decide),betaPos _ _ (by decide),betaPos _ _ (by decide),
      betaPos _ _ (by decide)⟩
  · intro L hl hz hB
    exact capLeaves hl hz hB (fun q => by
      by_cases h : 2 ≤ q
      · exact betaPos P q h
      have hn : q ∉ P := fun t => h (hP q t).1.two_le
      simp [beta,hn,show q<2 from by omega]) (by norm_num [beta,wt])
      (by norm_num [beta,wt])

end ForceThree

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R2_H1_R1_H2_R2.H1 := ForceThree.force

