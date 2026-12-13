import OMAReductions.R_OeisA214560_conjecture_R3
import Mathlib

/-! Half-length candidate sets. The split is at k+1 for roots
in [2^k,2^(k+1)). Two low zero bits of odd squares are forced.
Uses: #1809620 (counting by missing positions) and #1037041
(the split for four-zero squares). Digit lemmas by @julianibarz. -/
namespace HalfSquare
open Finset OeisA214560

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/OeisA214560.conjecture.R2.lean#L28-L71 (via LTS Wiki)
lemma missing_binary_powers (m : ℕ) :
    ∃ es : List ℕ,
      es.length = (Nat.digits 2 m).count 0 ∧ es.Pairwise (· < ·) ∧
      (∀ e ∈ es, e + 1 < (Nat.digits 2 m).length) ∧
      m + (es.map (fun e => 2 ^ e)).sum + 1 = 2 ^ (Nat.digits 2 m).length := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ 1
    · interval_cases m <;> exact ⟨[], by simp⟩
    have hd := Nat.digits_def' (by norm_num : 1 < (2 : ℕ)) (show 0 < m by omega)
    obtain ⟨es, hlen, horder, hrange, heq⟩ := ih (m / 2) (by omega)
    change m / 2 + (es.map (HPow.hPow (2 : ℕ))).sum + 1 = _ at heq
    have hsorted : (es.map Nat.succ).Pairwise (· < ·) :=
      List.pairwise_map.mpr (horder.imp (fun h => Nat.succ_lt_succ h))
    have hinside : ∀ e ∈ es.map Nat.succ, e + 1 < (Nat.digits 2 m).length := by
      intro e he
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      rw [hd, List.length_cons]
      exact Nat.succ_lt_succ (hrange f hf)
    have hlength : 0 < (Nat.digits 2 (m / 2)).length := by
      rw [Nat.digits_def' (by norm_num : 1 < (2 : ℕ)) (show 0 < m / 2 by omega)]
      simp
    by_cases hbit : m % 2 = 0
    · refine ⟨0 :: es.map Nat.succ, ?_, ?_, ?_, ?_⟩
      · simpa [hd, hbit] using hlen
      · refine List.pairwise_cons.mpr ⟨?_, hsorted⟩
        intro e he
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp he
        exact Nat.succ_pos f
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · simpa [hd] using hlength
        · exact hinside e he
      · simp only [List.map_cons, List.sum_cons, pow_zero, List.map_map, Function.comp_def,
          Nat.succ_eq_add_one, hd, List.length_cons, pow_succ']
        rw [List.sum_map_mul_left]
        omega
    · have hbit : m % 2 = 1 := by omega
      refine ⟨es.map Nat.succ, ?_, hsorted, hinside, ?_⟩
      · simpa [hd, hbit] using hlen
      · simp only [List.map_map, Function.comp_def, Nat.succ_eq_add_one,
          hd, List.length_cons, pow_succ']
        rw [List.sum_map_mul_left]
        omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddae9a7d9f578bacbcf0740d5028b0dbf0acdda/reductions/OeisA214560.conjecture.R2.lean#L73-L97 (via LTS Wiki)
lemma odd_square_tail {t : ℕ} (ht : Odd t) (ht1 : 1 < t) :
    ∃ q : ℕ, t ^ 2 = 8 * q + 1 ∧ OeisA214560.a t = (Nat.digits 2 q).count 0 + 2 := by
  obtain ⟨u, hu⟩ := ht
  have hparity : 2 ∣ u * (u + 1) := by
    rcases Nat.even_or_odd u with h | h
    · exact dvd_mul_of_dvd_left h.two_dvd _
    · exact dvd_mul_of_dvd_right h.add_one.two_dvd _
  obtain ⟨q, hq⟩ := hparity
  have hsq : t ^ 2 = 8 * q + 1 := by
    calc
      t ^ 2 = 4 * (u * (u + 1)) + 1 := by rw [hu]; ring
      _ = 8 * q + 1 := by rw [hq]; ring
  have hqpos : q ≠ 0 := by
    have ht2 : 2 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have htwo : 1 < (2 : ℕ) := by norm_num
  have hd0 : Nat.digits 2 (2 * q) = 0 :: Nat.digits 2 q :=
    Nat.digits_base_mul htwo (Nat.pos_of_ne_zero hqpos)
  have hd00 : Nat.digits 2 (2 * (2 * q)) = 0 :: Nat.digits 2 (2 * q) :=
    Nat.digits_base_mul htwo (by positivity)
  have hd1 : Nat.digits 2 (1 + 2 * (2 * (2 * q))) = 1 :: Nat.digits 2 (2 * (2 * q)) :=
    Nat.digits_add 2 htwo 1 _ (by norm_num) (Or.inl one_ne_zero)
  have hdigits : Nat.digits 2 (t ^ 2) = 1 :: 0 :: 0 :: Nat.digits 2 q := by
    rw [hsq, show 8 * q + 1 = 1 + 2 * (2 * (2 * q)) by omega, hd1, hd00, hd0]
  exact ⟨q, hsq, by simp [OeisA214560.a, show t ≠ 0 by omega, hdigits]⟩

theorem encode (n k r : ℕ) (hk : 2 ≤ k) (lo : 2^k ≤ n) (hi : n < 2^(k+1))
    (odd : Odd n) (few : a n ≤ r+2) :
    ∃ (L : ℕ) (S : Finset ℕ), L ∈ Icc (2*k+1) (2*k+2) ∧
      S ⊆ Ico 3 (L-1) ∧ S.card ≤ r ∧ n^2+7+∑ e ∈ S, 2^e = 2^L := by
  have b := Nat.pow_le_pow_right (by decide : 0<2) hk
  obtain ⟨q,hq,count⟩ := odd_square_tail odd (by omega)
  obtain ⟨es,len,sorted,below,h⟩ := missing_binary_powers q
  let l := (Nat.digits 2 q).length
  let A := es.toFinset
  let S := A.image (fun i => i+3)
  have size : S.card ≤ r := by
    refine card_image_le.trans ?_
    unfold A
    rw [List.card_toFinset, sorted.nodup.dedup]
    omega
  have eq : n^2+7+∑ e ∈ S, 2^e = 2^(l+3) := by
    unfold S
    rw [sum_image (by intro i hi j hj eq; dsimp at eq; omega)]
    simp only [pow_add]
    rw [← sum_mul, List.sum_toFinset _ sorted.nodup]
    change q + (es.map (fun e => 2^e)).sum + 1 = 2^l at h
    omega
  refine ⟨l+3,S,mem_Icc.mpr ⟨?_,?_⟩,?_,size,eq⟩
  · have u := Nat.pow_le_pow_left lo 2
    rw [← pow_mul,mul_comm k 2] at u
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  · have u := Nat.pow_lt_pow_left hi (by decide : (2:ℕ) ≠ 0)
    rw [← pow_mul,show (k+1)*2=(2*k-1)+3 by omega,pow_add] at u
    have qlt : q < 2^(2*k-1) := by omega
    have len' : l ≤ 2*k-1 := (Nat.digits_length_le_iff (by decide : 1 < 2) q).mpr qlt
    omega
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have u : i+1 < l := below i (List.mem_toFinset.mp hi)
    exact mem_Ico.mpr (by omega)

theorem candidates (k r n : ℕ) (hk : 2 ≤ k) (lo : 2^k ≤ n) (hi : n < 2^(k+1))
    (odd : Odd n) (few : a n ≤ r+2) :
    (∃ (L : ℕ) (U : Finset ℕ), L ∈ Icc (2*k+1) (2*k+2) ∧
      U ⊆ Ico (k+1) (L-1) ∧ U.card ≤ r/2 ∧
      n = Nat.sqrt (2^L - ∑ e ∈ U, 2^e)) ∨
    (∃ V : Finset ℕ, V ⊆ Ico 3 (k+1) ∧ V.card ≤ r/2 ∧
      2^(k+1) ∣ n^2+7+∑ e ∈ V, 2^e) := by
  obtain ⟨L,S,hL,sub,size,eq⟩ := encode n k r hk lo hi odd few
  let V := S.filter (· < k+1)
  let U := S.filter (fun i => ¬i < k+1)
  have sz : V.card + U.card = S.card := card_filter_add_card_filter_not _
  have split : (∑ e ∈ V, 2^e) + (∑ e ∈ U, 2^e) = ∑ e ∈ S, 2^e :=
    sum_filter_add_sum_filter_not _ _ _
  have vsub : V ⊆ Ico 3 (k+1) := by
    intro i hi
    obtain ⟨m,h⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨(mem_Ico.mp (sub m)).1,h⟩
  have usub : U ⊆ Ico (k+1) (L-1) := by
    intro i hi
    obtain ⟨m,h⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨le_of_not_gt h,(mem_Ico.mp (sub m)).2⟩
  by_cases small : V.card ≤ r/2
  · right
    refine ⟨V,vsub,small,?_⟩
    have a : 2^(k+1) ∣ (2:ℕ)^L :=
      pow_dvd_pow _ (by have := (mem_Icc.mp hL).1; omega)
    have b : 2^(k+1) ∣ ∑ e ∈ U, 2^e :=
      dvd_sum fun i hi => pow_dvd_pow _ (mem_Ico.mp (usub hi)).1
    rw [← eq,← split,← add_assoc] at a
    exact (Nat.dvd_add_iff_left b).mpr a
  left
  refine ⟨L,U,hL,usub,by omega,?_⟩
  have bound : 7+(∑ e ∈ V, 2^e) < 2^(k+1) := by
    have le := sum_le_sum_of_subset (f := fun i : ℕ => 2^i) vsub
    have ext := sum_range_add_sum_Ico (fun i : ℕ => 2^i) (by omega : 3 ≤ k+1)
    rw [Nat.geomSum_eq (by decide), Nat.geomSum_eq (by decide)] at ext
    norm_num at ext
    have := Nat.two_pow_pos (k+1)
    omega
  apply Nat.le_antisymm
  · rw [Nat.le_sqrt,← sq]
    omega
  · apply Nat.le_of_lt_succ
    rw [Nat.sqrt_lt,show (n+1)*(n+1) = n^2 + 2*n+1 by ring]
    rw [pow_succ] at bound
    omega

theorem unique_low (k u v w : ℕ)
    (u0 : 2^k ≤ u) (u1 : u < 2^(k+1)) (v0 : 2^k ≤ v) (v1 : v < 2^(k+1))
    (odd : Odd u) (same : u%4=v%4)
    (a : 2^(k+1) ∣ u^2+w) (b : 2^(k+1) ∣ v^2+w) : u=v := by
  have half : ∃ t : ℕ, u+v=2*t ∧ Odd t := by
    have := Nat.odd_iff.mp odd
    refine ⟨(u+v)/2,by omega,Nat.odd_iff.mpr (by omega)⟩
  obtain ⟨t,eq,h⟩ := half
  have cop := (Nat.coprime_two_left.mpr h).pow_left k
  have one (x y : ℕ) (l : y ≤ x) (e : x+y=2*t)
      (hx : 2^k ≤ y) (hy : x < 2^(k+1))
      (s : 2^(k+1) ∣ x^2+w) (r : 2^(k+1) ∣ y^2+w) : x=y := by
    have d := Nat.dvd_sub s r
    rw [Nat.add_sub_add_right, Nat.sq_sub_sq, e, mul_assoc, pow_succ'] at d
    have u := cop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) d)
    rw [pow_succ] at hy
    by_contra ne
    have := Nat.le_of_dvd (by omega : 0<x-y) u
    omega
  rcases le_total v u with l|l
  · exact one u v l eq v0 u1 a b
  · exact (one v u l (by omega) u0 v1 b a).symm

def positions (T : Finset ℕ) (m : ℕ) := (range (m+1)).biUnion fun i => T.powersetCard i

theorem mem_pos {S T : Finset ℕ} {m : ℕ} (h : S ⊆ T) (b : S.card ≤ m) :
    S ∈ positions T m :=
  mem_biUnion.mpr ⟨S.card,mem_range.mpr (by omega),mem_powersetCard.mpr ⟨h,rfl⟩⟩

theorem positions_bound (T : Finset ℕ) (m : ℕ) :
    (positions T m).card ≤ ∑ j ∈ range (m+1), T.card.choose j := by
  unfold positions
  exact card_biUnion_le.trans (by simp)

theorem shell_bound (k r : ℕ) (hk : 2 ≤ k) :
    ((Ico (2^k) (2^(k+1))).filter fun n => Odd n ∧ a n ≤ r+2).card ≤
    2*(∑ j ∈ range (r/2+1), k.choose j) +
    2*(∑ j ∈ range (r/2+1), (k-2).choose j) := by
  let T := positions (Ico (k+1) (2*k+1)) (r/2)
  let W := positions (Ico 3 (k+1)) (r/2)
  let A := (Icc (2*k+1) (2*k+2) ×ˢ T).image
    (fun z => Nat.sqrt (2^z.1 - ∑ e ∈ z.2, 2^e))
  let B (V : Finset ℕ) := (Ico (2^k) (2^(k+1))).filter
    (fun n => Odd n ∧ 2^(k+1) ∣ n^2+7+∑ e ∈ V, 2^e)
  have size (V : Finset ℕ) : (B V).card ≤ 2 := by
    have m : Set.MapsTo (fun n : ℕ => n%4) ↑(B V) ↑({1,3} : Finset ℕ) := by
      intro n hn
      have := Nat.odd_iff.mp (mem_filter.mp hn).2.1
      simp only [mem_coe,mem_insert,mem_singleton]
      omega
    refine le_trans (card_le_card_of_injOn _ m ?_) card_le_two
    intro u hu v hv e
    obtain ⟨a,b,c⟩ := mem_filter.mp hu
    obtain ⟨d,_,f⟩ := mem_filter.mp hv
    rw [add_assoc] at c f
    exact unique_low k u v _ (mem_Ico.mp a).1 (mem_Ico.mp a).2
      (mem_Ico.mp d).1 (mem_Ico.mp d).2 b e c f
  have ca : A.card ≤ 2*(∑ j ∈ range (r/2+1), k.choose j) := by
    apply card_image_le.trans
    have u := positions_bound (Ico (k+1) (2*k+1)) (r/2)
    rw [Nat.card_Ico,show 2*k+1-(k+1)=k by omega] at u
    rw [card_product,Nat.card_Icc,show 2*k+2+1-(2*k+1)=2 by omega]
    exact Nat.mul_le_mul_left _ u
  have cb : (W.biUnion B).card ≤ 2*(∑ j ∈ range (r/2+1), (k-2).choose j) := by
    have u := positions_bound (Ico 3 (k+1)) (r/2)
    rw [Nat.card_Ico,show k+1-3=k-2 by omega] at u
    refine card_biUnion_le.trans ((sum_le_sum (fun V _ => size V)).trans ?_)
    rw [sum_const,smul_eq_mul,mul_comm]
    exact Nat.mul_le_mul_left _ u
  refine le_trans (card_le_card (t := A ∪ W.biUnion B) ?_)
    ((card_union_le _ _).trans (Nat.add_le_add ca cb))
  intro n hn
  obtain ⟨m,odd,few⟩ := mem_filter.mp hn
  obtain ⟨l,h⟩ := mem_Ico.mp m
  rcases candidates k r n hk l h odd few with ⟨L,U,hL,sub,sz,eq⟩|⟨V,sub,sz,dv⟩
  · have u : U ⊆ Ico (k+1) (2*k+1) := by
      intro i hi
      have := mem_Icc.mp hL
      have := mem_Ico.mp (sub hi)
      exact mem_Ico.mpr (by omega)
    exact mem_union_left _ (mem_image.mpr ⟨(L,U),mem_product.mpr ⟨hL,mem_pos u sz⟩,eq.symm⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨V,mem_pos sub sz,mem_filter.mpr ⟨m,odd,dv⟩⟩)

end HalfSquare

theorem OMA.solution : OMA.R_OeisA214560_conjecture_R3.H1 := by
  exact HalfSquare.candidates

