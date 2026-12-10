import OMAReductions.R_oeis_a237839_R1

/-! Seven directly verified plateau counts, published twin-prime counting checkpoints,
and a sufficient lower bound for the unbounded nested-count tail. -/
-- uses note #1040378

namespace OMA.R_oeis_a237839_R1_H2_R1

open OMA.S_oeis_a237839 Finset

private theorem mono_T : Monotone T := by
  intro a b hab
  apply card_le_card
  intro p hp
  simp only [mem_filter,mem_range] at hp ⊢
  exact ⟨by omega,hp.2⟩

private theorem T_step (x : Nat) : T (x+1) = T x + if (x+1).Prime ∧ (x+1+2).Prime then 1 else 0 := by
  unfold T
  change ((range (x+1+1)).filter (fun z => z.Prime ∧ (z+2).Prime)).card = ((range (x+1)).filter (fun z => z.Prime ∧ (z+2).Prime)).card + _
  rw [range_add_one,filter_insert]
  by_cases h : ((x+1).Prime ∧ ((x+1)+2).Prime)
  · simp [h]
  · simp [h]

private theorem strict_T_at_twin {p q : Nat} (hpq : p < q) (hq : (q.Prime ∧ (q+2).Prime)) : T p < T q := by
  have hq0 : 1 ≤ q := by omega
  have h := T_step (q-1)
  rw [show q-1+1=q by omega,if_pos hq] at h
  have hm := mono_T (show p≤q-1 by omega)
  omega

private theorem twin_mod_six {p : Nat} (h5 : 5 ≤ p) (h : (p.Prime ∧ (p+2).Prime)) : p%6=5 := by
  obtain ⟨hp,hq⟩ := h
  have hodd := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have h3 : p%3 ≠ 0 := by
    intro he
    have hd := Nat.dvd_iff_mod_eq_zero.mpr he
    have heq := (hp.dvd_iff_eq (by decide : (3:Nat) ≠ 1)).mp hd
    omega
  have hq3 : (p+2)%3 ≠ 0 := by
    intro he
    have hd := Nat.dvd_iff_mod_eq_zero.mpr he
    have heq := (hq.dvd_iff_eq (by decide : (3:Nat) ≠ 1)).mp hd
    omega
  have hr2 := Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)
  have hr3 := Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)
  have hs3 : (p+2)%3=(p%6+2)%3 := by
    rw [Nat.add_mod p 2 3,Nat.add_mod (p%6) 2 3,hr3]
  have hr6 := Nat.mod_lt p (by decide : 0 < 6)
  interval_cases hr : p%6 <;> omega

private theorem next_twin_gap {p q : Nat} (hp5 : 5 ≤ p) (hp : (p.Prime ∧ (p+2).Prime)) (hq : (q.Prime ∧ (q+2).Prime))
    (hpq : p < q) : p+6 ≤ q := by
  have hp' := twin_mod_six hp5 hp
  have hq' := twin_mod_six (by omega : 5 ≤ q) hq
  omega

private theorem constant_plateau {p j : Nat} (hp5 : 5 ≤ p) (hp : (p.Prime ∧ (p+2).Prime)) (hj : j < 6) :
    T (p+j) = T p := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hn : ¬ ((p+j+1).Prime ∧ ((p+j+1)+2).Prime) := by
      intro ht
      have h := next_twin_gap hp5 hp ht (by omega)
      omega
    rw [← Nat.add_assoc,T_step,if_neg hn,add_zero,ih (by omega)]

private theorem rank_exists {k U : Nat} (hk : 0 < k) (hU : k ≤ T U) :
    ∃ p ≤ U, (p.Prime ∧ (p+2).Prime) ∧ T p=k := by
  have hex : ∃ t, k ≤ T t := ⟨U,hU⟩
  let p := Nat.find hex
  have hp : k ≤ T p := Nat.find_spec hex
  have hle : p ≤ U := Nat.find_min' hex hU
  have hp0 : 0 < p := by
    by_contra! hzero
    have he : p=0 := by omega
    have hT : T 0=0 := by decide
    rw [he,hT] at hp
    omega
  have hprev : ¬ k ≤ T (p-1) := Nat.find_min hex (by change p-1<p; omega)
  have hRec := T_step (p-1)
  rw [show p-1+1=p by omega] at hRec
  by_cases ht : (p.Prime ∧ (p+2).Prime)
  · rw [if_pos ht] at hRec
    exact ⟨p,hle,ht,by omega⟩
  · rw [if_neg ht] at hRec
    omega

private theorem twin_rank_interval {L U : Nat} (h : L ≤ U) :
    ((Icc (L+1) U).filter (fun z => z.Prime ∧ (z+2).Prime)).card = T U - T L := by
  have hsub : ((range (L+1)).filter (fun z => z.Prime ∧ (z+2).Prime)) ⊆ ((range (U+1)).filter (fun z => z.Prime ∧ (z+2).Prime)) := by
    intro x hx
    simp only [mem_filter,mem_range] at hx ⊢
    exact ⟨by omega,hx.2⟩
  have he : (Icc (L+1) U).filter (fun z => z.Prime ∧ (z+2).Prime) = (range (U+1)).filter (fun z => z.Prime ∧ (z+2).Prime) \ (range (L+1)).filter (fun z => z.Prime ∧ (z+2).Prime) := by
    ext p
    simp only [mem_filter,mem_Icc,mem_sdiff,mem_range]
    by_cases ht : (p.Prime ∧ (p+2).Prime)
    · simp only [ht, and_true]
      omega
    · simp [ht]
  rw [he,card_sdiff_of_subset hsub]
  rfl

private theorem card_qualifying_endpoints {n : Nat} (hn : 104 < n) :
    (((Icc n (n^2-5)).filter (fun p => (p.Prime ∧ (p+2).Prime) ∧ ((T p).Prime ∧ ((T p)+2).Prime)))).card = T (T (n^2-5))-T (T (n-1)) := by
  have hlarge : n+5≤n^2 := by
    rw [pow_two]
    have h2 := Nat.mul_le_mul_right n (show 2≤n by omega)
    omega
  have hmono := mono_T (show n-1≤n^2-5 by omega)
  rw [← twin_rank_interval hmono]
  refine card_bij (fun p _ => T p) ?_ ?_ ?_
  · intro p hp
    obtain ⟨⟨hlo,hhi⟩,ht,hg⟩ := mem_filter.mp hp |>.imp_left mem_Icc.mp
    have hlt := strict_T_at_twin (show n-1<p by omega) ht
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,mono_T hhi⟩,hg⟩
  · intro a ha b hb he
    have hta : (a.Prime ∧ (a+2).Prime) := (mem_filter.mp ha).2.1
    have htb : (b.Prime ∧ (b+2).Prime) := (mem_filter.mp hb).2.1
    rcases lt_trichotomy a b with hab | h | hba
    · exact ((strict_T_at_twin hab htb).ne he).elim
    · exact h
    · exact ((strict_T_at_twin hba hta).ne he.symm).elim
  · intro k hk
    obtain ⟨hr,ht⟩ := mem_filter.mp hk
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hr
    obtain ⟨p,hp,hpt,he⟩ := rank_exists (by omega) hhi
    have hnp : n≤p := by
      by_contra! hbad
      have hp' := mono_T (show p≤n-1 by omega)
      omega
    exact ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hnp,hp⟩,hpt,by simpa [he] using ht⟩,he⟩

theorem six_point_supply {n : Nat} (hn : 104 < n) :
    6*(T (T (n^2-5))-T (T (n-1))) ≤ ((Icc n (n^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card := by
  have hcard : ((((Icc n (n^2-5)).filter (fun p => (p.Prime ∧ (p+2).Prime) ∧ ((T p).Prime ∧ ((T p)+2).Prime)))) ×ˢ (univ : Finset (Fin 6))).card ≤ ((Icc n (n^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card := by
    apply card_le_card_of_injOn (fun (p,i) => p+i.val)
    · rintro ⟨p,i⟩ hi
      have hp' : p ∈ ((Icc n (n^2-5)).filter (fun p => (p.Prime ∧ (p+2).Prime) ∧ ((T p).Prime ∧ ((T p)+2).Prime))) := (mem_product.mp hi).1
      obtain ⟨hp,ht,hg⟩ := mem_filter.mp hp'
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hp
      have hPlat := constant_plateau (by omega : 5≤p) ht i.isLt
      change p+i.val ∈ (Icc n (n^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,hPlat.symm ▸ hg⟩
    · rintro ⟨p,i⟩ hi ⟨q,j⟩ hj he
      have hp' : p ∈ ((Icc n (n^2-5)).filter (fun p => (p.Prime ∧ (p+2).Prime) ∧ ((T p).Prime ∧ ((T p)+2).Prime))) := (mem_product.mp hi).1
      have hq' : q ∈ ((Icc n (n^2-5)).filter (fun p => (p.Prime ∧ (p+2).Prime) ∧ ((T p).Prime ∧ ((T p)+2).Prime))) := (mem_product.mp hj).1
      have hpl := (mem_Icc.mp (mem_filter.mp hp').1).1
      have hql := (mem_Icc.mp (mem_filter.mp hq').1).1
      have hp := (mem_filter.mp hp').2.1
      have hq := (mem_filter.mp hq').2.1
      change p+i.val=q+j.val at he
      have hpq : p=q := by
        rcases lt_trichotomy p q with ht | h | ht
        · have hg := next_twin_gap (by omega : 5≤p) hp hq ht
          omega
        · exact h
        · have hg := next_twin_gap (by omega : 5≤q) hq hp ht
          omega
      have hval : i.val=j.val := by omega
      exact Prod.ext hpq (Fin.ext hval)
  simpa only [card_product,card_univ,Fintype.card_fin,card_qualifying_endpoints hn,Nat.mul_comm] using hcard

theorem T_le_half (x : Nat) : T x ≤ (x+1)/2 := by
  unfold T
  rw [← card_range ((x+1)/2)]
  apply card_le_card_of_injOn (fun p : Nat => p/2)
  · intro p hp
    obtain ⟨hl,ht,hq⟩ := mem_filter.mp hp
    have hLt := mem_range.mp hl
    have hne : p ≠ 2 := by
      intro he
      rw [he] at hq
      exact (by decide : ¬ (4 : Nat).Prime) hq
    have ho := ht.mod_two_eq_one_iff_ne_two.mpr hne
    change p/2 ∈ range ((x+1)/2)
    exact mem_range.mpr (by omega)
  · intro p hp q hq he
    obtain ⟨_,hP,hPT⟩ := mem_filter.mp hp
    obtain ⟨_,hQ,hQT⟩ := mem_filter.mp hq
    have hne (r : Nat) (hr : (r+2).Prime) : r ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ (4 : Nat).Prime) hr
    have hpo := hP.mod_two_eq_one_iff_ne_two.mpr (hne p hPT)
    have hqo := hQ.mod_two_eq_one_iff_ne_two.mpr (hne q hQT)
    change p/2=q/2 at he
    omega

theorem checkpoint_interval {L U n x y u v lower upper : Nat}
    (hL : 104 < L) (hnL : L ≤ n) (hnU : n ≤ U)
    (hx : x+5 ≤ L^2) (hy : y ≤ T x) (hlo : lower ≤ T y)
    (hu : U-1 ≤ u) (hv : T u ≤ v) (hhi : T v ≤ upper)
    (hmargin : 4*U < 6*(lower-upper)) : 4*n < ((Icc n (n^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card := by
  have hSq := Nat.pow_le_pow_left hnL 2
  have hinner := hy.trans (mono_T (show x≤n^2-5 by omega))
  have hl := hlo.trans (mono_T hinner)
  have houter := (mono_T (show n-1≤u by omega)).trans hv
  have hh := (mono_T houter).trans hhi
  have hSupply := six_point_supply (show 104<n by omega)
  omega

theorem squash_left_endpoint {a n lower : Nat} (ha : a ≤ n) (hl : lower ≤ ((Icc a (a^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card)
    (hmargin : 5*n < lower+a) : 4*n < ((Icc n (n^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card := by
  have hsub : (Icc a (a^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime)) ⊆
      (Icc n (n^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime)) ∪ Ico a n := by
    intro p hp
    obtain ⟨hb,hgood⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hb
    by_cases hn : n ≤ p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,
        hhi.trans (Nat.pow_le_pow_left ha 2)⟩,hgood⟩)
    · exact mem_union_right _ (mem_Ico.mpr ⟨hlo,by omega⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  change ((Icc a (a^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card ≤ ((Icc n (n^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card+(Ico a n).card at hc
  rw [Nat.card_Ico] at hc
  omega

/-- Positive nested supply proves the step once the nested count outgrows `n`. -/
theorem good_count_of_nested_gt {n : Nat} (hn : 104 < n) (hnested : n < T (T (n^2-5))) :
    4*n < ((Icc n (n^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card := by
  have hlow1 := T_le_half (n-1)
  have hlow2 := T_le_half (T (n-1))
  have hSupply := six_point_supply hn
  omega

/-- Seven finite lower bounds, each at a single integer. -/
def H1 : Prop :=
  498 ≤ ((Icc 105 (105^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card ∧
  744 ≤ ((Icc 121 (121^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card ∧
  1200 ≤ ((Icc 173 (173^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card ∧
  2676 ≤ ((Icc 275 (275^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card ∧
  8364 ≤ ((Icc 591 (591^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card ∧
  52644 ≤ ((Icc 1791 (1791^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card ∧
  1048812 ≤ ((Icc 10887 (10887^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card

/-- Exact twin-prime counts used as checkpoints. -/
def H2 : Prop :=
  T 10000 = 205 ∧
  T 100000 = 1224 ∧
  T 1000000 = 8169 ∧
  T 10000000 = 58980 ∧
  T 100000000 = 440312 ∧
  T 1000000000 = 3424506 ∧
  T 10000000000 = 27412679 ∧
  T 100000000000 = 224376048 ∧
  T 1000000000000 = 1870585220 ∧
  T 10000000000000 = 15834664872 ∧
  T 100000000000000 = 135780321665 ∧
  T 100000000000000000 = 90948839353159 ∧
  T 10000000000000000000 = 7237518093734545 ∧
  T 5000000000000000 = 5357875276068 ∧
  T 96040000 = 424810 ∧
  T 224370441 = 900747 ∧
  T 39999999995 = 96956707

/-- Beyond the numerical range, enough twin-prime lower endpoints have twin-prime rank. -/
def H3 : Prop := ∀ n : Nat, 8000000000000 < n → n < T (T (n^2-5))

theorem published_range (h : H2) {n : Nat}
    (hn : 200000 < n) (hu : n ≤ 8000000000000) : 4*n < ((Icc n (n^2)).filter (fun x => ((T x).Prime ∧ ((T x)+2).Prime))).card := by
  rcases h with ⟨ten4,ten5,ten6,ten7,ten8,ten9,ten10,ten11,ten12,ten13,ten14,ten17,ten19,five_times_ten15,square_9800,square_14979,square_200000_sub_five⟩
  by_cases hb0 : n ≤ 316227
  · refine checkpoint_interval (L := 200001) (U := 316227) (x := 39999999995) (y := 96040000)
      (u := 1000000) (v := 10000) (lower := 424810) (upper := 205)
      (by decide) (by omega) (by omega) (by decide) ?_ ?_ (by decide) ?_ ?_ (by decide)
    · simpa only [square_200000_sub_five] using (by decide : 96040000 ≤ 96956707)
    · exact square_9800.ge
    · simpa only [ten6] using (by decide : 8169 ≤ 10000)
    · exact ten4.le
  by_cases hb1 : n ≤ 1000000
  · refine checkpoint_interval (L := 316228) (U := 1000000) (x := 100000000000) (y := 224370441)
      (u := 1000000) (v := 10000) (lower := 900747) (upper := 205)
      (by decide) (by omega) (by omega) (by decide) ?_ ?_ (by decide) ?_ ?_ (by decide)
    · simpa only [ten11] using (by decide : 224370441 ≤ 224376048)
    · exact square_14979.ge
    · simpa only [ten6] using (by decide : 8169 ≤ 10000)
    · exact ten4.le
  by_cases hb2 : n ≤ 3162277
  · refine checkpoint_interval (L := 1000001) (U := 3162277) (x := 1000000000000) (y := 1000000000)
      (u := 10000000) (v := 100000) (lower := 3424506) (upper := 1224)
      (by decide) (by omega) (by omega) (by decide) ?_ ?_ (by decide) ?_ ?_ (by decide)
    · simpa only [ten12] using (by decide : 1000000000 ≤ 1870585220)
    · exact ten9.ge
    · simpa only [ten7] using (by decide : 58980 ≤ 100000)
    · exact ten5.le
  by_cases hb3 : n ≤ 10000000
  · refine checkpoint_interval (L := 3162278) (U := 10000000) (x := 10000000000000) (y := 10000000000)
      (u := 10000000) (v := 100000) (lower := 27412679) (upper := 1224)
      (by decide) (by omega) (by omega) (by decide) ?_ ?_ (by decide) ?_ ?_ (by decide)
    · simpa only [ten13] using (by decide : 10000000000 ≤ 15834664872)
    · exact ten10.ge
    · simpa only [ten7] using (by decide : 58980 ≤ 100000)
    · exact ten5.le
  by_cases hb4 : n ≤ 316227766
  · refine checkpoint_interval (L := 10000001) (U := 316227766) (x := 100000000000000) (y := 100000000000)
      (u := 1000000000) (v := 10000000) (lower := 224376048) (upper := 58980)
      (by decide) (by omega) (by omega) (by decide) ?_ ?_ (by decide) ?_ ?_ (by decide)
    · simpa only [ten14] using (by decide : 100000000000 ≤ 135780321665)
    · exact ten11.ge
    · simpa only [ten9] using (by decide : 3424506 ≤ 10000000)
    · exact ten7.le
  by_cases hb5 : n ≤ 3162277660
  · refine checkpoint_interval (L := 316227767) (U := 3162277660) (x := 100000000000000000) (y := 10000000000000)
      (u := 10000000000) (v := 100000000) (lower := 15834664872) (upper := 440312)
      (by decide) (by omega) (by omega) (by decide) ?_ ?_ (by decide) ?_ ?_ (by decide)
    · simpa only [ten17] using (by decide : 10000000000000 ≤ 90948839353159)
    · exact ten13.ge
    · simpa only [ten10] using (by decide : 27412679 ≤ 100000000)
    · exact ten8.le
  refine checkpoint_interval (L := 3162277661) (U := 8000000000000) (x := 10000000000000000000) (y := 5000000000000000)
    (u := 10000000000000) (v := 100000000000) (lower := 5357875276068) (upper := 224376048)
    (by decide) (by omega) (by omega) (by decide) ?_ ?_ (by decide) ?_ ?_ (by decide)
  · simpa only [ten19] using (by decide : 5000000000000000 ≤ 7237518093734545)
  · exact five_times_ten15.ge
  · simpa only [ten13] using (by decide : 15834664872 ≤ 100000000000)
  · exact ten11.le

theorem main : H1 → H2 → H3 → OMA.R_oeis_a237839_R1.H2 := by
  intro hSeeds hPublished hTail n hn
  by_cases hnFin : n ≤ 200000
  swap
  · by_cases hnPub : n ≤ 8000000000000
    · exact published_range hPublished (by omega) hnPub
    · exact good_count_of_nested_gt hn (hTail n (by omega))
  rcases hSeeds with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  by_cases hb0 : n ≤ 120
  · exact squash_left_endpoint (a := 105) (by omega) h0 (by omega)
  by_cases hb1 : n ≤ 172
  · exact squash_left_endpoint (a := 121) (by omega) h1 (by omega)
  by_cases hb2 : n ≤ 274
  · exact squash_left_endpoint (a := 173) (by omega) h2 (by omega)
  by_cases hb3 : n ≤ 590
  · exact squash_left_endpoint (a := 275) (by omega) h3 (by omega)
  by_cases hb4 : n ≤ 1790
  · exact squash_left_endpoint (a := 591) (by omega) h4 (by omega)
  by_cases hb5 : n ≤ 10886
  · exact squash_left_endpoint (a := 1791) (by omega) h5 (by omega)
  exact squash_left_endpoint (a := 10887) (by omega) h6 (by omega)

end OMA.R_oeis_a237839_R1_H2_R1
