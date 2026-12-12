import OMAReductions.R_wp_vertex_coloring_game_R1
import Mathlib

/-! A two-move potential for the vertex coloring game.

For p colors only vertices in H of degree at least p can ever be blocked.
Each uncolored x in H contributes r raised to the number of colored
neighbors of x. Alice colors a maximum contributor v. After any reply at w,
each other contribution is multiplied by at most r for each of v,w adjacent
to x. The total increase is bounded by the removed maximum times an explicit
sum depending only on the two neighborhoods. If the sum is at most one,
the potential stays below r^p, including immediately after Alice moves.

The proof works directly on the larger palette. It makes no claim that
every winning partially colored position can be lifted to a new palette. -/

namespace OMA.R_wp_vertex_coloring_game_R1_H2_R3

open Finset Function OMA.S_wp_vertex_coloring_game

section

variable {n p : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (H : Finset (Fin n)) (r : ℝ)
  (W : (Fin n → Option (Fin p)) → Fin n → ℝ)

private theorem ready (hr : 1 ≤ r)
    (val : ∀ s x, W s x = if s x = none then
      r^((univ.filter fun y => G.Adj x y ∧ s y ≠ none).card) else 0)
    (high : ∀ x, p ≤ (univ.filter (G.Adj x)).card → x ∈ H)
    (s : Fin n → Option (Fin p)) (low : ∑ x ∈ H, W s x < r^p) :
    NoBlockedVertex G s := by
  intro x hx
  let U := univ.filter fun y => G.Adj x y ∧ s y ≠ none
  have hc : U.card < p := by
    by_contra! h
    have hu : U ⊆ univ.filter (G.Adj x) :=
      fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.1⟩
    have hmem := high x (h.trans (card_le_card hu))
    have nonneg (i : Fin n) : 0 ≤ W s i := by
      rw [val]
      split <;> positivity
    have hh := single_le_sum (f:=W s) (fun i _ => nonneg i) hmem
    rw [val s x,if_pos hx] at hh
    exact low.not_ge ((pow_le_pow_right₀ hr h).trans hh)
  have he : (U.image s).card < ((univ : Finset (Fin p)).image some).card := by
    rw [card_image_of_injective _ (Option.some_injective _),card_univ,Fintype.card_fin]
    exact card_image_le.trans_lt hc
  obtain ⟨z,hz,hno⟩ := exists_mem_notMem_of_card_lt_card he
  obtain ⟨c,_,rfl⟩ := mem_image.mp hz
  refine ⟨c,hx,fun y hy h => hno (mem_image.mpr ⟨y,?_,h⟩)⟩
  exact mem_filter.mpr ⟨mem_univ _,hy,by simp [h]⟩

private theorem load (s t : Fin n → Option (Fin p)) (x v w : Fin n)
    (cover : ∀ z, z ≠ v → z ≠ w → t z = s z) :
    (univ.filter fun y => G.Adj x y ∧ t y ≠ none).card ≤
    (univ.filter fun y => G.Adj x y ∧ s y ≠ none).card +
      ((if G.Adj x v then 1 else 0)+(if G.Adj x w then 1 else 0)) := by
  let B := fun z => if G.Adj x z then ({z} : Finset (Fin n)) else ∅
  have sz (z) : (B z).card = if G.Adj x z then 1 else 0 := by unfold B; split <;> simp
  let A := univ.filter fun y => G.Adj x y ∧ s y ≠ none
  have sub : (univ.filter fun y => G.Adj x y ∧ t y ≠ none) ⊆ A ∪ (B v ∪ B w) := by
    intro y hy
    obtain ⟨_,adj,ht⟩ := mem_filter.mp hy
    by_cases h : y=v
    · subst y
      simp [B, adj]
    by_cases h' : y=w
    · subst y
      simp [B, adj]
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,adj,by rwa [← cover y h h']⟩)
  rw [← sz,← sz]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))

set_option maxHeartbeats 600000 in
private theorem round (hr : 1 ≤ r)
    (val : ∀ s x, W s x = if s x = none then
      r^((univ.filter fun y => G.Adj x y ∧ s y ≠ none).card) else 0)
    (budget : ∀ v ∈ H, ∀ w, w ≠ v →
      ∑ x ∈ H.erase v, (r^((if G.Adj x v then 1 else 0)+(if G.Adj x w then 1 else 0) : ℕ)-1) ≤ 1)
    (s t : Fin n → Option (Fin p)) (v w : Fin n) (_hv : s v = none) (hw : w ≠ v)
    (top : ∀ x ∈ H, s x = none → v ∈ H ∧ W s x ≤ W s v)
    (gone : t v ≠ none) (mono : ∀ x, t x = none → s x = none)
    (cover : ∀ z, z ≠ v → z ≠ w → t z = s z) :
    ∑ x ∈ H, W t x ≤ ∑ x ∈ H, W s x := by
  have nn (a : Fin n → Option (Fin p)) (x : Fin n) : 0 ≤ W a x := by
    rw [val]
    split <;> positivity
  by_cases hit : v ∈ H
  · let gain := fun x => r^((if G.Adj x v then 1 else 0)+(if G.Adj x w then 1 else 0) : ℕ)-1
    have cap (x : Fin n) (hx : x ∈ H.erase v) : W t x ≤ W s x + gain x * W s v := by
      have pos : 0 ≤ gain x := sub_nonneg.mpr (one_le_pow₀ hr)
      by_cases blank : t x = none
      · have max := (top x (mem_of_mem_erase hx) (mono x blank)).2
        calc
          _ ≤ W s x + gain x * W s x := by
            rw [val t x,if_pos blank,val s x,if_pos (mono x blank)]
            unfold gain
            have hh := pow_le_pow_right₀ hr (load G s t x v w cover)
            rw [pow_add] at hh
            linarith
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left max pos)
      · rw [val t x,if_neg blank]
        exact add_nonneg (nn s x) (mul_nonneg pos (nn s v))
    have hsum := sum_le_sum cap
    rw [sum_add_distrib,← sum_mul] at hsum
    have hh : ∑ x ∈ H.erase v, gain x ≤ 1 := budget v hit w hw
    rw [← add_sum_erase H (W t) hit,← add_sum_erase H (W s) hit,val t v,if_neg gone]
    linarith only [hsum,mul_le_mul_of_nonneg_right hh (nn s v)]
  · refine sum_le_sum fun x hx => ?_
    have ht : t x ≠ none := fun h => hit (top x hx (mono x h)).1
    rw [val t x,if_neg ht]
    exact nn s x


private theorem fewer (s : Fin n → Option (Fin p)) (v : Fin n) (c : Fin p)
    (hv : s v = none) :
    (univ.filter fun x => update s v (some c) x = none).card <
    (univ.filter fun x => s x = none).card := by
  apply card_lt_card
  constructor
  · intro x hx
    by_cases h : x = v
    · simp [h] at hx
    · simpa [h] using hx
  · intro h
    have := h (show v ∈ univ.filter (fun x => s x = none) by simp [hv])
    simp at this

set_option maxHeartbeats 800000 in
theorem potential_win (hn : 2 ≤ n) (hr : 1 ≤ r)
    (high : ∀ x, p ≤ (univ.filter (G.Adj x)).card → x ∈ H)
    (budget : ∀ v ∈ H, ∀ w, w ≠ v →
      ∑ x ∈ H.erase v, (r^((if G.Adj x v then 1 else 0)+(if G.Adj x w then 1 else 0) : ℕ)-1) ≤ 1)
    (size : (H.card:ℝ) < r^p) :
    AliceWinsFrom G p .alice (fun _ => none) := by
  let W := fun (s : Fin n → Option (Fin p)) x => if s x = none then
    r^((univ.filter fun y => G.Adj x y ∧ s y ≠ none).card) else 0
  have val (s : Fin n → Option (Fin p)) (x : Fin n) : W s x = if s x = none then
      r^((univ.filter fun y => G.Adj x y ∧ s y ≠ none).card) else 0 := rfl
  let holes := fun (s : Fin n → Option (Fin p)) => (univ.filter fun x => s x = none).card
  have aux (m : ℕ) : ∀ s, holes s = m → ∑ x ∈ H, W s x < r^p →
      AliceWinsFrom G p .alice s := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s hm low
      by_cases empty : ∃ v, s v = none
      · obtain ⟨v,hv,top⟩ : ∃ v, s v = none ∧ (∀ x ∈ H, s x = none → v ∈ H ∧ W s x ≤ W s v) := by
          by_cases h : (H.filter fun x => s x = none).Nonempty
          · obtain ⟨v,hv,max⟩ := exists_max_image _ (W s) h
            exact ⟨v,(mem_filter.mp hv).2,fun x hx he =>
              ⟨(mem_filter.mp hv).1,max x (mem_filter.mpr ⟨hx,he⟩)⟩⟩
          · obtain ⟨v,hv⟩ := empty
            exact ⟨v,hv,fun x hx he => (h ⟨x,mem_filter.mpr ⟨hx,he⟩⟩).elim⟩
        have rdy := ready G H r W hr val high s low
        obtain ⟨c,leg⟩ := rdy v hv
        let t := update s v (some c)
        have drop : holes t < holes s := fewer s v c hv
        have off : t v ≠ none := by simp [t]
        have mono (x : Fin n) (hx : t x = none) : s x = none := by
          by_cases he : x=v
          · exact he.symm ▸ hv
          · simpa [t,he] using hx
        have lt : ∑ x ∈ H, W t x < r^p := by
          obtain ⟨w,_,hw⟩ := exists_mem_ne (s:=univ) (by simp; omega) v
          apply lt_of_le_of_lt _ low
          exact round G H r W hr val budget s t v w hv hw top off mono
            (fun z hz _ => update_of_ne hz _ _)
        refine .alice _ rdy v c leg (.bob t (ready G H r W hr val high t lt) ?_)
        intro w d hl
        have hw : w ≠ v := by
          intro h
          subst w
          exact off hl.1
        let u := update t w (some d)
        have drop' : holes u < holes t := fewer t w d hl.1
        apply ih (holes u) (by omega) u rfl
        apply lt_of_le_of_lt _ low
        refine round G H r W hr val budget s u v w hv hw top ?_ ?_ ?_
        · simpa [u,Ne.symm hw] using off
        · intro x hx
          by_cases e : x = w
          · simp [u,e] at hx
          · exact mono x (by simpa [u,e] using hx)
        · intro z hz hz'
          simp [u,t,hz,hz']
      · apply AliceWinsFrom.complete
        intro x
        obtain ⟨c,hc⟩ := Option.ne_none_iff_exists.mp (show s x ≠ none from fun h => empty ⟨x,h⟩)
        exact ⟨c,hc.symm⟩
  apply aux _ _ rfl
  simpa [W] using size


end

/-- Independent high vertices, with no small common neighborhood bound. -/
def H1 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    3 ≤ k → k + 2 ≤ n →
    (∃ f : Fin n → Fin k, ∀ u v, G.Adj u v → f u ≠ f v) →
    let H := univ.filter (fun v => k < (univ.filter (G.Adj v)).card)
    H.Nonempty →
    (∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y) →
    (∀ r : ℝ, 1 ≤ r → (H.card:ℝ) < r^(k+1) →
      ∃ w, 1 < ((H.filter fun x => G.Adj x w).card:ℝ)*(r-1)) →
    AliceWinsFrom G k .alice (fun _ => none) →
    AliceWinsFrom G (k+1) .alice (fun _ => none)

/-- An edge inside H and a pair violating the potential bound at every scale. -/
def H2 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    3 ≤ k → k + 2 ≤ n →
    (∃ f : Fin n → Fin k, ∀ u v, G.Adj u v → f u ≠ f v) →
    let H := univ.filter (fun v => k < (univ.filter (G.Adj v)).card)
    H.Nonempty →
    (∃ x ∈ H, ∃ y ∈ H, G.Adj x y) →
    (∀ r : ℝ, 1 ≤ r → (H.card:ℝ) < r^(k+1) →
      ∃ v ∈ H, ∃ w, w ≠ v ∧
        1 < ∑ x ∈ H.erase v, (r^((if G.Adj x v then 1 else 0)+(if G.Adj x w then 1 else 0) : ℕ)-1)) →
    AliceWinsFrom G k .alice (fun _ => none) →
    AliceWinsFrom G (k+1) .alice (fun _ => none)

theorem main : H1 → H2 → OMA.R_wp_vertex_coloring_game_R1.H2 := by
  intro independent touching n k G _ hk hn hc hh old
  let H := univ.filter (fun v => k < (univ.filter (G.Adj v)).card)
  have nonempty : H.Nonempty := by
    obtain ⟨x,hx⟩ := hh
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have high (x : Fin n) (hx : k+1 ≤ (univ.filter (G.Adj x)).card) : x ∈ H :=
    mem_filter.mpr ⟨mem_univ _,hx⟩
  by_contra bad
  have fail (r : ℝ) (hr : 1 ≤ r) (size : (H.card:ℝ) < r^(k+1)) :
      ∃ v ∈ H, ∃ w, w ≠ v ∧
        1 < ∑ x ∈ H.erase v, (r^((if G.Adj x v then 1 else 0)+(if G.Adj x w then 1 else 0) : ℕ)-1) := by
    by_contra! h
    exact bad (potential_win G H r (by omega) hr high h size)
  by_cases adj : ∃ x ∈ H, ∃ y ∈ H, G.Adj x y
  · exact bad (touching n k G hk hn hc nonempty adj fail old)
  push Not at adj
  apply bad
  refine independent n k G hk hn hc nonempty adj ?_ old
  intro r hr size
  obtain ⟨v,hv,w,_,gt⟩ := fail r hr size
  refine ⟨w,gt.trans_le ?_⟩
  calc
    _ = ∑ x ∈ H.erase v, if G.Adj x w then r-1 else 0 := by
      refine sum_congr rfl fun x hx => ?_
      rw [if_neg (adj x (mem_of_mem_erase hx) v hv)]
      by_cases hw : G.Adj x w <;> simp [hw]
    _ ≤ ∑ x ∈ H, if G.Adj x w then r-1 else 0 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun x _ _ => by split <;> linarith)
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]

end OMA.R_wp_vertex_coloring_game_R1_H2_R3
