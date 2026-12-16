import OMAReductions.R_arxiv_1811_10503_R2_H2_R1_H2_R2

/- The last two unassigned rows can be chosen not to be inverses.
If their two choices each cannot be paired, they form an intercalate,
forcing opposite rows by cancellation at a small exponent. -/
namespace SunRectangle
open Finset
open OMA.R_arxiv_1811_10503_R2_H2_R1

variable {G : Type} [CommGroup G] [Finite G] {n : ℕ}

def Fits (A : Finset G) (P : Finset ℕ) (f : G → ℕ) : Prop :=
  (∀ x ∈ A, f x ∈ P) ∧ Set.InjOn f A ∧ Set.InjOn (fun x => x ^ f x) A

def free [DecidableEq G] (A : Finset G) (P : Finset ℕ) (f : G → ℕ) (x : G) : Finset ℕ := by
  classical
  exact (P \ A.image f).filter fun c => x^c ∉ A.image (fun z => z ^ f z)

lemma room [DecidableEq G] (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1)) (A : Finset G) (P : Finset ℕ)
    (hP : ∀ e ∈ P, 1 ≤ e ∧ e ≤ n) (f : G → ℕ) (x : G) (hx : x ≠ 1) :
    P.card ≤ (free A P f x).card + 2*A.card := by
  classical
  let Q := P \ A.image f
  let R := A.image (fun z => z ^ f z)
  let B := Q.filter (fun c => x^c ∈ R)
  have he : B.card + (free A P f x).card = Q.card := card_filter_add_card_filter_not _
  have hi : Set.InjOn (fun e => x^e) B := by
    intro i hi j hj hij
    exact pow_inj_exp hG hx (hP i (mem_sdiff.mp (mem_filter.mp hi).1).1).2
      (hP j (mem_sdiff.mp (mem_filter.mp hj).1).1).2 hij
  have hb : B.card ≤ A.card := by
    rw [← card_image_of_injOn hi]
    refine le_trans (card_le_card ?_) (show R.card ≤ A.card from card_image_le)
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hi).2
  have hq : P.card ≤ Q.card + (A.image f).card := by
    refine le_trans (card_le_card ?_) (card_union_le Q (A.image f))
    intro i hi
    by_cases h : i ∈ A.image f
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  have hf : (A.image f).card ≤ A.card := card_image_le
  omega

omit [Finite G] in
lemma extend [DecidableEq G] {A : Finset G} {P : Finset ℕ}
    {f : G → ℕ} (hf : Fits A P f) {x : G} (hx : x ∉ A)
    {c : ℕ} (hc : c ∈ free A P f x) :
    ∃ g, Fits (insert x A) P g ∧ g x = c ∧ ∀ z ∈ A, g z = f z := by
  classical
  unfold free at hc
  obtain ⟨hc₁,hc₂⟩ := mem_filter.mp hc
  obtain ⟨hcp,hcf⟩ := mem_sdiff.mp hc₁
  let g : G → ℕ := fun z => if z = x then c else f z
  have gx : g x = c := if_pos rfl
  have ge (z : G) (hz : z ∈ A) : g z = f z :=
    if_neg (show z ≠ x from fun h => hx (h ▸ hz))
  refine ⟨g,⟨?_,?_,?_⟩,gx,ge⟩
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · rwa [gx]
    · rw [ge z hz]
      exact hf.1 z hz
  · rw [coe_insert,Set.injOn_insert (show x ∉ (A : Set G) from hx)]
    constructor
    · intro v hv w hw h
      rw [ge v hv, ge w hw] at h
      exact hf.2.1 hv hw h
    · rintro ⟨v,hv,h⟩
      rw [ge v hv,gx] at h
      exact hcf (mem_image.mpr ⟨v,hv,h⟩)
  · rw [coe_insert,Set.injOn_insert (show x ∉ (A : Set G) from hx)]
    constructor
    · intro v hv w hw h
      dsimp only at h
      rw [ge v hv,ge w hw] at h
      exact hf.2.2 hv hw h
    · rintro ⟨v,hv,h⟩
      dsimp only at h
      rw [ge v hv,gx] at h
      exact hc₂ (mem_image.mpr ⟨v,hv,h⟩)

lemma start (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1)) (A : Finset G) (P : Finset ℕ)
    (hP : ∀ e ∈ P, 1 ≤ e ∧ e ≤ n) (hne : ∀ x ∈ A, x ≠ 1)
    (hc : 2*A.card ≤ P.card) : ∃ f, Fits A P f := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp [Fits]⟩
  | @insert x A hx ih =>
    rw [card_insert_of_notMem hx] at hc
    obtain ⟨f,hf⟩ := ih (fun y hy => hne y (mem_insert_of_mem hy)) (by omega)
    have ht := room hG A P hP f x (hne x (mem_insert_self _ _))
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (free A P f x).card by omega)
    obtain ⟨g,hg,-⟩ := extend hf hx hi
    exact ⟨g,hg⟩

lemma last_two {x y : G} (hxy : x*y ≠ 1)
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1))
    (X Y : Finset ℕ) (hX : 1 < X.card) (hY : 1 < Y.card)
    (hx : x ≠ 1) (hxn : ∀ i ∈ X, i ≤ n) :
    ∃ a ∈ X, ∃ b ∈ Y, a ≠ b ∧ x^a ≠ y^b := by
  by_contra! h
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hX
  have sub (j : ℕ) (hj : j ∈ Y) : a = j ∨ b = j := by
    by_contra! h'
    exact hab (pow_inj_exp hG hx (hxn a ha) (hxn b hb)
      ((h a ha j hj h'.1).trans (h b hb j hj h'.2).symm))
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp hY
  have hay : a ∈ Y := by
    rcases sub u hu with h₁|h₁ <;> rcases sub v hv with h₂|h₂
    · rwa [h₁]
    · rwa [h₁]
    · rwa [h₂]
    · exact (huv (h₁.symm.trans h₂)).elim
  have hby : b ∈ Y := by
    rcases sub u hu with h₁|h₁ <;> rcases sub v hv with h₂|h₂
    · exact (huv (h₁.symm.trans h₂)).elim
    · rwa [h₂]
    · rwa [h₁]
    · rwa [h₁]
  apply hab
  apply pow_inj_exp hG hxy (hxn a ha) (hxn b hb)
  rw [mul_pow,mul_pow,h a ha b hby hab,h b hb a hay hab.symm,mul_comm]

theorem rectangle : ∀ (n : ℕ) (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) →
  ∀ (C : Finset G) (P : Finset ℕ), 3 ≤ C.card → (∀ x ∈ C, x ≠ 1) →
  (∀ e ∈ P, 1 ≤ e ∧ e ≤ n) → 2*C.card ≤ P.card + 2 →
  ∃ f : G → ℕ, (∀ x ∈ C, f x ∈ P) ∧ Set.InjOn f C ∧ Set.InjOn (fun x => x ^ f x) C := by
  intro n G _ _ hG C P hC hone hP hsize
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by omega)
  obtain ⟨y,hy,hxy⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,x⁻¹} : Finset G).card < C.card from lt_of_le_of_lt (card_le_two) hC)
  simp only [mem_insert,mem_singleton,not_or] at hxy
  have hprod : x*y ≠ 1 := fun h => hxy.2 (eq_inv_of_mul_eq_one_right h)
  let A := (C.erase x).erase y
  have hyx : y ∈ C.erase x := mem_erase.mpr ⟨hxy.1,hy⟩
  have hA : A.card + 2 = C.card := by
    unfold A
    rw [card_erase_of_mem hyx,card_erase_of_mem hx]
    omega
  have hsub : A ⊆ C := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨f,hf⟩ := start hG A P hP (fun z hz => hone z (hsub hz)) (by omega)
  have size (z : G) (hz : z ∈ C) : 1 < (free A P f z).card := by
    have := room hG A P hP f z (hone z hz)
    omega
  obtain ⟨a,ha,b,hb,hab,he⟩ := last_two hprod hG _ _ (size x hx) (size y hy) (hone x hx)
    (fun i hi => (hP i (mem_sdiff.mp (mem_filter.mp hi).1).1).2)
  have hxA : x ∉ A := fun h => (mem_erase.mp (mem_of_mem_erase h)).1 rfl
  have hyA : y ∉ insert x A := by simp [A,hxy.1]
  obtain ⟨g,hg,hgx,hge⟩ := extend hf hxA ha
  have hb' : b ∈ free (insert x A) P g y := by
    unfold free at hb ⊢
    obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
    obtain ⟨hbp,hbf⟩ := mem_sdiff.mp hb₁
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbp,?_⟩,?_⟩
    · intro h
      obtain ⟨v,hv,hv'⟩ := mem_image.mp h
      rcases mem_insert.mp hv with rfl|hv
      · exact hab (hgx.symm.trans hv')
      · exact hbf (mem_image.mpr ⟨v,hv,(hge v hv).symm.trans hv'⟩)
    · intro h
      obtain ⟨v,hv,hv'⟩ := mem_image.mp h
      rcases mem_insert.mp hv with rfl|hv
      · rw [hgx] at hv'
        exact he hv'
      · rw [hge v hv] at hv'
        exact hb₂ (mem_image.mpr ⟨v,hv,hv'⟩)
  obtain ⟨k,hk,-⟩ := extend hg hyA hb'
  have hu : insert y (insert x A) = C := by
    rw [insert_comm, show insert y A = C.erase x from insert_erase hyx,insert_erase hx]
  rw [hu] at hk
  exact ⟨k,hk⟩

end SunRectangle

theorem OMA.solution : OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R2.H1 := SunRectangle.rectangle
