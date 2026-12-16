import OMAReductions.R_arxiv_1811_10503_R2_H2_R1

/-!
Large classes first.  For any threshold t at least five that is
attained or exceeded, count elements lying in classes smaller than t.
Only the case of at most t-2 such elements for some t is left.
In particular, arbitrarily many large classes are allowed.

Credit: @ethduke for thmB, collide, toFin, the class decomposition
and the assembly of two disjoint numberings in the parent files.
-/
namespace OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R2
open OMA.R_arxiv_1811_10503_R2_H2_R1

/-- A rectangular power table with two fewer columns than twice the
number of rows. The exponents need not be consecutive. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) →
  ∀ (C : Finset G) (P : Finset ℕ), 3 ≤ C.card → (∀ x ∈ C, x ≠ 1) →
  (∀ e ∈ P, 1 ≤ e ∧ e ≤ n) → 2*C.card ≤ P.card + 2 →
  ∃ f : G → ℕ, (∀ x ∈ C, f x ∈ P) ∧ Set.InjOn f C ∧ Set.InjOn (fun x => x ^ f x) C

def H2 : Prop := ∀ n : ℕ, 8 ≤ n → ∀ (G : Type) [CommGroup G] [Finite G],
  (∀ g : G, orderOf g ∉ Finset.Icc 2 (n + 1)) → ∀ A : Finset G, A.card = n →
  (∀ b ∈ A, ∃ a ∈ A, a ≠ b ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ b ^ n = a ^ k) →
  (∃ a ∈ A, ∃ b ∈ A, Subgroup.zpowers a ≠ Subgroup.zpowers b) →
  (∃ a ∈ A, ∃ B ⊆ A, 5 ≤ B.card ∧ ∀ b ∈ B, Subgroup.zpowers b = Subgroup.zpowers a) →
  (∃ t : ℕ, 5 ≤ t ∧ ∃ B : Finset G, B ⊂ A ∧ B.card + 1 < t ∧
    ∀ x ∈ A, x ∉ B → ∃ D ⊆ A, t ≤ D.card ∧
      ∀ y ∈ D, Subgroup.zpowers y = Subgroup.zpowers x) →
  ∃ a : Fin n → G, Function.Injective a ∧ Set.range a = (A : Set G) ∧
    Function.Injective (fun i : Fin n => a i ^ (i.val + 1))

lemma peel (h1 : H1) {n : ℕ} (hn : 8 ≤ n) {G : Type} [CommGroup G] [Finite G]
    (hG : ∀ g : G, orderOf g ∉ Finset.Icc 2 (n+1)) (A : Finset G)
    (hok : ¬ (∃ t : ℕ, 5 ≤ t ∧ ∃ B : Finset G, B ⊂ A ∧ B.card + 1 < t ∧
    ∀ x ∈ A, x ∉ B → ∃ D ⊆ A, t ≤ D.card ∧
      ∀ y ∈ D, Subgroup.zpowers y = Subgroup.zpowers x))
    (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p ∧ p ≤ n)
    (hPc : P.card = A.card) (h1P : 1 ∈ P) :
    ∃ f : G → ℕ, (∀ x ∈ A, f x ∈ P) ∧ Set.InjOn f A ∧ Set.InjOn (fun x => x ^ f x) A := by
  classical
  induction A using Finset.strongInduction generalizing P with
  | H A ih =>
  have hne : A.Nonempty := Finset.card_pos.mp (hPc ▸ Finset.card_pos.mpr ⟨1,h1P⟩)
  obtain ⟨x0,hx0,hmax⟩ := A.exists_max_image
    (fun x => (A.filter fun y => Subgroup.zpowers y = Subgroup.zpowers x).card) hne
  set C := A.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers x0) with hCdef
  have hCA : C ⊆ A := Finset.filter_subset _ _
  have hx0C : x0 ∈ C := Finset.mem_filter.mpr ⟨hx0, rfl⟩
  have hCcls : ∀ c ∈ C, Subgroup.zpowers c = Subgroup.zpowers x0 := fun c hc =>
    (Finset.mem_filter.mp hc).2
  have hcap (x : G) (hx : x ∈ A) (D : Finset G) (hd : D ⊆ A)
      (hdx : ∀ y ∈ D, Subgroup.zpowers y = Subgroup.zpowers x) : D.card ≤ C.card := by
    refine le_trans (Finset.card_le_card ?_) (hmax x hx)
    exact fun y hy => Finset.mem_filter.mpr ⟨hd hy, hdx y hy⟩
  by_cases hs : C.card ≤ 4
  · exact thmB (by omega) hG A (fun x hx D hd hd' => (hcap x hx D hd hd').trans hs)
      P hP hPc (fun _ => h1P)
  have hA'A : A \ C ⊂ A := Finset.sdiff_ssubset hCA ⟨x0, hx0C⟩
  have hroom : C.card ≤ (A \ C).card + 1 := by
    by_contra! h
    apply hok
    refine ⟨C.card,by omega,A \ C,hA'A,h,?_⟩
    intro x hx hx'
    have hxc : x ∈ C := by
      by_contra hn'
      exact hx' (Finset.mem_sdiff.mpr ⟨hx,hn'⟩)
    exact ⟨C,hCA,le_rfl,fun y hy => (hCcls y hy).trans (hCcls x hxc).symm⟩
  have hA'c := Finset.card_sdiff_add_card_eq_card hCA
  have hQc := Finset.card_erase_add_one h1P
  obtain ⟨f1,hf1Q,hf1inj,hf1pow⟩ :=
    h1 n G hG C (P.erase 1) (by omega) (ne_one_of_class C x0 hCcls (by omega))
      (fun p hp => hP p (Finset.mem_of_mem_erase hp)) (by omega)
  let E := C.image f1
  have hf1E : ∀ z ∈ C, f1 z ∈ E := fun z hz => Finset.mem_image_of_mem f1 hz
  have hEQ : E ⊆ P.erase 1 := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact hf1Q z hz
  have hEP : E ⊆ P := fun e he => Finset.mem_of_mem_erase (hEQ he)
  have hEc : E.card = C.card := Finset.card_image_of_injOn hf1inj
  have hnext : ¬ (∃ t : ℕ, 5 ≤ t ∧ ∃ B : Finset G, B ⊂ A \ C ∧ B.card + 1 < t ∧
    ∀ x ∈ A \ C, x ∉ B → ∃ D ⊆ A \ C, t ≤ D.card ∧
      ∀ y ∈ D, Subgroup.zpowers y = Subgroup.zpowers x) := by
    rintro ⟨t,ht,B,hB,hb,hl⟩
    obtain ⟨z,hz,hzB⟩ := Finset.not_subset.mp hB.2
    obtain ⟨D,hD,hdt,hDz⟩ := hl z hz hzB
    have htc := hdt.trans (hcap z (Finset.sdiff_subset hz) D
      (hD.trans Finset.sdiff_subset) hDz)
    apply hok
    refine ⟨t,ht,B,hB.trans hA'A,hb,?_⟩
    intro x hx hxB
    by_cases hxc : x ∈ C
    · exact ⟨C,hCA,htc,fun y hy => (hCcls y hy).trans (hCcls x hxc).symm⟩
    · obtain ⟨D',hD',hd',hdx⟩ := hl x (Finset.mem_sdiff.mpr ⟨hx,hxc⟩) hxB
      exact ⟨D',hD'.trans Finset.sdiff_subset,hd',hdx⟩
  obtain ⟨f2,hf2P,hf2inj,hf2pow⟩ := ih (A \ C) hA'A hnext
    (P \ E) (fun p hp => hP p (Finset.sdiff_subset hp))
    (by rw [Finset.card_sdiff_of_subset hEP]; omega)
    (Finset.mem_sdiff.mpr ⟨h1P, fun h => (Finset.mem_erase.mp (hEQ h)).1 rfl⟩)
  have hmemA' : ∀ z ∈ A, z ∉ C → z ∈ A \ C := fun z hz hzC => Finset.mem_sdiff.mpr ⟨hz, hzC⟩
  refine ⟨fun z => if z ∈ C then f1 z else f2 z, ?_, ?_, ?_⟩
  · intro z hz
    dsimp only
    by_cases hzC : z ∈ C
    · rw [if_pos hzC]
      exact hEP (hf1E z hzC)
    · rw [if_neg hzC]
      exact Finset.sdiff_subset (hf2P z (hmemA' z hz hzC))
  · intro z hz w hw hzw
    dsimp only at hzw
    by_cases hzC : z ∈ C <;> by_cases hwC : w ∈ C
    · rw [if_pos hzC, if_pos hwC] at hzw
      exact hf1inj hzC hwC hzw
    · rw [if_pos hzC, if_neg hwC] at hzw
      exfalso
      have h1 := hf1E z hzC
      have h2 := hf2P w (hmemA' w hw hwC)
      rw [← hzw] at h2
      exact (Finset.mem_sdiff.mp h2).2 h1
    · rw [if_neg hzC, if_pos hwC] at hzw
      exfalso
      have h1 := hf1E w hwC
      have h2 := hf2P z (hmemA' z hz hzC)
      rw [hzw] at h2
      exact (Finset.mem_sdiff.mp h2).2 h1
    · rw [if_neg hzC, if_neg hwC] at hzw
      exact hf2inj (hmemA' z hz hzC) (hmemA' w hw hwC) hzw
  · intro z hz w hw hzw
    dsimp only at hzw
    by_cases hzC : z ∈ C <;> by_cases hwC : w ∈ C
    · rw [if_pos hzC, if_pos hwC] at hzw
      exact hf1pow hzC hwC hzw
    · rw [if_pos hzC, if_neg hwC] at hzw
      exfalso
      have he1 := hP _ (hEP (hf1E z hzC))
      have he2 := hP _ (Finset.sdiff_subset (hf2P w (hmemA' w hw hwC)))
      have hcz := OMA.R_arxiv_1811_10503_R2.collide hG (orderOf_pos z).ne' (orderOf_pos w).ne'
        he1.1 he1.2 he2.1 he2.2 hzw
      exact hwC (Finset.mem_filter.mpr ⟨hw, by rw [← hcz, hCcls z hzC]⟩)
    · rw [if_neg hzC, if_pos hwC] at hzw
      exfalso
      have he1 := hP _ (hEP (hf1E w hwC))
      have he2 := hP _ (Finset.sdiff_subset (hf2P z (hmemA' z hz hzC)))
      have hcz := OMA.R_arxiv_1811_10503_R2.collide hG (orderOf_pos w).ne' (orderOf_pos z).ne'
        he1.1 he1.2 he2.1 he2.2 hzw.symm
      exact hzC (Finset.mem_filter.mpr ⟨hz, by rw [← hcz, hCcls w hwC]⟩)
    · rw [if_neg hzC, if_neg hwC] at hzw
      exact hf2pow (hmemA' z hz hzC) (hmemA' w hw hwC) hzw

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2_H2_R1.H2 := by
  intro h1 h2 n hn G _ _ hG A hA hb hc hd
  classical
  by_cases h : ∃ t : ℕ, 5 ≤ t ∧ ∃ B : Finset G, B ⊂ A ∧ B.card + 1 < t ∧
    ∀ x ∈ A, x ∉ B → ∃ D ⊆ A, t ≤ D.card ∧
      ∀ y ∈ D, Subgroup.zpowers y = Subgroup.zpowers x
  · exact h2 n hn G hG A hA hb hc hd h
  obtain ⟨f,hf,hi,hp⟩ := peel h1 hn hG A h (Finset.Icc 1 n)
    (fun p h' => Finset.mem_Icc.mp h') (by simp [hA]) (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
  exact toFin A n hA f hf hi hp

end OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R2
