import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1

/-!
Pack disjoint violations of the Sidon property. We can work with exactly
m residues and allow any number of pair-sum coincidences, provided only
subpolynomially many have disjoint supports. A maximal packing of minimal
violations costs at most four points per violation. Conversely, padding a
large Sidon set gives precisely such a configuration.
-/
namespace OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R3

def H1 : Prop :=
  ∀ (M : ℕ) (A : Finset (ZMod M)), ∃ D : Finset (Finset (ZMod M)),
    (∀ T ∈ D, T ⊆ A ∧ ¬ IsSidon (T : Set (ZMod M))) ∧
    (D : Set (Finset (ZMod M))).PairwiseDisjoint id ∧
    ∃ B : Finset (ZMod M), B ⊆ A ∧ IsSidon (B : Set (ZMod M)) ∧
      A.card ≤ B.card + 4 * D.card

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    ∃ M : ℕ, 0 < M ∧ M ≤ m^2 ∧ ∃ A : Finset (ZMod M), A.card = m ∧
      ∀ D : Finset (Finset (ZMod M)),
        (∀ T ∈ D, T ⊆ A ∧ ¬ IsSidon (T : Set (ZMod M))) →
        (D : Set (Finset (ZMod M))).PairwiseDisjoint id →
        (D.card : ℝ) ≤ (m : ℝ)^ε

open Filter

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R3_H2_R1.H2 := by
  intro repair construct ε hε
  obtain ⟨K,hK⟩ := construct (ε/2) (by linarith)
  have ht : Tendsto (fun m : ℕ => (m:ℝ)^(ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < ε/2)).comp tendsto_natCast_atTop_atTop
  obtain ⟨L,hL⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop 4))
  refine ⟨max 1 (max K L),fun m hm => ?_⟩
  obtain ⟨M,hpos,hM,A,hA,hbad⟩ := hK m (by omega)
  obtain ⟨D,hD,hsep,B,_,hb,he⟩ := repair M A
  refine ⟨M,hpos,hM,B,hb,?_⟩
  rw [hA] at he
  have hc : (m:ℝ) ≤ B.card + 4*(D.card:ℝ) := by exact_mod_cast he
  have hh : 4 ≤ (m:ℝ)^(ε/2) := hL m (by omega)
  have hpow : (m:ℝ)^ε = (m:ℝ)^(ε/2) * (m:ℝ)^(ε/2) := by
    rw [← Real.rpow_add (by exact_mod_cast (show 0 < m by omega) : (0:ℝ) < m)]
    ring_nf
  have hbound := mul_le_mul hh (hbad D hD hsep) (by positivity) (by positivity)
  linarith

lemma room {M : ℕ} (hM : 0 < M) {S : Finset (ZMod M)}
    (hs : IsSidon (S : Set (ZMod M))) : 2*S.card ≤ M+1 := by
  classical
  by_cases hx : S.Nonempty
  · obtain ⟨x,hx⟩ := hx
    let A := S.image (fun a => a-x)
    let B := S.image (fun a => x-a)
    have ha : A.card = S.card := Finset.card_image_of_injective _ (fun _ _ h => by linear_combination h)
    have hb : B.card = S.card := Finset.card_image_of_injective _ (fun _ _ h => by linear_combination -h)
    have hi : A ∩ B ⊆ ({0} : Finset (ZMod M)) := by
      intro y hy
      obtain ⟨p,q⟩ := Finset.mem_inter.mp hy
      obtain ⟨a,hA,rfl⟩ := Finset.mem_image.mp p
      obtain ⟨b,hB,e⟩ := Finset.mem_image.mp q
      have hh : a+b = x+x := by linear_combination -e
      obtain ⟨rfl,_⟩ | ⟨rfl,_⟩ := hs a hA x hx b hB x hx hh <;> simp
    have hu := Finset.card_le_card hi
    rw [Finset.card_singleton] at hu
    let : NeZero M := ⟨hM.ne'⟩
    have hw := Finset.card_le_univ (A ∪ B)
    rw [ZMod.card] at hw
    have he := Finset.card_union_add_card_inter A B
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hx]; simp

lemma count_bad {M : ℕ} {S A : Finset (ZMod M)}
    (hs : IsSidon (S : Set (ZMod M))) (hsa : S ⊆ A)
    (D : Finset (Finset (ZMod M)))
    (hD : ∀ T ∈ D, T ⊆ A ∧ ¬ IsSidon (T : Set (ZMod M)))
    (hd : (D : Set (Finset (ZMod M))).PairwiseDisjoint id) :
    D.card + S.card ≤ A.card := by
  classical
  have hh : ∀ T ∈ D, ∃ t, t ∈ T ∧ t ∉ S := by
    intro T ht
    by_contra! h
    apply (hD T ht).2
    exact fun a ha b hb c hc d he => hs a (h a ha) b (h b hb) c (h c hc) d (h d he)
  choose! f hf hnot using hh
  have hi : D.card ≤ (A \ S).card := by
    apply Finset.card_le_card_of_injOn f
    · exact fun T ht => Finset.mem_sdiff.mpr ⟨(hD T ht).1 (hf T ht),hnot T ht⟩
    · intro T ht U hu he
      by_contra hne
      exact Finset.disjoint_left.mp (hd ht hu hne) (hf T ht) (he.symm ▸ hf U hu)
  rw [Finset.card_sdiff_of_subset hsa] at hi
  have := Finset.card_le_card hsa
  omega

theorem converse (h : OMA.R_Erdos30_erdos_30_R3_H2_R1.H2) : H2 := by
  intro ε hε
  obtain ⟨K,hK⟩ := h (min ε (1/2)) (lt_min hε (by norm_num))
  refine ⟨max K 16,fun m hm => ?_⟩
  obtain ⟨M,hpos,hM,S,hS,hsize⟩ := hK m (by omega)
  let : NeZero M := ⟨hpos.ne'⟩
  have hm16 : (16:ℝ) ≤ m := by exact_mod_cast (show 16 ≤ m by omega)
  have he := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ m by linarith)
    (min_le_left ε (1/2))
  have hr := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ m by linarith)
    (min_le_right ε (1/2))
  rw [← Real.sqrt_eq_rpow] at hr
  have sq : Real.sqrt m ≤ (m:ℝ)/4 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  have hroom := room hpos hS
  have hbig : m + 1 ≤ 2*S.card := by
    exact_mod_cast (show (m:ℝ)+1 ≤ 2*S.card by linarith)
  have huniv : m ≤ (Finset.univ : Finset (ZMod M)).card := by
    rw [Finset.card_univ,ZMod.card]; omega
  refine ⟨M,hpos,hM,?_⟩
  rcases le_total S.card m with hl|hl
  · obtain ⟨A,hsa,_,hA⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ S) hl huniv
    refine ⟨A,hA,fun D hD hd => ?_⟩
    have hc := count_bad hS hsa D hD hd
    rw [hA] at hc
    have hc' : (D.card:ℝ) + S.card ≤ m := by exact_mod_cast hc
    linarith
  · obtain ⟨A,_,has,hA⟩ := Finset.exists_subsuperset_card_eq
      (Finset.empty_subset S) (by simp : (∅ : Finset (ZMod M)).card ≤ m) hl
    refine ⟨A,hA,fun D hD hd => ?_⟩
    have ha : IsSidon (A : Set (ZMod M)) :=
      fun a ha b hb c hc d he => hS a (has ha) b (has hb) c (has hc) d (has he)
    have hc := count_bad ha (Finset.Subset.refl A) D hD hd
    rw [show D.card = 0 by omega]
    simp only [Nat.cast_zero]
    positivity

end OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R3
