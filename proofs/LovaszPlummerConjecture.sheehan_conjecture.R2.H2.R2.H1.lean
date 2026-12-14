import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2
import Mathlib
/-!
The walk construction, rotation graph and closing uniqueness argument are
adapted from @danwahl. The parity condition is only imposed on the last
vertex of the given orientation. A second odd rotation vertex either
closes in the ambient graph or gives a forced even terminal.
Source: https://github.com/lefttosolve2/open-math-agents/blob/efd9f219734fd1719e0741ccba32058836d4cb1f/reductions/LovaszPlummerConjecture.sheehan_conjecture.R2.H2.R1.lean
(via LTS Wiki)
-/
open SimpleGraph Finset
open scoped Classical

private lemma walkOfChain_exists {V : Type*} (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1]) :
    ∃ p : G.Walk (l.head hl) (l.getLast hl),
      p.support = l ∧ p.length + 1 = l.length ∧
      ∀ e, e ∈ p.edges ↔ ∃ i : ℕ, ∃ (hi : i + 1 < l.length), e = s(l[i], l[i + 1]) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨Walk.nil, by simp, by simp, ?_⟩
      intro e; simp
    | cons b t' =>
      have ht_ne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hadj_t : ∀ i : ℕ, (hi : i + 1 < (b :: t').length) →
          G.Adj (b :: t')[i] (b :: t')[i + 1] := by
        intro i hi
        have h1 := hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simpa only [List.getElem_cons_succ] using h1
      obtain ⟨q, hq_sup, hq_len, hq_edges⟩ := ih ht_ne hadj_t
      have hab : G.Adj a ((b :: t').head ht_ne) := hadj 0 (by simp)
      refine ⟨(Walk.cons hab q).copy (List.head_cons (a := a) (l := b :: t') (h := hl)).symm
          (List.getLast_cons ht_ne).symm, ?_, ?_, ?_⟩
      · simp only [Walk.support_copy, Walk.support_cons, hq_sup]
      · rw [Walk.length_copy, Walk.length_cons, hq_len]
        rfl
      · intro e
        simp only [Walk.edges_copy, Walk.edges_cons, List.mem_cons, hq_edges]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, by simp⟩
        · rintro ⟨i, hi, rfl⟩
          cases i with
          | zero => left; rfl
          | succ i' =>
            right
            exact ⟨i', by simp only [List.length_cons] at hi ⊢; omega, by simp⟩


theorem OMA.solution : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R2_H2_R2.H1 := by
  intro V _ _ G _ v c hc H' _ hHG hcH h3 e a he0 he_edges hodd
  let n : ℕ := Fintype.card V
  have hn3 : 3 ≤ n := h3
  let b : V := e ⟨1, by omega⟩
  -- Define Hamiltonian paths of H' starting at a, b
  let HamPath : Finset (Fin n → V) := Finset.univ.filter fun p : Fin n → V =>
    Function.Bijective p ∧
    p ⟨0, by omega⟩ = a ∧
    p ⟨1, by omega⟩ = b ∧
    ∀ i : ℕ, (hi : i + 1 < n) → H'.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)
  let rot : (Fin n → V) → (k : ℕ) → k < n → (Fin n → V) := fun p k hk j =>
    p ⟨if j.val ≤ k then j.val else n + k - j.val, by split_ifs <;> omega⟩
  have hrot_invol : ∀ (p : Fin n → V) (k : ℕ) (hk : k + 2 < n), rot (rot p k (by omega)) k (by omega) = p := by
    intro p k hk
    ext ⟨j, hj⟩
    dsimp only [rot]
    congr 1; apply Fin.ext; dsimp only
    split_ifs <;> omega
  have hrot_mem : ∀ (p : Fin n → V), p ∈ HamPath → ∀ k : ℕ, 1 ≤ k → (hk2 : k + 2 < n) →
      H'.Adj (p ⟨n - 1, by omega⟩) (p ⟨k, by omega⟩) → rot p k (by omega) ∈ HamPath := by
    intro p hp k hk1 hk2 hadj
    rcases (Finset.mem_filter.mp hp).2 with ⟨hbij, hp0, hp1, hstep⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · have hinj : Function.Injective (rot p k (by omega)) := by
        intro j₁ j₂ h
        have h1 := hbij.1 h
        have hval := congrArg Fin.val h1
        dsimp only at hval
        apply Fin.ext; split_ifs at hval <;> omega
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, Fintype.card_fin _⟩
    · dsimp only [rot]
      have hfin : (⟨if 0 ≤ k then 0 else n + k - 0, by split_ifs <;> omega⟩ : Fin n) = ⟨0, by omega⟩ :=
        Fin.ext (by simp)
      rw [hfin]; exact hp0
    · dsimp only [rot]
      have hfin : (⟨if 1 ≤ k then 1 else n + k - 1, by split_ifs <;> omega⟩ : Fin n) = ⟨1, by omega⟩ :=
        Fin.ext (by simp [hk1])
      rw [hfin]; exact hp1
    · intro i hi
      dsimp only [rot]
      by_cases hik : i < k
      · have hf1 : (⟨if i ≤ k then i else n + k - i, by split_ifs <;> omega⟩ : Fin n) = ⟨i, by omega⟩ :=
          Fin.ext (by simp [le_of_lt hik])
        have hf2 : (⟨if i + 1 ≤ k then i + 1 else n + k - (i + 1), by split_ifs <;> omega⟩ : Fin n) = ⟨i + 1, hi⟩ :=
          Fin.ext (by simp [Nat.succ_le_of_lt hik])
        rw [hf1, hf2]
        exact hstep i hi
      · by_cases hieq : i = k
        · subst hieq
          have hf1 : (⟨if i ≤ i then i else n + i - i, by split_ifs <;> omega⟩ : Fin n) = ⟨i, by omega⟩ :=
            Fin.ext (by simp)
          have hf2 : (⟨if i + 1 ≤ i then i + 1 else n + i - (i + 1), by split_ifs <;> omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
            Fin.ext (by dsimp only; split_ifs <;> omega)
          rw [hf1, hf2]
          exact hadj.symm
        · have hf1 : (⟨if i ≤ k then i else n + k - i, by split_ifs <;> omega⟩ : Fin n) = ⟨n + k - (i + 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; split_ifs <;> omega)
          have hf2 : (⟨if i + 1 ≤ k then i + 1 else n + k - (i + 1), by split_ifs <;> omega⟩ : Fin n) = ⟨n + k - (i + 1), by omega⟩ :=
            Fin.ext (by dsimp only; split_ifs <;> omega)
          rw [hf1, hf2]
          exact (hstep (n + k - (i + 1)) (by omega)).symm
  -- Build the lollipop graph L on HamPath
  let L : SimpleGraph HamPath :=
    { Adj := fun P Q => ∃ k : ℕ, ∃ (_ : 1 ≤ k) (hk2 : k + 2 < n),
        H'.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, by omega⟩) ∧ Q.1 = rot P.1 k (by omega)
      symm := ⟨by
        rintro P Q ⟨k, hk1, hk2, hadj, hQ⟩
        refine ⟨k, hk1, hk2, ?_, ?_⟩
        · rw [hQ]; dsimp only [rot]
          have hf1 : (⟨if n - 1 ≤ k then n - 1 else n + k - (n - 1), by split_ifs <;> omega⟩ : Fin n) = ⟨k + 1, by omega⟩ :=
            Fin.ext (by dsimp only; split_ifs <;> omega)
          have hf2 : (⟨if k ≤ k then k else n + k - k, by split_ifs <;> omega⟩ : Fin n) = ⟨k, by omega⟩ :=
            Fin.ext (by simp)
          rw [hf1, hf2]
          exact ((Finset.mem_filter.mp P.2).2.2.2.2 k (by omega)).symm
        · rw [hQ, hrot_invol P.1 k hk2]⟩
      loopless := ⟨by
        rintro P ⟨k, hk1, hk2, _, hP⟩
        have h1 := congrFun hP ⟨k + 1, by omega⟩
        dsimp only [rot] at h1
        have hf : (⟨if k + 1 ≤ k then k + 1 else n + k - (k + 1), by split_ifs <;> omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp only; split_ifs <;> omega)
        rw [hf] at h1
        have hbij := (Finset.mem_filter.mp P.2).2.1
        have := congrArg Fin.val (hbij.1 h1)
        dsimp only at this; omega⟩ }
  -- Every vertex P of L has Odd (L.degree P) ↔ H'.Adj (P.1 (n - 1)) a
  have hL_odd_iff : ∀ P : HamPath, Odd (H'.degree (P.1 ⟨n - 1, by omega⟩)) → (Odd (L.degree P) ↔ H'.Adj (P.1 ⟨n - 1, by omega⟩) a) := by
    intro P hPodd
    rcases (Finset.mem_filter.mp P.2).2 with ⟨hbij, hP0, _, hstep⟩
    let K : Finset ℕ := (Finset.Icc 1 (n - 3)).filter fun k =>
      if hk : k < n then H'.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 ⟨k, hk⟩) else False
    have hdeg_eq : L.degree P = K.card := by
      rw [SimpleGraph.degree]
      refine Finset.card_bij (fun Q hQ => Classical.choose ((SimpleGraph.mem_neighborFinset L P Q).mp hQ)) ?_ ?_ ?_
      · intro Q hQ
        have hspec := Classical.choose_spec ((SimpleGraph.mem_neighborFinset L P Q).mp hQ)
        rcases hspec with ⟨hk1, hk2, hadj, _⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, by omega⟩, ?_⟩
        rw [dif_pos (by omega)]; exact hadj
      · intro Q₁ h₁ Q₂ h₂ heq
        rcases Classical.choose_spec ((SimpleGraph.mem_neighborFinset L P Q₁).mp h₁) with ⟨_, _, _, hQ1⟩
        rcases Classical.choose_spec ((SimpleGraph.mem_neighborFinset L P Q₂).mp h₂) with ⟨_, _, _, hQ2⟩
        apply Subtype.ext
        rw [hQ1, hQ2]
        funext j; dsimp only [rot]; exact congrArg P.1 (Fin.ext (by dsimp only; rw [heq]))
      · intro k hk
        have hkIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        have hkAdj' := (Finset.mem_filter.mp hk).2
        rw [dif_pos (by omega)] at hkAdj'
        have hQmem : rot P.1 k (by omega) ∈ HamPath := hrot_mem P.1 P.2 k hkIcc.1 (by omega) hkAdj'
        let Q : HamPath := ⟨rot P.1 k (by omega), hQmem⟩
        have hLQ : L.Adj P Q := ⟨k, hkIcc.1, by omega, hkAdj', rfl⟩
        refine ⟨Q, (SimpleGraph.mem_neighborFinset L P Q).mpr hLQ, ?_⟩
        rcases Classical.choose_spec hLQ with ⟨hk'1, hk'2, _, hrot_eq⟩
        let k' := Classical.choose hLQ
        change k' = k
        by_contra hne
        have hrot_eq' : rot P.1 k' (by omega) = rot P.1 k (by omega) := hrot_eq.symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hev := congrFun hrot_eq' ⟨k' + 1, by omega⟩
          dsimp only [rot] at hev
          have hf1 : (⟨if k' + 1 ≤ k' then k' + 1 else n + k' - (k' + 1), by split_ifs <;> omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
            Fin.ext (by dsimp only; split_ifs <;> omega)
          have hf2 : (⟨if k' + 1 ≤ k then k' + 1 else n + k - (k' + 1), by split_ifs <;> omega⟩ : Fin n) = ⟨k' + 1, by omega⟩ :=
            Fin.ext (by dsimp only; split_ifs <;> omega)
          rw [hf1, hf2] at hev
          have := congrArg Fin.val (hbij.1 hev)
          dsimp only at this; omega
        · have hev := congrFun hrot_eq' ⟨k + 1, by omega⟩
          dsimp only [rot] at hev
          have hf1 : (⟨if k + 1 ≤ k' then k + 1 else n + k' - (k + 1), by split_ifs <;> omega⟩ : Fin n) = ⟨k + 1, by omega⟩ :=
            Fin.ext (by dsimp only; split_ifs <;> omega)
          have hf2 : (⟨if k + 1 ≤ k then k + 1 else n + k - (k + 1), by split_ifs <;> omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
            Fin.ext (by dsimp only; split_ifs <;> omega)
          rw [hf1, hf2] at hev
          have := congrArg Fin.val (hbij.1 hev)
          dsimp only at this; omega
    -- Relate H'.degree (P.1 (n - 1)) to K.card
    have hH_deg : H'.degree (P.1 ⟨n - 1, by omega⟩) =
        1 + (if H'.Adj (P.1 ⟨n - 1, by omega⟩) a then 1 else 0) + K.card := by
      let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n => H'.Adj (P.1 ⟨n - 1, by omega⟩) (P.1 j)
      have hS_card : H'.degree (P.1 ⟨n - 1, by omega⟩) = S.card := by
        rw [SimpleGraph.degree]
        refine Finset.card_bij (fun w hw => Classical.choose (hbij.2 w)) ?_ ?_ ?_
        · intro w hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [Classical.choose_spec (hbij.2 w)]
          exact (SimpleGraph.mem_neighborFinset H' _ w).mp hw
        · intro w₁ _ w₂ _ heq
          rw [← Classical.choose_spec (hbij.2 w₁), ← Classical.choose_spec (hbij.2 w₂), heq]
        · intro j hj
          refine ⟨P.1 j, (SimpleGraph.mem_neighborFinset H' _ (P.1 j)).mpr (Finset.mem_filter.mp hj).2, ?_⟩
          exact hbij.1 (Classical.choose_spec (hbij.2 (P.1 j)))
      rw [hS_card]
      have hS_split : S = ({⟨n - 2, by omega⟩} : Finset (Fin n)) ∪
          (if H'.Adj (P.1 ⟨n - 1, by omega⟩) a then {⟨0, by omega⟩} else ∅) ∪
          (K.attach.image fun k => ⟨k.1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp k.2).1).2; omega⟩) := by
        ext ⟨j, hj⟩
        simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_attach, Subtype.exists]
        constructor
        · intro hadj
          have hj_ne : j ≠ n - 1 := by
            intro h; subst h; exact H'.ne_of_adj hadj rfl
          by_cases hj2 : j = n - 2
          · left; left; exact Fin.ext hj2
          · by_cases hj0 : j = 0
            · left; right
              have hja : P.1 ⟨j, hj⟩ = a := by
                have : (⟨j, hj⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hj0
                rw [this, hP0]
              rw [hja] at hadj
              simp [hadj, hj0]
            · right
              refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by rw [dif_pos hj]; exact hadj⟩, Fin.ext rfl⟩
        · rintro ((heq | h0) | ⟨k, hk, heq⟩)
          · rw [heq]
            have h1 := hstep (n - 2) (by omega)
            have hidx : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hidx] at h1
            exact h1.symm
          · split_ifs at h0 with hadj
            · rw [Finset.mem_singleton.mp h0, hP0]; exact hadj
            · exact (Finset.notMem_empty _ h0).elim
          · have hjk : j = k := congrArg Fin.val heq.symm
            subst hjk
            have h := (Finset.mem_filter.mp hk).2
            rw [dif_pos hj] at h
            exact h
      rw [hS_split]
      have hdisj1 : Disjoint ({⟨n - 2, by omega⟩} : Finset (Fin n))
          (if H'.Adj (P.1 ⟨n - 1, by omega⟩) a then {⟨0, by omega⟩} else ∅) := by
        split_ifs
        · rw [Finset.disjoint_singleton]; intro h; have := congrArg Fin.val h; dsimp at this; omega
        · exact Finset.disjoint_empty_right _
      have hdisj2 : Disjoint (({⟨n - 2, by omega⟩} : Finset (Fin n)) ∪
          (if H'.Adj (P.1 ⟨n - 1, by omega⟩) a then {⟨0, by omega⟩} else ∅))
          (K.attach.image fun k => ⟨k.1, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp k.2).1).2; omega⟩) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨⟨k, hk⟩, _, rfl⟩
        have hkIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        rcases Finset.mem_union.mp hx1 with h1 | h2
        · have := congrArg Fin.val (Finset.mem_singleton.mp h1); dsimp at this; omega
        · by_cases hadj : H'.Adj (P.1 ⟨n - 1, by omega⟩) a
          · rw [if_pos hadj] at h2
            have := congrArg Fin.val (Finset.mem_singleton.mp h2); dsimp at this; omega
          · rw [if_neg hadj] at h2
            exact Finset.notMem_empty _ h2
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_singleton, Finset.card_image_of_injective _ (fun k₁ k₂ h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach]
      split_ifs <;> simp
    rw [hH_deg] at hPodd
    rw [hdeg_eq]
    by_cases hadj : H'.Adj (P.1 ⟨n - 1, by omega⟩) a
    · simp only [hadj, ↓reduceIte, iff_true] at hPodd ⊢
      rcases hPodd with ⟨m, hm⟩
      exact ⟨m - 1, by omega⟩
    · simp only [hadj, ↓reduceIte, iff_false] at hPodd ⊢
      rintro ⟨m, hm⟩
      rcases hPodd with ⟨m', hm'⟩
      omega
  -- Handshaking lemma on L: the number of odd-degree vertices of L is even
  have heven_odd : Even (Finset.univ.filter fun P : HamPath => Odd (L.degree P)).card := by
    have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges L
    have heven_sum : Even (∑ P : HamPath, L.degree P) := ⟨L.edgeFinset.card, by omega⟩
    have hmod : (∑ P : HamPath, L.degree P) % 2 =
        (Finset.univ.filter fun P : HamPath => Odd (L.degree P)).card % 2 := by
      have h1 : ∀ P : HamPath, L.degree P % 2 = if Odd (L.degree P) then 1 else 0 := by
        intro P
        by_cases h : Odd (L.degree P)
        · rw [if_pos h]; exact Nat.odd_iff.mp h
        · rw [if_neg h]; exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp h)
      rw [Finset.sum_nat_mod]
      have h2 : ∑ P : HamPath, L.degree P % 2 =
          (Finset.univ.filter fun P : HamPath => Odd (L.degree P)).card := by
        rw [Finset.sum_congr rfl (fun P _ => h1 P), Finset.sum_boole, Nat.cast_id]
      rw [h2]
    rw [Nat.even_iff] at heven_sum ⊢
    omega
  -- P₀ from the original cycle c is in HamPath and closes to a cycle
  have hP0_mem : (e : Fin n → V) ∈ HamPath := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.bijective, he0, rfl, fun i hi => ?_⟩
    exact hcH _ _ ((he_edges _ _).mpr (Or.inl ⟨i, hi, rfl⟩))
  let P₀ : HamPath := ⟨e, hP0_mem⟩
  have hP0_odd : P₀ ∈ Finset.univ.filter fun P : HamPath => Odd (L.degree P) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hL_odd_iff P₀ hodd).mpr ?_⟩
    exact hcH _ _ ((he_edges _ _).mpr (Or.inr rfl))
  have hcard_ge2 : 2 ≤ (Finset.univ.filter fun P : HamPath => Odd (L.degree P)).card := by
    have hpos : 0 < (Finset.univ.filter fun P : HamPath => Odd (L.degree P)).card :=
      Finset.card_pos.mpr ⟨P₀, hP0_odd⟩
    rcases heven_odd with ⟨m, hm⟩
    omega
  have hex_P1 : ∃ P₁ : HamPath, P₁ ≠ P₀ ∧ Odd (L.degree P₁) := by
    have hne_emp : ((Finset.univ.filter fun P : HamPath => Odd (L.degree P)).erase P₀).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hP0_odd]
      omega
    obtain ⟨P₁, hP₁⟩ := hne_emp
    exact ⟨P₁, Finset.ne_of_mem_erase hP₁,
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hP₁)).2⟩
  rcases hex_P1 with ⟨P₁, hP1_ne, hP1_odd⟩
  rcases (Finset.mem_filter.mp P₁.2).2 with ⟨hP1_bij, hP1_0, hP1_1, hP1_step⟩
  by_cases hP1_close : G.Adj (P₁.1 ⟨n-1, by omega⟩) a
  case neg =>
    right
    refine ⟨P₁.1,hP1_bij,hP1_0,hP1_1,hP1_step,Nat.not_odd_iff_even.mp ?_,hP1_close⟩
    intro hterminal
    exact hP1_close (hHG ((hL_odd_iff P₁ hterminal).mp hP1_odd))
  left
  -- Build the second Hamiltonian cycle d from P₁
  let l : List V := List.ofFn P₁.1 ++ [a]
  have hl_len : l.length = n + 1 := by simp [l]
  have hl_ne : l ≠ [] := by intro h; have := congrArg List.length h; simp [l] at this
  have hl_get : ∀ i : ℕ, (hi : i < n) → l[i]'(by omega) = P₁.1 ⟨i, hi⟩ := by
    intro i hi
    dsimp only [l]
    rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
  have hl_last : l[n]'(by omega) = a := by
    dsimp only [l]
    rw [List.getElem_append_right (by simp)]
    simp
  have hl_adj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1] := by
    intro i hi
    by_cases hin : i + 1 < n
    · rw [hl_get i (by omega), hl_get (i + 1) hin]
      exact hHG (hP1_step i hin)
    · have hi_eq : i = n - 1 := by omega
      have hi1_eq : i + 1 = n := by omega
      have h1 : l[i] = P₁.1 ⟨n - 1, by omega⟩ := by rw [hl_get i (by omega)]; exact congrArg P₁.1 (Fin.ext hi_eq)
      have h2 : l[i + 1] = a := by
        have : l[i + 1] = l[n]'(by omega) := by congr 1
        rw [this, hl_last]
      rw [h1, h2]
      exact hP1_close
  obtain ⟨d0, hd0_sup, hd0_len, hd0_edges⟩ := walkOfChain_exists G l hl_ne hl_adj
  have hl_head : l.head hl_ne = a := by
    rw [List.head_eq_getElem_zero, hl_get 0 (by omega), hP1_0]
  have hl_getLast : l.getLast hl_ne = a := by
    rw [List.getLast_eq_getElem]
    have : l[l.length - 1]'(by omega) = l[n]'(by omega) := by congr 1; omega
    rw [this, hl_last]
  let d : G.Walk a a := d0.copy hl_head hl_getLast
  have hd_sup : d.support = l := by simp [d, hd0_sup]
  have hd_dl : d.support.dropLast = List.ofFn P₁.1 := by
    rw [hd_sup]; simp [l]
  have hd_nodup : d.support.dropLast.Nodup := by
    rw [hd_dl, List.nodup_ofFn]
    exact hP1_bij.1
  have hd_len : d.length = n := by
    have : d.length + 1 = n + 1 := by rw [Walk.length_copy, hd0_len, hl_len]
    omega
  have hd_ham : LovaszPlummerConjecture.IsHamiltonianCycle G d := by
    refine ⟨?_, fun w => ?_⟩
    · have hnodup_edges : d.edges.Nodup := by
        have hlen_e : d.edges.length = n := by rw [Walk.length_edges, hd_len]
        rw [List.nodup_iff_injective_getElem]
        intro i j hij
        have hedge_get : ∀ k : Fin d.edges.length, d.edges[k.val] = s(l[k.val]'(by omega), l[k.val + 1]'(by omega)) := by
          intro k
          have h1 : d.getVert k.val = l[k.val]'(by omega) := by
            rw [Walk.getVert_eq_support_getElem d (by omega)]; simp [hd_sup]
          have h2 : d.getVert (k.val + 1) = l[k.val + 1]'(by omega) := by
            rw [Walk.getVert_eq_support_getElem d (by omega)]; simp [hd_sup]
          rw [← h1, ← h2]
          exact Walk.getElem_edges k.isLt
        dsimp only at hij
        rw [hedge_get i, hedge_get j, Sym2.eq_iff] at hij
        have hl_inj : ∀ x y : ℕ, (hx : x < n) → (hy : y < n) → l[x]'(by omega) = l[y]'(by omega) → x = y := by
          intro x y hx hy hxy
          rw [hl_get x hx, hl_get y hy] at hxy
          exact congrArg Fin.val (hP1_bij.1 hxy)
        have hl_eq_a : ∀ x : ℕ, (hx : x < n) → l[x]'(by omega) = a → x = 0 := by
          intro x hx hxa
          rw [hl_get x hx, ← hP1_0] at hxa
          exact congrArg Fin.val (hP1_bij.1 hxa)
        rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Fin.ext (hl_inj i.val j.val (by omega) (by omega) h1)
        · by_cases hi1 : i.val + 1 < n <;> by_cases hj1 : j.val + 1 < n
          · have e1 := hl_inj i.val (j.val + 1) (by omega) hj1 h1
            have e2 := hl_inj (i.val + 1) j.val hi1 (by omega) h2
            omega
          · have hj_eq : j.val + 1 = n := by omega
            have h1' : l[i.val]'(by omega) = a := by
              have : l[j.val + 1]'(by omega) = l[n]'(by omega) := by congr 1
              rw [h1, this, hl_last]
            have hi0 := hl_eq_a i.val (by omega) h1'
            have e2 := hl_inj (i.val + 1) j.val hi1 (by omega) h2
            omega
          · have hi_eq : i.val + 1 = n := by omega
            have h2' : l[j.val]'(by omega) = a := by
              have : l[i.val + 1]'(by omega) = l[n]'(by omega) := by congr 1
              rw [← h2, this, hl_last]
            have hj0 := hl_eq_a j.val (by omega) h2'
            have e1 := hl_inj i.val (j.val + 1) (by omega) hj1 h1
            omega
          · have : i.val = n - 1 := by omega
            have : j.val = n - 1 := by omega
            exact Fin.ext (by omega)
      have hd_tail_nodup : d.support.tail.Nodup := by
        rw [hd_sup]
        have hcons : l = a :: ((List.ofFn P₁.1).tail ++ [a]) := by
          have hof : List.ofFn P₁.1 = a :: (List.ofFn P₁.1).tail := by
            have hne : List.ofFn P₁.1 ≠ [] := by simp; omega
            have h0 : (List.ofFn P₁.1).head hne = a := by
              rw [List.head_eq_getElem_zero, List.getElem_ofFn]; exact hP1_0
            conv_lhs => rw [← List.cons_head_tail hne, h0]
          dsimp only [l]; rw [hof]; simp
        rw [hcons, List.tail_cons, List.nodup_append]
        have hnod : (a :: (List.ofFn P₁.1).tail).Nodup := by
          have hne : List.ofFn P₁.1 ≠ [] := by simp; omega
          have h0 : (List.ofFn P₁.1).head hne = a := by
            rw [List.head_eq_getElem_zero, List.getElem_ofFn]; exact hP1_0
          rw [← h0, List.cons_head_tail hne, List.nodup_ofFn]; exact hP1_bij.1
        rw [List.nodup_cons] at hnod
        refine ⟨hnod.2, List.nodup_singleton a, fun x hx y hy => ?_⟩
        rw [List.mem_singleton.mp hy]
        intro hxa; exact hnod.1 (hxa ▸ hx)
      exact Walk.IsCycle.mk (Walk.IsCircuit.mk ⟨hnodup_edges⟩ (by intro h; rw [h] at hd_len; simp at hd_len; omega)) hd_tail_nodup
    · obtain ⟨j, hj⟩ := hP1_bij.2 w
      rw [hd_sup]
      have : w = l[j.val]'(by omega) := by rw [hl_get j.val j.isLt, hj]
      rw [this]
      exact List.getElem_mem (by omega)
  -- Show d.edges.toFinset ≠ c.edges.toFinset
  refine ⟨a, d, hd_ham, ?_⟩
  intro hset_eq
  apply hP1_ne
  apply Subtype.ext
  funext ⟨k, hk⟩
  -- Strong induction on k < n showing P₁.1 ⟨k, hk⟩ = e ⟨k, hk⟩
  have hrec : ∀ m : ℕ, (hm : m < n) → P₁.1 ⟨m, hm⟩ = e ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      by_cases hm0 : m = 0
      · subst hm0; exact hP1_0.trans he0.symm
      · by_cases hm1 : m = 1
        · subst hm1; exact hP1_1
        · have hprev := ih (m - 1) (by omega) (by omega)
          have hprev2 := ih (m - 2) (by omega) (by omega)
          have hedge_d : s(P₁.1 ⟨m - 1, by omega⟩, P₁.1 ⟨m, hm⟩) ∈ d.edges := by
            rw [Walk.edges_copy, hd0_edges]
            refine ⟨m - 1, by omega, ?_⟩
            have hm1_eq : m - 1 + 1 = m := by omega
            have hl1 : l[m - 1]'(by omega) = P₁.1 ⟨m - 1, by omega⟩ := hl_get (m - 1) (by omega)
            have hl2 : l[m - 1 + 1]'(by omega) = P₁.1 ⟨m, hm⟩ := by
              rw [hl_get (m - 1 + 1) (by omega)]; exact congrArg P₁.1 (Fin.ext hm1_eq)
            rw [hl1, hl2]
          have hedge_c : s(e ⟨m - 1, by omega⟩, P₁.1 ⟨m, hm⟩) ∈ c.edges := by
            have hmem : s(P₁.1 ⟨m - 1, by omega⟩, P₁.1 ⟨m, hm⟩) ∈ c.edges.toFinset := by
              rw [← hset_eq, List.mem_toFinset]; exact hedge_d
            rw [List.mem_toFinset, hprev] at hmem
            exact hmem
          have hne_prev2 : P₁.1 ⟨m, hm⟩ ≠ e ⟨m - 2, by omega⟩ := by
            rw [← hprev2]; intro h; have := congrArg Fin.val (hP1_bij.1 h); dsimp at this; omega
          rcases (he_edges _ _).mp hedge_c with ⟨i, hi, heq⟩ | heq
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have hi_eq : i = m - 1 := by have := congrArg Fin.val (e.injective h1).symm; dsimp at this; exact this
              rw [h2]; exact congrArg e (Fin.ext (by change i + 1 = m; omega))
            · have hi_eq : i + 1 = m - 1 := by have := congrArg Fin.val (e.injective h1).symm; dsimp at this; exact this
              exact absurd (by rw [h2]; exact congrArg e (Fin.ext (by change i = m - 2; omega))) hne_prev2
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
            · have := congrArg Fin.val (e.injective h1); dsimp at this; omega
            · have h1' : e ⟨m - 1, by omega⟩ = e ⟨0, by omega⟩ := h1.trans he0.symm
              have := congrArg Fin.val (e.injective h1'); dsimp at this; omega
  exact hrec k hk
