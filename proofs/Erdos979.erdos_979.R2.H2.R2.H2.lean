import OMAReductions.R_Erdos979_erdos_979_R2_H2_R2
import Mathlib

/-!
A quantitative descent for sparse equal-sum families.
A fiber of length t and size greater than B^t contains a shorter
(possibly unchanged) fiber with relative degree below 1/B. Erasing
the same term in every representation preserves distinctness.
-/
namespace PowerPetals
open Finset

def fiber (k t n : ℕ) (S : Finset (Multiset ℕ)) :=
  ∀ P ∈ S, P.card = t ∧ (∀ p ∈ P, Nat.Prime p) ∧ n = (P.map (· ^ k)).sum

def sparse (B : ℕ) (S : Finset (Multiset ℕ)) :=
  ∀ p : ℕ, B * (S.filter (fun P => p ∈ P)).card < S.card

theorem descend (k B t n : ℕ) (S : Finset (Multiset ℕ)) (hf : fiber k t n S)
    (hs : B^t < S.card) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ t ∧ ∃ m : ℕ, ∃ U : Finset (Multiset ℕ),
      fiber k r m U ∧ sparse B U := by
  induction t generalizing S n with
  | zero =>
    have h : S ⊆ {0} := fun P hp => mem_singleton.mpr (Multiset.card_eq_zero.mp (hf P hp).1)
    have hc := card_le_card h
    simp only [card_singleton] at hc
    exact False.elim (hs.not_ge (by simpa using hc))
  | succ t ih =>
    by_cases h : sparse B S
    · exact ⟨t+1,by omega,le_rfl,n,S,hf,h⟩
    unfold sparse at h
    push Not at h
    obtain ⟨p,hp⟩ := h
    let T := S.filter fun P => p ∈ P
    let U := T.image (fun P => P.erase p)
    have hc : U.card = T.card := by
      apply card_image_iff.mpr
      intro P hP Q hQ he
      have ha := Multiset.cons_erase (mem_filter.mp hP).2
      have hb := Multiset.cons_erase (mem_filter.mp hQ).2
      exact ha.symm.trans ((congrArg (Multiset.cons p) he).trans hb)
    have hu : B^t < U.card := by
      rw [hc]
      by_contra! hle
      rw [pow_succ', mul_comm] at hs
      exact hs.not_ge ((hp.trans (Nat.mul_le_mul_left B hle)).trans_eq (mul_comm _ _))
    have hg : fiber k t (n-p^k) U := by
      intro Q hQ
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hQ
      obtain ⟨a,b⟩ := mem_filter.mp hP
      obtain ⟨hl,ha,hn⟩ := hf P a
      rw [← Multiset.cons_erase b, Multiset.card_cons] at hl
      rw [← Multiset.cons_erase b, Multiset.map_cons, Multiset.sum_cons] at hn
      exact ⟨Nat.succ.inj hl, fun q hq => ha q (Multiset.mem_of_mem_erase hq), by omega⟩
    obtain ⟨r,h1,h2,hh⟩ := ih _ U hg hu
    exact ⟨r,h1,by omega,hh⟩

theorem avoid (B : ℕ) (S : Finset (Multiset ℕ)) (hs : sparse B S)
    (C : Finset ℕ) (hc : C.card ≤ B) :
    ∃ P ∈ S, ∀ p ∈ P, p ∉ C := by
  by_contra! h
  let d := fun p : ℕ => S.filter (fun P => p ∈ P)
  have he : S ⊆ C.biUnion d := by
    intro P hP
    obtain ⟨p,hp,hc⟩ := h P hP
    exact mem_biUnion.mpr ⟨p,hc,mem_filter.mpr ⟨hP,hp⟩⟩
  have hh : S.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hs 0))
  obtain ⟨Q,hQ⟩ := hh
  obtain ⟨p,_,hp⟩ := h Q hQ
  obtain ⟨q,hq,hm⟩ := C.exists_max_image (fun z => (d z).card) ⟨p,hp⟩
  apply (hs q).not_ge
  calc
    _ ≤ _ := card_le_card he
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _p ∈ C, (d q).card := sum_le_sum hm
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hc

theorem pack (k M N : ℕ) (S : Finset (Multiset ℕ))
    (hl : ∀ P ∈ S, 1 ≤ P.card ∧ P.card ≤ k) (hs : sparse (N+M*k) S) :
    ∃ T ⊆ S, T.card = M ∧ (∀ P ∈ T, ∀ p ∈ P, N ≤ p) ∧
      ∀ P ∈ T, ∀ Q ∈ T, P ≠ Q → ∀ p ∈ P, p ∉ Q := by
  induction M with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp,by simp⟩
  | succ M ih =>
    have h' : sparse (N+M*k) S := by
      intro p
      apply lt_of_le_of_lt _ (hs p)
      exact Nat.mul_le_mul_right _ (by rw [Nat.succ_mul]; omega)
    obtain ⟨T,ht,hcard,hbig,hdis⟩ := ih h'
    let C := range N ∪ T.biUnion Multiset.toFinset
    have hc : C.card ≤ N + M.succ*k := by
      apply le_trans (card_union_le _ _)
      rw [card_range]
      apply Nat.add_le_add_left
      calc
        _ ≤ _ := card_biUnion_le
        _ ≤ ∑ _Q ∈ T, k :=
          sum_le_sum fun Q hQ => Q.toFinset_card_le.trans (hl Q (ht hQ)).2
        _ ≤ _ := by rw [sum_const, smul_eq_mul, hcard, Nat.succ_mul]; omega
    obtain ⟨P,hP,ha⟩ := avoid _ S hs C hc
    have hd (Q) (hQ : Q ∈ T) (p) (hp : p ∈ P) (hq : p ∈ Q) : False :=
      ha p hp (mem_union_right _ (mem_biUnion.mpr ⟨Q,hQ,Multiset.mem_toFinset.mpr hq⟩))
    have hn : P ∉ T := by
      intro h
      obtain ⟨p,hp⟩ := Multiset.card_pos_iff_exists_mem.mp (hl P hP).1
      exact hd P h p hp hp
    refine ⟨insert P T, insert_subset hP ht, by rw [card_insert_of_notMem hn, hcard], ?_, ?_⟩
    · intro Q hQ p hp
      rcases mem_insert.mp hQ with rfl|hQ
      · exact le_of_not_gt (fun h => ha p hp (mem_union_left _ (mem_range.mpr h)))
      · exact hbig Q hQ p hp
    · intro A hA B hB hn' p hp hq
      rcases mem_insert.mp hA with rfl|ha' <;> rcases mem_insert.mp hB with rfl|hb'
      · exact hn' rfl
      · exact hd B hb' p hp hq
      · exact hd A ha' p hq hp
      · exact hdis A ha' B hb' hn' p hp hq

theorem extract (k M N n : ℕ) (S : Finset (Multiset ℕ)) (hf : fiber k k n S)
    (hs : (N+M*k)^k < S.card) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ ∃ m : ℕ, ∃ U : Finset (Multiset ℕ),
      fiber k r m U ∧ U.card = M ∧ (∀ P ∈ U, ∀ p ∈ P, N ≤ p) ∧
      ∀ P ∈ U, ∀ Q ∈ U, P ≠ Q → ∀ p ∈ P, p ∉ Q := by
  obtain ⟨r,h1,hk,m,T,hT,hb⟩ := descend k (N+M*k) k n S hf hs
  obtain ⟨U,hu,hc,hl,hd⟩ := pack k M N T
    (fun P a => by rw [(hT P a).1]; exact ⟨h1,hk⟩) hb
  exact ⟨r,h1,hk,m,U,fun P a => hT P (hu a),hc,hl,hd⟩

end PowerPetals
namespace PowerPetals
open Finset

/-- A single shorter length works simultaneously for every size and cutoff. -/
theorem fixed_length (k : ℕ) (hk : 2 ≤ k) :
    (∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ S : Finset (Multiset ℕ), S.card = M ∧ fiber k k n S) →
    (∃ t : ℕ, 2 ≤ t ∧ t ≤ k ∧ ∀ M N : ℕ, ∃ n : ℕ, ∃ S : Finset (Multiset ℕ),
      S.card = M ∧ fiber k t n S ∧ (∀ P ∈ S, ∀ p ∈ P, N ≤ p) ∧
        ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → ∀ p ∈ P, p ∉ Q) := by
  classical
  intro h
  have hex : ∃ t : ℕ, 1 ≤ t ∧ t ≤ k ∧ ∀ B : ℕ, ∃ n S, fiber k t n S ∧ sparse B S := by
    by_contra! hno
    choose! B hb using hno
    obtain ⟨i,_,hmax⟩ := (Icc 1 k).exists_max_image B ⟨k,mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) hk,le_rfl⟩⟩
    obtain ⟨n,_,S,hS,hf⟩ := h (B i ^ k + 1) 0
    obtain ⟨t,ht,hu,m,T,hT,hs⟩ := descend k (B i) k n S hf (by omega)
    apply hb t ht hu m T hT
    intro p
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (hmax t (mem_Icc.mpr ⟨ht,hu⟩))) (hs p)
  obtain ⟨t,ht,hu,hs⟩ := hex
  have ht2 : 2 ≤ t := by
    by_contra! h1
    obtain ⟨n,S,hf,hd⟩ := hs 1
    have hne : S.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (hd 0))
    obtain ⟨P,hP⟩ := hne
    obtain ⟨p,hp⟩ := Multiset.card_eq_one.mp ((hf P hP).1.trans (by omega))
    have he (Q) (hQ : Q ∈ S) : p ∈ Q := by
      obtain ⟨q,hq⟩ := Multiset.card_eq_one.mp ((hf Q hQ).1.trans (by omega))
      have hh := (hf P hP).2.2.symm.trans (hf Q hQ).2.2
      simp only [hp,hq,Multiset.map_singleton,Multiset.sum_singleton] at hh
      have hpp : p = q := Nat.pow_left_injective (by omega : k ≠ 0) hh
      simp [hq,hpp]
    have hp' := hd p
    rw [one_mul, filter_eq_self.mpr he] at hp'
    omega
  refine ⟨t,ht2,hu,?_⟩
  intro M N
  obtain ⟨n,S,hf,hd⟩ := hs (N+M*k)
  obtain ⟨U,hu',hc,hl,hh⟩ := pack k M N S
    (fun P a => by rw [(hf P a).1]; exact ⟨ht,hu⟩) hd
  exact ⟨n,U,hc,fun P a => hf P (hu' a),hl,hh⟩

end PowerPetals

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R2_H2_R2.H2 := PowerPetals.pack
