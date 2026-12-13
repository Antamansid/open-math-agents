import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R3_H2_R2
import Mathlib

/-!
Switching across cuts preserves triangle parity. Bound the total number
of monochromatic sets over all switches by coding the signs off the set
and one additional bit at a vertex of the set.
-/
namespace CutSwitch
open Finset
open scoped Classical
variable {m : ℕ}

def switched (C : Fin m → Fin m → Bool) (f : Fin m → Bool) (x y : Fin m) :=
  (C x y != f x) != f y

def flat (C : Fin m → Fin m → Bool) (S : Finset (Fin m)) (c : Bool) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z →
    ((C x y != C y z) != C x z) = c

def mono (D : Fin m → Fin m → Bool) (S : Finset (Fin m)) (c : Bool) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y = c

private lemma tri : ∀ a b d x y z c : Bool, ((a != x) != y) = c →
    ((b != y) != z) = c → ((d != x) != z) = c → ((a != b) != d) = c := by decide

lemma parity {C : Fin m → Fin m → Bool} {S : Finset (Fin m)}
    {f : Fin m → Bool} {c : Bool} (h : mono (switched C f) S c) : flat C S c := by
  intro x hx y hy z hz hxy hyz hxz
  exact tri _ _ _ (f x) (f y) (f z) c
    (h x hx y hy hxy) (h y hy z hz hyz) (h x hx z hz hxz)

lemma few (C : Fin m → Fin m → Bool) (S : Finset (Fin m)) (hs : 2 < S.card) :
    (univ.filter (fun f : Fin m → Bool => ∃ c, mono (switched C f) S c)).card ≤
      2 * 2 ^ (m - S.card) := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hs
  let code := fun f : Fin m → Bool => (f x,fun i : ↥(Sᶜ : Finset (Fin m)) => f i)
  have he : 2 * 2 ^ (m - S.card) =
      (univ : Finset (Bool × (↥(Sᶜ : Finset (Fin m)) → Bool))).card := by
    simp
  rw [he]
  apply card_le_card_of_injOn code (fun _ _ => mem_univ _)
  intro f hf g hg e
  obtain ⟨c,hc⟩ := (mem_filter.mp hf).2
  obtain ⟨d,hd⟩ := (mem_filter.mp hg).2
  have h0 := parity hc x hx y hy z hz hxy hyz hxz
  have h1 := parity hd x hx y hy z hz hxy hyz hxz
  have heq : c = d := h0.symm.trans h1
  have hx' : f x = g x := congrArg Prod.fst e
  funext i
  by_cases hi : i ∈ S
  · by_cases h : x = i
    · exact h ▸ hx'
    have hh := (hc x hx i hi h).trans (heq.trans (hd x hx i hi h).symm)
    unfold switched at hh
    rw [hx'] at hh
    exact (show ∀ a b c : Bool, (a != b) = (a != c) → b = c by decide) _ _ _ hh
  · exact congrFun (congrArg Prod.snd e) ⟨i,mem_compl.mpr hi⟩

lemma realizable {C : Fin m → Fin m → Bool} (hC : ∀ x y, C x y = C y x)
    {S : Finset (Fin m)} (hs : S.Nonempty) {c : Bool} (h : flat C S c) :
    ∃ f, mono (switched C f) S c := by
  obtain ⟨x,hx⟩ := hs
  let f := fun y => if y = x then false else C x y != c
  refine ⟨f, ?_⟩
  intro y hy z hz hyz
  by_cases a : y = x
  · subst y
    simp [switched, f, hyz.symm]
  by_cases b : z = x
  · subst z
    simp [switched, f, a, hC y x]
  have ht := h x hx y hy z hz (Ne.symm a) hyz (Ne.symm b)
  simp only [switched, f, if_neg a, if_neg b]
  exact (show ∀ u v w d : Bool, ((u != v) != w) = d →
      ((v != (u != d)) != (w != d)) = d by decide) _ _ _ _ ht

theorem averaging (k L : ℕ) (hk : 3 ≤ k) (C : Fin m → Fin m → Bool)
    (hC : ∀ x y, C x y = C y x)
    (h : 2 * (((univ : Finset (Fin m)).powersetCard k).filter
      (fun S => ∃ c, flat C S c)).card < 2 ^ k * (L+1)) :
    ∃ D : Fin m → Fin m → Bool, (∀ x y, D x y = D y x) ∧
      (((univ : Finset (Fin m)).powersetCard k).filter (fun S => ∃ c, mono D S c)).card ≤ L := by
  by_cases hkm : k ≤ m
  swap
  · refine ⟨C,hC,?_⟩
    rw [powersetCard_eq_empty.mpr (show (univ : Finset (Fin m)).card < k by simpa using not_le.mp hkm)]
    simp
  let A := (univ : Finset (Fin m)).powersetCard k
  let B := A.filter fun S => ∃ c, flat C S c
  let F := (univ : Finset (Fin m → Bool))
  let R := fun (f : Fin m → Bool) S => ∃ c, mono (switched C f) S c
  have ht : (∑ f ∈ F, (B.filter (R f)).card) < F.card * (L+1) := by
    calc
      _ = ∑ S ∈ B, (F.filter fun f => R f S).card := by
        simp only [card_filter]
        exact sum_comm
      _ ≤ ∑ _S ∈ B, 2 * 2 ^ (m-k) := by
        apply sum_le_sum
        intro S hS
        have hsk := (mem_powersetCard.mp (mem_filter.mp hS).1).2
        simpa only [hsk] using few C S (by omega)
      _ = 2 * B.card * 2^(m-k) := by rw [sum_const, smul_eq_mul]; ring
      _ < 2 ^ k * (L+1) * 2 ^ (m-k) := Nat.mul_lt_mul_of_pos_right h (by positivity)
      _ = _ := by
        rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hkm]
        simp [F]
  obtain ⟨f,_,hs⟩ : ∃ f ∈ F, (B.filter (R f)).card ≤ L := by
    by_contra! hbad
    have hh := sum_le_sum (s := F) (fun f a => Nat.succ_le_iff.mpr (hbad f a))
    rw [sum_const, smul_eq_mul] at hh
    exact ht.not_ge hh
  refine ⟨switched C f, ?_, le_trans (card_le_card ?_) hs⟩
  · intro x y
    unfold switched
    rw [hC y x]
    exact (show ∀ a b c : Bool, ((a != b) != c) = ((a != c) != b) by decide) _ _ _
  · intro S hS
    obtain ⟨ha,c,hc⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,c,parity hc⟩,c,hc⟩

end CutSwitch
open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R3_H2_R2.H2 := by
  intro m n k _ hk C hC h
  have he : (((univ : Finset (Fin m)).powersetCard k).filter (fun S =>
        ∃ c : Bool, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z →
          ((C x y != C y z) != C x z) = c)) =
      (((univ : Finset (Fin m)).powersetCard k).filter (fun S => ∃ c, CutSwitch.flat C S c)) := by
    congr 1
  rw [he] at h
  obtain ⟨D,hD,hm⟩ := CutSwitch.averaging k (m-n) hk C hC h
  refine ⟨D,hD,le_trans (card_le_card ?_) hm⟩
  intro S hs
  exact mem_filter.mpr (mem_filter.mp hs)
