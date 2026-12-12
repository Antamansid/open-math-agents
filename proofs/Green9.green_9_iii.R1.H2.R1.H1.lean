import OMAReductions.R_Green9_green_9_iii_R1_H2_R1
/-! Embedding Boolean-direction lines on the cyclic four-letter cube. -/

open Finset
namespace CyclicFour

def encode {n : ℕ} (x : Fin n → ZMod 4) : 𝔽₅ n := fun i => (2 : ZMod 5) ^ (x i).val

theorem average {n : ℕ} (A : Finset (𝔽₅ n)) :
    ∃ v : 𝔽₅ n, A.card * 4^n ≤
      (univ.filter fun x : Fin n → ZMod 4 => v + encode x ∈ A).card * 5^n := by
  let T := A ×ˢ (univ : Finset (Fin n → ZMod 4))
  let f (z : 𝔽₅ n × (Fin n → ZMod 4)) := z.1 - encode z.2
  let g (v : 𝔽₅ n) := (T.filter fun z => f z = v).card
  have count : ∑ v, g v = A.card * 4^n := by
    unfold g
    rw [sum_card_fiberwise_eq_card_filter]
    simp [T,ZMod.card]
  have sum : ∑ _v : 𝔽₅ n, A.card * 4^n ≤ ∑ v : 𝔽₅ n, g v * 5^n := by
    rw [sum_const,← sum_mul,count]
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin,ZMod.card,smul_eq_mul]
    exact le_of_eq (Nat.mul_comm _ _)
  obtain ⟨v,_,hv⟩ := exists_le_of_sum_le univ_nonempty sum
  refine ⟨v,hv.trans (Nat.mul_le_mul_right _ ?_)⟩
  apply card_le_card_of_injOn Prod.snd
  · intro z hz
    obtain ⟨hz,hv'⟩ := mem_filter.mp hz
    have eq := sub_eq_iff_eq_add.mp (show z.1 - encode z.2 = v from hv')
    exact mem_filter.mpr ⟨mem_univ _,eq ▸ (mem_product.mp hz).1⟩
  · intro z hz y hy e
    have ez := sub_eq_iff_eq_add.mp (show z.1 - encode z.2 = v from (mem_filter.mp hz).2)
    have ey := sub_eq_iff_eq_add.mp (show y.1 - encode y.2 = v from (mem_filter.mp hy).2)
    exact Prod.ext (ez.trans ((congrArg (fun u => v + encode u) e).trans ey.symm)) e

def index (j : Fin 4) : ZMod 4 := if j = 2 then 3 else if j = 3 then 2 else j.val

theorem cycle : ∀ (x : ZMod 4) (j : Fin 4),
    (2 : ZMod 5) ^ (x + index j).val = (2 : ZMod 5)^x.val + j.val • (2 : ZMod 5)^x.val := by
  decide +kernel

theorem distinct : ∀ (x : ZMod 4) (i j : Fin 4),
    i.val • (2 : ZMod 5)^x.val = j.val • (2 : ZMod 5)^x.val → i = j := by
  decide +kernel

theorem free {n : ℕ} {A : Finset (𝔽₅ n)} (hA : (A : Set (𝔽₅ n)).IsAPOfLengthFree 4)
    (v : 𝔽₅ n) (x w : Fin n → ZMod 4) (hw : ∀ i, w i = 0 ∨ w i = 1)
    (hc : ∀ t : ZMod 4, v + encode (x + t • w) ∈ A) : w = 0 := by
  by_contra h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have wi : w i = 1 := (hw i).resolve_left hi
  let a := v + encode x
  let d : 𝔽₅ n := fun k => if w k = 1 then encode x k else 0
  let u (j : ℕ) := a + j • d
  have spec (j : Fin 4) : u j.val = v + encode (x + index j • w) := by
    funext k
    rcases hw k with e|e
    · simp [u,a,d,encode,Pi.smul_apply,e,show (0 : ZMod 4) ≠ 1 by decide]
    · simp [u,a,d,encode,Pi.smul_apply,e,cycle,add_assoc]
  let S := (range 4).image u
  have card : S.card = 4 := by
    unfold S
    rw [card_image_of_injOn,card_range]
    intro b hb c hc' e
    have he := congrFun (add_left_cancel (show a + b • d = a + c • d from e)) i
    simp only [Pi.smul_apply,d,wi,if_true,encode] at he
    exact congrArg Fin.val (distinct (x i) ⟨b,mem_range.mp hb⟩ ⟨c,mem_range.mp hc'⟩ he)
  have sub : (S : Set (𝔽₅ n)) ⊆ ↑A := by
    intro z hz
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    rw [show u b = _ from spec ⟨b,mem_range.mp hb⟩]
    exact hc _
  have ap : (S : Set (𝔽₅ n)).IsAPOfLength 4 := by
    refine ⟨a,d,?_,?_⟩
    · change (S : Set (𝔽₅ n)).encard = _
      rw [Set.encard_coe_eq_coe_finsetCard,card]
      norm_num
    · ext z
      simp only [Set.mem_ofPred_eq,exists_prop,mem_coe,S,mem_image,mem_range,u]
      change (∃ j : ℕ, j < 4 ∧ a + j • d = z) ↔
        ∃ j : ℕ, (j : ℕ∞) < ((4 : ℕ) : ℕ∞) ∧ a + j • d = z
      simp only [ENat.natCast_lt_natCast]
  exact (by norm_num : ¬ (4 : ℕ∞) ≤ 1) (hA _ sub ap)

end CyclicFour

theorem OMA.solution : OMA.R_Green9_green_9_iii_R1_H2_R1.H1 := by
  intro n A hA
  obtain ⟨v,hv⟩ := CyclicFour.average A
  refine ⟨univ.filter (fun x => v + CyclicFour.encode x ∈ A),hv,?_⟩
  intro x w hw h
  exact CyclicFour.free hA v x w hw fun t => (mem_filter.mp (h t)).2

