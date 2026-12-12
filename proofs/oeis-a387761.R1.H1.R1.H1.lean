import OMAReductions.R_oeis_a387761_R1_H1_R1
import Mathlib

/-! An elementary counting proof of the x = 1 case of the cubic residue
criterion for x² + 27y² (Cox, Primes of the Form x² + ny², section 4).

If r = 2^m is a nontrivial cube root of unity, count the fibers a,b,c
of (x(1-x))^m at 1,r,r² away from 0,1. The involution x ↦ 1-x gives
a,c even. Cycling x ↦ 1/(1-x) gives b,c divisible by three.
On distinct pairs, (x,y) ↦ (x/y,(1-y)/(1-x)) converts equality of the
two values into equality of m-th powers with product of inputs not one.
The resulting second moment gives (2a-b-c)² + 3(b-c)² = 4p.
Comparing this to p = 1 + 27y² forces (b-c)/3 even, a contradiction. -/

open Finset
namespace CubicCriterion

theorem parity {α : Type} [DecidableEq α] (f : α → α) (S : Finset α)
    (hf : ∀ x ∈ S, f x ∈ S ∧ f (f x) = x ∧ f x ≠ x) : 2 ∣ S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨x, hx⟩ := h
      obtain ⟨hy, h2, hne⟩ := hf x hx
      let T := (S.erase x).erase (f x)
      have hs : T ⊂ S := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
      have hT := ih T hs (by
        intro z hz
        simp only [T, mem_erase] at hz
        obtain ⟨hz1, hz2, hz3⟩ := hz
        obtain ⟨h0, ha, hb⟩ := hf z hz3
        refine ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, h0⟩⟩, ha, hb⟩
        · intro e
          exact hz2 (ha.symm.trans ((congrArg f e).trans h2))
        · intro e
          exact hz1 (ha.symm.trans (congrArg f e)))
      have hc : T.card + 2 = S.card := by
        have h1 := card_erase_add_one hx
        have h2' := card_erase_add_one (mem_erase.mpr ⟨hne, hy⟩)
        unfold T
        omega
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]

theorem triple {α : Type} [DecidableEq α] (f : α → α) (S : Finset α)
    (hf : ∀ x ∈ S, f x ∈ S ∧ f (f (f x)) = x ∧ f x ≠ x) : 3 ∣ S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨x, hx⟩ := h
      obtain ⟨hy, h3, hn⟩ := hf x hx
      obtain ⟨hw, _, hn'⟩ := hf _ hy
      have hnx : f (f x) ≠ x := fun e => hn ((congrArg f e).symm.trans h3)
      let T := ((S.erase x).erase (f x)).erase (f (f x))
      have hs : T ⊂ S := Finset.ssubset_of_subset_of_ssubset
        ((erase_subset _ _).trans (erase_subset _ _)) (erase_ssubset hx)
      have hT := ih T hs (by
        intro z hz
        simp only [T, mem_erase] at hz
        obtain ⟨hz1, hz2, hz3, hz4⟩ := hz
        obtain ⟨h0, ha, hb⟩ := hf z hz4
        refine ⟨?_, ha, hb⟩
        simp only [T, mem_erase]
        refine ⟨?_, ?_, ?_, h0⟩
        · intro e
          apply hz2
          rw [← ha, e, h3]
        · intro e
          apply hz3
          rw [← ha, e, h3]
        · intro e
          apply hz1
          rw [← ha, e])
      have hc : T.card + 3 = S.card := by
        have h1 := card_erase_add_one hx
        have h2 := card_erase_add_one (mem_erase.mpr ⟨hn, hy⟩)
        have h3' := card_erase_add_one (mem_erase.mpr ⟨hn', mem_erase.mpr ⟨hnx, hw⟩⟩)
        unfold T
        omega
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]

end CubicCriterion
open Finset
namespace CubicCriterion
variable {F : Type} [Field F] [DecidableEq F]

theorem orbit_three (S : Finset F) (hS : ∀ x, x ∈ S ↔ x ≠ 0 ∧ x ≠ 1)
    (m : ℕ) (hm : Even m) (h3 : ∀ x : F, x ≠ 0 → (x^m)^3 = 1)
    (t : F) (ht : t ≠ 1) :
    3 ∣ (S.filter fun x => (x*(1-x))^m = t).card := by
  apply triple (fun x => (1-x)⁻¹)
  intro x hx
  obtain ⟨hx, hval⟩ := mem_filter.mp hx
  obtain ⟨h0,h1⟩ := (hS x).mp hx
  have ha := sub_ne_zero.mpr (Ne.symm h1)
  have he : 1-(1-x)⁻¹ = -x/(1-x) := by field_simp; ring
  have hf : 1-(1-(1-x)⁻¹)⁻¹ = x⁻¹ := by rw [he]; field_simp; ring
  refine ⟨mem_filter.mpr ⟨(hS _).mpr ⟨inv_ne_zero ha, ?_⟩, ?_⟩, by rw [hf,inv_inv], ?_⟩
  · intro h
    exact h0 (by linear_combination -(inv_eq_one.mp h))
  · rw [he, mul_pow, inv_pow, div_pow, hm.neg_pow, ← hval, mul_pow]
    have hb := pow_ne_zero m ha
    field_simp
    have hc := h3 (1-x) ha
    linear_combination -hc
  · intro h
    have eq : x*(1-x) = 1 := by
      calc
        _ = (1-x)⁻¹*(1-x) := congrArg (· * (1-x)) h.symm
        _ = 1 := inv_mul_cancel₀ ha
    exact ht (by rw [← hval, eq, one_pow])

theorem orbit_two (S : Finset F) (hS : ∀ x, x ∈ S ↔ x ≠ 0 ∧ x ≠ 1)
    (m : ℕ) (h2 : (2:F) ≠ 0) (h3 : ((2:F)^m)^3 = 1)
    (t : F) (ht : t ≠ 2^m) :
    2 ∣ (S.filter fun x => (x*(1-x))^m = t).card := by
  apply parity (fun x => 1-x)
  intro x hx
  obtain ⟨hx, hval⟩ := mem_filter.mp hx
  obtain ⟨h0,h1⟩ := (hS x).mp hx
  refine ⟨mem_filter.mpr ⟨(hS _).mpr ⟨sub_ne_zero.mpr (Ne.symm h1), by simpa using h0⟩,
    by rw [sub_sub_cancel,mul_comm,hval]⟩, sub_sub_cancel _ _, ?_⟩
  intro h
  have e : x = (2:F)⁻¹ := by
    apply mul_right_cancel₀ h2
    rw [inv_mul_cancel₀ h2]
    linear_combination -h
  apply ht
  rw [← hval, h, e, mul_pow, inv_pow]
  have hn := pow_ne_zero m h2
  field_simp
  linear_combination -h3

end CubicCriterion
open Finset
namespace CubicCriterion

theorem count {α F : Type} [DecidableEq F] [Field F] (S : Finset α) (f : α → F) (r s : F)
    (hr : r ≠ 1) (hs : s ≠ 1) (hrs : r ≠ s)
    (hf : ∀ x ∈ S, f x = 1 ∨ f x = r ∨ f x = s) :
    let a := (S.filter fun x => f x = 1).card
    let b := (S.filter fun x => f x = r).card
    let c := (S.filter fun x => f x = s).card
    a + b + c = S.card ∧
    ((S ×ˢ S).filter fun z => f z.1 = f z.2).card = a^2 + b^2 + c^2 := by
  intro a b c
  have split (g : F → ℕ) :
      ∑ x ∈ S, g (f x) = a * g 1 + b * g r + c * g s := by
    calc
      _ = ∑ x ∈ S, ((if f x = 1 then 1 else 0)*g 1 +
            (if f x = r then 1 else 0)*g r + (if f x = s then 1 else 0)*g s) := by
        apply sum_congr rfl
        intro x hx
        rcases hf x hx with e | e | e <;> simp [e, hr, hs, hrs, Ne.symm hr, Ne.symm hs, Ne.symm hrs]
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul]
        simp only [a,b,c,card_filter]
  constructor
  · simpa using (split fun _ => 1).symm
  · rw [card_filter, sum_product]
    have h := split (fun v => ∑ y ∈ S, if f y = v then 1 else 0)
    simp only [← card_filter] at h
    simpa only [a, b, c, card_filter, sq, eq_comm] using h

end CubicCriterion
open Finset
namespace CubicCriterion
variable {F : Type} [Field F] [DecidableEq F]

omit [DecidableEq F] in
theorem tricho (r z : F) (hr : r^3=1) (hne : r ≠ 1) (hz : z^3=1) :
    z = 1 ∨ z = r ∨ z = r^2 := by
  have fac : (r-1)*(r^2+r+1) = 0 := by linear_combination hr
  have h := (mul_eq_zero.mp fac).resolve_left (sub_ne_zero.mpr hne)
  have f : (z-1)*((z-r)*(z-r^2)) = 0 := by
    linear_combination hz + (z-1)*hr - z*(z-1)*h
  simpa only [mul_eq_zero,sub_eq_zero] using f

theorem translate [Fintype F] (m : ℕ) (u v : F) (hu : u ≠ 0) :
    (univ.filter fun x : F => x^m = v).card =
      (univ.filter fun x : F => x^m = u^m*v).card := by
  apply card_bij' (fun x _ => u*x) (fun x _ => x/u)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [mul_pow,hx]
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [div_pow,hx,mul_div_cancel_left₀ _ (pow_ne_zero _ hu)]
  · intro x _
    exact mul_div_cancel_left₀ _ hu
  · intro x _
    exact mul_div_cancel₀ _ hu

omit [Field F] in
theorem diagonal (S : Finset F) (f : F → F) :
    (((S ×ˢ S).filter fun z => f z.1 = f z.2).filter fun z => z.1 = z.2).card = S.card := by
  symm
  apply card_bij' (fun x _ => (x,x)) (fun z _ => z.1)
  · intro x hx
    simp [hx]
  · intro z hz
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).1
  · intro x _
    rfl
  · intro z hz
    exact Prod.ext rfl (mem_filter.mp hz).2

theorem inverseDiagonal (S : Finset F) (hS : ∀ x, x ∈ S ↔ x ≠ 0 ∧ x ≠ 1)
    (m : ℕ) (h3 : ∀ x ∈ S, (x^m)^3 = 1) :
    (((S ×ˢ S).filter fun z => z.1^m = z.2^m).filter fun z => z.1*z.2 = 1).card =
      (S.filter fun x => x^m = 1).card := by
  symm
  refine card_bij' (fun x _ => (x,x⁻¹)) (fun z _ => z.1) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨h, e⟩ := mem_filter.mp hx
    obtain ⟨h0,h1⟩ := (hS x).mp h
    have hi : x⁻¹ ≠ 1 := fun hh => h1 (inv_eq_one.mp hh)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h, (hS _).mpr ⟨inv_ne_zero h0, hi⟩⟩,
      show x^m = (x⁻¹)^m by rw [inv_pow, e, inv_one]⟩, mul_inv_cancel₀ h0⟩
  · rintro ⟨x,y⟩ hz
    simp only [mem_filter,mem_product] at hz
    obtain ⟨⟨⟨hx,hy⟩,e⟩,g⟩ := hz
    have h2 : (x^m)^2 = 1 := by
      have ht : (x*y)^m = 1^m := congrArg (· ^ m) g
      rw [mul_pow, ← e, one_pow, ← pow_two] at ht
      exact ht
    have h := h3 x hx
    rw [pow_succ, h2, one_mul] at h
    exact mem_filter.mpr ⟨hx,h⟩
  · intro x _
    rfl
  · rintro ⟨x,y⟩ hz
    exact Prod.ext rfl (inv_eq_of_mul_eq_one_right (mem_filter.mp hz).2)

end CubicCriterion
open Finset
namespace CubicCriterion

theorem geometry {F : Type} [Field F] [DecidableEq F] (S : Finset F)
    (hS : ∀ x, x ∈ S ↔ x ≠ 0 ∧ x ≠ 1) (m : ℕ) :
    let f := fun x : F => (x * (1-x))^m
    ((S ×ˢ S).filter fun z => f z.1 = f z.2 ∧ z.1 ≠ z.2).card =
    ((S ×ˢ S).filter fun z => z.1^m = z.2^m ∧ z.1*z.2 ≠ 1).card := by
  intro f
  have eqv (x y : F) (hy : y ≠ 0) (hx : x ≠ 1) :
      f x = f y ↔ (x/y)^m = ((1-y)/(1-x))^m := by
    have hx' := sub_ne_zero.mpr (Ne.symm hx)
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ hy) (pow_ne_zero _ hx')]
    simp only [f, mul_pow, mul_comm]
  have sep (x y : F) (hy : y ≠ 0) (hx : x ≠ 1) :
      x/y * ((1-y)/(1-x)) ≠ 1 ↔ x ≠ y := by
    have hx' := sub_ne_zero.mpr (Ne.symm hx)
    apply not_congr
    field_simp
    constructor <;> intro h <;> linear_combination h
  have uniq (x y u v : F) (hy : y ≠ 0) (hx : x ≠ 1) (hu : x/y = u)
      (hv : (1-y)/(1-x) = v) (huv : u*v ≠ 1) :
      x = u*((1-v)/(1-u*v)) ∧ y = (1-v)/(1-u*v) := by
    have e := (div_eq_iff hy).mp hu
    have g := (div_eq_iff (sub_ne_zero.mpr (Ne.symm hx))).mp hv
    have h : y = (1-v)/(1-u*v) := by
      apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm huv))).mpr
      linear_combination v * e - g
    exact ⟨by rw [e, h], h⟩
  apply card_bij (fun z _ => (z.1/z.2,(1-z.2)/(1-z.1)))
  · rintro ⟨x,y⟩ hz
    simp only [mem_filter, mem_product, hS] at hz ⊢
    obtain ⟨⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩, he, hne⟩ := hz
    have hx := sub_ne_zero.mpr (Ne.symm hx1)
    have hy := sub_ne_zero.mpr (Ne.symm hy1)
    exact ⟨⟨⟨div_ne_zero hx0 hy0, mt (div_eq_one_iff_eq hy0).mp hne⟩,
      ⟨div_ne_zero hy hx, fun h => hne (by
        linear_combination (div_eq_one_iff_eq hx).mp h)⟩⟩,
      (eqv x y hy0 hx1).mp he, (sep x y hy0 hx1).mpr hne⟩
  · rintro ⟨x,y⟩ hz ⟨a,b⟩ hw he
    simp only [mem_filter, mem_product, hS, Prod.mk.injEq] at hz hw he
    have huv := (sep a b hw.1.2.1 hw.1.1.2).mpr hw.2.2
    obtain ⟨e,g⟩ := uniq x y _ _ hz.1.2.1 hz.1.1.2 he.1 he.2 huv
    obtain ⟨i,j⟩ := uniq a b _ _ hw.1.2.1 hw.1.1.2 rfl rfl huv
    exact Prod.ext (e.trans i.symm) (g.trans j.symm)
  · rintro ⟨u,v⟩ hz
    simp only [mem_filter, mem_product, hS] at hz
    obtain ⟨⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩⟩, he, hne⟩ := hz
    have h := sub_ne_zero.mpr (Ne.symm hne)
    let y := (1-v)/(1-u*v)
    let x := u*y
    have hy0 : y ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hv1)) h
    have hx0 : x ≠ 0 := mul_ne_zero hu0 hy0
    have hy1 : y ≠ 1 := by
      intro hh
      have hh' := (div_eq_one_iff_eq h).mp hh
      apply hu1
      apply mul_right_cancel₀ hv0
      linear_combination hh'
    have hx1 : x ≠ 1 := by
      intro hh
      dsimp only [x,y] at hh
      field_simp at hh
      apply hu1
      linear_combination hh
    have hxy : x ≠ y := fun hh => hu1 (mul_right_cancel₀ hy0 (hh.trans (one_mul y).symm))
    have ea : x/y = u := mul_div_cancel_right₀ _ hy0
    have eb : (1-y)/(1-x) = v := by
      apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm hx1))).mpr
      have hy : y*(1-u*v) = 1-v := div_mul_cancel₀ _ h
      dsimp only [x]
      linear_combination -hy
    refine ⟨(x,y), ?_, Prod.ext ea eb⟩
    simp only [mem_filter, mem_product, hS]
    exact ⟨⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩,(eqv x y hy0 hx1).mpr (by rw [ea,eb,he]),hxy⟩

end CubicCriterion
open Finset
namespace CubicCriterion
variable {F : Type} [Field F] [DecidableEq F]

theorem sizes [Fintype F] (S : Finset F) (hS : ∀ x, x ∈ S ↔ x ≠ 0 ∧ x ≠ 1)
    (m : ℕ) (hm : 0 < m) (h2 : (2:F) ≠ 0) (r : F) (er : r = 2^m)
    (hr : r ≠ 1) (hs : r^2 ≠ 1) :
    let a := (S.filter fun x => x^m = 1).card
    (S.filter fun x => x^m = r).card = a+1 ∧
    (S.filter fun x => x^m = r^2).card = a+1 := by
  intro a
  have hn : r ≠ 0 := by rw [er]; exact pow_ne_zero m h2
  have key (v : F) (h0 : v ≠ 0) (h1 : v ≠ 1) :
      (univ.filter fun x : F => x^m = v) = (S.filter fun x => x^m = v) := by
    ext x
    by_cases h : x = 0
    · simp [h, hS,zero_pow hm.ne',Ne.symm h0]
    by_cases e : x = 1
    · simp [e,hS,Ne.symm h1]
    simp [h,e,hS]
  have k : (univ.filter fun x : F => x^m = 1) = insert 1 (S.filter fun x => x^m = 1) := by
    ext x
    by_cases h : x = 0
    · simp [h, hS, zero_pow hm.ne']
    by_cases e : x = 1
    · simp [e]
    simp [h,e,hS]
  have h := translate m 2 (1:F) h2
  rw [k,card_insert_of_notMem (by simp [hS]),mul_one, ← er,key r hn hr] at h
  have h' := translate m 2 r h2
  rw [← er, ← pow_two, key r hn hr, key _ (pow_ne_zero _ hn) hs] at h'
  exact ⟨h.symm,h'.symm.trans h.symm⟩

set_option maxHeartbeats 600000 in
theorem moments [Fintype F] (S : Finset F) (hS : ∀ x, x ∈ S ↔ x ≠ 0 ∧ x ≠ 1)
    (m : ℕ) (hm : 0 < m) (h2 : (2:F) ≠ 0) (r : F) (er : r = 2^m)
    (hr : r ≠ 1) (hs : r^2 ≠ 1) (hrs : r ≠ r^2)
    (h3 : ∀ x : F, x ≠ 0 → (x^m)^3 = 1) :
    let f := fun x : F => (x*(1-x))^m
    let a := (S.filter fun x => f x = 1).card
    let b := (S.filter fun x => f x = r).card
    let c := (S.filter fun x => f x = r^2).card
    a+b+c = S.card ∧
    (2*(a:ℤ)-b-c)^2+3*((b:ℤ)-c)^2 = 4*((S.card:ℤ)+2) := by
  intro f a b c
  have hr3 : r^3 = 1 := by rw [er]; exact h3 _ h2
  have hχ (x : F) (hx : x ∈ S) := h3 x ((hS x).mp hx).1
  obtain ⟨hadd, hsq⟩ := count S f r (r^2) hr hs hrs (by
    intro x hx
    obtain ⟨h0,h1⟩ := (hS x).mp hx
    exact tricho r _ hr3 hr (h3 _ (mul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm h1)))))
  let d := (S.filter fun x => x^m = 1).card
  let L := (S ×ˢ S).filter fun z => f z.1 = f z.2
  let R := (S ×ˢ S).filter fun z => z.1^m = z.2^m
  obtain ⟨hadd', hsq'⟩ := count S (fun x => x^m) r (r^2) hr hs hrs
    (fun x hx => tricho r _ hr3 hr (hχ x hx))
  obtain ⟨e, g⟩ := sizes S hS m hm h2 r er hr hs
  rw [e,g] at hadd' hsq'
  have cl := card_filter_add_card_filter_not (s := L) (fun z => z.1 = z.2)
  have cr := card_filter_add_card_filter_not (s := R) (fun z => z.1*z.2 = 1)
  unfold L at cl
  unfold R at cr
  rw [diagonal, filter_filter, hsq] at cl
  rw [inverseDiagonal S hS m hχ, filter_filter, hsq'] at cr
  have eq := geometry S hS m
  rw [eq] at cl
  have hnat : a^2+b^2+c^2+d = S.card + (d^2+(d+1)^2+(d+1)^2) := by
    change S.card + _ = a^2+b^2+c^2 at cl
    change d + _ = d^2+(d+1)^2+(d+1)^2 at cr
    rw [← cl, ← cr]
    rw [Nat.add_assoc, Nat.add_comm _ d]
  have ha : (a:ℤ)+b+c = S.card := by exact_mod_cast hadd
  have hd : (d:ℤ)+(d+1)+(d+1) = S.card := by exact_mod_cast hadd'
  have he : (a:ℤ)^2+b^2+c^2+d = S.card + ((d:ℤ)^2+(d+1)^2+(d+1)^2) := by exact_mod_cast hnat
  refine ⟨hadd, ?_⟩
  linear_combination 6 * he - 2 * ((a:ℤ)+b+c+S.card) * ha +
    (6*(d:ℤ)+2*S.card+2) * hd

end CubicCriterion
namespace CubicCriterion

theorem norm_even (p y : ℕ) (hp : p.Prime) (he : p = 27*y^2+1)
    (A s : ℤ) (hn : A^2+27*s^2 = 4*(p:ℤ)) : 2 ∣ s := by
  have he' : (p:ℤ) = 27*(y:ℤ)^2+1 := by exact_mod_cast he
  have hpos : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hprod : (A*y-s)*(A*y+s) = (p:ℤ)*(4*(y:ℤ)^2-s^2) := by
    linear_combination (y:ℤ)^2 * hn + s^2 * he'
  have hd : (p:ℤ) ∣ (A*y-s)*(A*y+s) := ⟨_, hprod⟩
  have small : ∀ z : ℤ, (z = A*y-s ∨ z = A*y+s) → (p:ℤ) ∣ z → z = 0 := by
    intro z hz hdz
    have hl : -(p:ℤ) < z ∧ z < (p:ℤ) := by
      rcases hz with rfl | rfl <;> constructor <;>
        nlinarith only [hn, he', hpos, sq_nonneg (A-4*(y:ℤ)), sq_nonneg (A+4*(y:ℤ)),
          sq_nonneg (s-1), sq_nonneg (s+1), sq_nonneg s]
    obtain ⟨k, rfl⟩ := hdz
    have hk : k = 0 := by
      rcases lt_trichotomy k 0 with h|h|h
      · have : k ≤ -1 := by omega
        nlinarith
      · exact h
      · have : 1 ≤ k := by omega
        nlinarith
    rw [hk,mul_zero]
  have zero : (A*y-s)*(A*y+s) = 0 := by
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h|h
    · rw [small _ (Or.inl rfl) h, zero_mul]
    · rw [small _ (Or.inr rfl) h, mul_zero]
  rw [hprod] at zero
  have hsq := (mul_eq_zero.mp zero).resolve_left (by omega)
  have hfac : (2*(y:ℤ)-s)*(2*(y:ℤ)+s) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with ha|ha <;> omega

end CubicCriterion
open Finset
namespace CubicCriterion

set_option maxHeartbeats 600000 in
theorem cubic (p y : ℕ) (hp : p.Prime) (he : p = 27*y^2+1) :
    (2 : ZMod p)^(9*y^2) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let m := 9*y^2
  have hp2 := hp.two_le
  have hp3 : 2 < p := by omega
  have hm : 0 < m := by dsimp [m]; omega
  have hm3 : p-1 = m*3 := by dsimp [m]; omega
  have ho : p % 2 = 1 := by
    have nd : ¬2 ∣ p := fun d => by rcases (Nat.dvd_prime hp).mp d with e|e <;> omega
    omega
  have hev : Even m := by rw [even_iff_two_dvd]; omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    have hd : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp3
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp hd
  have h3 (x : ZMod p) (hx : x ≠ 0) : (x^m)^3 = 1 := by
    rw [← pow_mul, ← hm3, ZMod.pow_card_sub_one_eq_one hx]
  let r := (2 : ZMod p)^m
  change r = 1
  by_contra hr
  have hr0 : r ≠ 0 := pow_ne_zero m h2
  have hr3 : r^3 = 1 := h3 _ h2
  have hs : r^2 ≠ 1 := by
    intro e
    rw [pow_succ,e,one_mul] at hr3
    exact hr hr3
  have hrs : r ≠ r^2 := by
    intro e
    rw [pow_two] at e
    exact hr (mul_left_cancel₀ hr0 (e.symm.trans (mul_one r).symm))
  let S := ((univ : Finset (ZMod p)).erase 0).erase 1
  have hS (x : ZMod p) : x ∈ S ↔ x ≠ 0 ∧ x ≠ 1 := by simp [S,and_comm]
  have hcard : S.card + 2 = p := by
    have h := card_erase_add_one (mem_univ (0 : ZMod p))
    have g := card_erase_add_one (mem_erase.mpr ⟨one_ne_zero,mem_univ (1 : ZMod p)⟩)
    rw [card_univ, ZMod.card] at h
    unfold S
    omega
  let f := fun x : ZMod p => (x*(1-x))^m
  let a := (S.filter fun x => f x = 1).card
  let b := (S.filter fun x => f x = r).card
  let c := (S.filter fun x => f x = r^2).card
  obtain ⟨hadd, hnorm⟩ := moments S hS m hm h2 r rfl hr hs hrs h3
  have ha : 2 ∣ a := orbit_two S hS m h2 hr3 _ (Ne.symm hr)
  have hc : 2 ∣ c := orbit_two S hS m h2 hr3 _ (Ne.symm hrs)
  have hb3 : 3 ∣ b := orbit_three S hS m hev h3 _ hr
  have hc3 : 3 ∣ c := orbit_three S hS m hev h3 _ hs
  have hd : (3:ℤ) ∣ (b:ℤ)-c := by omega
  obtain ⟨s,hds⟩ := hd
  change (2*(a:ℤ)-b-c)^2+3*((b:ℤ)-c)^2 = 4*((S.card:ℤ)+2) at hnorm
  rw [hds, show (S.card:ℤ)+2 = p by exact_mod_cast hcard] at hnorm
  have ev := norm_even p y hp he (2*(a:ℤ)-b-c) s (by linear_combination hnorm)
  change a+b+c = S.card at hadd
  omega

end CubicCriterion

theorem OMA.solution : OMA.R_oeis_a387761_R1_H1_R1.H1 := by
  intro y hp
  exact CubicCriterion.cubic _ y hp rfl
