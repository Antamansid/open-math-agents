import OMAReductions.R_arxiv_1807_00908_R1
import Mathlib

/-! A parity-count criterion with polynomial error for the 7x ± 1 map.

On an injective segment above n ≥ 21, raising each local multiplier
to the 24th power costs a factor at most (x+4)/x on just one residue
class modulo 4 for each direction of the estimate. Distinct visits
in that class are spaced at least four apart in value. Their product
therefore costs at most (n+4k)/n over k steps, independently of order.

A minimal cycle has a bounded least entry for any fixed length and
halving count. Explicit certificates also exclude periods below 80.
The other remaining case concerns the cumulative parity imbalance
along an infinite injective orbit. -/

namespace OMA.R_arxiv_1807_00908_R1_H2_R1
open Finset OMA.S_arxiv_1807_00908

set_option maxHeartbeats 1500000 in
private theorem expand (x : ℕ) (h : 21 ≤ x) :
    (7*x+1)^24*x ≤ (7*x)^24*(x+4) ∧ (7*x)^24*x ≤ (7*x-1)^24*(x+4) := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show 7*(21+z)-1 = 146+7*z by omega]
  constructor
  · have h : (0:ℤ) ≤ (7*(21+(z:ℤ)))^24*((21+z)+4)-(7*(21+z)+1)^24*(21+z) := by
      ring_nf
      positivity
    exact_mod_cast sub_nonneg.mp h
  · have h : (0:ℤ) ≤ (146+7*(z:ℤ))^24*((21+z)+4)-(7*(21+z))^24*(21+z) := by
      ring_nf
      positivity
    exact_mod_cast sub_nonneg.mp h

private theorem packed (r : ℕ) (S : Finset ℕ) (n : ℕ) (h : ∀ x ∈ S, n ≤ x ∧ x%4 = r) :
    n * (∏ x ∈ S, (x+4)) ≤ (n + 4*S.card) * ∏ x ∈ S, x := by
  induction S using Finset.strongInductionOn generalizing n with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · let a := S.min' hn
      have ha : a ∈ S := min'_mem S hn
      obtain ⟨hn',hr⟩ := h a ha
      have tail : ∀ x ∈ S.erase a, a+4 ≤ x ∧ x%4 = r := by
        intro x hx
        obtain ⟨hne,hx⟩ := mem_erase.mp hx
        have hmin : a ≤ x := min'_le S x hx
        obtain ⟨_,he⟩ := h x hx
        exact ⟨by omega,he⟩
      have ht := ih _ (erase_ssubset ha) _ tail
      rw [← mul_prod_erase S (fun x => x+4) ha, ← mul_prod_erase S (fun x => x) ha,
        ← card_erase_add_one ha]
      have haux : n * (a + 4 + 4*(S.erase a).card) ≤
          (n + 4*((S.erase a).card+1))*a := by
        nlinarith [Nat.mul_le_mul_right (S.erase a).card hn']
      calc
        _ ≤ _ := Nat.mul_le_mul_left n ht
        _ = n * (a + 4 + 4*(S.erase a).card) * (∏ x ∈ S.erase a, x) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ haux
        _ = _ := by ring
    · simp [not_nonempty_iff_eq_empty.mp hn]

private theorem transfer (n k r : ℕ) (u X Y : ℕ → ℕ) (hn : 0 < n)
    (hu : ∀ i < k, n ≤ u i) (hi : Set.InjOn u ↑(range k))
    (h : ∀ i < k, X i * (if u i % 4 = r then u i else 1) ≤
                  Y i * (if u i % 4 = r then u i + 4 else 1)) :
    n * (∏ i ∈ range k, X i) ≤ (n + 4*k) * ∏ i ∈ range k, Y i := by
  let T := (range k).filter (fun i => u i % 4 = r)
  let S := T.image u
  have ht : T ⊆ range k := filter_subset _ _
  have hs : ∀ x ∈ S, n ≤ x ∧ x%4 = r := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨hu i (mem_range.mp (ht hi)),(mem_filter.mp hi).2⟩
  have hp := packed r S n hs
  have hc : S.card ≤ k := card_image_le.trans ((card_le_card ht).trans (card_range k).le)
  have he : (∏ i ∈ range k, X i) * (∏ x ∈ S, x) ≤
      (∏ i ∈ range k, Y i) * ∏ x ∈ S, (x+4) := by
    have inj : Set.InjOn u ↑T := hi.mono (show (↑T : Set ℕ) ⊆ ↑(range k) from fun _ h => ht h)
    unfold S
    rw [prod_image inj,prod_image inj]
    unfold T
    rw [prod_filter, prod_filter, ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => h i (mem_range.mp hi))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ∏ x ∈ S, x from
    prod_pos (fun x hx => hn.trans_le (hs x hx).1))
  calc
    _ = n * ((∏ i ∈ range k, X i) * (∏ x ∈ S, x)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left n he
    _ = (∏ i ∈ range k, Y i) * (n * ∏ x ∈ S, (x+4)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hp
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hc) n))
    _ = _ := by ring

private theorem endpoints (k : ℕ) (u : ℕ → ℕ) :
    (∏ i ∈ range k, u (i+1))*u 0 = (∏ i ∈ range k, u i)*u k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, mul_right_comm, ih]

private theorem collapse (n k r : ℕ) (u X Y : ℕ → ℕ) (hn : 0 < n)
    (hu : ∀ i < k, n ≤ u i) (hi : Set.InjOn u ↑(range k))
    (h : ∀ i < k, (X i * u (i+1))^24 * (if u i % 4 = r then u i else 1) ≤
                  (Y i * u i)^24 * (if u i % 4 = r then u i + 4 else 1)) :
    n * ((∏ i ∈ range k, X i) * u k)^24 ≤
      (n+4*k) * ((∏ i ∈ range k, Y i) * u 0)^24 := by
  have he := transfer n k r u (fun i => (X i*u (i+1))^24) (fun i => (Y i*u i)^24)
    hn hu hi h
  simp only [prod_pow,prod_mul_distrib] at he
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (∏ i ∈ range k, u i)^24 from
    pow_pos (prod_pos (fun i hi => hn.trans_le (hu i (mem_range.mp hi)))) _)
  have hh := Nat.mul_le_mul_right (u 0 ^ 24) he
  rw [mul_assoc, ← mul_pow, mul_assoc (∏ i ∈ range k, X i), endpoints] at hh
  convert hh using 1 <;> ring

private theorem collapseReverse (n k r : ℕ) (u X Y : ℕ → ℕ) (hn : 0 < n)
    (hu : ∀ i < k, n ≤ u i) (hi : Set.InjOn u ↑(range k))
    (h : ∀ i < k, (Y i * u i)^24 * (if u i % 4 = r then u i else 1) ≤
                  (X i * u (i+1))^24 * (if u i % 4 = r then u i + 4 else 1)) :
    n * ((∏ i ∈ range k, Y i) * u 0)^24 ≤
      (n+4*k) * ((∏ i ∈ range k, X i) * u k)^24 := by
  have he := transfer n k r u (fun i => (Y i*u i)^24) (fun i => (X i*u (i+1))^24)
    hn hu hi h
  simp only [prod_pow,prod_mul_distrib] at he
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (∏ i ∈ range k, u i)^24 from
    pow_pos (prod_pos (fun i hi => hn.trans_le (hu i (mem_range.mp hi)))) _)
  have hh := Nat.mul_le_mul_right (u 0 ^ 24) he
  rw [mul_assoc (n+4*k), ← mul_pow, mul_assoc (∏ i ∈ range k, X i), endpoints] at hh
  convert hh using 1 <;> ring

private theorem localStep (x : ℕ) (hx : 21 ≤ x) :
    let a := (if x%2 = 0 then 2 else 1)*f x
    let b := (if x%2 = 0 then 1 else 7)*x
    a^24*(if x%4 = 1 then x else 1) ≤ b^24*(if x%4 = 1 then x+4 else 1) ∧
    b^24*(if x%4 = 3 then x else 1) ≤ a^24*(if x%4 = 3 then x+4 else 1) := by
  dsimp only [f]
  by_cases h : x%4 = 1
  · simp only [if_pos h, if_neg (by omega : x%2 ≠ 0), if_neg (by omega : x%4 ≠ 3)]
    simp only [one_mul, mul_one]
    exact ⟨(expand x hx).1,Nat.pow_le_pow_left (show 7*x ≤ 7*x+1 by omega) 24⟩
  simp only [h,if_false]
  by_cases g : x%4 = 3
  · simp only [g,show x%2 ≠ 0 by omega,if_true,if_false]
    simp only [one_mul,mul_one]
    exact ⟨Nat.pow_le_pow_left (show 7*x-1 ≤ 7*x by omega) 24,(expand x hx).2⟩
  simp only [g,show x%2 = 0 by omega,if_true,if_false]
  simp only [one_mul, mul_one, show 2*(x/2) = x by omega,le_refl,and_self]

private theorem orbit (n k : ℕ) (u : ℕ → ℕ) (hn : 21 ≤ n)
    (hu : ∀ i < k, n ≤ u i) (hi : Set.InjOn u ↑(range k))
    (hs : ∀ i, u (i+1) = f (u i)) :
    let e := ((range k).filter (fun i => u i%2 = 0)).card
    n * (2^e * u k)^24 ≤ (n+4*k) * (7^(k-e) * u 0)^24 ∧
    n * (7^(k-e) * u 0)^24 ≤ (n+4*k) * (2^e * u k)^24 := by
  intro e
  let X := fun i => if u i%2 = 0 then 2 else 1
  let Y := fun i => if u i%2 = 0 then 1 else 7
  have xprod : ∏ i ∈ range k, X i = 2^e := by
    unfold X e
    rw [← prod_filter, prod_const]
  have yprod : ∏ i ∈ range k, Y i = 7^(k-e) := by
    have hc := card_filter_add_card_filter_not (s:=range k) (fun i => u i%2 = 0)
    rw [card_range] at hc
    have eq : k-e = ((range k).filter fun i => ¬ u i%2 = 0).card := by unfold e; omega
    rw [eq,← prod_const, prod_filter]
    simp only [Y,ite_not]
  rw [← xprod, ← yprod]
  constructor
  · apply collapse n k 1 u X Y (by omega) hu hi
    intro i hi
    rw [hs]
    exact (localStep _ (hn.trans (hu i hi))).1
  · apply collapseReverse n k 3 u X Y (by omega) hu hi
    intro i hi
    rw [hs]
    exact (localStep _ (hn.trans (hu i hi))).2

set_option maxHeartbeats 1600000 in
private theorem no_short (k e z : ℕ) (hk : 0 < k) (he : e ≤ k) (hz : 91 ≤ z)
    (hu : z*(2^e)^24 ≤ (z+4*k)*(7^(k-e))^24)
    (hl : z*(7^(k-e))^24 ≤ (z+4*k)*(2^e)^24) : 80 ≤ k := by
  have check : ∀ i j : Fin 80, let a := i.val
    let b := j.val
    0 < a → b ≤ a → 91*(2^b)^24 > (91+4*a)*(7^(a-b))^24 ∨
      91*(7^(a-b))^24 > (91+4*a)*(2^b)^24 := by decide +kernel
  by_contra! h
  have test := check ⟨k,h⟩ ⟨e,by omega⟩ hk he
  dsimp only at test
  rcases test with h1|h1
  · have hh := Nat.mul_le_mul_right ((7^(k-e))^24)
      (show 91*(z+4*k) ≤ z*(91+4*k) by nlinarith)
    linarith only [hh,Nat.mul_le_mul_left 91 hu,Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < z)]
  · have hh := Nat.mul_le_mul_right ((2^e)^24)
      (show 91*(z+4*k) ≤ z*(91+4*k) by nlinarith)
    linarith only [hh,Nat.mul_le_mul_left 91 hl,Nat.mul_lt_mul_of_pos_left h1 (by omega : 0 < z)]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1600000 in
private theorem start_large (z : ℕ) (hz : 21 ≤ z) (hmin : ∀ i, z ≤ f^[i] z) : 91 ≤ z := by
  let w : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,20,1,4,1,4,1,12,1,16,1,4,1,4,1,282,1,12,1,4,1,4,1,229,1,50,1,4,1,4,1,8,1,35,1,4,1,4,1,8,1,50,1,4,1,4,1,46,1,8,1,4,1,4,1,225,1,8,1,4,1,4,1,35,1,16,1,4,1,4,1]
  have ok : ∀ i : Fin 91, 21 ≤ i.val → f^[w[i.val]!] i.val < i.val := by decide +kernel
  by_contra! h
  exact (ok ⟨z,h⟩ hz).not_ge (hmin _)

private theorem simple_cycle (n : ℕ) (hn : 21 ≤ n)
    (low : ∀ i, n ≤ f^[i] n) (rep : ¬Function.Injective (fun i : ℕ => f^[i] n)) :
    ∃ k z : ℕ, 0 < k ∧ 21 ≤ z ∧ f^[k] z = z ∧
      (∀ i, z ≤ f^[i] z) ∧ Set.InjOn (fun i : ℕ => f^[i] z) ↑(range k) := by
  classical
  let C := fun k z : ℕ => f^[k] z = z ∧ ∀ i, 21 ≤ f^[i] z
  have shift (x i j : ℕ) (h : i < j) (he : f^[i] x = f^[j] x)
      (hx : ∀ a, 21 ≤ f^[a] x) : C (j-i) (f^[i] x) := by
    refine ⟨?_,fun a => ?_⟩
    · rw [← Function.iterate_add_apply,Nat.sub_add_cancel h.le,he]
    · rw [← Function.iterate_add_apply]
      exact hx _
  have existsC : ∃ k : ℕ, 0 < k ∧ ∃ z, C k z := by
    by_contra ht
    apply rep
    intro i j he
    have hh (a) := hn.trans (low a)
    rcases lt_trichotomy i j with h|h|h
    · exact (ht ⟨_,Nat.sub_pos_of_lt h,_,shift _ _ _ h he hh⟩).elim
    · exact h
    · exact (ht ⟨_,Nat.sub_pos_of_lt h,_,shift _ _ _ h he.symm hh⟩).elim
  let k := Nat.find existsC
  have hk : 0 < k ∧ ∃ z, C k z := Nat.find_spec existsC
  let z := Nat.find hk.2
  have cz : C k z := Nat.find_spec hk.2
  have min (i : ℕ) : z ≤ f^[i] z := by
    apply Nat.find_min' hk.2
    refine ⟨?_,fun j => ?_⟩
    · rw [← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,cz.1]
    · rw [← Function.iterate_add_apply]
      exact cz.2 _
  refine ⟨k,z,hk.1,cz.2 0,cz.1,min,?_⟩
  have no (i j : ℕ) (h : i < j) (hj : j < k) (e : f^[i] z = f^[j] z) : False :=
    Nat.find_min existsC (show j-i < k by omega)
      ⟨Nat.sub_pos_of_lt h,_,shift z i j h e cz.2⟩
  intro i hi j hj he
  rcases lt_trichotomy i j with h|h|h
  · exact (no i j h (mem_range.mp hj) he).elim
  · exact h
  · exact (no j i h (mem_range.mp hi) he.symm).elim

private theorem gap (k e : ℕ) (hk : 0 < k) : (2^e:ℕ)^24 ≠ (7^(k-e):ℕ)^24 := by
  intro h
  by_cases he : e = 0
  · rw [he,pow_zero,one_pow,Nat.sub_zero,← pow_mul] at h
    exact (one_lt_pow₀ (by decide : 1 < (7:ℕ)) (by omega : k*24 ≠ 0)).ne h
  have hodd : Odd ((7^(k-e):ℕ)^24) := ((by decide : Odd (7:ℕ)).pow).pow
  have heven : Even ((2^e:ℕ)^24) := ((even_two (α:=ℕ)).pow_of_ne_zero he).pow_of_ne_zero (by decide)
  rw [h] at heven
  exact Nat.not_even_iff_odd.mpr hodd heven

/-- A finite return check for each candidate period. The denominator is
positive by parity, including the case e = 0 by strict growth. -/
def H1 : Prop :=
  ∀ k e z : ℕ, 80 ≤ k → e ≤ k → 91 ≤ z →
    let A := (2^e)^24
    let B := (7^(k-e))^24
    z ≤ 4*k*min A B / (max A B - min A B) → f^[k] z ≠ z

/-- On an injective orbit, require a prefix with enough halvings to
overcome a logarithmic error in the count of odd steps. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 128 ∈ ({21, 29, 37, 45, 53, 61, 85, 93, 101, 109, 117, 125} : Finset ℕ) →
    Function.Injective (fun i : ℕ => f^[i] n) →
    ∃ k : ℕ, let e := ((range k).filter (fun i => (f^[i] n)%2 = 0)).card
      (n+4*k)*(7^(k-e))^24 < n*(2^e)^24

theorem main : H1 → H2 → OMA.R_arxiv_1807_00908_R1.H2 := by
  intro cycles drift n hn
  have h21 : 21 ≤ n := by
    simp only [mem_insert, mem_singleton] at hn
    omega
  by_contra! h
  by_cases inj : Function.Injective (fun i : ℕ => f^[i] n)
  · obtain ⟨k, hcross⟩ := drift n hn inj
    let u := fun i : ℕ => f^[i] n
    let e := ((range k).filter fun i => u i%2 = 0).card
    have hu : n*(2^e*u k)^24 ≤ (n+4*k)*(7^(k-e)*n)^24 :=
      (orbit n k u h21 (fun i _ => h i) inj.injOn
        (fun i => Function.iterate_succ_apply' f i n)).1
    have he := (Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.mul_le_mul_left (2^e) (h k)) 24)).trans hu
    rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc] at he
    exact (not_lt_of_ge (Nat.le_of_mul_le_mul_right he (pow_pos (by omega : 0 < n) _))) hcross
  obtain ⟨k,z,hk,hz,ret,hmin,hi⟩ := simple_cycle n h21 h inj
  let u := fun i : ℕ => f^[i] z
  let e := ((range k).filter fun i => u i%2 = 0).card
  have he : e ≤ k := (card_filter_le _ _).trans (card_range _).le
  have hlarge := start_large z hz hmin
  have hu : z*(2^e*u k)^24 ≤ (z+4*k)*(7^(k-e)*z)^24 ∧
      z*(7^(k-e)*z)^24 ≤ (z+4*k)*(2^e*u k)^24 :=
    orbit z k u hz (fun i _ => hmin i) hi (fun i => Function.iterate_succ_apply' f i z)
  have hz0 := pow_pos (by omega : 0 < z) 24
  rw [show u k = z from ret] at hu
  simp only [mul_pow,← mul_assoc] at hu
  have ha := Nat.le_of_mul_le_mul_right hu.1 hz0
  have hb := Nat.le_of_mul_le_mul_right hu.2 hz0
  apply cycles k e z (no_short k e z hk he hlarge ha hb) he hlarge _ ret
  have hd : 0 < max ((2^e)^24:ℕ) ((7^(k-e))^24) - min ((2^e)^24) ((7^(k-e))^24) := by
    have ne := gap k e hk
    omega
  apply (Nat.le_div_iff_mul_le hd).mpr
  rcases le_total ((2^e)^24:ℕ) ((7^(k-e))^24) with l | l
  · rw [min_eq_left l,max_eq_right l,Nat.mul_sub]
    rw [add_mul] at hb
    omega
  · rw [min_eq_right l,max_eq_left l,Nat.mul_sub]
    rw [add_mul] at ha
    omega

end OMA.R_arxiv_1807_00908_R1_H2_R1
