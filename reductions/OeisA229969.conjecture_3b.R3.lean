import FormalConjectures.OEIS.«229969»
import Mathlib

/-! A prime-power support criterion for Sun's shifted product.

Write s = n - x, restrict to y ≤ s-y, and let t be any integer
with s ≤ t^3. The quadratic 2xy(s-y)+1 is increasing on this arc.
H1 counts its square values by the distinct short chords of an ellipse.
H2 counts the other higher powers by the base and exponent.
H3 asks for many prime powers after imposing the two linear primalities.
The cutoff is O(s^(2/3)). The second option in the minimum, meant for
small s, uses a computable error count without testing the second linear
form. It counts only powers of prime bases. -/

namespace OMA.R_OeisA229969_conjecture_3b_R3
open Finset
open scoped Classical

lemma inc {x s a b : ℕ} (hx : 0 < x) (h : a < b) (hb : b ≤ s/2) :
    2*x*a*(s-a)+1 < 2*x*b*(s-b)+1 := by
  have ha : a ≤ s := by omega
  have he : b ≤ s := by omega
  have h₁ : a*(s-a) < b*(s-b) := by
    have hab : a+b < s := by omega
    have hpos := Nat.mul_lt_mul_of_pos_left hab (show 0 < b-a by omega)
    rw [Nat.sub_mul,Nat.sub_mul] at hpos
    rw [Nat.mul_sub,Nat.mul_sub]
    have hle := Nat.mul_le_mul_left a ha
    have hle' := Nat.mul_le_mul_left b he
    have hle₁ := Nat.mul_le_mul_right (a+b) h.le
    have hle₂ := Nat.mul_le_mul_right s h.le
    nlinarith [Nat.sub_add_cancel hle, Nat.sub_add_cancel hle',
      Nat.sub_add_cancel hle₁,Nat.sub_add_cancel hle₂]
  rw [mul_assoc (2*x),mul_assoc (2*x)]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h₁ (by positivity)) _

lemma cap {x s t y : ℕ} (hx : x ≤ 3) (ht : 0 < t) (hs : s ≤ t^3)
    (hy : y ≤ s/2) : 2*x*y*(s-y)+1 ≤ 8*t^6 := by
  have h₁ : 2*x*y*(s-y) ≤ 2*3*(t^3)*(t^3) := by
    have : y ≤ t^3 := by omega
    have : s-y ≤ t^3 := by omega
    gcongr
  nlinarith [Nat.one_le_pow 6 t ht]

def H1 : Prop :=
  ∀ x s t : ℕ, 1 ≤ x → x ≤ 3 → 0 < t → s ≤ t^3 →
    ((Icc 1 (s/2)).filter (fun y => ∃ a : ℕ, 1 ≤ a ∧ a^2 = 2*x*y*(s-y)+1)).card ≤ 6*t^2

def H2 : Prop :=
  ∀ x s t : ℕ, 1 ≤ x → x ≤ 3 → 0 < t → s ≤ t^3 →
    ((Icc 1 (s/2)).filter (fun y => ∃ a e : ℕ, 2 ≤ a ∧ 3 ≤ e ∧
      a^e = 2*x*y*(s-y)+1)).card ≤ 24*t^2

def H3 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ x t : ℕ, x ∈ ({1,2,3} : Finset ℕ) ∧ x < n ∧
    0 < t ∧ n-x ≤ t^3 ∧
    let s := n-x
    let A := (Icc 1 (s/2)).filter fun y => (2*y+1).Prime
    let E := A.filter fun y => ∃ a e : ℕ, a.Prime ∧ 2 ≤ e ∧ a^e = 2*x*y*(s-y)+1
    min (30*t^2) E.card <
      (A.filter fun y => (2*(s-y)+1).Prime ∧ IsPrimePow (2*x*y*(s-y)+1)).card


theorem main : H1 → H2 → H3 → type_of% @OeisA229969.conjecture_3b := by
  intro squares higher rows n hn
  obtain ⟨x,t,hx,hxn,ht,hs,hh⟩ := rows n hn
  let s := n-x
  let I := Icc 1 (s/2)
  let A := I.filter fun y => (2*y+1).Prime
  let E := A.filter fun y => ∃ a e : ℕ, a.Prime ∧ 2 ≤ e ∧ a^e = 2*x*y*(s-y)+1
  let G := A.filter fun y => (2*(s-y)+1).Prime ∧ IsPrimePow (2*x*y*(s-y)+1)
  let U := I.filter (fun y => ∃ a : ℕ, 1 ≤ a ∧ a^2 = 2*x*y*(s-y)+1)
  let V := I.filter fun y => ∃ a e : ℕ, 2 ≤ a ∧ 3 ≤ e ∧ a^e = 2*x*y*(s-y)+1
  have hhx : 1 ≤ x ∧ x ≤ 3 ∧ (2*x+1).Prime := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> decide
  have hin : E ⊆ U ∪ V := by
    intro y hy
    obtain ⟨hay,a,e,hp,he,hv⟩ := mem_filter.mp hy
    have mem := (mem_filter.mp hay).1
    rw [mem_union]
    by_cases h : e = 2
    · subst e
      left
      unfold U
      rw [mem_filter]
      exact ⟨mem,a,hp.one_le,hv⟩
    · exact Or.inr (mem_filter.mpr ⟨mem,a,e,hp.two_le,by omega,hv⟩)
  have hc : E.card ≤ 30*t^2 := by
    have h₁ : U.card ≤ 6*t^2 := squares x s t hhx.1 hhx.2.1 ht hs
    have h₂ : V.card ≤ 24*t^2 := higher x s t hhx.1 hhx.2.1 ht hs
    have h₃ := (card_le_card hin).trans (card_union_le _ _)
    omega
  change min (30*t^2) E.card < G.card at hh
  rw [min_eq_right hc] at hh
  obtain ⟨y,hg,he⟩ := Finset.not_subset.mp
    (show ¬ G ⊆ E from fun h => hh.not_ge (card_le_card h))
  obtain ⟨hay,hz,p,e,hp,he',hv⟩ := mem_filter.mp hg
  have hpp := Nat.prime_iff.mpr hp
  have he1 : e = 1 := by
    by_contra hne
    exact he (mem_filter.mpr ⟨hay,p,e,hpp,by omega,hv⟩)
  rw [he1,pow_one] at hv
  obtain ⟨hy,hpy⟩ := mem_filter.mp hay
  obtain ⟨hy₁,hy₂⟩ := mem_Icc.mp hy
  refine ⟨x,y,s-y,hhx.1,hy₁,by omega,?_,hx,hhx.2.2,hpy,hz,hv ▸ hpp⟩
  unfold s at *
  omega

end OMA.R_OeisA229969_conjecture_3b_R3
