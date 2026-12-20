import OMAReductions.R_OeisA229969_conjecture_3b_R3

/-! Counting points on a monotone arc by pairing points within each short box. -/
namespace SunArc
open OMA.R_OeisA229969_conjecture_3b_R3
open Finset
open scoped Classical

lemma chord {x s a b u v h j : ℕ} (hx : 0 < x)
    (hab : a < b) (huv : u ≤ v) (hh : 0 < h) (hle : b+h ≤ s)
    (ha : u^2 = 2*x*a*(s-a)+1) (hb : v^2 = 2*x*b*(s-b)+1)
    (ha' : (u+j)^2 = 2*x*(a+h)*(s-(a+h))+1)
    (hb' : (v+j)^2 = 2*x*(b+h)*(s-(b+h))+1) : False := by
  have H (z : ℕ) (hz : z ≤ s) : 2*x*z*(s-z) + 2*x*z*z = 2*x*z*s := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hz]
  have hpos : 2*x*h*a < 2*x*h*b := Nat.mul_lt_mul_of_pos_left hab (by positivity)
  have hu := Nat.mul_le_mul_right j huv
  nlinarith only [H a (by omega), H b (by omega), H (a+h) (by omega), H (b+h) hle,
    ha,hb,ha',hb',hpos,hu]


lemma grid (S : Finset ℕ) (u : ℕ → ℕ) (x s t : ℕ)
    (hx : 0 < x) (ht : 0 < t)
    (hh : ∀ a ∈ S, a ≤ s/2 ∧ u a ^ 2 = 2*x*a*(s-a)+1 ∧ a+u a < 5*t^3) :
    S.card ≤ 6*t^2 := by
  let b := fun a => (a+u a)/t
  have mono {a c} (ha : a ∈ S) (hc : c ∈ S) (h : a < c) : u a < u c := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [(hh a ha).2.1,(hh c hc).2.1]
    exact inc hx h (hh c hc).1
  let P := fun c => ∃ a ∈ S, a < c ∧ b a = b c
  let F := S.filter P
  have he : ∀ c ∈ F, ∃ a ∈ S, a < c ∧ b a = b c :=
    fun c hc => (mem_filter.mp hc).2
  choose! p hp using he
  let f := fun c => (c - p c, u c - u (p c))
  have pos (c) (hc : c ∈ F) :
      p c < c ∧ u (p c) < u c ∧ c+u c < p c+u (p c)+t := by
    obtain ⟨ha,h,hb⟩ := hp c hc
    have hu := mono ha (mem_filter.mp hc).1 h
    refine ⟨h,hu,?_⟩
    have hl := Nat.lt_mul_div_succ (c+u c) ht
    have hd := Nat.mul_div_le (p c+u (p c)) t
    change (p c+u (p c))/t = (c+u c)/t at hb
    rw [hb] at hd
    rw [Nat.mul_add,mul_one] at hl
    omega
  have no {c d} (hc : c ∈ F) (hd : d ∈ F) (heq : f c = f d) (hlt : p c < p d) : False := by
    have h₁ := (hp c hc).1
    have h₂ := (hp d hd).1
    have h₃ := (mem_filter.mp hc).1
    have h₄ := (mem_filter.mp hd).1
    obtain ⟨h,hu⟩ := Prod.mk.inj heq
    obtain ⟨hca,hcu,_⟩ := pos c hc
    obtain ⟨hda,hdu,_⟩ := pos d hd
    have hcs := (hh c h₃).1
    have hds := (hh d h₄).1
    apply chord (h:=c-p c) (j:=u c-u (p c)) hx hlt (mono h₁ h₂ hlt).le
      (by omega) (by omega) (hh _ h₁).2.1 (hh _ h₂).2.1
    · rw [Nat.add_sub_of_le hcu.le,Nat.add_sub_of_le hca.le]
      exact (hh _ h₃).2.1
    · change c-p c=d-p d at h
      change u c-u (p c)=u d-u (p d) at hu
      rw [h,hu,Nat.add_sub_of_le hdu.le,Nat.add_sub_of_le hda.le]
      exact (hh _ h₄).2.1
  have hF : F.card ≤ t*t := by
    rw [← card_range t,← card_product]
    apply card_le_card_of_injOn f
    · intro c hc
      obtain ⟨ha,hb,hc'⟩ := pos c hc
      exact mem_product.mpr ⟨mem_range.mpr (show c-p c < t by omega),
        mem_range.mpr (show u c - u (p c) < t by omega)⟩
    · intro c hc d hd heq
      rcases lt_trichotomy (p c) (p d) with h|h|h
      · exact (no hc hd heq h).elim
      · have : c-p c=d-p d := (Prod.mk.inj heq).1
        have := (pos c hc).1
        have := (pos d hd).1
        omega
      · exact (no hd hc heq.symm h).elim
  have hG : (S.filter (fun c => ¬ P c)).card ≤ 5*t^2 := by
    rw [← card_range (5*t^2)]
    apply card_le_card_of_injOn b
    · intro c hc
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul ht).mpr
      rw [mul_assoc, ← pow_succ]
      exact (hh c (mem_filter.mp hc).1).2.2
    · intro c hc d hd heq
      rcases lt_trichotomy c d with h|h|h
      · exact ((mem_filter.mp hd).2 ⟨c,(mem_filter.mp hc).1,h,heq⟩).elim
      · exact h
      · exact ((mem_filter.mp hc).2 ⟨d,(mem_filter.mp hd).1,h,heq.symm⟩).elim
  have hsum := card_filter_add_card_filter_not (s:=S) P
  unfold F at hF
  nlinarith
end SunArc


open OMA.R_OeisA229969_conjecture_3b_R3 Finset
open scoped Classical

theorem OMA.solution : OMA.R_OeisA229969_conjecture_3b_R3.H1 := by
  intro x s t hx hx' ht hs
  let S := (Icc 1 (s/2)).filter (fun y => ∃ a : ℕ, 1 ≤ a ∧ a^2 = 2*x*y*(s-y)+1)
  have pick : ∀ y ∈ S, ∃ a : ℕ, 1 ≤ a ∧ a^2 = 2*x*y*(s-y)+1 :=
    fun y hy => (mem_filter.mp hy).2
  choose! u hu using pick
  apply SunArc.grid S u x s t hx ht
  intro y hy
  have hh := (mem_Icc.mp (mem_filter.mp hy).1).2
  refine ⟨hh,(hu y hy).2,?_⟩
  have hl : u y ≤ 3*t^3 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [(hu y hy).2]
    exact (cap hx' ht hs hh).trans (by nlinarith [Nat.zero_le (t^6)])
  have hpos : 0 < t^3 := by positivity
  omega
