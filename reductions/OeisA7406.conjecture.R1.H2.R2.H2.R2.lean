import OMAReductions.R_OeisA7406_conjecture_R1_H2_R2
import Mathlib

/-! Follow a putative counterexample up the entire tree of square prefixes.
Separate the second Wolstenholme prime, the middle and final first digits,
and genuinely exceptional leading digits. The first step classifies the
square indices for one prime without any upper bound on the index.
The parent descent below is extracted from @MrSeizy, adapting
@marcusbuffett, in reductions/OeisA7406.conjecture.R1.H2.R2.lean. -/

namespace OMA.R_OeisA7406_conjecture_R1_H2_R2_H2_R2
open Finset

set_option maxRecDepth 6000 in
theorem down {p : ℕ} [Fact p.Prime] :
    ∀ t : ℕ, p ≤ t → p^2 ∣ OeisA7406.a t → p^2 ∣ OeisA7406.a (t/p) := by
  let h (n : ℕ) : ℚ := ∑ k ∈ Icc 1 n, (1 : ℚ) / (k : ℚ)^2

  have h_zero : h 0 = 0 := by simp [h]

  have h_succ (n : ℕ) : h (n+1) = h n + 1 / ((n+1 : ℕ) : ℚ)^2 := by
    dsimp only [h]
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ n+1),
      Finset.sum_insert (by simp), add_comm]

  have h_pos {n : ℕ} (hn : 0 < n) : 0 < h n := by
    apply Finset.sum_pos
    · intro i hi
      have : 0 < i := (mem_Icc.mp hi).1
      positivity
    · exact ⟨1, mem_Icc.mpr ⟨le_rfl, hn⟩⟩



  let Res (x : ℚ) (z : ZMod p) : Prop :=
    ¬ p ∣ x.den ∧ (x : ZMod p) = z

  have res_add {x y : ℚ} {a b : ZMod p} (hx : Res x a) (hy : Res y b) :
      Res (x+y) (a+b) := by
    refine ⟨fun hd => (Fact.out : p.Prime).dvd_mul.mp (hd.trans (Rat.add_den_dvd x y)) |>.elim hx.1 hy.1, ?_⟩
    rw [Rat.cast_add_of_ne_zero (by simpa [ZMod.natCast_eq_zero_iff] using hx.1)
      (by simpa [ZMod.natCast_eq_zero_iff] using hy.1), hx.2, hy.2]

  have res_term {i : ℕ} (hi : ¬ p ∣ i) :
      Res ((1:ℚ) / (i:ℚ)^2) (((i:ZMod p)⁻¹)^2) := by
    have hip : (i : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr hi
    have hi0 : i ≠ 0 := by rintro rfl; simp at hi
    have eq : (1:ℚ) / (i:ℚ)^2 = ((i^2:ℕ):ℚ)⁻¹ := by push_cast; rw [one_div]
    rw [eq]
    refine ⟨?_, ?_⟩
    · rw [Rat.den_inv_of_ne_zero (by positivity)]
      simpa using (show ¬ p ∣ i^2 from fun d => hi ((Fact.out : p.Prime).dvd_of_dvd_pow d))
    · rw [Rat.cast_inv_of_ne_zero (q := ((i^2:ℕ):ℚ)) (by simpa using pow_ne_zero 2 hip)]
      simp [inv_pow]

  let rem (n : ℕ) : ℚ := h n - h (n/p) / (p:ℚ)^2

  have rem_res (n : ℕ) : Res (rem n)
      (∑ i ∈ range (n+1), ((i:ZMod p)⁻¹)^2) := by
    induction n with
    | zero =>
      simp [rem, h_zero, Res, (Fact.out : p.Prime).not_dvd_one]
    | succ n ih =>
      rw [sum_range_succ]
      by_cases hd : p ∣ n+1
      · have he : rem (n+1) = rem n := by
          have hq := Nat.succ_div_of_dvd hd
          have hn : (n+1:ℕ) = p * (n/p+1) := by
            rw [← hq, Nat.mul_div_cancel' hd]
          have cast : ((n+1:ℕ):ℚ) = (p:ℚ)*((n/p:ℕ)+1:ℚ) := by exact_mod_cast hn
          dsimp only [rem]
          rw [ hq, h_succ, h_succ]
          push_cast at cast ⊢
          rw [cast, mul_pow, one_div, mul_inv_rev]
          ring
        rw [he, (ZMod.natCast_eq_zero_iff ..).mpr hd]
        simpa using ih
      · have he : rem (n+1) = rem n + 1 / ((n+1:ℕ):ℚ)^2 := by
          dsimp only [rem]
          rw [ Nat.succ_div_of_not_dvd hd, h_succ]
          ring
        rw [he]
        exact res_add ih (res_term hd)

  have val_num_iff {x : ℚ} (hx : x ≠ 0) {e : ℕ} (he : 0 < e) :
      p^e ∣ x.num.natAbs ↔ (e:ℤ) ≤ padicValRat p x := by
    have hp : p.Prime := Fact.out
    have hnum : x.num.natAbs ≠ 0 := by simpa using (Rat.num_ne_zero.mpr hx)
    rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one hnum, padicValRat_def, padicValInt]
    by_cases hden : p ∣ x.den
    · have hu : ¬ p ∣ x.num.natAbs := fun d => hp.not_dvd_one
        ((Nat.dvd_gcd d hden).trans (by simp [x.reduced.gcd_eq_one]))
      rw [padicValNat.eq_zero_of_not_dvd hu]
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hden]
      omega

  have nonneg_of_res {x : ℚ} {a : ZMod p} (hx : Res x a) :
      0 ≤ padicValRat p x := by
    rw [padicValRat_def, padicValNat.eq_zero_of_not_dvd hx.1]
    simp

  have val_scale {t : ℕ} (ht : 0 < t) :
      padicValRat p (h t / (p:ℚ)^2) = padicValRat p (h t) - 2 := by
    have hp : p.Prime := Fact.out
    have hpr : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [padicValRat.div (h_pos ht).ne' (pow_ne_zero _ hpr),padicValRat.pow,
      padicValRat.self hp.one_lt]
    norm_num

  have val_split {n : ℕ} (hn : 0 < n) (ht : 0 < n/p)
      (hs : padicValRat p (h (n/p))-2 < padicValRat p (rem n) ∨ rem n = 0) :
      padicValRat p (h n) = padicValRat p (h (n/p))-2 := by
    have eq : h n = h (n/p)/(p:ℚ)^2 + rem n := by unfold rem; ring
    by_cases hz : rem n = 0
    · rw [eq, hz, add_zero, val_scale ht]
    have hp : p.Prime := Fact.out
    have hpr : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [eq, padicValRat.add_eq_of_lt (eq ▸ (h_pos hn).ne')
      (div_ne_zero (h_pos ht).ne' (pow_ne_zero _ hpr)) hz
      (by rw [val_scale ht]; exact hs.resolve_right hz), val_scale ht]

  have drop_two {n : ℕ} (ht : 0 < n/p) (hv : padicValRat p (h (n/p)) < 2) :
      padicValRat p (h n) = padicValRat p (h (n/p))-2 := by
    have hn : 0 < n := by contrapose! ht; simp [Nat.eq_zero_of_le_zero ht]
    have hi := nonneg_of_res (rem_res n)
    exact val_split hn ht (Or.inl (by omega))

  · intro t hpt square
    have hp : p.Prime := Fact.out
    have ht : 0 < t := hp.pos.trans_le hpt
    have hq := Nat.div_pos hpt hp.pos
    have hv := (val_num_iff (h_pos ht).ne' (e:=2) (by decide)).mp square
    apply (val_num_iff (h_pos hq).ne' (e:=2) (by decide)).mpr
    by_contra! low
    have eq := drop_two hq low
    omega

theorem ancestry (p : ℕ) (hp : p.Prime) (t : ℕ) (ht : 0 < t) (sq : p^2 ∣ OeisA7406.a t) :
    ∃ e : ℕ, 0 < t/p^e ∧ t/p^e < p ∧ (∀ i ≤ e, p^2 ∣ OeisA7406.a (t/p^i)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases small : t < p
    · exact ⟨0,by simpa,by simpa,by intro i hi; simp [show i=0 by omega,sq]⟩
    obtain ⟨e,he,bound,all⟩ := ih (t/p) (Nat.div_lt_self ht hp.one_lt)
      (Nat.div_pos (le_of_not_gt small) hp.pos) (down t (le_of_not_gt small) sq)
    have step (i : ℕ) : t/p^(i+1) = t/p/p^i := by rw [Nat.div_div_eq_div_mul,pow_succ']
    refine ⟨e+1,by rwa [step],by rwa [step],?_⟩
    rintro (_|i) hi
    · simpa using sq
    · rw [step]
      exact all i (by omega)

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (2124679^2 ∣ OeisA7406.a n ↔ n = 1062339 ∨ n = 2124678)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10000 < p → p ≠ 2124679 →
    ∀ t e : ℕ, 0 < t → 0 < t/p^e → t/p^e < p →
    (∀ i ≤ e, p^2 ∣ OeisA7406.a (t/p^i)) →
    (t/p^e = (p-1)/2 ∨ t/p^e = p-1) →
    ¬ p^3 ∣ OeisA7406.a t →
    ∀ r : ℕ, r < p → ¬ p ∣ OeisA7406.a r → ¬ p^3 ∣ OeisA7406.a (t*p+r)

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 10000 < p → p ≠ 2124679 →
    ∀ t e : ℕ, 0 < t → 0 < t/p^e → t/p^e < p →
    (∀ i ≤ e, p^2 ∣ OeisA7406.a (t/p^i)) →
    (t/p^e ≠ (p-1)/2 ∧ t/p^e ≠ p-1) →
    ¬ p^3 ∣ OeisA7406.a t →
    ∀ r : ℕ, r < p → ¬ p ∣ OeisA7406.a r → ¬ p^3 ∣ OeisA7406.a (t*p+r)

theorem main : H1 → H2 → H3 → OMA.R_OeisA7406_conjecture_R1_H2_R2.H2 := by
  intro exceptional regular other p hp hb t ht sq noCube r hr nr cube
  by_cases special : p = 2124679
  · subst p
    have low : 2124679 ≤ t*2124679+r := by omega
    have hit := (exceptional (t*2124679+r) (by omega)).mp
      ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans cube)
    omega
  obtain ⟨e,lo,hi,all⟩ := ancestry p hp t ht sq
  by_cases flag : t/p^e = (p-1)/2 ∨ t/p^e = p-1
  · exact regular p hp hb special t e ht lo hi all flag noCube r hr nr cube
  · exact other p hp hb special t e ht lo hi all (not_or.mp flag) noCube r hr nr cube

end OMA.R_OeisA7406_conjecture_R1_H2_R2_H2_R2
