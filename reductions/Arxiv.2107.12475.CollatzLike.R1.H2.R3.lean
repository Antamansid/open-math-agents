import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1

/-! Digit obstruction on the first two blocks of every ternary truncation.
The finite certificate supplies a long forbidden interval for the low 58 places
of the half-exponent. Treat the surviving anchors and the wider prefixes separately. -/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3

private theorem per (d : ℕ) : 4^(3^d) ≡ 1 [MOD 3^(d+1)] := by
  induction d with
  | zero => decide
  | succ d ih =>
    have pp : 1 ≤ 4^(3^d) := Nat.succ_le_of_lt (by positivity)
    obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' pp).mp ih.symm
    have e : 4^(3^d) = 1+3^(d+1)*v := by omega
    rw [pow_succ 3 d,pow_mul,e]
    symm
    apply (Nat.modEq_iff_dvd' (show 1 ≤ (1+3^(d+1)*v)^3 from Nat.succ_le_of_lt (by positivity))).mpr
    refine ⟨v+3^(d+1)*v^2+3^(d+1)*3^d*v^3,?_⟩
    rw [show (1+3^(d+1)*v)^3 = 1 + 3^(d+1+1)*(v+3^(d+1)*v^2+3^(d+1)*3^d*v^3) by
      rw [pow_succ 3 (d+1),pow_succ 3 d]; ring]
    omega


private theorem at_digit {x a i : ℕ} (e : x ≡ a [MOD 3^(i+1)]) :
    x / 3^i % 3 = a / 3^i % 3 := by
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self a,← pow_succ]
  exact congrArg (fun z => z / 3^i) (show x % 3^(i+1)=a % 3^(i+1) from e)



private theorem scale {d b w i : ℕ} (u : i ≤ d) :
    4^(b+3^d*w) / 3^i % 3 = 4^b / 3^i % 3 := by
  have p := (per d).pow w
  rw [one_pow] at p
  apply at_digit
  rw [pow_add 4 b,pow_mul 4]
  apply Nat.ModEq.of_dvd (pow_dvd_pow 3 (show i+1 ≤ d+1 by omega))
  simpa only [mul_one] using p.mul_left (4^b)

private theorem toDigit {m i : ℕ} (h : m / 3^i % 3 = 2) : 2 ∈ Nat.digits 3 m := by
  have hg := Nat.getD_digits m i (b := 3) (by decide)
  rw [h] at hg
  by_cases hi : i < (Nat.digits 3 m).length
  · rw [List.getD_eq_getElem _ _ hi] at hg
    exact hg ▸ List.getElem_mem (l := Nat.digits 3 m) hi
  rw [List.getD_eq_default _ _ (by omega)] at hg
  omega

private theorem shiftDigit {x d i : ℕ} (h : i ≤ d) :
    (x / 3^(d+1) % 3^(d+1)) / 3^i % 3 = x / 3^(d+1+i) % 3 := by
  rw [pow_add 3 (d+1), ← Nat.div_div_eq_div_mul]
  exact at_digit ((Nat.mod_modEq _ _).of_dvd (pow_dvd_pow _ (by omega : i+1 ≤ d+1)))

/-- Compressed finite search. In particular a bad digit is found below position 59. -/
def H1 : Prop := ∀ j : ℕ, 4 < j → j < 3^19 → ∃ i < 59, 4^j / 3^i % 3 = 2

/-- Linearize an entire block of d+1 ternary places at any anchor. -/
def H2 : Prop :=
  ∀ b d w : ℕ,
    let h := 3^(d+1)
    let c := (4^(3^d)-1)/h
    4^(b+3^d*w) / h % h = (4^b / h + 4^b*c*w) % h

/-- The bottom 58 digits of j give one of the three exceptional anchors.
Only upper digits beyond the clean linear block need be considered. -/
def H3 : Prop :=
  ∀ b d w : ℕ, 58 ≤ d → (b=0 ∨ b=1 ∨ b=4) → 0 < w →
    (∀ i ≤ d,
      let h := 3^(d+1)
      ((4^b * ((4^(3^d)-1)/h) * w) % h) / 3^i % 3 ≠ 2) →
    ∃ i : ℕ, 2*(d+1) ≤ i ∧ 4^(b+3^d*w) / 3^i % 3 = 2

/-- All other potential first exceptions. No proper ternary truncation b>4
can have a bad digit at or below position d, and b must be large enough
to have a bad digit higher up. Require the exact linear block tests as well. -/
def H4 : Prop :=
  ∀ j : ℕ, 3^19 ≤ j % 3^58 →
    (∀ b d w : ℕ, j=b+3^d*w → b < 3^d → 0 < w →
      (4 < b → 3^(d+1) ≤ 4^b) ∧
      (∀ i ≤ d, 4^b / 3^i % 3 ≠ 2) ∧
      (∀ i ≤ d,
        let h := 3^(d+1)
        let c := (4^(3^d)-1)/h
        ((4^b/h+4^b*c*w)%h) / 3^i % 3 ≠ 2)) →
    ∃ i : ℕ, 4^j / 3^i % 3 = 2


theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2107_12475_CollatzLike_R1.H2 := by
  intro small lin deep normal n hn cls
  have even : n % 2 = 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at cls
    omega
  suffices all : ∀ j : ℕ, 4 < j → ∃ i : ℕ, 4^j / 3^i % 3 = 2 by
    obtain ⟨i,h⟩ := all (n/2) (by omega)
    rw [show 4=2^2 by decide, ← pow_mul,show 2*(n/2)=n by omega] at h
    exact toDigit h
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro big
    by_contra! no
    have low (b d w : ℕ) (e : j=b+3^d*w) (i : ℕ) (hi : i ≤ d) :
        4^b / 3^i % 3 ≠ 2 := by
      rw [← scale (w:=w) hi,e.symm]
      exact no _
    have mid (b d w : ℕ) (e : j=b+3^d*w) (i : ℕ) (hi : i ≤ d) :
        ((4^b/3^(d+1)+4^b*((4^(3^d)-1)/3^(d+1))*w)%3^(d+1)) / 3^i % 3 ≠ 2 := by
      have t := lin b d w
      dsimp only at t
      rw [← t,shiftDigit hi,e.symm]
      exact no _
    by_cases wide : 3^19 ≤ j % 3^58
    · apply (not_exists.mpr no)
      apply normal j wide
      intro b d w eq _ wp
      refine ⟨?_,low b d w eq,mid b d w eq⟩
      intro bp
      have pw := Nat.mul_pos (by positivity : 0 < 3^d) wp
      obtain ⟨i,e⟩ := ih b (by omega) bp
      have high : d < i := lt_of_not_ge (fun a => low b d w eq i a e)
      refine (Nat.pow_le_pow_right (by decide : 0 < 3) high).trans ?_
      by_contra! bad
      rw [Nat.div_eq_of_lt bad] at e
      omega
    let b := j%3^58
    let w := j/3^58
    have eq : j=b+3^58*w := (Nat.mod_add_div _ _).symm
    have tiny : b ≤ 4 := by
      by_contra! bp
      obtain ⟨i,hi,t⟩ := small b bp (lt_of_not_ge wide)
      exact low b 58 w eq i (by omega) t
    have ex : b=0 ∨ b=1 ∨ b=4 := by
      have f := low b 58 w eq 1 (by decide)
      have g := low b 58 w eq 3 (by decide)
      interval_cases b <;> omega
    have wp : 0 < w := by omega
    obtain ⟨i,_,e⟩ := deep b 58 w le_rfl ex wp (by
      intro i hi
      have k := mid b 58 w eq i hi
      have lt : 4^b < 3^(58+1) :=
        (Nat.pow_le_pow_right (by decide : 0 < 4) tiny).trans_lt (by decide)
      rw [Nat.div_eq_of_lt lt,zero_add] at k
      exact k)
    rw [← eq] at e
    exact no _ e

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3

