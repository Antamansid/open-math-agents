import FormalConjectures.OEIS.«110835»
import Mathlib

/-! A strict strip for the prime problem, including the boundary case
of Yi Yu, Zenodo 24703637, Theorems 1 and 2. At equality the left
endpoint is a perfect square, so strict containment can fail. The
additional integer to the left is however a composite endpoint.
Inside the strip, only tests surviving a seven-sum sieve remain.
Related: PR 273745 treats ordinary containment and a wider strip. -/

namespace OMA.R_OeisA110835_conjecture_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/60eafc3ba88882dbcc8ac77d90ba315b5e1c9dce/reductions/OeisA110835.conjecture.R1.lean#L27-L48 (via LTS Wiki)
lemma nonempty_free (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, m > 0 ∧ ∀ p : ℕ, p.Prime → ¬ (n * m ≤ p ∧ p ≤ n * (m + 1)) := by
  refine ⟨((2 * n + 2).factorial + 1) / n + 1, Nat.succ_pos _, ?_⟩
  rintro p hp ⟨h1, h2⟩
  have hF : 0 < (2 * n + 2).factorial := Nat.factorial_pos _
  have hdm := Nat.div_add_mod ((2 * n + 2).factorial + 1) n
  have hr := Nat.mod_lt ((2 * n + 2).factorial + 1) hn
  generalize ((2 * n + 2).factorial + 1) / n = q at h1 h2 hdm
  generalize ((2 * n + 2).factorial + 1) % n = r at hdm hr
  have e1 : n * (q + 1) = n * q + n := by ring
  have e2 : n * (q + 1 + 1) = n * q + n + n := by ring
  rw [e1] at h1
  rw [e2] at h2
  generalize n * q = A at h1 h2 hdm
  have hj : p - (2 * n + 2).factorial ∣ (2 * n + 2).factorial :=
    Nat.dvd_factorial (by omega) (by omega)
  have hjp : p - (2 * n + 2).factorial ∣ p := by
    have hsplit : p = (2 * n + 2).factorial + (p - (2 * n + 2).factorial) := by omega
    have : p - (2 * n + 2).factorial ∣ (2 * n + 2).factorial + (p - (2 * n + 2).factorial) :=
      (Nat.dvd_add_right hj).2 dvd_rfl
    rwa [← hsplit] at this
  rcases hp.eq_one_or_self_of_dvd _ hjp with h | h <;> omega

private theorem small {n m : ℕ} (hn : n < 8) (hm : 1 ≤ m) (hlt : m < n) :
    ∃ p : ℕ, p.Prime ∧ n*m ≤ p ∧ p ≤ n*(m+1) := by
  have check : ∀ a b : Fin 8, 1 ≤ b.val → b.val < a.val →
      ∃ p : Fin 50, p.val.Prime ∧ a.val*b.val ≤ p.val ∧ p.val ≤ a.val*(b.val+1) := by
    decide +kernel
  obtain ⟨p,hp⟩ := check ⟨n,hn⟩ ⟨m,by omega⟩ hm hlt
  exact ⟨p.val,hp⟩

private theorem interior {a b p : ℕ} (hab : b<a) (hb : 2≤b) (hp : p.Prime)
    (lo : a*b ≤ p) (hi : p ≤ a*(b+1)) :
    a*b < p ∧ p < a*(b+1) := by
  have ne (t : ℕ) (ht : 2≤t) : p ≠ a*t := by
    rintro rfl
    have := hp.eq_one_or_self_of_dvd a (dvd_mul_right a t)
    have hlt : a < a*t := by
      simpa using Nat.mul_lt_mul_of_pos_left (show 1<t by omega) (by omega : 0<a)
    omega
  exact ⟨lt_of_le_of_ne lo (ne _ hb).symm,lt_of_le_of_ne hi (ne _ (by omega))⟩

/-- Prime transfer allows a one-unit fringe at either end. -/
def H1 : Prop := ∀ n m : ℕ, 8 ≤ n → 1 ≤ m → m < n → 32*n ≤ (n-m+8)^2 →
    ∃ d j : ℕ, 2 ≤ j ∧ j < d ∧ d < n ∧ n*m ≤ d*j+1 ∧ d*(j+1) ≤ n*(m+1)+1

/-- Strict strip, excluding also the transferable cells with smaller sum
of indices by 1 through 7. -/
def H2 : Prop := ∀ n m : ℕ, 8 ≤ n → 1 ≤ m → m < n → (n-m+8)^2 < 32*n →
    (∀ d j : ℕ, 2 ≤ j → j < d → d < n → d+j < n+m → n+m ≤ d+j+7 →
      n*m ≤ d*j+1 → n*(m+1)+1 < d*(j+1)) →
    ∃ p : ℕ, p.Prime ∧ n*m ≤ p ∧ p ≤ n*(m+1)

theorem main : H1 → H2 → type_of% @OeisA110835.conjecture := by
  intro geom core
  have cells (n m : ℕ) (hm : 1 ≤ m) (hlt : m < n) :
      ∃ p : ℕ, p.Prime ∧ n*m ≤ p ∧ p ≤ n*(m+1) := by
    induction n using Nat.strong_induction_on generalizing m with
    | h n ih =>
      by_cases hn : n < 8
      · exact small hn hm hlt
      by_cases lift : ∃ d j : ℕ, 2 ≤ j ∧ j < d ∧ d < n ∧ n*m ≤ d*j+1 ∧ d*(j+1) ≤ n*(m+1)+1
      · obtain ⟨d,j,hj,hjd,hd,l,r⟩ := lift
        obtain ⟨p,hp,lo,hi⟩ := ih d hd j (by omega) hjd
        obtain ⟨pl,pu⟩ := interior hjd hj hp lo hi
        exact ⟨p,hp,by omega,by omega⟩
      · apply core n m (by omega) hm hlt
        · exact lt_of_not_ge (fun far => lift (geom n m (by omega) hm hlt far))
        · intro d j hj hjd hd _ _ l
          exact lt_of_not_ge (fun r => lift ⟨d,j,hj,hjd,hd,l,r⟩)
  intro n hn
  obtain ⟨u,hu,free⟩ := nonempty_free n hn
  have ha : 0 < OeisA110835.a n ∧ ∀ p : ℕ, p.Prime →
      ¬ (n*OeisA110835.a n ≤ p ∧ p ≤ n*(OeisA110835.a n+1)) :=
    Nat.sInf_mem (s:={m : ℕ | m>0 ∧ ∀ p : ℕ, p.Prime → ¬ (n*m ≤ p ∧ p ≤ n*(m+1))}) ⟨u,hu,free⟩
  by_contra! h
  obtain ⟨p,hp,he⟩ := cells n _ ha.1 h
  exact ha.2 p hp he

end OMA.R_OeisA110835_conjecture_R3
