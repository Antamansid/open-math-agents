import OMAReductions.R_oeis_a216539_R1_H2_R2
import Mathlib

/-! A two-residue small-prime sieve in an arbitrary auxiliary progression. -/

namespace TwoResidues
open Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/proofs/oeis-a350085.R2.H2.lean#L55-L62 (via LTS Wiki)
private theorem count_modEq_error (Y d v : ℕ) (hd : 0 < d) :
    |((Nat.count (· ≡ v [MOD d]) Y : ℕ) : ℝ) - (Y : ℝ) / d| ≤ 1 := by
  rw [Nat.count_modEq_card _ hd, Nat.cast_add]
  have h₁ : ((Y / d : ℕ) : ℝ) ≤ (Y : ℝ) / d := Nat.cast_div_le
  have h₂ : (Y : ℝ) / d < ((Y / d : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ (by positivity)).2
    exact_mod_cast (Nat.lt_mul_div_succ Y hd |> fun h => by simpa [mul_comm] using h : Y < (Y / d + 1) * d)
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith


noncomputable def C (P : ℕ → ℕ → Prop) (s : Finset ℕ) (N m a : ℕ) :=
  ((range N).filter (fun x => x ≡ a [MOD m] ∧ ∀ q ∈ s, P q x)).card

theorem decompose (P : ℕ → ℕ → Prop) (s : Finset ℕ) (N m a q u v : ℕ)
    (hc : m.Coprime q) (huv : ¬ u ≡ v [MOD q])
    (hp : ∀ x, P q x ↔ ¬ x ≡ u [MOD q] ∧ ¬ x ≡ v [MOD q]) :
    ∃ b c, C P s N m a =
      C P (insert q s) N m a + C P s N (m*q) b + C P s N (m*q) c := by
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder hc a u
  obtain ⟨c,hc₁,hc₂⟩ := Nat.chineseRemainder hc a v
  have eq (z t : ℕ) (hz : z ≡ a [MOD m]) (ht : z ≡ t [MOD q]) (x : ℕ) :
      x ≡ z [MOD m*q] ↔ x ≡ a [MOD m] ∧ x ≡ t [MOD q] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
    exact ⟨fun h => ⟨h.1.trans hz,h.2.trans ht⟩,fun h => ⟨h.1.trans hz.symm,h.2.trans ht.symm⟩⟩
  refine ⟨b,c,?_⟩
  unfold C
  simp only [card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  simp only [eq b u hb hb' x,eq c v hc₁ hc₂ x,forall_mem_insert,hp]
  have hdis : ¬ (x ≡ u [MOD q] ∧ x ≡ v [MOD q]) :=
    fun h => huv (h.1.symm.trans h.2)
  split_ifs <;> first | rfl | tauto



theorem sieve (P : ℕ → ℕ → Prop) (s : Finset ℕ) (N : ℕ)
    (prime : ∀ q ∈ s, Nat.Prime q)
    (hP : ∀ q ∈ s, ∃ u v, ¬ u ≡ v [MOD q] ∧
      ∀ x, P q x ↔ ¬ x ≡ u [MOD q] ∧ ¬ x ≡ v [MOD q])
    (m a : ℕ) (hm : 0 < m) (cop : ∀ q ∈ s, m.Coprime q) :
    |(C P s N m a : ℝ) - (N:ℝ)/m * ∏ q ∈ s, (1 - 2/(q:ℝ))| ≤
      (3:ℝ)^s.card - (if m = 1 then 1 else 0) := by
  induction s using Finset.induction_on generalizing m a with
  | empty =>
    by_cases h : m = 1
    · subst m
      simp [C,Nat.ModEq,Nat.mod_one]
    simp only [C,prod_empty,mul_one,card_empty,pow_zero,if_neg h,sub_zero]
    have ht := count_modEq_error N m a hm
    rw [Nat.count_eq_card_filter_range] at ht
    simpa using ht
  | @insert q s hq ih =>
    have hprime := prime q (mem_insert_self ..)
    have hq0 := hprime.pos
    have hc := cop q (mem_insert_self ..)
    obtain ⟨u,v,huv,hp⟩ := hP q (mem_insert_self ..)
    obtain ⟨b,c,e⟩ := decompose P s N m a q u v hc huv hp
    have hs : ∀ l ∈ s, Nat.Prime l := fun l hl => prime _ (mem_insert_of_mem hl)
    have ho := fun l (hl : l ∈ s) => hP l (mem_insert_of_mem hl)
    have hm' := fun l (hl : l ∈ s) => cop l (mem_insert_of_mem hl)
    have hc' : ∀ l ∈ s, (m*q).Coprime l := by
      intro l hl
      exact (hm' l hl).mul_left ((Nat.coprime_primes hprime (hs l hl)).mpr
        (fun he => hq (he.symm ▸ hl)))
    have h1 := abs_le.mp (ih hs ho m a hm hm')
    have h2 := abs_le.mp (ih hs ho (m*q) b (by positivity) hc')
    have h3 := abs_le.mp (ih hs ho (m*q) c (by positivity) hc')
    have hne : m*q ≠ 1 := by
      have := Nat.mul_le_mul_right q hm
      have := hprime.two_le
      nlinarith
    rw [if_neg hne,Nat.cast_mul] at h2 h3
    have ee := congrArg (Nat.cast : ℕ → ℝ) e
    push_cast at ee
    rw [prod_insert hq,card_insert_of_notMem hq,pow_succ]
    have alg (D : ℝ) : (N:ℝ)/m*((1-2/(q:ℝ))*D) =
        (N:ℝ)/m*D - 2*((N:ℝ)/(m*q)*D) := by
      field_simp
    rw [alg,abs_le]
    constructor <;> linarith

theorem endpoint (p N : ℕ) (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ 5 ≤ q ∧ q < p) :
    |(((range N).filter (fun x => ∀ q ∈ s,
      ¬ 6*x ≡ p [MOD q] ∧ ¬ 12*x ≡ p [MOD q])).card : ℝ) -
        (N:ℝ) * ∏ q ∈ s, (1 - 2/(q:ℝ))| ≤ (3:ℝ)^s.card - 1 := by
  let P (q x : ℕ) := ¬ 6*x ≡ p [MOD q] ∧ ¬ 12*x ≡ p [MOD q]
  have hit (q : ℕ) (hq : q ∈ s) :
      ∃ u v, ¬ u ≡ v [MOD q] ∧ ∀ x, P q x ↔ ¬ x ≡ u [MOD q] ∧ ¬ x ≡ v [MOD q] := by
    obtain ⟨pq,h5,lt⟩ := hs q hq
    have nd : ¬ q ∣ p := fun h => lt.ne ((Nat.prime_dvd_prime_iff_eq pq hp).mp h)
    have six : q.Coprime 6 := by
      rw [pq.coprime_iff_not_dvd,show (6:ℕ) = 2*3 by decide,pq.dvd_mul]
      exact fun h => h.elim (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
        (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
    have twelve : q.Coprime 12 := six.mul_right (pq.coprime_iff_not_dvd.mpr
      (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega) : q.Coprime 2)
    have sol (a : ℕ) (ha : q.Coprime a) :
        ∃ v, a*v ≡ p [MOD q] ∧ ∀ x, a*x ≡ p [MOD q] ↔ x ≡ v [MOD q] := by
      obtain ⟨b,_,h⟩ := Nat.exists_mul_mod_eq_one_of_coprime ha.symm pq.one_lt
      have hb : a*b ≡ 1 [MOD q] := by
        unfold Nat.ModEq
        rwa [Nat.mod_eq_of_lt pq.one_lt]
      have he : a*(b*p) ≡ p [MOD q] := by
        simpa [mul_assoc] using hb.mul_right p
      exact ⟨_,he,fun x => ⟨fun h => Nat.ModEq.cancel_left_of_coprime ha.gcd_eq_one
        (h.trans he.symm),fun h => (h.mul_left a).trans he⟩⟩
    obtain ⟨u,hu,hu'⟩ := sol 6 six
    obtain ⟨v,hv,hv'⟩ := sol 12 twelve
    refine ⟨u,v,?_,fun x => by simp only [P,hu',hv']⟩
    intro he
    have h : 6*v ≡ p [MOD q] := (hu' v).mpr he.symm
    have e : 6*v+6*v ≡ 6*v+0 [MOD q] := by
      rw [← two_mul,← mul_assoc,add_zero]
      exact hv.trans h.symm
    exact nd (Nat.modEq_zero_iff_dvd.mp (h.symm.trans ((Nat.ModEq.refl _).add_left_cancel e)))
  have ht := sieve P s N (fun q h => (hs q h).1) hit 1 0 (by decide)
    (fun q _ => Nat.coprime_one_left _)
  simpa only [C,show ∀ x, x ≡ 0 [MOD 1] from fun x => Nat.modEq_zero_iff_dvd.mpr (one_dvd x),
    true_and, Nat.cast_one,div_one,if_true,P] using ht

theorem lower (s : Finset ℕ) (z : ℕ) (hz : 3 ≤ z)
    (hs : ∀ q ∈ s, q.Prime ∧ 5 ≤ q ∧ q ≤ z) :
    3 ≤ (z:ℝ) * ∏ q ∈ s, (1 - 2/(q:ℝ)) := by
  induction s using Finset.strongInductionOn generalizing z with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let m := s.max' h
      have hm : m ∈ s := s.max'_mem h
      obtain ⟨pm,h5,hmz⟩ := hs m hm
      have hh := ih (s.erase m) (erase_ssubset hm) (m-2) (by omega) (by
        intro q hq
        obtain ⟨hne,hq⟩ := mem_erase.mp hq
        obtain ⟨pq,hq5,hqz⟩ := hs q hq
        have hn : q ≤ m := le_max' s _ hq
        have ho := Nat.odd_iff.mp (pq.odd_of_ne_two (by omega))
        have ho' := Nat.odd_iff.mp (pm.odd_of_ne_two (by omega))
        exact ⟨pq,hq5,by omega⟩)
      have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hprod : 0 ≤ ∏ q ∈ s, (1 - 2/(q:ℝ)) := by
        apply prod_nonneg
        intro q hq
        have hq' := (hs q hq).2.1
        have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
        rw [sub_nonneg,div_le_iff₀ hq0,one_mul]
        exact_mod_cast (show 2 ≤ q by omega)
      apply le_trans _ (mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ z by exact_mod_cast hmz) hprod)
      rw [← mul_prod_erase _ _ hm, ← mul_assoc, show (m:ℝ)*(1-2/m) = (m:ℝ)-2 by field_simp]
      rw [Nat.cast_sub (by omega : 2 ≤ m)] at hh
      norm_num at hh
      exact hh
    · rw [not_nonempty_iff_eq_empty.mp h,prod_empty,mul_one]
      exact_mod_cast hz

theorem survivors (p N z : ℕ) (hp : p.Prime) (hz : 3 ≤ z) (hzp : z < p)
    (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime ∧ 5 ≤ q ∧ q ≤ z) :
    3*(N:ℝ)/z - (3:ℝ)^s.card ≤
      (((range N).filter (fun x => 0 < x ∧ ∀ q ∈ s,
        ¬ 6*x ≡ p [MOD q] ∧ ¬ 12*x ≡ p [MOD q])).card : ℝ) := by
  let S := (range N).filter (fun x => ∀ q ∈ s, ¬ 6*x ≡ p [MOD q] ∧ ¬ 12*x ≡ p [MOD q])
  let T := (range N).filter (fun x => 0 < x ∧ ∀ q ∈ s,
      ¬ 6*x ≡ p [MOD q] ∧ ¬ 12*x ≡ p [MOD q])
  have he : |(S.card:ℝ) - (N:ℝ) * ∏ q ∈ s, (1 - 2/(q:ℝ))| ≤ (3:ℝ)^s.card - 1 :=
    endpoint p N hp s (fun q h =>
      ⟨(hs q h).1,(hs q h).2.1,lt_of_le_of_lt (hs q h).2.2 hzp⟩)
  have hc : S ⊆ insert 0 T := by
    intro x hx
    by_cases h : x = 0
    · exact mem_insert.mpr (.inl h)
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hx,Nat.pos_of_ne_zero h,hh⟩))
  have hs' : (S.card:ℝ) ≤ T.card + 1 := by
    exact_mod_cast (card_le_card hc).trans (card_insert_le _ _)
  have hmain : 3*(N:ℝ)/z ≤ (N:ℝ)*∏ q ∈ s, (1 - 2/(q:ℝ)) := by
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < z by omega) : (0:ℝ) < z)]
    nlinarith [mul_le_mul_of_nonneg_left (lower s z hz hs) (Nat.cast_nonneg (α := ℝ) N)]
  change _ ≤ (T.card : ℝ)
  linarith [(abs_le.mp he).1]

end TwoResidues

theorem OMA.solution : OMA.R_oeis_a216539_R1_H2_R2.H1 := TwoResidues.survivors
