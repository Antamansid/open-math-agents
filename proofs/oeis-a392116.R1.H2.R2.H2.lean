import OMAReductions.R_oeis_a392116_R1_H2_R2
import Mathlib
namespace GapWheel

theorem endpoints {g a M : ℕ} (hm : 0 < M) (ha : a.Coprime M) (hb : (a+g).Coprime M) :
    (∀ L : ℕ, ∃ p > L, p ≡ a [MOD M] ∧ p.Prime) ∧
    (∀ L : ℕ, ∃ p > L, p ≡ a [MOD M] ∧ (p+g).Prime) := by
  constructor
  · intro L
    obtain ⟨p,hp,hpr,hpm⟩ := Nat.forall_exists_prime_gt_and_modEq L hm.ne' ha
    exact ⟨p,hp,hpm,hpr⟩
  · intro L
    obtain ⟨p,hp,hpr,hpm⟩ := Nat.forall_exists_prime_gt_and_modEq (L+g) hm.ne' hb
    have hr := Nat.ModEq.sub (by omega : g ≤ p) (by omega : g ≤ a+g) hpm (Nat.ModEq.refl g)
    rw [Nat.add_sub_cancel] at hr
    exact ⟨p-g,by omega,hr,by rw [Nat.sub_add_cancel (by omega)]; exact hpr⟩

theorem admissible {g a M : ℕ} (hg : Even g)
    (left : ∀ L : ℕ, ∃ p > L, p ≡ a [MOD M] ∧ p.Prime)
    (right : ∀ L : ℕ, ∃ p > L, p ≡ a [MOD M] ∧ (p+g).Prime)
    (r : ℕ) (hr : r.Prime) : ∃ p : ℕ, p ≡ a [MOD M] ∧ ¬ r ∣ p*(p+g) := by
  obtain ⟨p,hp,hpm,hpr⟩ := left r
  have hn : ¬r ∣ p := fun h => hp.ne ((Nat.prime_dvd_prime_iff_eq hr hpr).mp h)
  by_cases h : r ∣ p+g
  · have nr : r ≠ 2 := by
      intro he
      subst r
      obtain ⟨k,hk⟩ := hg
      omega
    obtain ⟨q,hq,hqm,hqr⟩ := right r
    have hn' : ¬ r ∣ q+g := fun h =>
      (show r < q+g by omega).ne ((Nat.prime_dvd_prime_iff_eq hr hqr).mp h)
    by_cases hq' : r ∣ q
    · have hM : ¬r ∣ M := fun hd => hn (((hpm.trans hqm.symm).dvd_iff hd).mpr hq')
      have hR : 2 < r := by have := hr.two_le; omega
      by_cases h1 : r ∣ p+M
      · have hb : ¬ r ∣ p+M+M := fun hx => hM ((Nat.dvd_add_iff_right h1).mpr hx)
        have h2 : ¬ r ∣ p+M+M+g := by
          intro hx
          rw [show p+M+M+g=p+g+2*M by omega] at hx
          exact (hr.dvd_mul.mp ((Nat.dvd_add_iff_right h).mpr hx)).elim
            (Nat.not_dvd_of_pos_of_lt (by decide) hR) hM
        refine ⟨p+M+M,?_,fun hd => (hr.dvd_mul.mp hd).elim hb h2⟩
        exact (show p+M+M ≡ p [MOD M] by simp [Nat.ModEq]).trans hpm
      · have h2 : ¬ r ∣ p+M+g := by
          intro hx
          rw [show p+M+g=p+g+M by omega] at hx
          exact hM ((Nat.dvd_add_iff_right h).mpr hx)
        exact ⟨p+M,(show p+M ≡ p [MOD M] by simp [Nat.ModEq]).trans hpm,
          fun hd => (hr.dvd_mul.mp hd).elim h1 h2⟩
    · exact ⟨q,hqm,fun hd => (hr.dvd_mul.mp hd).elim hq' hn'⟩
  · exact ⟨p,hpm,fun hd => (hr.dvd_mul.mp hd).elim hn h⟩

end GapWheel

theorem OMA.solution : OMA.R_oeis_a392116_R1_H2_R2.H2 := by
  intro g a M he hm ha hb
  obtain ⟨left,right⟩ := GapWheel.endpoints hm ha hb
  exact ⟨left,right,GapWheel.admissible he left right⟩
