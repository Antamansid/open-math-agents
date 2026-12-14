import OMAReductions.R_oeis_a392116_R1_H2_R2
import Mathlib
namespace GapWheel

theorem local_pair {r g : ℕ} (hr : r.Prime) (hg : Even g) (hpos : 0 < g) :
    ∃ x : ℕ, ¬r ∣ x ∧ ¬r ∣ x+g := by
  by_cases h : r ∣ 1+g
  · have h2 : r ≠ 2 := by
      intro he
      subst r
      obtain ⟨k,hk⟩ := hg
      omega
    refine ⟨r-1,Nat.not_dvd_of_pos_of_lt (by have := hr.two_le; omega) (by have := hr.two_le; omega),?_⟩
    intro hd
    rw [show r-1+g = r+(g-1) by have := hr.two_le; omega] at hd
    have h' := (Nat.dvd_add_iff_right (dvd_refl r)).mpr hd
    have h3 := Nat.dvd_sub h h'
    rw [show 1+g-(g-1) = 2 by omega] at h3
    exact h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h3)
  · exact ⟨1,fun hh => hr.ne_one (Nat.dvd_one.mp hh),h⟩

theorem transport {a b M : ℕ} (h : a ≡ b [MOD M]) (hc : b.Coprime M) :
    a.Coprime M := h.gcd_eq.trans hc

theorem base (g B : ℕ) (hg : Even g) (hpos : 0 < g) :
    ∃ a M : ℕ, 0 < M ∧ a.Coprime M ∧ (a+g).Coprime M ∧
      ∀ p : ℕ, p.Prime → p ≤ B → p ∣ M := by
  induction B with
  | zero =>
    refine ⟨1,1,by decide,by simp,by simp,?_⟩
    intro p hp h
    have := hp.two_le
    omega
  | succ B ih =>
    obtain ⟨a,M,hm,ha,hb,hcov⟩ := ih
    by_cases h : (B+1).Prime ∧ ¬(B+1) ∣ M
    · obtain ⟨b,hb1,hb2⟩ := local_pair h.1 hg hpos
      obtain ⟨z,hz1,hz2⟩ := Nat.chineseRemainder
        (h.1.coprime_iff_not_dvd.mpr h.2).symm a b
      refine ⟨z,M*(B+1),by positivity,?_,?_,?_⟩
      · exact Nat.coprime_mul_iff_right.mpr ⟨transport hz1 ha,
          transport hz2 (h.1.coprime_iff_not_dvd.mpr hb1).symm⟩
      · exact Nat.coprime_mul_iff_right.mpr ⟨transport (hz1.add_right g) hb,
          transport (hz2.add_right g) (h.1.coprime_iff_not_dvd.mpr hb2).symm⟩
      · intro p hp hpB
        by_cases he : p=B+1
        · rw [he]; exact dvd_mul_left _ _
        · exact dvd_mul_of_dvd_left (hcov p hp (by omega)) _
    · refine ⟨a,M,hm,ha,hb,?_⟩
      intro p hp hpB
      by_cases he : p=B+1
      · subst p
        exact of_not_not fun hnd => h ⟨hp,hnd⟩
      · exact hcov p hp (by omega)

theorem build (g B L n : ℕ) (hg : Even g) (hpos : 0 < g) (hl : 0 < L) (hn : n < g) :
    ∃ a M : ℕ, 0 < M ∧ a.Coprime M ∧ (a+g).Coprime M ∧
      (∀ p : ℕ, p.Prime → p ≤ B → p ∣ M) ∧
      ∀ i : ℕ, 0 < i → i ≤ n →
        ∃ r : ℕ, r.Prime ∧ B < r ∧ r^L ∣ M ∧ r^L ∣ a+i := by
  induction n with
  | zero =>
    obtain ⟨a,M,hm,ha,hb,hcov⟩ := base g B hg hpos
    exact ⟨a,M,hm,ha,hb,hcov,fun i hi h => by omega⟩
  | succ n ih =>
    obtain ⟨a,M,hm,ha,hb,hcov,hper⟩ := ih (by omega)
    obtain ⟨r,hr,rp⟩ := Nat.exists_infinite_primes (M+g+B+1)
    have hcop := (rp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hm (by omega))).symm
    let i := n+1
    let b := r^L-i
    have hrg : g < r^L := by
      have hh := Nat.pow_le_pow_right rp.pos hl
      rw [pow_one] at hh
      omega
    have hir : i < g := hn
    have hdr : r ∣ r^L := dvd_pow_self _ hl.ne'
    have hca : b.Coprime r := by
      apply Nat.coprime_comm.mpr
      apply rp.coprime_iff_not_dvd.mpr
      intro h
      have hd := (Nat.dvd_sub_iff_right (by omega : i ≤ r^L) hdr).mp h
      have := Nat.le_of_dvd (by unfold i; omega) hd
      omega
    have hcb : (b+g).Coprime r := by
      apply Nat.coprime_comm.mpr
      apply rp.coprime_iff_not_dvd.mpr
      intro h
      rw [show b+g = r^L+(g-i) by unfold b; omega] at h
      have hd := (Nat.dvd_add_iff_right hdr).mpr h
      have := Nat.le_of_dvd (by omega : 0 < g-i) hd
      omega
    obtain ⟨z,hz1,hz2⟩ := Nat.chineseRemainder (hcop.pow_right L) a b
    refine ⟨z,M*r^L,by have := rp.pos; positivity,?_,?_,?_,?_⟩
    · exact Nat.coprime_mul_iff_right.mpr ⟨transport hz1 ha,
        transport hz2 (hca.pow_right _)⟩
    · exact Nat.coprime_mul_iff_right.mpr ⟨transport (hz1.add_right g) hb,
        transport (hz2.add_right g) (hcb.pow_right _)⟩
    · exact fun p hp h => dvd_mul_of_dvd_left (hcov p hp h) _
    · intro j hj hjn
      by_cases he : j=i
      · subst j
        refine ⟨r,rp,by omega,dvd_mul_left _ _,?_⟩
        apply ((hz2.add_right i).dvd_iff (dvd_refl _)).mpr
        rw [show b+i = r^L by unfold b; omega]
      · obtain ⟨s,hsp,hB,hM,hA⟩ := hper j hj (by unfold i at he; omega)
        exact ⟨s,hsp,hB,dvd_mul_of_dvd_left hM _,((hz1.add_right j).dvd_iff hM).mpr hA⟩

end GapWheel

theorem OMA.solution : OMA.R_oeis_a392116_R1_H2_R2.H1 := by
  intro g B L he hg hl
  obtain ⟨a,M,hm,ha,hb,hc,hi⟩ := GapWheel.build g B L (g-1) he hg hl (by omega)
  exact ⟨a,M,hm,ha,hb,hc,fun i h h' => hi i h (by omega)⟩
