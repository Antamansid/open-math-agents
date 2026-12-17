import OMAReductions.R_oeis_a356851_R1_H2_R1

/-! First appearances as prime divisors in the generalized EKG sequence. -/

namespace PrimeArrival

open OMA.S_oeis_a356851 OMA.R_oeis_a356851_R1

def Fresh (p : ℕ) (l : List ℕ) := ∀ x ∈ l, ¬p ∣ x

lemma length_prime_mul {r k : ℕ} (hr : r.Prime) (hk : k ≠ 0) :
    (r*k).primeFactorsList.length = 1 + k.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul hr.ne_zero hk).length_eq,List.length_append,
    Nat.primeFactorsList_prime hr]
  rfl

lemma first {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (k : ℕ)
    (hnew : Fresh p (terms k)) (hlarge : Fresh r (terms k))
    (hd : r ∣ next (terms k)) : r ≤ p := by
  obtain ⟨⟨x,y,z,hxy,hg⟩,_,_,_,_⟩ := inv k
  rw [hxy] at hnew hlarge hd
  let l := x::y::z
  have hn : 0 < next l ∧ next l ∉ l ∧
      ∀ a ∈ l.take (next l).primeFactorsList.length, 1 < Nat.gcd (next l) a :=
    Nat.sInf_mem (adm_nonempty x y z hg)
  obtain ⟨b,hb⟩ := hd
  change next l = r*b at hb
  rw [hb] at hn
  have hb0 : 0 < b := Nat.pos_of_mul_pos_left hn.1
  have hs : next l ≤ p*b := by
    apply Nat.sInf_le
    refine ⟨Nat.mul_pos hp.pos hb0,fun h => hnew _ h (dvd_mul_right _ _),?_⟩
    rw [length_prime_mul hp hb0.ne',← length_prime_mul hr hb0.ne']
    intro a ha
    have hu := hn.2.2 a ha
    let d := (r*b).gcd a
    have hd' : d.Coprime r := (hr.coprime_iff_not_dvd.mpr
      (fun h => hlarge a (List.mem_of_mem_take ha) (h.trans (Nat.gcd_dvd_right _ _)))).symm
    have hdb : d ∣ b := hd'.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
    exact lt_of_lt_of_le hu (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp.pos hb0))
      (Nat.dvd_gcd (hdb.trans (dvd_mul_left _ _)) (Nat.gcd_dvd_right _ _)))
  rw [hb] at hs
  exact Nat.le_of_mul_le_mul_right hs hb0

theorem ordered {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p < r) (k : ℕ)
    (h : Fresh p (terms k)) : Fresh r (terms k) := by
  induction k with
  | zero =>
    have h2 := hp.two_le
    have hn : ¬r ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0<2) hd;omega
    intro x hx hd
    simp [terms] at hx
    rcases hx with rfl|rfl|rfl
    · exact hn (hr.dvd_of_dvd_pow (n:=2) (by exact hd))
    · exact hn hd
    · exact hr.not_dvd_one hd
  | succ k ih =>
    rw [terms_succ] at h ⊢
    have hf : Fresh p (terms k) := fun x hx => h _ (List.mem_cons_of_mem _ hx)
    have hg := ih hf
    intro x hx hd
    rcases List.mem_cons.mp hx with rfl|hx
    · exact (not_le_of_gt hpr) (first hp hr k hf hg hd)
    · exact hg x hx hd

lemma semiprime {r p x y : ℕ} {l : List ℕ}
    (hr : r.Prime) (hp : p.Prime) (hx : r ∣ x) (hy : r ∣ y)
    (hm : r*p ∉ x::y::l) : next (x::y::l) ≤ r*p := by
  apply Nat.sInf_le
  refine ⟨Nat.mul_pos hr.pos hp.pos,hm,?_⟩
  rw [length_prime_mul hr hp.ne_zero,Nat.primeFactorsList_prime hp]
  intro z hz
  have hd : r ∣ z := by
    have : z=x ∨ z=y := by simpa using hz
    rcases this with rfl|rfl <;> assumption
  exact hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hr.pos hp.pos))
    (Nat.dvd_gcd (dvd_mul_right _ _) hd))

lemma small {p : ℕ} (hp : p.Prime) (k : ℕ) (h : Fresh p (terms k)) :
    ∀ x ∈ terms k, x < p*p := by
  induction k with
  | zero =>
    have h2 : p ≠ 2 := by rintro rfl;exact h 2 (by simp [terms]) (dvd_refl _)
    have hf : 4 < p*p := by nlinarith [show 3≤p by have := hp.two_le;omega]
    intro x hx
    simp [terms] at hx
    omega
  | succ k ih =>
    rw [terms_succ] at h ⊢
    have hf : Fresh p (terms k) := fun x hx => h _ (List.mem_cons_of_mem _ hx)
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · obtain ⟨x,y,l,he,hg⟩ := (inv k).1
      let r := (x.gcd y).minFac
      have hr : r.Prime := Nat.minFac_prime (by omega)
      have hx : r ∣ x := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
      have hy : r ∣ y := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
      have hm : x ∈ terms k := by simp [he]
      have hlt : r < p := by
        rcases lt_trichotomy r p with hlo|heq|hhi
        · exact hlo
        · exact False.elim (hf x hm (heq ▸ hx))
        · exact False.elim (ordered hp hr hhi k hf x hm hx)
      have hnew : r*p ∉ terms k := fun he => hf _ he (dvd_mul_left _ _)
      rw [he] at hnew ⊢
      exact (semiprime hr hp hx hy hnew).trans_lt (Nat.mul_lt_mul_of_pos_right hlt hp.pos)
    · exact ih hf z hz

theorem reached {p : ℕ} (hp : p.Prime) :
    ∃ x ∈ terms (p*p-3), p ∣ x := by
  by_contra! h
  have hsub : (terms (p*p-3)).toFinset ⊆ Finset.Ico 1 (p*p) := by
    intro x hx
    have hm := List.mem_toFinset.mp hx
    exact Finset.mem_Ico.mpr ⟨(inv _).2.2.1 _ hm,small hp _ h x hm⟩
  have hh := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (inv _).2.1,(inv _).2.2.2.2,Nat.card_Ico] at hh
  omega

lemma seed (p k : ℕ) (hp : p.Prime) (h : ∃ x ∈ terms k, p ∣ x) :
    ∃ j ≤ k, ∀ x ∈ (terms j).take 1, p ∣ x := by
  induction k with
  | zero =>
    obtain ⟨x,hx,hd⟩ := h
    simp [terms] at hx
    have hh : p ∣ 4 := by
      rcases hx with rfl|rfl|rfl
      · exact hd
      · exact hd.trans (by decide)
      · exact False.elim (hp.not_dvd_one hd)
    exact ⟨0,le_rfl,by simpa [terms] using hh⟩
  | succ k ih =>
    obtain ⟨x,hx,hd⟩ := h
    rw [terms_succ] at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨k+1,le_rfl,by simpa [terms_succ] using hd⟩
    obtain ⟨j,hj,hj'⟩ := ih ⟨_,hx,hd⟩
    exact ⟨j,by omega,hj'⟩

end PrimeArrival

theorem OMA.solution : OMA.R_oeis_a356851_R1_H2_R1.H1 := by
  intro p hp
  exact PrimeArrival.seed p _ hp (PrimeArrival.reached hp)
