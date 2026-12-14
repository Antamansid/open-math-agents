import OMAReductions.R_Erdos295_erdos_295_R1_H2_R1_H2_R3
import Mathlib
namespace EgyptianTail
open Finset

theorem clear (S : Finset ℕ) {D : ℕ} (_hD : 0 < D)
    (hs : ∀ x ∈ S, 0 < x) (hd : ∀ x ∈ S, x ∣ D) :
    ((∑ x ∈ S, D/x : ℕ) : ℚ) = D * ∑ x ∈ S, (1:ℚ)/x := by
  rw [Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [Nat.cast_div (hd x hx) (by exact_mod_cast (hs x hx).ne'),mul_div_assoc',mul_one]

/-- A prime seen in an Egyptian expansion must also be seen at
a large multiple, provided the prime exceeds the cofactor budget. -/
theorem large_multiple {p : ℕ} (hp : p.Prime) (hb : 32*144403552893600 < p)
    (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x)
    (hs : (∑ x ∈ S, (1:ℚ)/x) = 1) (hex : ∃ x ∈ S, p ∣ x) :
    ∃ x ∈ S, p ∣ x ∧ 32*p < x := by
  classical
  by_contra! hsmall
  let U := S.filter (fun x => p ∣ x)
  let V := S.filter (fun x => ¬ p ∣ x)
  let L := p*144403552893600
  let P := ∏ x ∈ V, x
  have hp0 := hp.pos
  have hL : 0 < L := Nat.mul_pos hp0 (by decide)
  have hu : ∀ x ∈ U, 0 < x := fun x hx => hpos x (mem_filter.mp hx).1
  have hv : ∀ x ∈ V, 0 < x := fun x hx => hpos x (mem_filter.mp hx).1
  have hP : 0 < P := prod_pos hv
  have hnd : ¬ p ∣ P := by
    intro h
    obtain ⟨x,hx,hpx⟩ := (hp.prime.dvd_finsetProd_iff (S := V) (fun x => x)).mp h
    exact (mem_filter.mp hx).2 hpx
  have co (x : ℕ) (hx : x ∈ U) : x/p ∈ Icc 1 32 := by
    obtain ⟨hsx,hpx⟩ := mem_filter.mp hx
    have := hsmall x hsx hpx
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hpos x hsx) hpx) hp0,
      Nat.div_le_of_le_mul (by rwa [mul_comm])⟩
  have hcard : U.card ≤ 32 := by
    have h := card_le_card_of_injOn (s := U) (t := Icc 1 32) (fun x => x/p) co
      (by
        intro x hx y hy he
        have h1 := Nat.mul_div_cancel' (mem_filter.mp (show x ∈ U from hx)).2
        have h2 := Nat.mul_div_cancel' (mem_filter.mp (show y ∈ U from hy)).2
        exact h1.symm.trans ((congrArg (fun z => p*z) he).trans h2))
    simpa [Nat.card_Icc] using h
  have dv (x : ℕ) (hx : x ∈ U) : x ∣ L := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp (co x hx)
    have htest : ∀ i : Fin 33, 1 ≤ i.val → i.val ∣ 144403552893600 := by decide +kernel
    have h := mul_dvd_mul_left p (htest ⟨x/p,by omega⟩ h1)
    rwa [Nat.mul_div_cancel' (mem_filter.mp hx).2] at h
  let T := ∑ x ∈ U, L/x
  let J := ∑ x ∈ V, P/x
  have hT : 0 < T := by
    obtain ⟨x,hx,hd⟩ := hex
    exact sum_pos (fun y hy => Nat.div_pos (Nat.le_of_dvd hL (dv y hy)) (hu y hy))
      ⟨x,mem_filter.mpr ⟨hx,hd⟩⟩
  have hT' : T < p := by
    refine lt_of_le_of_lt ?_ hb
    refine le_trans (sum_le_card_nsmul U (fun x => L/x) 144403552893600 ?_) ?_
    · intro x hx
      have hh := Nat.le_of_dvd (hu x hx) (mem_filter.mp hx).2
      exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hh)
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ hcard
  have eq : P*T + L*J = L*P := by
    have h1 : (T:ℚ) = L * ∑ x ∈ U, (1:ℚ)/x := clear U hL hu dv
    have h2 : (J:ℚ) = P * ∑ x ∈ V, (1:ℚ)/x :=
      clear V hP hv (fun _ hx => dvd_prod_of_mem _ hx)
    have h3 : (∑ x ∈ U, (1:ℚ)/x) + (∑ x ∈ V, (1:ℚ)/x) = 1 :=
      (sum_filter_add_sum_filter_not S (fun x => p ∣ x) _).trans hs
    have h4 : (P:ℚ)*T + L*J = L*P := by
      rw [h1,h2]
      linear_combination (L:ℚ)*P*h3
    exact_mod_cast h4
  have hd : p ∣ L := dvd_mul_right _ _
  have hd' : p ∣ P*T := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd J)).mpr
    (by rw [eq]; exact dvd_mul_of_dvd_left hd _)
  exact Nat.not_dvd_of_pos_of_lt hT hT' ((hp.dvd_mul.mp hd').resolve_left hnd)

end EgyptianTail

theorem OMA.solution : OMA.R_Erdos295_erdos_295_R1_H2_R1_H2_R3.H1 := fun _ hp hb => EgyptianTail.large_multiple hp hb
