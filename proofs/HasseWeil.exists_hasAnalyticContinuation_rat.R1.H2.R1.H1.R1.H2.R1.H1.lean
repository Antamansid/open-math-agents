import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H2_R1
import Mathlib
/-! From modular interpolation on finite prefixes to an exact rational solution.
The modulus and the integer solution may both vary with the prefix. -/
namespace ModularLift
open Finset Submodule

variable {d : ℕ}

def checkRow (z : Fin d → ℤ) (x : (Fin d → ℚ) × ℚ) : ℚ :=
  (∑ i, (z i : ℚ) * x.1 i) - x.2

theorem lift (A : ℕ → Fin d → ℤ) (b : ℕ → ℤ)
    (test : ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ∃ z : Fin d → ℤ, ∀ n : ℕ, 1 ≤ n → n ≤ B →
      (m : ℤ) ∣ (∑ i, z i * A n i) - b n) :
    ∃ c : Fin d → ℚ, ∀ n : ℕ, 1 ≤ n → (∑ i, c i * (A n i : ℚ)) = (b n : ℚ) := by
  classical
  choose m large z ht using test
  let row : ℕ → (Fin d → ℚ) × ℚ := fun n => (fun i => (A n i : ℚ), (b n : ℚ))
  let S := row '' {n | 1 ≤ n}
  let e : (Fin d → ℚ) × ℚ := (0,1)
  let cert := fun x : (Fin d → ℚ) × ℚ => ∃ D : ℕ, 0 < D ∧ ∃ K : ℕ, ∀ B ≥ K,
    ∃ t : ℤ, (D : ℚ)*checkRow (z B) x = (m B:ℚ)*t
  have stable (x) (hx : x ∈ span ℚ S) : cert x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n,hn,rfl⟩ := hx
      refine ⟨1,by decide,n,fun B hB => ?_⟩
      obtain ⟨t,eq⟩ := ht B n hn hB
      refine ⟨t,?_⟩
      have u := congrArg (fun a : ℤ => (a:ℚ)) eq
      simpa [checkRow,row] using u
    | zero => exact ⟨1,by decide,0,fun _ _ => ⟨0,by simp [checkRow]⟩⟩
    | add x y _ _ ih jh =>
      obtain ⟨a,pa,r,ha⟩ := ih
      obtain ⟨b,pb,s,hb⟩ := jh
      refine ⟨a*b,by positivity,max r s,?_⟩
      intro B hB
      obtain ⟨t,u⟩ := ha B (le_of_max_le_left hB)
      obtain ⟨v,w⟩ := hb B (le_of_max_le_right hB)
      have add : checkRow (z B) (x+y)=checkRow (z B) x+checkRow (z B) y := by
        simp [checkRow,mul_add,sum_add_distrib]
        ring
      refine ⟨b*t+a*v,?_⟩
      rw [add]
      push_cast
      linear_combination (b:ℚ)*u+(a:ℚ)*w
    | smul a x _ ih =>
      obtain ⟨r,pr,k,h⟩ := ih
      refine ⟨r*a.den,Nat.mul_pos pr a.den_pos,k,?_⟩
      intro B hB
      obtain ⟨t,u⟩ := h B hB
      have smul : checkRow (z B) (a • x) = a*checkRow (z B) x := by
        simp only [checkRow,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_sub,mul_sum]
        simp_rw [mul_left_comm a]
      refine ⟨a.num*t,?_⟩
      rw [smul]
      push_cast
      rw [show (r:ℚ)*a.den*(a*checkRow (z B) x) =
        (a.den*a)*((r:ℚ)*checkRow (z B) x) by ring,a.den_mul_eq_num,u]
      ring
  have free : e ∉ span ℚ S := by
    intro he
    obtain ⟨D,p,K,h⟩ := stable e he
    obtain ⟨t,eq⟩ := h (max D K) (le_max_right _ _)
    have h' : (-(D:ℤ))=(m (max D K):ℤ)*t := by
      simp only [checkRow,e,Pi.zero_apply,mul_zero,sum_const_zero,zero_sub,mul_neg,mul_one] at eq
      exact_mod_cast eq
    have div : m (max D K) ∣ D := by
      have u := Int.natAbs_dvd_natAbs.mpr
        (show (m (max D K):ℤ) ∣ -(D:ℤ) from ⟨t,h'⟩)
      simpa using u
    exact (lt_of_le_of_lt (le_max_left D K) (large (max D K))).not_ge (Nat.le_of_dvd p div)
  obtain ⟨f,fe,kern⟩ := Submodule.exists_le_ker_of_notMem free
  let u : Fin d → (Fin d → ℚ) × ℚ := fun i => (fun j => if i=j then 1 else 0,0)
  refine ⟨fun i => -f (u i)/f e,?_⟩
  intro n hn
  have zero : f (row n)=0 := kern (subset_span (show row n ∈ S from ⟨n,hn,rfl⟩))
  have split : row n = (∑ i, (A n i : ℚ) • u i) + (b n : ℚ) • e := by
    ext j
    · simp [row,u,e,Prod.fst_sum,Finset.sum_apply]
    · simp [row,u,e,Prod.snd_sum]
  rw [split,map_add,map_sum,map_smul] at zero
  simp only [map_smul,smul_eq_mul] at zero
  simp_rw [div_mul_eq_mul_div,neg_mul,mul_comm (f (u _))]
  rw [← sum_div,sum_neg_distrib,div_eq_iff fe]
  linarith

theorem reconstruct (N : ℕ) (pos : 0 < N) (b : ℕ → ℤ)
    (modular : ∃ d : ℕ, ∃ f : Fin d → CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∃ A : ℕ → Fin d → ℤ,
        (∀ i n, 1 ≤ n → (UpperHalfPlane.qExpansion 1 (f i)).coeff n = (A n i : ℂ)) ∧
        ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ∃ z : Fin d → ℤ, ∀ n : ℕ, 1 ≤ n → n ≤ B →
          (m : ℤ) ∣ (∑ i, z i * A n i) - b n) :
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (b n : ℂ) := by
  obtain ⟨r,F,A,q,h⟩ := modular
  obtain ⟨c,eq⟩ := lift A b h
  let G := ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ))
  have nz : NeZero N := ⟨pos.ne'⟩
  have period : (1:ℝ) ∈ G.strictPeriods := by
    have u := Subgroup.strictWidthInfty_mem_strictPeriods G
    rw [show G.strictWidthInfty=1 from CongruenceSubgroup.strictWidthInfty_Gamma0 N] at u
    exact u
  let coeff (n : ℕ) : CuspForm G 2 →ₗ[ℂ] ℂ :=
    { toFun := fun f => (UpperHalfPlane.qExpansion 1 f).coeff n
      map_add' := by
        intro f g
        rw [FunLike.coe_add,ModularForm.qExpansion_add (by norm_num) period f g,map_add]
      map_smul' := by
        intro a f
        rw [FunLike.coe_smul,ModularForm.qExpansion_smul (by norm_num) period a f,
          PowerSeries.coeff_smul]
        rfl }
  refine ⟨∑ i, (c i : ℂ) • F i,?_⟩
  intro n hn
  change coeff n (∑ i, (c i : ℂ) • F i) = _
  rw [map_sum]
  have v (i) : coeff n (F i)=(A n i : ℂ) := q i n hn
  simp only [map_smul,smul_eq_mul,v]
  simpa using congrArg (fun t : ℚ => (t:ℂ)) (eq n hn)

end ModularLift

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H2_R1.H1 := by
  exact ModularLift.reconstruct

