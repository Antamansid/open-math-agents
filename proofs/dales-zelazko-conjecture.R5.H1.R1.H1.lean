import OMAReductions.R_dales_zelazko_conjecture_R5_H1_R1
import Mathlib

namespace SandwichAvoidance

variable {B : Type} [Ring B] [Algebra ℂ B]

def sandwich (a b : B) : Submodule ℂ B :=
  LinearMap.range ((LinearMap.mulRight ℂ b).comp (LinearMap.mulLeft ℂ a))

theorem mem {a b z : B} : z ∈ sandwich a b ↔ ∃ x, a * x * b = z := Iff.rfl

theorem nested {a b y z : B} (hy : y ∈ sandwich a b) (hz : z ∈ sandwich a b) :
    sandwich y z ≤ sandwich a b := by
  intro w hw
  obtain ⟨s, rfl⟩ := mem.mp hy
  obtain ⟨t, rfl⟩ := mem.mp hz
  obtain ⟨x, rfl⟩ := mem.mp hw
  exact mem.mpr ⟨s * b * x * a * t, by simp only [mul_assoc]⟩

theorem separate :
  ∀ (B : Type) [Ring B] [Algebra ℂ B],
    (∀ a b : B, (∀ x : B, a * x * b = 0) → a = 0 ∨ b = 0) →
    (∀ p : B, p * p = p → (∀ x : B, ∃ c : ℂ, p * x * p = c • p) → p = 0) →
    (∀ a b : B, a ≠ 0 → b ≠ 0 → ∀ V : Submodule ℂ B,
      Module.Finite ℂ V → ∃ x : B, a * x * b ∉ V) := by
  classical
  intro B _ _ prime nosoc a b ha hb V hV
  by_contra! h
  have nz (u v : B) (hu : u ≠ 0) (hv : v ≠ 0) :
      ∃ z ∈ sandwich u v, z ≠ 0 := by
    by_contra! bad
    exact hv ((prime u v fun x => bad _ (mem.mpr ⟨x, rfl⟩)).resolve_left hu)
  let P (n : ℕ) := ∃ u : B, u ≠ 0 ∧ Module.Finite ℂ (sandwich u u) ∧
    Module.finrank ℂ (sandwich u u) = n
  have ex : ∃ n, P n := by
    obtain ⟨z, hz, hz0⟩ := nz a b ha hb
    have le : sandwich a b ≤ V := by
      intro w hw
      obtain ⟨x, rfl⟩ := mem.mp hw
      exact h x
    exact ⟨_, z, hz0, Submodule.finiteDimensional_of_le ((nested hz hz).trans le), rfl⟩
  obtain ⟨u, hu, hfin, hr⟩ := Nat.find_spec ex
  let R := sandwich u u
  have full (z : B) (hz : z ∈ R) (hz0 : z ≠ 0) : sandwich z z = R := by
    have le : sandwich z z ≤ R := nested hz hz
    refine Submodule.eq_of_le_of_finrank_le le ?_
    change Module.finrank ℂ (sandwich u u) ≤ _
    rw [hr]
    exact Nat.find_min' ex ⟨z, hz0, Submodule.finiteDimensional_of_le le, rfl⟩
  obtain ⟨y, hy, hy0⟩ := nz u u hu hu
  have fy := full y hy hy0
  obtain ⟨t, ht⟩ := mem.mp (show y ∈ sandwich y y from fy.symm ▸ hy)
  have unit (w : B) (hw : w ∈ R) : y * t * w = w := by
    obtain ⟨s, rfl⟩ := mem.mp (show w ∈ sandwich y y from fy.symm ▸ hw)
    rw [← mul_assoc, ← mul_assoc, ht]
  have nt : Nontrivial R := ⟨⟨⟨y, hy⟩, 0, fun e => hy0 (congrArg Subtype.val e)⟩⟩
  have line (z : B) (hz : z ∈ R) : ∃ c : ℂ, z = c • y := by
    let T : Module.End ℂ R := (LinearMap.mulLeft ℂ (z * t)).restrict
      (p := R) (q := R) (fun w hw => nested hz hw (mem.mpr ⟨t, rfl⟩))
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
    obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
    have e : z * t * (w : B) = c • (w : B) := congrArg Subtype.val hw.apply_eq_smul
    refine ⟨c, sub_eq_zero.mp ?_⟩
    let d := z - c • y
    have hd : d ∈ R := R.sub_mem hz (R.smul_mem c hy)
    have kill : d * t * (w : B) = 0 := by
      dsimp only [d]
      rw [sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, unit _ w.property, e, sub_self]
    by_contra hd0
    have fd := full d hd hd0
    obtain ⟨s, hs⟩ := mem.mp (show y ∈ sandwich d d from fd.symm ▸ hy)
    apply hw.2
    apply Subtype.ext
    change (w : B) = 0
    calc
      (w : B) = y * t * (w : B) := (unit _ w.property).symm
      _ = d * s * (d * t * (w : B)) := by rw [← hs]; simp only [mul_assoc]
      _ = 0 := by rw [kill, mul_zero]
  have hp := nosoc (y * t) (by rw [← mul_assoc, ht]) (by
    intro x
    have hm : y * (t * x) * y ∈ R := fy ▸ mem.mpr ⟨t * x, rfl⟩
    obtain ⟨c, hc⟩ := line _ hm
    exact ⟨c, by rw [← smul_mul_assoc, ← hc]; simp only [mul_assoc]⟩)
  exact hy0 (by rw [← ht, hp, zero_mul])

end SandwichAvoidance

theorem OMA.solution : OMA.R_dales_zelazko_conjecture_R5_H1_R1.H1 :=
  SandwichAvoidance.separate
