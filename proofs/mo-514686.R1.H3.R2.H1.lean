import OMAReductions.R_mo_514686_R1_H3_R2

/-! Full-degree reductions preserve degrees of integer factors.
A subset of the irreducible factors over the residue field accounts
for each such degree, with multiplicity handled by the list. -/

namespace FactorDegreeSieve
open Polynomial


def mask : List ℕ → ℕ
  | [] => 1
  | d :: ds => let m := mask ds; m ||| (m <<< d)

theorem skip {ds : List ℕ} {a : ℕ} (d : ℕ) (h : (mask ds).testBit a) :
    (mask (d::ds)).testBit a := by
  simp [mask,Nat.testBit_or,h]

theorem take {ds : List ℕ} {a : ℕ} (d : ℕ) (h : (mask ds).testBit a) :
    (mask (d::ds)).testBit (d+a) := by
  simp [mask,Nat.testBit_or,Nat.testBit_shiftLeft,h]

theorem permits {K : Type} [Field K] (fs : List K[X]) (hf : ∀ f ∈ fs, Irreducible f)
    {A B : K[X]} (hp : A * B = fs.prod) :
    (mask (fs.map natDegree)).testBit A.natDegree := by
  induction fs generalizing A B with
  | nil =>
    have hu : IsUnit A := isUnit_of_dvd_one ⟨B, hp.symm⟩
    rw [natDegree_eq_zero_of_isUnit hu]
    simp [mask,Nat.testBit_zero]
  | cons f fs ih =>
    have fi : Irreducible f := hf f (by simp)
    have ht : ∀ g ∈ fs, Irreducible g := fun g h => hf g (by simp [h])
    have hn : fs.prod ≠ 0 := List.prod_ne_zero (fun hg => (ht 0 hg).ne_zero rfl)
    rw [List.prod_cons] at hp
    rw [List.map_cons]
    have dv : f ∣ A * B := hp.symm ▸ dvd_mul_right f fs.prod
    rcases fi.prime.dvd_or_dvd dv with ⟨C,hC⟩ | ⟨C,hC⟩
    · rw [hC,mul_assoc] at hp
      have hh := mul_left_cancel₀ fi.ne_zero hp
      have hc : C ≠ 0 := by intro he; rw [he,zero_mul] at hh; exact hn hh.symm
      rw [hC,natDegree_mul fi.ne_zero hc]
      exact take _ (ih ht hh)
    · rw [hC,mul_left_comm] at hp
      exact skip _ (ih ht (mul_left_cancel₀ fi.ne_zero hp))

theorem reduction {K : Type} [Field K] (f : ℤ →+* K) (A B : ℤ[X]) (fs : List K[X])
    (hf : ∀ P ∈ fs, Irreducible P)
    (hp : (A*B).map f = fs.prod) (he : ((A*B).map f).natDegree = (A*B).natDegree) :
    (mask (fs.map natDegree)).testBit A.natDegree := by
  rw [Polynomial.map_mul] at hp he
  have hn : fs.prod ≠ 0 := List.prod_ne_zero (fun hg => (hf 0 hg).ne_zero rfl)
  rw [← hp] at hn
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  have ha' : A ≠ 0 := by intro e; simp [e] at ha
  have hb' : B ≠ 0 := by intro e; simp [e] at hb
  rw [natDegree_mul ha hb,natDegree_mul ha' hb'] at he
  have le : (B.map f).natDegree ≤ B.natDegree := natDegree_map_le
  have le' : (A.map f).natDegree ≤ A.natDegree := natDegree_map_le
  rw [← show (A.map f).natDegree = A.natDegree by omega]
  exact permits fs hf hp
lemma limits {u v i n : ℕ} (h : u &&& v = 1 ||| (1 <<< n))
    (hu : u.testBit i) (hv : v.testBit i) : i = 0 ∨ i = n := by
  have he : (u &&& v).testBit i = true := by simp [Nat.testBit_and,hu,hv]
  have h1 (t : ℕ) : (1:ℕ).testBit t = true ↔ t = 0 := by
    cases t with
    | zero => decide
    | succ t => simp [Nat.testBit_succ]
  rw [h,Nat.testBit_or,Nat.testBit_shiftLeft] at he
  simp only [Bool.or_eq_true, Bool.and_eq_true, h1,decide_eq_true_eq] at he
  omega



theorem agrees {K : Type} [Field K] (fs : List K[X]) :
    fs.foldr (fun F b => b ||| (b <<< F.natDegree)) (1:ℕ) =
    mask (fs.map natDegree) := by
  induction fs with
  | nil => rfl
  | cons F fs ih => simp only [List.foldr_cons,List.map_cons,mask,ih]

end FactorDegreeSieve

theorem OMA.solution : OMA.R_mo_514686_R1_H3_R2.H1 := by
  intro K inst f P A fs ha hf he hl
  obtain ⟨B,rfl⟩ := ha
  rw [FactorDegreeSieve.agrees]
  exact FactorDegreeSieve.reduction f A B fs hf he hl
