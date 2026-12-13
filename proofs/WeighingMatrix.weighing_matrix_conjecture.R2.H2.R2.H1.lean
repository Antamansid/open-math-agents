import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R2_H2_R2
import Mathlib
/-! An integer stability threshold for tournament cores.
The ordered sum of c(c-1) over distinct vertices, where c is
the common outdegree, is four times the transitive four-set count.
Budgeting at most 2q above the convexity bound
forces every required scalar product. -/
namespace TourGram
open Finset Matrix

variable {V : Type} [Fintype V] [DecidableEq V]


theorem energy (D : V → V → ℤ) (sym : ∀ i j, D i j=D j i)
    (diag : ∀ i, D i i=0) {i j : V} (ne : i≠j) :
    4 * |∑ k, D i k*D j k| + 2*(D i j)^2 ≤ ∑ k, ∑ l, (D k l)^2 := by
  let R (x : V) := ∑ k, (D x k)^2
  let T := (univ.erase i).erase j
  have split (f : V → ℤ) : (∑ k, f k)=f i+f j+∑ k ∈ T, f k := by
    have e := sum_erase_add univ f (mem_univ i)
    have g := sum_erase_add (univ.erase i) f (mem_erase.mpr ⟨ne.symm,mem_univ j⟩)
    unfold T
    omega
  have e : 2*|∑ k, D i k*D j k| ≤ ∑ k ∈ T, ((D i k)^2 + (D j k)^2) := by
    rw [split,diag,diag,zero_mul,mul_zero,add_zero,zero_add]
    apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0:ℤ)≤2)).trans
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    rcases le_total 0 (D i k*D j k) with h|h
    · rw [abs_of_nonneg h];nlinarith [sq_nonneg (D i k-D j k)]
    rw [abs_of_nonpos h];nlinarith [sq_nonneg (D i k+D j k)]
  have l : ∑ k ∈ T, ((D i k)^2 + (D j k)^2) ≤ ∑ k ∈ T, R k := by
    apply sum_le_sum
    intro k _
    unfold R
    rw [split,sym k i,sym k j]
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))
  have p : R i + R j=2*(D i j)^2+∑ k ∈ T, ((D i k)^2 + (D j k)^2) := by
    unfold R
    rw [split,split (fun k => (D j k)^2),diag,diag,sym j i,sum_add_distrib]
    ring
  change _ ≤ ∑ k, R k
  rw [split R]
  linarith

theorem commute (S D : V → V → ℤ) (n : ℤ)
    (skew : ∀ i j, S i j = -S j i) (bal : ∀ i, ∑ j, S i j=0)
    (gram : ∀ i j, (∑ k, S i k*S j k) =
      (if i=j then n else 0)-1+4*D i j) (i j : V) :
    ∑ k, S i k*D k j = ∑ k, D i k*S k j := by
  have z : ∑ k, S k j=0 := by
    simp_rw [fun k => skew k j,sum_neg_distrib,bal,neg_zero]
  have e : ∑ k, S i k*(∑ l, S k l*S j l) = ∑ l, (∑ k, S i k*S l k)*S l j := by
    simp only [mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    apply sum_congr rfl
    intro k _
    rw [skew k l,skew j l]
    ring
  simp_rw [gram] at e
  simp only [mul_add,mul_sub,add_mul,sub_mul,mul_one,one_mul,mul_ite,ite_mul,
    mul_zero,zero_mul,sum_add_distrib,sum_sub_distrib,sum_ite_eq,sum_ite_eq',mem_univ,
    ite_true,bal,z] at e
  have h (k : V) : S i k*(4*D k j)=4*(S i k*D k j) := by ring
  simp_rw [h,mul_assoc (4:ℤ),← mul_sum] at e
  linarith

theorem obstruction (S D : V → V → ℤ) (n : ℤ)
    (skew : ∀ i j, S i j = -S j i) (bal : ∀ i, ∑ j, S i j=0)
    (gram : ∀ i j, (∑ k, S i k*S j k) =
      (if i=j then n else 0)-1+4*D i j)
    (label : ∀ i j, |S i j| ≤ 1) (sym : ∀ i j, D i j=D j i)
    (diag : ∀ i, D i i=0) (z : ∀ i, ∑ j, D i j=0)
    (i j : V) (ne : i≠j) (bad : D i j≠0) :
    n+2 ≤ 2*∑ k, ∑ l, (D k l)^2 := by
  let L := ∑ k, ∑ l, S i k*D k l*S j l
  have eq : L=D i j*n+4*∑ k, D i k*D j k := by
    have e : L=∑ k, D i k*(∑ l, S k l*S j l) := by
      unfold L
      rw [sum_comm]
      simp_rw [← sum_mul,commute S D n skew bal gram]
      simp only [sum_mul,mul_sum,← mul_assoc]
      rw [sum_comm]
    rw [e]
    have h (k : V) : D i k*(∑ l, S k l*S j l) =
        (if k=j then D i k*n else 0) - D i k + 4*(D i k*D j k) := by
      rw [gram,sym j k]
      split <;> ring
    simp_rw [h,sum_add_distrib,sum_sub_distrib]
    simp [z,← mul_sum]
  have bd : |L| ≤ ∑ k, ∑ l, (D k l)^2 := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro l _
    rw [abs_mul,abs_mul]
    have e : |D k l| ≤ D k l ^ 2 := by
      have g := sq_abs (D k l)
      rcases eq_or_lt_of_le (abs_nonneg (D k l)) with t|t
      · rw [← t]; exact sq_nonneg _
      nlinarith [show 1 ≤ |D k l| by omega]
    calc
      _ ≤ 1*|D k l| * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (label i k) (abs_nonneg _))
        (label j l) (abs_nonneg _) (by positivity)
      _ ≤ _ := by simpa using e
  have d2 : 1 ≤ D i j ^ 2 := by
    rcases lt_or_gt_of_ne bad with h|h
    · nlinarith [show D i j ≤ -1 by omega]
    nlinarith [show 1 ≤ D i j by omega]
  have g : n ≤ |D i j*n| := by
    rw [abs_mul]
    have t : 1 ≤ |D i j| := by have v := abs_pos.mpr bad;omega
    simpa using (le_abs_self n).trans (show |n| ≤ |D i j| * |n| by
      simpa using mul_le_mul_of_nonneg_right t (abs_nonneg n))
  have lhs := abs_sub (L) (4*∑ k, D i k*D j k)
  rw [show L - 4*∑ k, D i k*D j k = D i j*n by linarith,abs_mul (4:ℤ),abs_of_pos (by decide : (0:ℤ)<4)] at lhs
  linarith only [g,lhs,energy D sym diag ne,bd,d2]

theorem variance (a : V → ℤ) (z : ∑ i, a i=0) (one : (∑ i, (a i)^2) < 2) :
    ∀ i, a i=0 := by
  have pos (i : V) : 0 ≤ (a i)^2-a i := by
    rcases lt_or_ge (a i) 1 with h|h
    · linarith [sq_nonneg (a i),show a i ≤ 0 by omega]
    nlinarith
  have nonneg (i : V) : 0 ≤ a i := by
    have le := single_le_sum (f:=fun i => (a i)^2-a i) (fun k _ => pos k) (mem_univ i)
    rw [sum_sub_distrib,z] at le
    by_contra! h
    nlinarith [show a i ≤ -1 by omega]
  exact fun i => le_antisymm (by
    rw [← z]; exact single_le_sum (fun k _ => nonneg k) (mem_univ i)) (nonneg i)

variable (A : V → V → ℤ)

def deg (i : V) := ∑ j, A i j
def inc (j : V) := ∑ i, A i j
def co (i j : V) := ∑ k, A i k*A j k
def err (q : ℕ) (i j : V) := if i=j then 0 else co A i j - ((q:ℤ)-1)
def score : ℤ := ∑ i, ∑ j, if i=j then 0 else co A i j*(co A i j-1)

variable {q : ℕ}
    (size : (Fintype.card V : ℤ)=4*(q:ℤ)-1)
    (entry : ∀ i j, A i j=0 ∨ A i j=1)
    (tourn : ∀ i j, A i j+A j i=if i=j then 0 else 1)

include entry in
theorem self (i : V) : co A i i=deg A i := by
  apply sum_congr rfl
  intro j _
  rcases entry i j with u|u <;> rw [u] <;> norm_num

include size tourn in
theorem total (i : V) : deg A i + inc A i=4*(q:ℤ)-2 := by
  have h (j : V) : A i j+A j i=1-(if i=j then 1 else 0 : ℤ) := by
    rw [tourn];split <;> decide
  unfold deg inc
  rw [← sum_add_distrib]
  simp_rw [h]
  rw [sum_sub_distrib]
  simp [size]
  ring

include size tourn in
theorem edges : ∑ i, inc A i = (4*(q:ℤ)-1)*(2*q-1) := by
  have eq : ∑ i, deg A i=∑ i, inc A i := sum_comm
  have t := sum_congr (s₁:=univ) rfl (fun i _ => total A size tourn i)
  rw [sum_add_distrib,eq,sum_const,card_univ,nsmul_eq_mul,size] at t
  linarith

theorem rows (i : V) : ∑ j, co A i j = ∑ k, A i k*inc A k := by
  unfold co inc
  rw [sum_comm]
  simp_rw [mul_sum]

theorem squares : ∑ i, ∑ j, co A i j = ∑ k, (inc A k)^2 := by
  simp_rw [rows]
  rw [sum_comm]
  exact sum_congr rfl (fun k _ => by rw [← sum_mul,sq];rfl)

include entry in
theorem off : (∑ i, ∑ j, if i=j then (0:ℤ) else co A i j) =
    (∑ k, (inc A k)^2) - ∑ k, inc A k := by
  have e (i j : V) : (if i=j then (0:ℤ) else co A i j) =
      co A i j - if i=j then deg A i else 0 := by
    by_cases h : i=j
    · subst j;simp [self A entry]
    simp [h]
  simp_rw [e,sum_sub_distrib]
  have eq : ∑ i, deg A i=∑ i, inc A i := sum_comm
  simp [squares,eq]

def varIn (q : ℕ) := ∑ i, (inc A i-(2*(q:ℤ)-1))^2

include size entry tourn in
theorem excess :
    score A - (4*(q:ℤ)-1)*(4*q-2)*(q-1)*(q-2) =
      (∑ i, ∑ j, (err A q i j)^2) + (2*(q:ℤ)-3)*varIn A q := by
  have p (i j : V) :
      (if i=j then 0 else co A i j*(co A i j-1)) =
      (err A q i j)^2 + (2*(q:ℤ)-3)*(if i=j then 0 else co A i j)
        - ((q:ℤ)-1)^2*(1-(if i=j then 1 else 0)) := by
    unfold err
    split <;> ring
  have v (i : V) : (inc A i-(2*(q:ℤ)-1))^2 =
      (inc A i)^2 - (2*(2*(q:ℤ)-1))*inc A i + (2*(q:ℤ)-1)^2 := by ring
  have n (i : V) : (∑ j, (1-(if i=j then 1 else 0) : ℤ)) = 4*(q:ℤ)-2 := by
    rw [sum_sub_distrib];simp [size];ring
  unfold score varIn
  simp_rw [p,v]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum]
  rw [off A entry,edges A size tourn]
  simp only [sum_const,card_univ,nsmul_eq_mul,size,sum_ite_eq,mem_univ,ite_true]
  ring
def sign (i j : V) : ℤ := A i j-A j i

include tourn in
theorem sign_id (i j : V) : sign A i j = 2*A i j-1+if i=j then 1 else 0 := by
  have h := tourn i j
  unfold sign
  split_ifs at * <;> omega

include entry tourn in
theorem label (i j : V) : sign A i j = -1 ∨ sign A i j=0 ∨ sign A i j=1 := by
  have a := entry i j
  have b := entry j i
  unfold sign
  omega

include size entry tourn in
theorem gram_full (ro : ∀ i, deg A i=2*(q:ℤ)-1)
    (i j : V) :
    ∑ k, sign A i k*sign A j k = (if i=j then 4*(q:ℤ)-1 else 0)-1+4*err A q i j := by
  have diag (x : V) : A x x=0 := by have := tourn x x;simp at this;omega
  have f (k : V) :
      sign A i k*sign A j k =
      4*(A i k*A j k) - 2*A i k - 2*A j k + 1 +
      (if i=k then 2*A j k-1 else 0) +
      (if j=k then 2*A i k-1 else 0) +
      (if i=k then (if j=k then (1:ℤ) else 0) else 0) := by
    rw [sign_id A tourn,sign_id A tourn]
    split_ifs <;> ring
  simp_rw [f,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [show ∑ k, A i k*A j k=co A i j from rfl,show ∑ k, A i k=deg A i from rfl,
    show ∑ k, A j k=deg A j from rfl,ro,ro]
  simp only [sum_const,card_univ,nsmul_eq_mul,size,
    sum_ite_eq,mem_univ,ite_true]
  by_cases e : i=j
  · subst j
    simp [self A entry,ro,diag,err]
    ring
  · rw [if_neg (Ne.symm e),if_neg e,err,if_neg e]
    have h := tourn i j
    rw [if_neg e] at h
    linarith

include size entry tourn in
theorem force (big : 6 ≤ q)
    (low : score A < (4*(q:ℤ)-1)*(4*q-2)*(q-1)*(q-2)+2*(q:ℤ)+1) :
    (∀ i, deg A i=2*(q:ℤ)-1) ∧ (∀ i j, i ≠ j → co A i j=(q:ℤ)-1) := by
  have u := excess A size entry tourn
  have cv : 0 ≤ ∑ i, ∑ j, (err A q i j)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have iv : 0 ≤ varIn A q := sum_nonneg fun _ _ => sq_nonneg _
  have vi : varIn A q < 2 := by
    by_contra! h
    have mul := mul_le_mul_of_nonneg_left h (by omega : (0:ℤ) ≤ 2*(q:ℤ)-3)
    linarith [show (6:ℤ) ≤ q by exact_mod_cast big]
  have ri (i : V) : inc A i=2*(q:ℤ)-1 := by
    apply sub_eq_zero.mp
    apply variance (fun i => inc A i-(2*(q:ℤ)-1)) _ vi
    rw [sum_sub_distrib,edges A size tourn,sum_const,card_univ,nsmul_eq_mul,size]
    ring
  have v0 : varIn A q=0 := by simp [varIn,ri]
  have ro (i : V) : deg A i=2*(q:ℤ)-1 := by linarith [total A size tourn i,ri i]
  have f (i j : V) : err A q i j = co A i j - ((q:ℤ)-1) - if i=j then (q:ℤ) else 0 := by
    by_cases h : i=j
    · subst j;simp [err,self A entry,ro];ring
    simp [err,h]
  have z (i : V) : ∑ j, err A q i j=0 := by
    simp_rw [f,sum_sub_distrib,rows,ri]
    rw [← sum_mul,show ∑ j, A i j=2*(q:ℤ)-1 from ro i]
    simp [size]
    ring
  have sym (i j : V) : err A q i j=err A q j i := by
    have t : co A i j=co A j i := sum_congr rfl fun k _ => mul_comm _ _
    by_cases h : i=j
    · subst j;rfl
    simp [err,h,Ne.symm h,t]
  have sm : ∑ i, ∑ j, (err A q i j)^2 < 2*(q:ℤ)+1 := by rw [v0] at u;linarith
  have skew (i j : V) : sign A i j = -sign A j i := by unfold sign;ring
  have bal (i : V) : ∑ j, sign A i j=0 := by
    unfold sign
    rw [sum_sub_distrib]
    change deg A i-inc A i=0
    rw [ri,ro,sub_self]
  have lab (i j : V) : |sign A i j| ≤ 1 := by
    rcases label A entry tourn i j with h|h|h <;> rw [h] <;> decide
  refine ⟨ro,fun i j h => ?_⟩
  by_contra bad
  have b : err A q i j ≠ 0 := by simpa [err,h,sub_eq_zero] using bad
  have := obstruction (sign A) (err A q) (4*(q:ℤ)-1) skew bal
    (gram_full A size entry tourn ro) lab sym (fun x => by simp [err]) z i j h b
  omega

include size entry tourn in
theorem matrix (big : 6 ≤ q)
    (low : score A < (4*(q:ℤ)-1)*(4*q-2)*(q-1)*(q-2)+2*(q:ℤ)+1) :
    ∃ C : Matrix (Fin (4*q)) (Fin (4*q)) ℤ,
      (∀ i j, C i j = -1 ∨ C i j=0 ∨ C i j=1) ∧
        C*C.transpose = ((↑(4*q-1:ℕ)):ℤ) • 1 := by
  obtain ⟨ro,co'⟩ := force A size entry tourn big low
  let C : Matrix (Option V) (Option V) ℤ
    | none, none => 0
    | none, some _ => 1
    | some _, none => -1
    | some i, some j => sign A i j
  have bal (i : V) : ∑ j, sign A i j=0 := by
    unfold sign
    rw [sum_sub_distrib]
    change deg A i-inc A i=0
    linarith [ro i,total A size tourn i]
  have cn : (↑(4*q-1:ℕ):ℤ)=4*(q:ℤ)-1 := by omega
  have g : C * C.transpose = ((↑(4*q-1:ℕ)):ℤ) • 1 := by
    ext i j
    rw [Matrix.mul_apply,Fintype.sum_option]
    simp only [Matrix.transpose_apply]
    cases i with
    | none => cases j with
      | none => simp [C,size,cn]
      | some b => simp [C,bal]
    | some a => cases j with
      | none => simp [C,bal]
      | some b =>
        change (-1:ℤ)*(-1)+(∑ k, sign A a k*sign A b k) = _
        rw [gram_full A size entry tourn ro,cn]
        by_cases e : a=b
        · subst b;simp [err]
        · simp [e,err,co' a b e]
  let e : Fin (4*q) ≃ Option V := (finCongr (show 4*q=Fintype.card (Option V) by
      rw [Fintype.card_option];omega)).trans (Fintype.equivFin _).symm
  refine ⟨C.submatrix e e,?_,?_⟩
  · intro i j
    change C (e i) (e j) = -1 ∨ C (e i) (e j)=0 ∨ C (e i) (e j)=1
    cases e i <;> cases e j <;> simp [C,label A entry tourn]
  · change C.submatrix e e * C.transpose.submatrix e e = _
    rw [submatrix_mul_equiv,g]
    change ((↑(4*q-1:ℕ)):ℤ) • (1 : Matrix (Option V) (Option V) ℤ).submatrix e e = _
    rw [submatrix_one_equiv]

end TourGram

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2_H2_R2.H1 := by
  rintro q big A ⟨entry,tourn,low⟩
  have size : (Fintype.card (Fin (4*q-1)) : ℤ)=4*(q:ℤ)-1 := by rw [Fintype.card_fin];omega
  exact TourGram.matrix A size entry tourn big low

