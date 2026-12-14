import OMAReductions.R_mo_286052_R1_H2_R2
import Mathlib
/-!
Intervals in the image of the permanent on binary matrices.
Link square blocks through one column. Copying a selected column value
into a new coordinate implements a binary reader for all blocks together.
-/
namespace BinaryPerm
open Matrix Equiv Equiv.Perm Finset

section
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

-- Compare the triangular determinant argument in Mathlib.
lemma triangular (A : Matrix α α ℕ) (B : Matrix α β ℕ) (D : Matrix β β ℕ) :
    (fromBlocks A B 0 D).permanent = A.permanent * D.permanent := by
  classical
  let f := sumCongrHom α β
  let w := fun σ : Perm (α ⊕ β) => ∏ i, (fromBlocks A B 0 D) (σ i) i
  have H : ∑ σ, w σ = ∑ σ ∈ univ.image f, w σ := by
    symm
    apply sum_subset (subset_univ _)
    intro σ _ hn
    have hex : ∃ i : α, ∃ j : β, σ (Sum.inl i) = Sum.inr j := by
      by_contra! h
      have hm : Set.MapsTo σ (Set.range Sum.inl) (Set.range Sum.inl) := by
        rintro _ ⟨i,rfl⟩
        rcases he : σ (Sum.inl i) with a|b
        · exact ⟨a,rfl⟩
        · exact False.elim (h i b he)
      obtain ⟨τ,hτ⟩ := mem_sumCongrHom_range_of_perm_mapsTo_inl hm
      exact hn (mem_image.mpr ⟨τ,mem_univ _,hτ⟩)
    obtain ⟨i,j,h⟩ := hex
    apply prod_eq_zero (mem_univ (Sum.inl i))
    rw [h,fromBlocks_apply₂₁,Matrix.zero_apply]
  change ∑ σ, w σ = _
  rw [H,sum_image (sumCongrHom_injective.injOn),permanent,permanent,sum_mul_sum,
    ← sum_product',univ_product_univ]
  apply sum_congr rfl
  rintro ⟨σ,τ⟩ _
  change (∏ i, (fromBlocks A B 0 D) (Perm.sumCongr σ τ i) i) = _
  rw [Fintype.prod_sum_type]
  simp

lemma lower (A : Matrix α α ℕ) (C : Matrix β α ℕ) (D : Matrix β β ℕ) :
    (fromBlocks A 0 C D).permanent = A.permanent * D.permanent := by
  rw [← permanent_transpose,fromBlocks_transpose,transpose_zero,triangular,
    permanent_transpose,permanent_transpose]

def val (A : Matrix α α ℕ) (a : α) (x : α → ℕ) := (A.updateCol a x).permanent

lemma val_add (A : Matrix α α ℕ) (a : α) (x y : α → ℕ) :
    val A a (x+y) = val A a x + val A a y := by
  simp only [val,permanent, ← mul_prod_erase _ _ (mem_univ a), updateCol_self, Pi.add_apply,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  have aux (z : α → ℕ) :
      ∏ j ∈ univ.erase a, A.updateCol a z (σ j) j = ∏ j ∈ univ.erase a, A (σ j) j :=
    prod_congr rfl fun _ hj => updateCol_ne (ne_of_mem_erase hj)
  rw [aux,aux,aux,add_mul]

def link (A : Matrix α α ℕ) (h : α → ℕ) (D : Matrix β β ℕ) (b : β) :=
  fromBlocks A (Matrix.of fun i j => if j=b then h i else 0) 0 D

lemma link_val (A : Matrix α α ℕ) (a : α) (h x : α → ℕ)
    (D : Matrix β β ℕ) (b : β) (y : β → ℕ) :
    val (link A h D b) (.inl a) (Sum.elim x y) =
      val A a x * D.permanent + val A a h * val D b y := by
  have split : Sum.elim x y = (Sum.elim x 0 : α ⊕ β → ℕ) + Sum.elim (0 : α → ℕ) y := by
    funext j
    cases j <;> simp
  rw [split,val_add]
  congr 1
  · have eq : (link A h D b).updateCol (.inl a) (Sum.elim x 0) =
        fromBlocks (A.updateCol a x) (Matrix.of fun i j => if j=b then h i else 0) 0 D := by
      ext i j
      cases i <;> cases j <;> simp [link,updateCol_apply]
    rw [val,eq,triangular,val]
  · let σ := Equiv.swap (Sum.inl a : α ⊕ β) (Sum.inr b)
    have eq : ((link A h D b).updateCol (.inl a) (Sum.elim 0 y)).submatrix id σ =
        fromBlocks (A.updateCol a h) 0 (Matrix.of fun i j => if j=a then D i b else 0)
          (D.updateCol b y) := by
      ext i j
      cases i <;> cases j <;>
        simp [σ,Equiv.swap_apply_def,link,updateCol_apply] <;> split <;> simp_all
    rw [val,← permanent_permute_rows σ, eq,lower,val,val]

end


def Binary {α : Type} (x : α → ℕ) := ∀ i, x i ≤ 1

def BinaryMat {α : Type} (A : Matrix α α ℕ) := ∀ i j, A i j ≤ 1

def Pack {r : ℕ} (n : ℕ) (w : Fin r → ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (A : Matrix α α ℕ) (a : α),
    Fintype.card α = n ∧ BinaryMat A ∧ ∀ x : Fin r → ℕ, Binary x →
      ∃ z : α → ℕ, Binary z ∧ val A a z = ∑ i, x i * w i

def InRange (n v : ℕ) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) ℕ, BinaryMat A ∧ A.permanent = v

lemma reindexValue {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]
    (hn : Fintype.card α = n) (A : Matrix α α ℕ) (ha : BinaryMat A) :
    InRange n A.permanent := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨A.submatrix e e,fun i j => ha _ _,?_⟩
  apply Fintype.sum_equiv e.permCongr
  intro σ
  apply Fintype.prod_equiv e
  intro i
  simp [Equiv.permCongr_apply]

lemma packValue {r n : ℕ} {w : Fin r → ℕ} (h : Pack n w)
    (x : Fin r → ℕ) (hx : Binary x) : InRange n (∑ i, x i * w i) := by
  obtain ⟨α,ft,de,A,a,hn,hA,hw⟩ := h
  obtain ⟨z,hz,hv⟩ := hw x hx
  rw [← hv]
  apply reindexValue hn
  intro i j
  rw [updateCol_apply]
  split
  · exact hz _
  · exact hA _ _

lemma packOne : Pack 1 (fun _ : Fin 1 => 1) := by
  refine ⟨Fin 1,inferInstance,inferInstance,0,0,by simp,fun _ _ => by simp,?_⟩
  intro x hx
  exact ⟨x,hx,by simp [val,permanent_unique]⟩

lemma grow {r n : ℕ} {w : Fin r → ℕ} (h : Pack n w)
    {β : Type} [Fintype β] [DecidableEq β] (D : Matrix β β ℕ)
    (hd : BinaryMat D) (b : β) (y : β → ℕ) (hy : Binary y)
    (x : Fin r → ℕ) (hx : Binary x) :
    Pack (n+Fintype.card β) (Fin.cons ((∑ i, x i * w i)*val D b y)
      (fun i : Fin r => w i * D.permanent)) := by
  obtain ⟨α,ft,de,A,a,hn,hA,hw⟩ := h
  obtain ⟨v,hv,he⟩ := hw x hx
  refine ⟨α ⊕ β,inferInstance,inferInstance,link A v D b,.inl a,by simp [hn],?_,?_⟩
  · rintro (i|i) (j|j)
    · exact hA i j
    · simp [link]; split <;> [exact hv _; omega]
    · simp [link]
    · exact hd i j
  intro u hu
  obtain ⟨z,hz,hz'⟩ := hw (fun i => u i.succ) (fun i => hu _)
  refine ⟨Sum.elim z (u 0 • y),?_,?_⟩
  · rintro (i|j)
    · exact hz i
    · exact (Nat.mul_le_mul (hu 0) (hy j)).trans (by decide)
  rw [link_val,he,hz',Fin.sum_univ_succ,Fin.cons_zero]
  have hvy : val D b (u 0 • y) = u 0 * val D b y := permanent_updateCol_smul _ _ _ _
  rw [hvy]
  simp only [Fin.cons_succ,← mul_assoc,← sum_mul]
  ring


-- The cost of the binary reader is independent of the number of weights.
theorem reader {r : ℕ} (l : ℕ) {n : ℕ} {w : Fin r → ℕ} (h : Pack n w)
    (x : Fin r → ℕ) (hx : ∀ i, x i ≤ 2^l) :
    InRange (n+l) (∑ i, x i * w i) := by
  induction l generalizing r n with
  | zero => exact packValue h x (by simpa [Binary] using hx)
  | succ l ih =>
    let b := fun i => if 2^l < x i then 1 else 0
    have hb : Binary b := by intro i; unfold b; split <;> omega
    let y := fun i => x i - 2^l * b i
    have hy (i) : y i ≤ 2^l ∧ x i = 2^l * b i + y i := by
      have hh := hx i
      rw [pow_succ] at hh
      unfold y b
      split <;> simp only [mul_zero,mul_one] <;> omega
    let v : Fin (r+1) → ℕ := Fin.cons (∑ i, b i * w i) w
    have hv : Pack (n+1) v := by
      have he := grow h (Matrix.of fun _ _ => 1 : Matrix (Fin 1) (Fin 1) ℕ) (fun _ _ => le_rfl)
        0 (fun _ => 1) (fun _ => le_rfl) b hb
      simpa [val,permanent_unique,v] using he
    let z : Fin (r+1) → ℕ := Fin.cons (2^l) y
    have hz : ∀ i, z i ≤ 2^l := by
      intro i
      induction i using Fin.cases with
      | zero => simp [z]
      | succ i => simpa [z] using (hy i).1
    have hh := ih hv z hz
    have he : (∑ i, z i * v i) = ∑ i, x i * w i := by
      rw [Fin.sum_univ_succ]
      simp only [z,v,Fin.cons_zero,Fin.cons_succ,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [(hy i).2,add_mul,mul_assoc]
    rw [he,show n+1+l=n+(l+1) by omega] at hh
    exact hh

def off (k : ℕ) : Matrix (Fin k) (Fin k) ℕ := Matrix.of fun i j => if i ≠ j then 1 else 0

lemma off_perm (k : ℕ) : (off k).permanent = numDerangements k := by
  classical
  rw [← card_derangements_fin_eq_numDerangements]
  simp only [permanent,off,of_apply,Fintype.prod_boole]
  let f := fun σ : Perm (Fin k) => ∀ i, σ i ≠ i
  have he : Fintype.card (derangements (Fin k)) = (univ.filter f).card :=
    (Fintype.card_congr (show derangements (Fin k) ≃ {x // f x} from Equiv.refl _)).trans
      (Fintype.card_subtype f)
  rw [he, ← Nat.cast_id (univ.filter f).card, ← sum_boole]
  apply sum_congr rfl
  intro σ _
  split_ifs <;> rfl

def pin (k : ℕ) : Fin (k+1) → ℕ := fun i => if i=0 then 1 else 0

lemma pin_val (k : ℕ) : val (off (k+1)) 0 (pin k) = numDerangements k := by
  let A := (off (k+1)).updateCol 0 (pin k)
  change A.permanent = _
  rw [permanent,Finset.univ_perm_fin_succ,← univ_product_univ]
  simp only [sum_map, Equiv.toEmbedding_apply,sum_product,Fin.prod_univ_succ,
    Perm.decomposeFin_symm_apply_zero,Perm.decomposeFin_symm_apply_succ]
  rw [sum_eq_single 0]
  · rw [← off_perm,permanent]
    apply sum_congr rfl
    intro σ _
    simp [A,off,pin]
  · intro j _ hj
    apply sum_eq_zero
    intro σ _
    simp [A,pin,hj]
  · simp

def weights (M L t : ℕ) (i : Fin (t+1)) := M^i.val * L^(t-i.val)

lemma chain (k t : ℕ) :
    Pack (1+t*(k+1)) (weights (numDerangements (k+1)) (numDerangements k) t) := by
  induction t with
  | zero =>
    rw [zero_mul,add_zero]
    convert packOne using 1
    funext i
    simp [weights]
  | succ t ih =>
    let x := fun i : Fin (t+1) => if i=0 then 1 else 0
    have he := grow ih (off (k+1)) (by intro i j; simp [off]; split <;> omega)
      0 (pin k) (by intro i; unfold pin; split <;> omega) x
      (by intro i; unfold x; split <;> omega)
    rw [pin_val,off_perm,Fintype.card_fin] at he
    rw [Nat.succ_mul,← add_assoc]
    convert he using 1
    funext j
    induction j using Fin.cases with
    | zero =>
      simp [weights,x,pow_succ]
    | succ i =>
      simp [weights,pow_succ]
      ring


lemma coprimeD (k : ℕ) : (numDerangements k).Coprime (numDerangements (k+1)) := by
  have h : IsCoprime (numDerangements k : ℤ) (numDerangements (k+1) : ℤ) := by
    refine ⟨(-1:ℤ)^k * (k+1), -(-1:ℤ)^k,?_⟩
    rw [numDerangements_succ]
    have he : ((-1:ℤ)^k)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    nlinarith only [he]
  simpa using Int.isCoprime_iff_nat_coprime.mp h

lemma sizeD (k : ℕ) (hk : 2 ≤ k) :
    0 < numDerangements k ∧ 2*numDerangements k ≤ numDerangements (k+1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [numDerangements_add_two k]
    constructor <;> nlinarith [ih.1,ih.2]

def start (M L : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => M*start M L t + M*L^(t+1)

lemma start_bound {M L : ℕ} (h : 2*L ≤ M) (t : ℕ) :
    start M L t + M*L^t ≤ M^(t+1) := by
  induction t with
  | zero => simp [start]
  | succ t ih =>
    rw [start,pow_succ L, pow_succ M (t+1)]
    nlinarith only [Nat.mul_le_mul_left M ih, Nat.mul_le_mul_right (M*L^t) h]

lemma digit {M L : ℕ} (hm : 1 < M) (hc : L.Coprime M) (z : ℕ) :
    ∃ a < M, a * L ≡ z [MOD M] := by
  obtain ⟨b,_,h⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hm
  have he : L*b ≡ 1 [MOD M] := by rw [Nat.ModEq,Nat.mod_eq_of_lt hm]; exact h
  refine ⟨z*b%M,Nat.mod_lt _ (by omega),((Nat.mod_modEq _ M).mul_right L).trans ?_⟩
  rw [mul_assoc,mul_comm b L]
  simpa using he.mul_left z


lemma digits {M L : ℕ} (hm : 1 < M) (hc : L.Coprime M) (t z : ℕ)
    (lo : start M L t ≤ z) (hi : z ≤ M^(t+2)) :
    ∃ x : Fin (t+1) → ℕ, (∀ i, x i ≤ M^2) ∧ ∑ i, x i * weights M L t i = z := by
  induction t generalizing z with
  | zero =>
    exact ⟨fun _ => z,fun _ => hi, by simp [weights]⟩
  | succ t ih =>
    obtain ⟨a,ha,hd⟩ := digit hm (hc.pow_left (t+1)) z
    rw [start] at lo
    have hu := Nat.mul_le_mul_right (L^(t+1)) ha.le
    obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' (show a*L^(t+1) ≤ z by omega)).mp hd
    have he : z = a*L^(t+1)+M*b := by omega
    have lb : start M L t ≤ b := Nat.le_of_mul_le_mul_left (by omega : M*start M L t ≤ M*b) (by omega)
    have ub : b ≤ M^(t+2) := by
      rw [show t+1+2=t+2+1 by omega, pow_succ'] at hi
      exact Nat.le_of_mul_le_mul_left (by omega : M*b ≤ M*M^(t+2)) (by omega)
    obtain ⟨x,hx,hv⟩ := ih b lb ub
    refine ⟨Fin.cons a x,?_,?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => rw [Fin.cons_zero]; nlinarith
      | succ i => simpa using hx i
    rw [Fin.sum_univ_succ,he,← hv, mul_sum]
    congr 1
    · simp [weights]
    · apply sum_congr rfl
      intro i _
      simp [weights,pow_succ]
      ring

/-- An entire initial interval, with a binary reader shared across blocks. -/
theorem interval (k t l : ℕ) (hk : 2 ≤ k) (hl : numDerangements (k+1)^2 ≤ 2^l)
    (z : ℕ) (hz : z ≤ numDerangements (k+1)^(t+2)) :
    InRange (1+t*(k+1)+l) z := by
  obtain ⟨hp,hr⟩ := sizeD k hk
  have hm : 1 < numDerangements (k+1) := by omega
  induction t generalizing l with
  | zero =>
    obtain ⟨x,hx,he⟩ := digits hm (coprimeD k) 0 z (by simp [start]) hz
    rw [← he]
    exact reader l (chain k 0) x (fun i => (hx i).trans hl)
  | succ t ih =>
    by_cases h : z ≤ numDerangements (k+1)^(t+2)
    · rw [Nat.succ_mul,← add_assoc,add_assoc (1+t*(k+1))]
      exact ih (k+1+l) (hl.trans (Nat.pow_le_pow_right (by decide) (by omega))) h
    · have hlow := start_bound hr (t+1)
      rw [show t+1+1=t+2 by omega] at hlow
      obtain ⟨x,hx,he⟩ := digits hm (coprimeD k) (t+1) z (by omega) hz
      rw [← he]
      exact reader l (chain k (t+1)) x (fun i => (hx i).trans hl)


lemma derLower (k : ℕ) (hk : 1 ≤ k) : k.factorial ≤ numDerangements (k+1) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [numDerangements_add_two, Nat.factorial_succ]
    exact Nat.mul_le_mul_left _ (by omega)

lemma derUpper (k : ℕ) : numDerangements k ≤ k^k := by
  rw [← card_derangements_fin_eq_numDerangements]
  have h := Fintype.card_le_of_injective (fun σ : derangements (Fin k) => σ.val)
    Subtype.val_injective
  rw [Fintype.card_perm,Fintype.card_fin] at h
  exact h.trans (Nat.factorial_le_pow k)

lemma factorialChunk {p k : ℕ} (hp : 0 < p) (h : p ≤ k+1) :
    p^(k+1-p) ≤ k.factorial := by
  induction k with
  | zero =>
    have : p=1 := by omega
    subst p
    decide
  | succ k ih =>
    by_cases h' : p ≤ k+1
    · rw [show k+1+1-p=k+1-p+1 by omega, pow_succ',Nat.factorial_succ]
      exact Nat.mul_le_mul h' (ih h')
    · rw [show k+1+1-p=0 by omega, pow_zero]
      exact Nat.factorial_pos _

def cutoff (a : ℕ) := 2^(a+3) + 4*(a+1)^2

lemma pickScale (a n : ℕ) (hn : (cutoff a)^(a+3) ≤ n) :
    ∃ s : ℕ, cutoff a ≤ s ∧ s^(a+3) ≤ n ∧ n ≤ s^(a+4) := by
  let P := fun s : ℕ => s^(a+3) ≤ n
  let s := Nat.findGreatest P n
  have hh : cutoff a ≤ n := (Nat.le_self_pow (by omega : a+3 ≠ 0) _).trans hn
  have hs : cutoff a ≤ s := Nat.le_findGreatest hh hn
  have hp : s^(a+3) ≤ n := Nat.findGreatest_spec (P:=P) hh hn
  refine ⟨s,hs,hp,?_⟩
  have hs1 : 1 ≤ s := by unfold cutoff at hs; have := Nat.two_pow_pos (a+3); omega
  have hu : n ≤ (s+1)^(a+3) := by
    by_contra! h
    have hu := Nat.le_findGreatest (P:=P)
      ((Nat.le_self_pow (by omega : a+3 ≠ 0) (s+1)).trans h.le) h.le
    change s+1 ≤ s at hu
    omega
  have hb : 2^(a+3) ≤ s := by unfold cutoff at hs; omega
  calc
    _ ≤ (2*s)^(a+3) := hu.trans (Nat.pow_le_pow_left (by omega) _)
    _ = 2^(a+3)*s^(a+3) := by rw [mul_pow]
    _ ≤ s * s^(a+3) := Nat.mul_le_mul_right _ hb
    _ = _ := (pow_succ' _ _).symm

lemma costs {a s n : ℕ} (ha : 1 ≤ a) (hs : cutoff a ≤ s) (hn : s^(a+3) ≤ n) :
    let k := s^(a+1)
    let p := s^a
    let l := 2*((a+1)*s)*k
    3 ≤ k ∧ p ≤ k ∧ numDerangements k ^ 2 ≤ 2^l ∧
    ∃ t L : ℕ, 1 + t*k + L = n ∧ l ≤ L ∧ a*n ≤ a*t*(k-p) + 2*n := by
  intro k p l
  have hs' : 4*(a+1)^2 ≤ s := (Nat.le_add_left _ _).trans hs
  have hs1 : 3 ≤ s := by nlinarith
  have hsp : 0 < s := by omega
  have hk : 3 ≤ k := hs1.trans (Nat.le_self_pow (by omega : a+1 ≠ 0) _)
  have he : k = s*p := pow_succ' _ _
  have hp : p ≤ k := Nat.pow_le_pow_right hsp (by omega : a ≤ a+1)
  have hkp : a*p ≤ k := by rw [he]; exact Nat.mul_le_mul_right _ (by nlinarith)
  refine ⟨hk,hp,?_,?_⟩
  · have hb : k ≤ 2^((a+1)*s) := by
      rw [mul_comm (a+1),pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    apply (Nat.pow_le_pow_left ((derUpper k).trans (Nat.pow_le_pow_left hb k)) 2).trans
    rw [← pow_mul,← pow_mul,show (a+1)*s*(k*2)=l by unfold l; ring]
  have he' : k*s^2 ≤ n := by
    unfold k
    rw [← pow_add]
    exact hn
  have hu : a*(1+l+k) ≤ n := by
    have hc : a*(2+2*((a+1)*s)) ≤ s^2 := by
      nlinarith only [Nat.mul_le_mul_right s hs',Nat.mul_le_mul_left (2*a) hs1,
        Nat.zero_le (a*s),hsp]
    have hcc := Nat.mul_le_mul_right k hc
    unfold l
    nlinarith only [hcc,he', Nat.mul_le_mul_left a (show 1 ≤ k by omega)]
  have hn' : 1+l ≤ n := by
    have := (Nat.le_mul_of_pos_left (1+l+k) ha).trans hu
    omega
  let t := (n-(1+l))/k
  have hmul : t*k ≤ n-(1+l) := Nat.div_mul_le_self _ _
  have hm : n-(1+l) < (t+1)*k :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mp (Nat.lt_succ_self _)
  rw [add_mul,one_mul] at hm
  refine ⟨t,n-(1+t*k),by omega,by omega,?_⟩
  have h1 := Nat.mul_le_mul_left a (show n ≤ t*k+(1+l+k) by omega)
  have h2 := Nat.mul_le_mul_left t hkp
  rw [Nat.mul_sub]
  have h3 := Nat.mul_le_mul_left (a*t) hp
  have h4 : a*n ≤ a*t*k + n := by nlinarith only [h1,hu]
  have h5 : a*t*p ≤ n := by nlinarith only [h2,show t*k ≤ n by omega]
  omega


/-- For every positive integer h, all nonnegative z with
z^h ≤ n^((h-1)n) are binary permanents for all sufficiently large n. -/
theorem fullExponent (h n : ℕ) (hh : 1 ≤ h)
    (hn : (cutoff (6*h))^(6*h+3) ≤ n) (z : ℕ)
    (hz : z^h ≤ n^((h-1)*n)) : InRange n z := by
  let a := 6*h
  have ha : 1 ≤ a := by unfold a; omega
  obtain ⟨s,hs,hlo,hhi⟩ := pickScale a n hn
  let p := s^a
  let k := s^(a+1)
  have hs0 : 0 < s := (Nat.two_pow_pos (a+3)).trans_le ((Nat.le_add_right _ _).trans hs)
  have hp0 : 0 < p := pow_pos hs0 _
  obtain ⟨hk,hp,hcost,t,L,hn',hl,he⟩ := costs ha hs hlo
  change 3 ≤ k at hk
  change p ≤ k at hp
  change a*n ≤ a*t*(k-p)+2*n at he
  have hu : p^(k-p) ≤ numDerangements k := by
    have hu := (factorialChunk (k:=k-1) hp0 (by omega)).trans (derLower (k-1) (by omega))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hu
  have hex : (a+4)*((h-1)*n) ≤ a*((k-p)*((t+2)*h)) := by
    have he1 := Nat.mul_le_mul_right h he
    have h1 : (a+4)*(h-1) + 2*h ≤ a*h := by
      have hh' : (h-1)+1=h := Nat.sub_add_cancel hh
      unfold a
      nlinarith [congrArg (fun x : ℕ => x*h) hh']
    have h2 := Nat.mul_le_mul_right n h1
    nlinarith only [he1,h2,Nat.zero_le (a*(k-p)*h)]
  have hb : z ≤ numDerangements k ^ (t+2) := by
    apply (Nat.pow_le_pow_iff_left (by omega : h ≠ 0)).mp
    apply hz.trans
    apply (Nat.pow_le_pow_left hhi _).trans
    rw [← pow_mul,← pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left hu ((t+2)*h))
    unfold p at *
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right hs0 hex
  have heq : k-1+1=k := Nat.sub_add_cancel (by omega)
  have out := interval (k-1) t L (by omega) (by rw [heq]; exact hcost.trans (Nat.pow_le_pow_right (by decide) hl)) z
    (by rw [heq]; exact hb)
  rw [heq] at out
  change 1 + t*k + L = n at hn'
  rwa [hn'] at out

end BinaryPerm
open OMA.S_mo_286052
open scoped Classical

theorem OMA.solution : OMA.R_mo_286052_R1_H2_R2.H1 := by
  intro h n hh hn z hz
  obtain ⟨A,hA,hv⟩ := BinaryPerm.fullExponent h (n+1) hh hn z hz
  let M := fun i j => decide (A i j = 1)
  have he : perm01 M = z := by
    have H : (fun i j => if M i j then 1 else 0 : Matrix (Fin (n+1)) (Fin (n+1)) ℕ) = A := by
      ext i j
      simp only [M,decide_eq_true_eq]
      have := hA i j
      split <;> omega
    rw [perm01,H,hv]
  let B := fun i (j : Fin n) => M i j.succ
  let x := fun i => M i 0
  let Z : Fin (n+1) → Fin (n+1) → Bool := fun i => Fin.cons false (B i)
  have H0 : perm01 Z = 0 := by
    unfold perm01 Matrix.permanent
    apply Finset.sum_eq_zero
    intro σ _
    apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n+1)))
    simp [Z]
  have hem : z ∈ R (n+1) := Finset.mem_image.mpr ⟨M,Finset.mem_univ _,he⟩
  have he0 : 0 ∈ R (n+1) := Finset.mem_image.mpr ⟨Z,Finset.mem_univ _,H0⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(z,0),
    Finset.mem_product.mpr ⟨hem,he0⟩,by simp⟩,B,x,fun _ => false,?_⟩
  have hx : (fun i => Fin.cons (x i) (B i) : Fin (n+1) → Fin (n+1) → Bool) = M := by
    funext i j
    induction j using Fin.cases <;> simp [x,B]
  change z = _ + perm01 Z
  rw [hx,he,H0,add_zero]
