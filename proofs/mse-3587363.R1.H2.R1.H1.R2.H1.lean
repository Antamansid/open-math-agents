import OMAReductions.R_mse_3587363_R1_H2_R1_H1_R2
import Mathlib
/-! An effective cubic nonresidue obstruction for a prime offset in a factorial.
The elementary Eisenstein integer and cubic reciprocity lemmas are credited
to @7fff-zip. We use only their number-theoretic part. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/375c4e5139df5cd359360ac2f69d3700b87b3464/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H1.lean#L2183-L2594 (via LTS Wiki)
namespace DirectWeakBSD_EisensteinArith

open scoped BigOperators


/- ### 1. Eisenstein Integers `ℤ[ω]` (`ω² = -1 - ω`) -/

structure EisensteinInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace EisensteinInt

lemma ext {z w : EisensteinInt} (ha : z.a = w.a) (hb : z.b = w.b) : z = w := by
  cases z; cases w; simp_all

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Neg EisensteinInt := ⟨fun z ↦ ⟨-z.a, -z.b⟩⟩
instance : Add EisensteinInt := ⟨fun z w ↦ ⟨z.a + w.a, z.b + w.b⟩⟩
instance : Sub EisensteinInt := ⟨fun z w ↦ ⟨z.a - w.a, z.b - w.b⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun z w ↦ ⟨z.a * w.a - z.b * w.b, z.a * w.b + z.b * w.a - z.b * w.b⟩⟩
instance : SMul ℕ EisensteinInt := ⟨fun n z ↦ ⟨(n : ℤ) * z.a, (n : ℤ) * z.b⟩⟩
instance : SMul ℤ EisensteinInt := ⟨fun n z ↦ ⟨n * z.a, n * z.b⟩⟩
instance : NatCast EisensteinInt := ⟨fun n ↦ ⟨(n : ℤ), 0⟩⟩
instance : IntCast EisensteinInt := ⟨fun n ↦ ⟨n, 0⟩⟩

@[simp] lemma zero_a : (0 : EisensteinInt).a = 0 := rfl
@[simp] lemma zero_b : (0 : EisensteinInt).b = 0 := rfl
@[simp] lemma one_a : (1 : EisensteinInt).a = 1 := rfl
@[simp] lemma one_b : (1 : EisensteinInt).b = 0 := rfl
@[simp] lemma neg_a (z : EisensteinInt) : (-z).a = -z.a := rfl
@[simp] lemma neg_b (z : EisensteinInt) : (-z).b = -z.b := rfl
@[simp] lemma add_a (z w : EisensteinInt) : (z + w).a = z.a + w.a := rfl
@[simp] lemma add_b (z w : EisensteinInt) : (z + w).b = z.b + w.b := rfl
@[simp] lemma sub_a (z w : EisensteinInt) : (z - w).a = z.a - w.a := rfl
@[simp] lemma sub_b (z w : EisensteinInt) : (z - w).b = z.b - w.b := rfl
@[simp] lemma mul_a (z w : EisensteinInt) : (z * w).a = z.a * w.a - z.b * w.b := rfl
@[simp] lemma mul_b (z w : EisensteinInt) : (z * w).b = z.a * w.b + z.b * w.a - z.b * w.b := rfl
@[simp] lemma natCast_a (n : ℕ) : (n : EisensteinInt).a = n := rfl
@[simp] lemma natCast_b (n : ℕ) : (n : EisensteinInt).b = 0 := rfl
@[simp] lemma intCast_a (n : ℤ) : (n : EisensteinInt).a = n := rfl
@[simp] lemma intCast_b (n : ℤ) : (n : EisensteinInt).b = 0 := rfl

instance : CommRing EisensteinInt where
  add := (· + ·)
  add_assoc _ _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  zero := 0
  zero_add _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  add_zero _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  nsmul n z := n • z
  nsmul_zero _ := by refine EisensteinInt.ext ?_ ?_ <;> simp [HSMul.hSMul, SMul.smul]
  nsmul_succ n z := by refine EisensteinInt.ext ?_ ?_ <;> (simp [HSMul.hSMul, SMul.smul]; ring)
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  zsmul n z := n • z
  zsmul_zero' _ := by refine EisensteinInt.ext ?_ ?_ <;> simp [HSMul.hSMul, SMul.smul]
  zsmul_succ' n z := by refine EisensteinInt.ext ?_ ?_ <;> (simp [HSMul.hSMul, SMul.smul]; ring)
  zsmul_neg' n z := by refine EisensteinInt.ext ?_ ?_ <;> (simp [HSMul.hSMul, SMul.smul, Int.negSucc_eq]; ring)
  neg_add_cancel _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  add_comm _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  mul := (· * ·)
  left_distrib _ _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  right_distrib _ _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  zero_mul _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  mul_zero _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  mul_assoc _ _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
  one := 1
  one_mul _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  mul_one _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  natCast := Nat.cast
  natCast_zero := by refine EisensteinInt.ext ?_ ?_ <;> simp
  natCast_succ _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  intCast := Int.cast
  intCast_ofNat _ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  intCast_negSucc _ := by refine EisensteinInt.ext ?_ ?_ <;> simp [Int.negSucc_eq]
  mul_comm _ _ := by refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)

@[simp] lemma ofNat_a (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : EisensteinInt).a = OfNat.ofNat n := rfl
@[simp] lemma ofNat_b (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : EisensteinInt).b = 0 := rfl

lemma sum_a {ι : Type*} (s : Finset ι) (f : ι → EisensteinInt) :
    (∑ i ∈ s, f i).a = ∑ i ∈ s, (f i).a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_a, ih]

lemma sum_b {ι : Type*} (s : Finset ι) (f : ι → EisensteinInt) :
    (∑ i ∈ s, f i).b = ∑ i ∈ s, (f i).b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_b, ih]

/-- Galois conjugation `a + b ω ↦ a + b ω² = (a - b) - b ω`. -/
def conj (z : EisensteinInt) : EisensteinInt := ⟨z.a - z.b, -z.b⟩

@[simp] lemma conj_a (z : EisensteinInt) : z.conj.a = z.a - z.b := rfl
@[simp] lemma conj_b (z : EisensteinInt) : z.conj.b = -z.b := rfl
@[simp] lemma conj_conj (z : EisensteinInt) : z.conj.conj = z := by refine EisensteinInt.ext ?_ ?_ <;> simp
@[simp] lemma conj_zero : (0 : EisensteinInt).conj = 0 := by refine EisensteinInt.ext ?_ ?_ <;> simp
@[simp] lemma conj_one : (1 : EisensteinInt).conj = 1 := by refine EisensteinInt.ext ?_ ?_ <;> simp
@[simp] lemma conj_neg (z : EisensteinInt) : (-z).conj = -z.conj := by
  refine EisensteinInt.ext ?_ ?_
  · simp; ring
  · simp
@[simp] lemma conj_add (z w : EisensteinInt) : (z + w).conj = z.conj + w.conj := by
  refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
@[simp] lemma conj_sub (z w : EisensteinInt) : (z - w).conj = z.conj - w.conj := by
  refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
@[simp] lemma conj_mul (z w : EisensteinInt) : (z * w).conj = z.conj * w.conj := by
  refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
@[simp] lemma conj_pow (z : EisensteinInt) (k : ℕ) : (z ^ k).conj = z.conj ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, conj_mul, ih]
@[simp] lemma conj_intCast (n : ℤ) : (n : EisensteinInt).conj = n := by refine EisensteinInt.ext ?_ ?_ <;> simp
@[simp] lemma conj_natCast (n : ℕ) : (n : EisensteinInt).conj = n := by refine EisensteinInt.ext ?_ ?_ <;> simp

lemma conj_sum {ι : Type*} (s : Finset ι) (f : ι → EisensteinInt) :
    (∑ i ∈ s, f i).conj = ∑ i ∈ s, (f i).conj := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, conj_add, ih]

/-- Algebraic norm `N(a + b ω) = a² - a b + b²`. -/
def norm (z : EisensteinInt) : ℤ := z.a ^ 2 - z.a * z.b + z.b ^ 2

lemma four_mul_norm (z : EisensteinInt) :
    4 * z.norm = (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 := by
  unfold norm; ring

lemma four_mul_norm' (z : EisensteinInt) :
    4 * z.norm = 3 * z.a ^ 2 + (2 * z.b - z.a) ^ 2 := by
  unfold norm; ring

lemma two_mul_norm (z : EisensteinInt) :
    2 * z.norm = z.a ^ 2 + z.b ^ 2 + (z.a - z.b) ^ 2 := by
  unfold norm; ring

lemma norm_nonneg (z : EisensteinInt) : 0 ≤ z.norm := by
  have h := four_mul_norm z
  have : 0 ≤ (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 := by positivity
  linarith

@[simp] lemma norm_zero : (0 : EisensteinInt).norm = 0 := rfl
@[simp] lemma norm_one : (1 : EisensteinInt).norm = 1 := rfl
@[simp] lemma norm_neg (z : EisensteinInt) : (-z).norm = z.norm := by
  unfold EisensteinInt.norm; simp
@[simp] lemma norm_conj (z : EisensteinInt) : z.conj.norm = z.norm := by
  unfold EisensteinInt.norm; simp; ring
@[simp] lemma norm_intCast (n : ℤ) : (n : EisensteinInt).norm = n * n := by
  unfold EisensteinInt.norm; simp; ring
@[simp] lemma norm_natCast (n : ℕ) : (n : EisensteinInt).norm = (n : ℤ) * n := by
  unfold EisensteinInt.norm; simp; ring

lemma norm_mul (z w : EisensteinInt) : (z * w).norm = z.norm * w.norm := by
  unfold EisensteinInt.norm; simp; ring

lemma norm_pow (z : EisensteinInt) (k : ℕ) : (z ^ k).norm = z.norm ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, norm_mul, ih]

lemma mul_conj (z : EisensteinInt) : z * z.conj = (z.norm : EisensteinInt) := by
  unfold EisensteinInt.norm
  refine EisensteinInt.ext ?_ ?_ <;> (simp [pow_two]; ring)

lemma norm_eq_zero {z : EisensteinInt} : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h4 := four_mul_norm z
    rw [h, mul_zero] at h4
    have hb2 : z.b ^ 2 = 0 := by nlinarith [sq_nonneg (2 * z.a - z.b), sq_nonneg z.b]
    have hb : z.b = 0 := sq_eq_zero_iff.mp hb2
    have ha2 : (2 * z.a - 0) ^ 2 = 0 := by rw [hb] at h4; linarith
    have ha : z.a = 0 := by
      have := sq_eq_zero_iff.mp ha2
      omega
    exact EisensteinInt.ext ha hb
  · rintro rfl; exact norm_zero

lemma norm_pos {z : EisensteinInt} (hz : z ≠ 0) : 0 < z.norm :=
  lt_of_le_of_ne (norm_nonneg z) (fun h ↦ hz (norm_eq_zero.mp h.symm))

instance : Nontrivial EisensteinInt := ⟨⟨0, 1, fun h ↦ by simpa using congrArg EisensteinInt.a h⟩⟩

instance : NoZeroDivisors EisensteinInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {z w} h := by
    have hn : z.norm * w.norm = 0 := by rw [← norm_mul, h, norm_zero]
    rcases mul_eq_zero.mp hn with h1 | h1
    · exact Or.inl (norm_eq_zero.mp h1)
    · exact Or.inr (norm_eq_zero.mp h1)

instance : IsDomain EisensteinInt := NoZeroDivisors.to_isDomain EisensteinInt

lemma intCast_dvd_intCast {m n : ℤ} : ((m : EisensteinInt) ∣ (n : EisensteinInt)) ↔ m ∣ n := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c.a, by simpa using congrArg EisensteinInt.a hc⟩
  · rintro ⟨c, rfl⟩
    exact ⟨(c : EisensteinInt), by refine EisensteinInt.ext ?_ ?_ <;> simp⟩

lemma intCast_dvd (m : ℤ) (z : EisensteinInt) :
    (m : EisensteinInt) ∣ z ↔ m ∣ z.a ∧ m ∣ z.b := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c.a, by simp⟩, ⟨c.b, by simp⟩⟩
  · rintro ⟨⟨ca, ha⟩, ⟨cb, hb⟩⟩
    exact ⟨⟨ca, cb⟩, by refine EisensteinInt.ext ?_ ?_ <;> simp [ha, hb]⟩

/-- Nearest-integer Euclidean division on `EisensteinInt`. -/
def ediv (x y : EisensteinInt) : EisensteinInt :=
  if y = 0 then 0
  else
    let N := y.norm
    let z := x * y.conj
    ⟨(2 * z.a + N) / (2 * N), (2 * z.b + N) / (2 * N)⟩

def emod (x y : EisensteinInt) : EisensteinInt := x - y * ediv x y

lemma emod_norm_lt (x : EisensteinInt) {y : EisensteinInt} (hy : y ≠ 0) :
    (emod x y).norm < y.norm := by
  have hN : 0 < y.norm := norm_pos hy
  have h2N : 0 < 2 * y.norm := by linarith
  set N := y.norm
  set z := x * y.conj
  set qa := (2 * z.a + N) / (2 * N)
  set qb := (2 * z.b + N) / (2 * N)
  have hdiv : ediv x y = ⟨qa, qb⟩ := by simp [ediv, hy, N, z, qa, qb]
  have hrem_eq : emod x y * y.conj = ⟨z.a - N * qa, z.b - N * qb⟩ := by
    calc emod x y * y.conj
        = x * y.conj - (y * y.conj) * ediv x y := by unfold emod; ring
      _ = z - (N : EisensteinInt) * ⟨qa, qb⟩ := by rw [mul_conj, hdiv]
      _ = ⟨z.a - N * qa, z.b - N * qb⟩ := by refine EisensteinInt.ext ?_ ?_ <;> simp
  set u := 2 * (z.a - N * qa)
  set v := 2 * (z.b - N * qb)
  have hu_eq : u = (2 * z.a + N) % (2 * N) - N := by
    have h1 := Int.emod_add_mul_ediv (2 * z.a + N) (2 * N)
    change (2 * z.a + N) % (2 * N) + 2 * N * qa = 2 * z.a + N at h1
    dsimp [u]
    linarith
  have hv_eq : v = (2 * z.b + N) % (2 * N) - N := by
    have h1 := Int.emod_add_mul_ediv (2 * z.b + N) (2 * N)
    change (2 * z.b + N) % (2 * N) + 2 * N * qb = 2 * z.b + N at h1
    dsimp [v]
    linarith
  have hu_lo : -N ≤ u := by
    rw [hu_eq]; linarith [Int.emod_nonneg (2 * z.a + N) h2N.ne']
  have hu_hi : u < N := by
    rw [hu_eq]; linarith [Int.emod_lt_of_pos (2 * z.a + N) h2N]
  have hv_lo : -N ≤ v := by
    rw [hv_eq]; linarith [Int.emod_nonneg (2 * z.b + N) h2N.ne']
  have hv_hi : v < N := by
    rw [hv_eq]; linarith [Int.emod_lt_of_pos (2 * z.b + N) h2N]
  have hu2 : u ^ 2 ≤ N ^ 2 := by nlinarith
  have hv2 : v ^ 2 ≤ N ^ 2 := by nlinarith
  have hquad : u ^ 2 - u * v + v ^ 2 ≤ 3 * N ^ 2 := by
    have : 0 ≤ 3 * (N ^ 2 - u ^ 2) + 3 * (N ^ 2 - v ^ 2) + (u + v) ^ 2 := by positivity
    linarith
  have hlt4 : 4 * ((emod x y).norm * N) < 4 * (N * N) := by
    have hnorm_prod : (emod x y).norm * N = (z.a - N * qa) ^ 2 -
        (z.a - N * qa) * (z.b - N * qb) + (z.b - N * qb) ^ 2 := by
      have h1 := congrArg EisensteinInt.norm hrem_eq
      rw [norm_mul, norm_conj] at h1
      simpa [norm, N] using h1
    have h4 : 4 * ((emod x y).norm * N) = u ^ 2 - u * v + v ^ 2 := by
      rw [hnorm_prod]; dsimp [u, v]; ring
    rw [h4]
    nlinarith
  nlinarith

instance : EuclideanDomain EisensteinInt where
  quotient := ediv
  quotient_zero _ := by simp [ediv]
  remainder := emod
  quotient_mul_add_remainder_eq x y := by unfold emod; ring
  r x y := x.norm.natAbs < y.norm.natAbs
  r_wellFounded := InvImage.wf (fun z : EisensteinInt ↦ z.norm.natAbs) wellFounded_lt
  remainder_lt x {y} hy := by
    have hlt := emod_norm_lt x hy
    exact (Int.ofNat_lt).mp (by
      rw [Int.natAbs_of_nonneg (norm_nonneg _), Int.natAbs_of_nonneg (norm_nonneg _)]
      exact hlt)
  mul_left_not_lt a {b} hb := by
    rw [not_lt]
    have hb1 : 1 ≤ b.norm := norm_pos hb
    have hle : a.norm ≤ (a * b).norm := by
      rw [norm_mul]
      exact le_mul_of_one_le_right (norm_nonneg a) hb1
    exact (Int.ofNat_le).mp (by
      rw [Int.natAbs_of_nonneg (norm_nonneg _), Int.natAbs_of_nonneg (norm_nonneg _)]
      exact hle)

lemma norm_eq_one_iff_isUnit (u : EisensteinInt) : u.norm = 1 ↔ IsUnit u := by
  constructor
  · intro h
    refine IsUnit.of_mul_eq_one u.conj ?_
    rw [mul_conj, h, Int.cast_one]
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    change u.norm = 1
    have hn : u.norm * v.norm = 1 := by rw [← norm_mul, huv, norm_one]
    have hv1 : 1 ≤ v.norm := by
      by_contra hv0
      have h0 : v.norm = 0 := by linarith [norm_nonneg v]
      rw [h0, mul_zero] at hn
      omega
    nlinarith [norm_nonneg u]

/-- The 6 units of `ℤ[ω]`: `±1, ±ω, ±(1 + ω)`. -/
lemma unit_cases {u : EisensteinInt} (hu : IsUnit u) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨1, 1⟩ ∨ u = ⟨-1, -1⟩ := by
  have h := (norm_eq_one_iff_isUnit u).mpr hu
  have h4 := four_mul_norm u
  have h4' := four_mul_norm' u
  rw [h] at h4 h4'
  obtain ⟨a, b⟩ := u
  simp only at h4 h4'
  have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * b - a)]
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
    have : -1 ≤ b ∧ b ≤ 1 := abs_le_of_sq_le_sq' (by linarith) (by norm_num)
    omega
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by
    have : -1 ≤ a ∧ a ≤ 1 := abs_le_of_sq_le_sq' (by linarith) (by norm_num)
    omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact Or.inr (Or.inl rfl)
  · exact absurd h4 (by norm_num)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact absurd h4 (by norm_num)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd h4 (by norm_num)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

end EisensteinInt

/- ### 2. Primary Index Set `eisSet` and Arithmetic Function `c27` -/

open EisensteinInt

lemma eis_mod_mul {a b c d : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0)
    (hc : c % 3 = 1) (hd : d % 3 = 0) :
    (a * c - b * d) % 3 = 1 ∧ (a * d + b * c - b * d) % 3 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ k, c = 3 * k + 1 := ⟨c / 3, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ k, d = 3 * k := ⟨d / 3, by omega⟩
  have e1 : (3 * a' + 1) * (3 * c' + 1) - (3 * b') * (3 * d') =
      3 * (3 * a' * c' + a' + c' - 3 * b' * d') + 1 := by ring
  have e2 : (3 * a' + 1) * (3 * d') + (3 * b') * (3 * c' + 1) - (3 * b') * (3 * d') =
      3 * (3 * a' * d' + d' + 3 * b' * c' + b' - 3 * b' * d') := by ring
  rw [e1, e2]
  constructor <;> omega

lemma eis_mod_cancel {a b c d : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0)
    (h1 : (a * c - b * d) % 3 = 1) (h2 : (a * d + b * c - b * d) % 3 = 0) :
    c % 3 = 1 ∧ d % 3 = 0 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
  have e2 : (3 * a' + 1) * d + (3 * b') * c - (3 * b') * d =
      3 * (a' * d + b' * c - b' * d) + d := by ring
  rw [e2] at h2
  have hd : d % 3 = 0 := by omega
  obtain ⟨d', rfl⟩ : ∃ k, d = 3 * k := ⟨d / 3, by omega⟩
  have e1 : (3 * a' + 1) * c - (3 * b') * (3 * d') = 3 * (a' * c - 3 * b' * d') + c := by ring
  rw [e1] at h1
  exact ⟨by omega, hd⟩

lemma eis_mod_norm {a b : ℤ} (ha : a % 3 = 1) (hb : b % 3 = 0) :
    (a ^ 2 - a * b + b ^ 2) % 3 = 1 := by
  obtain ⟨a', rfl⟩ : ∃ k, a = 3 * k + 1 := ⟨a / 3, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ k, b = 3 * k := ⟨b / 3, by omega⟩
  have e : (3 * a' + 1) ^ 2 - (3 * a' + 1) * (3 * b') + (3 * b') ^ 2 =
      3 * (3 * a' ^ 2 + 2 * a' - 3 * a' * b' - b' + 3 * b' ^ 2) + 1 := by ring
  rw [e]
  omega

/-- Primary Eisenstein integers of norm `n`: `a ≡ 1 (mod 3)` and `b ≡ 0 (mod 3)`. -/
noncomputable def eisSet (n : ℕ) : Finset EisensteinInt :=
  (((Finset.Icc (-2 * (n : ℤ)) (2 * (n : ℤ))) ×ˢ
    (Finset.Icc (-2 * (n : ℤ)) (2 * (n : ℤ)))).filter
    (fun v : ℤ × ℤ ↦ v.1 ^ 2 - v.1 * v.2 + v.2 ^ 2 = n ∧ v.1 % 3 = 1 ∧ v.2 % 3 = 0)).image
    (fun v : ℤ × ℤ ↦ (⟨v.1, v.2⟩ : EisensteinInt))

lemma eis_mem_set {n : ℕ} {α : EisensteinInt} :
    α ∈ eisSet n ↔ α.norm = n ∧ α.a % 3 = 1 ∧ α.b % 3 = 0 := by
  unfold eisSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, h1, h2, h3⟩, rfl⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    have hn_le : (n : ℤ) ≤ (n : ℤ) ^ 2 := Int.le_self_sq (n : ℤ)
    have h4 := four_mul_norm α
    have h4' := four_mul_norm' α
    rw [h1] at h4 h4'
    have ha_sq : α.a ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by nlinarith [sq_nonneg (2 * α.b - α.a)]
    have hb_sq : α.b ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by nlinarith [sq_nonneg (2 * α.a - α.b)]
    have ha_bd := abs_le_of_sq_le_sq' ha_sq (by positivity)
    have hb_bd := abs_le_of_sq_le_sq' hb_sq (by positivity)
    exact ⟨α.a, α.b, ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, h1, h2, h3⟩, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/375c4e5139df5cd359360ac2f69d3700b87b3464/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H1.lean#L2637-L2647 (via LTS Wiki)
lemma eis_eq_of_associated {α β : EisensteinInt} (h : Associated α β)
    (ha1 : α.a % 3 = 1) (ha2 : α.b % 3 = 0) (hb1 : β.a % 3 = 1) (hb2 : β.b % 3 = 0) :
    α = β := by
  obtain ⟨u, rfl⟩ := h
  rcases unit_cases u.isUnit with hu | hu | hu | hu | hu | hu
  · rw [hu]; refine EisensteinInt.ext ?_ ?_ <;> simp
  · exfalso; rw [hu] at hb1; simp at hb1; omega
  · exfalso; rw [hu] at hb2; simp at hb2; omega
  · exfalso; rw [hu] at hb2; simp at hb2; omega
  · exfalso; rw [hu] at hb2; simp at hb2; omega
  · exfalso; rw [hu] at hb2; simp at hb2; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/375c4e5139df5cd359360ac2f69d3700b87b3464/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H1.lean#L2832-L2882 (via LTS Wiki)
lemma eis_norm_ne_of_mod_three_eq_two {p : ℕ} (h2 : p % 3 = 2) (z : EisensteinInt) :
    z.norm ≠ p := by
  intro hn
  have hmod : (z.a ^ 2 - z.a * z.b + z.b ^ 2) % 3 = 2 := by
    change z.norm % 3 = 2
    rw [hn]
    omega
  have ha : z.a % 3 = 0 ∨ z.a % 3 = 1 ∨ z.a % 3 = 2 := by omega
  have hb : z.b % 3 = 0 ∨ z.b % 3 = 1 ∨ z.b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  all_goals
    obtain ⟨ka, hka⟩ : ∃ k, z.a = 3 * k + z.a % 3 := ⟨z.a / 3, by omega⟩
    obtain ⟨kb, hkb⟩ : ∃ k, z.b = 3 * k + z.b % 3 := ⟨z.b / 3, by omega⟩
    rw [hka, hkb, ha, hb] at hmod
    ring_nf at hmod
    omega

lemma eis_prime_natCast_of_mod_three_eq_two {p : ℕ} (hp : p.Prime) (h2 : p % 3 = 2) :
    Prime (p : EisensteinInt) := by
  apply Irreducible.prime
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := (norm_eq_one_iff_isUnit (p : EisensteinInt)).mpr hu
    rw [norm_natCast] at h1
    have hp2 := hp.two_le
    nlinarith
  · intro u v huv
    have hn : u.norm * v.norm = (p : ℤ) ^ 2 := by
      have h1 := congrArg EisensteinInt.norm huv
      rw [norm_natCast, norm_mul] at h1
      linarith
    have hn_nat : u.norm.natAbs * v.norm.natAbs = p ^ 2 := by
      have h1 := congrArg Int.natAbs hn
      rwa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
    obtain ⟨k, hk, hku⟩ := (Nat.dvd_prime_pow hp).mp ⟨v.norm.natAbs, hn_nat.symm⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · left
      rw [pow_zero] at hku
      exact (norm_eq_one_iff_isUnit u).mp (by
        have := norm_nonneg u; omega)
    · exfalso
      rw [pow_one] at hku
      have hu_norm : u.norm = p := by have := norm_nonneg u; omega
      exact eis_norm_ne_of_mod_three_eq_two h2 u hu_norm
    · right
      rw [hku] at hn_nat
      have hv1 : v.norm.natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by rw [hn_nat, mul_one])
      exact (norm_eq_one_iff_isUnit v).mp (by have := norm_nonneg v; omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/375c4e5139df5cd359360ac2f69d3700b87b3464/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H1.lean#L2940-L2959 (via LTS Wiki)
lemma eis_prime_of_norm {p : ℕ} (hp : p.Prime) {w : EisensteinInt} (h : w.norm = p) :
    Prime w := by
  apply Irreducible.prime
  rw [irreducible_iff]
  refine ⟨?_, ?_⟩
  · intro hu
    have h1 := (norm_eq_one_iff_isUnit w).mpr hu
    rw [h] at h1
    exact hp.ne_one (by exact_mod_cast h1)
  · intro u v huv
    have hn : u.norm * v.norm = p := by rw [← norm_mul, ← huv, h]
    have hn' : u.norm.natAbs * v.norm.natAbs = p := by
      rw [← Int.natAbs_mul, hn, Int.natAbs_natCast]
    rcases hp.eq_one_or_self_of_dvd _ ⟨v.norm.natAbs, hn'.symm⟩ with h1 | h1
    · exact Or.inl ((norm_eq_one_iff_isUnit u).mp (by have := norm_nonneg u; omega))
    · right
      rw [h1] at hn'
      have hv1 : v.norm.natAbs = 1 :=
        Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hn', mul_one])
      exact (norm_eq_one_iff_isUnit v).mp (by have := norm_nonneg v; omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/375c4e5139df5cd359360ac2f69d3700b87b3464/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H1.lean#L3067-L3719 (via LTS Wiki)
/- ### 3. Cubic Jacobi Sum `J(χ₃, χ₃)` over `ZMod p` for `p ≡ 1 (mod 3)` -/

/-- General 3-cycle divisibility lemma: if `σ` is a fixed-point-free involution-free cube-root
permutation (`σ³ = id`, `σ x ≠ x`) on a finite set `A`, and `f (σ x) = f x`, then `3 ∣ ∑ x ∈ A, f x`. -/
lemma three_dvd_sum_of_order_three {α : Type*} [DecidableEq α] (σ : α → α) (f : α → EisensteinInt)
    (A : Finset α)
    (hmem : ∀ x ∈ A, σ x ∈ A)
    (h3 : ∀ x ∈ A, σ (σ (σ x)) = x)
    (hfp : ∀ x ∈ A, σ x ≠ x)
    (hinv : ∀ x ∈ A, f (σ x) = f x) :
    (3 : EisensteinInt) ∣ ∑ x ∈ A, f x := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · set y := σ x
      set z := σ y
      have hyA : y ∈ A := hmem x hx
      have hzA : z ∈ A := hmem y hyA
      have hzx : σ z = x := h3 x hx
      have hxy : x ≠ y := (hfp x hx).symm
      have hyz : y ≠ z := (hfp y hyA).symm
      have hxz : x ≠ z := by
        intro h
        apply hfp x hx
        calc σ x = σ z := by rw [← h]
          _ = x := hzx
      let B : Finset α := {x, y, z}
      have hBsub : B ⊆ A := by
        intro t ht
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      let A' : Finset α := A \ B
      have hcardlt : A'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hBsub ⟨x, Finset.mem_insert_self _ _⟩)
      have hmem' : ∀ t ∈ A', σ t ∈ A' := by
        intro t ht
        rw [Finset.mem_sdiff] at ht ⊢
        refine ⟨hmem t ht.1, fun hσt ↦ ht.2 ?_⟩
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hσt ⊢
        rcases hσt with h1 | h1 | h1
        · right; right
          calc t = σ (σ (σ t)) := (h3 t ht.1).symm
            _ = σ (σ x) := by rw [h1]
            _ = z := rfl
        · left
          calc t = σ (σ (σ t)) := (h3 t ht.1).symm
            _ = σ (σ y) := by rw [h1]
            _ = x := hzx
        · right; left
          calc t = σ (σ (σ t)) := (h3 t ht.1).symm
            _ = σ (σ z) := by rw [h1]
            _ = y := by rw [hzx]
      have hdvd' := ih A'.card hcardlt A'
        hmem'
        (fun t ht ↦ h3 t (Finset.sdiff_subset ht))
        (fun t ht ↦ hfp t (Finset.sdiff_subset ht))
        (fun t ht ↦ hinv t (Finset.sdiff_subset ht))
        rfl
      have hsplit : ∑ t ∈ A, f t = ∑ t ∈ A', f t + ∑ t ∈ B, f t := by
        rw [← Finset.sum_sdiff hBsub]
      have hBsum : ∑ t ∈ B, f t = (3 : EisensteinInt) * f x := by
        have hnot1 : x ∉ ({y, z} : Finset α) := by simp [hxy, hxz]
        have hnot2 : y ∉ ({z} : Finset α) := by simp [hyz]
        dsimp [B]
        rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
        have fy : f y = f x := hinv x hx
        have fz : f z = f x := (hinv y hyA).trans fy
        rw [fy, fz]
        refine EisensteinInt.ext ?_ ?_ <;> (simp; ring)
      rw [hsplit, hBsum]
      exact dvd_add hdvd' (dvd_mul_right _ _)

section CubicField

variable {p : ℕ} [Fact p.Prime]

/-- Existence of a primitive cube root of unity `ζ ∈ ZMod p` when `p ≡ 1 (mod 3)`. -/
lemma exists_zeta3 (h1 : p % 3 = 1) : ∃ ζ : ZMod p, ζ ≠ 1 ∧ ζ ^ 2 + ζ + 1 = 0 := by
  have hp : p.Prime := Fact.out
  have hp1 : 3 ∣ p - 1 := by omega
  obtain ⟨m, hm⟩ := hp1
  have hm_pos : 0 < m := by
    have hp2 := hp.two_le
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hzp : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := fun x ↦ by
    obtain ⟨k, rfl⟩ := hg x
    exact ⟨(k : ℤ), zpow_natCast g k⟩
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hzp, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  let ζu : (ZMod p)ˣ := g ^ m
  have hζ3 : ζu ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, ← hm, ← hord, pow_orderOf_eq_one]
  have hζ1 : ζu ≠ 1 := by
    intro h1'
    have hdvd : orderOf g ∣ m := orderOf_dvd_iff_pow_eq_one.mpr h1'
    rw [hord, hm] at hdvd
    have hle := Nat.le_of_dvd hm_pos hdvd
    omega
  refine ⟨(ζu : ZMod p), fun h ↦ hζ1 (Units.ext h), ?_⟩
  have h3Z : ((ζu : ZMod p)) ^ 3 - 1 = 0 := by
    have := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hζ3
    simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mpr this
  have hfac : ((ζu : ZMod p) - 1) * ((ζu : ZMod p) ^ 2 + (ζu : ZMod p) + 1) = 0 := by
    linear_combination h3Z
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr fun h ↦ hζ1 (Units.ext h))

/-- Explicit cubic multiplicative character `chi3F p ζ : ZMod p → EisensteinInt`. -/
def chi3F (p : ℕ) (ζ : ZMod p) (u : ZMod p) : EisensteinInt :=
  if u = 0 then 0
  else if u ^ ((p - 1) / 3) = 1 then ⟨1, 0⟩
  else if u ^ ((p - 1) / 3) = ζ then ⟨0, 1⟩
  else ⟨-1, -1⟩

lemma zeta3_props {ζ : ZMod p} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ζ ^ 3 = 1 ∧ ζ ≠ 0 ∧ (2 * ζ + 1) ^ 2 = -3 := by
  refine ⟨by linear_combination (ζ - 1) * hζ, ?_, by linear_combination 4 * hζ⟩
  rintro rfl
  simp at hζ

lemma pow_third_cases (h1 : p % 3 = 1) {ζ : ZMod p} (hζ : ζ ^ 2 + ζ + 1 = 0)
    {u : ZMod p} (hu : u ≠ 0) :
    u ^ ((p - 1) / 3) = 1 ∨ u ^ ((p - 1) / 3) = ζ ∨ u ^ ((p - 1) / 3) = ζ ^ 2 := by
  have hm : 3 * ((p - 1) / 3) = p - 1 := by omega
  have hζ3 := (zeta3_props hζ).1
  set w := u ^ ((p - 1) / 3)
  have hw3 : w ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, hm]
    exact ZMod.pow_card_sub_one_eq_one hu
  have hfac : (w - 1) * (w - ζ) * (w - ζ ^ 2) = 0 := by
    linear_combination hw3 - w ^ 2 * hζ + w * (hζ + hζ3) - hζ3
  rcases mul_eq_zero.mp hfac with h12 | h3'
  · rcases mul_eq_zero.mp h12 with h1' | h2'
    · exact Or.inl (sub_eq_zero.mp h1')
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2'))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3'))

lemma zeta3_distinct {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ζ ^ 2 ≠ 1 ∧ ζ ^ 2 ≠ ζ := by
  have hζ0 := (zeta3_props hζ).2.1
  have hζ3 := (zeta3_props hζ).1
  refine ⟨fun h ↦ hζ1 ?_, fun h ↦ hζ1 ?_⟩
  · calc ζ = ζ ^ 4 := by rw [pow_succ, hζ3, one_mul]
      _ = (ζ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [h, one_pow]
  · exact mul_left_cancel₀ hζ0 (by rw [mul_one, ← sq, h])

lemma chi3F_zero (ζ : ZMod p) : chi3F p ζ 0 = 0 := by simp [chi3F]
lemma chi3F_one (ζ : ZMod p) : chi3F p ζ 1 = 1 := by simp [chi3F]; rfl

lemma chi3F_zeta (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ u : ZMod p, chi3F p ζ u = ⟨0, 1⟩ := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hzp : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := fun x ↦ by
    obtain ⟨k, rfl⟩ := hg x
    exact ⟨(k : ℤ), zpow_natCast g k⟩
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hzp, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  set m := (p - 1) / 3
  have hm : 3 * m = p - 1 := by omega
  have hm_pos : 0 < m := by have := hp.two_le; omega
  let w0 : ZMod p := ((g ^ m : (ZMod p)ˣ) : ZMod p)
  have hw0_1 : w0 ≠ 1 := by
    intro h
    have hdvd : orderOf g ∣ m := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext h)
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd hm_pos hdvd
    omega
  have hw0_m : ((g : ZMod p)) ^ m = w0 := by simp [w0, Units.val_pow_eq_pow_val]
  have hg0 : (g : ZMod p) ≠ 0 := Units.ne_zero g
  rcases pow_third_cases h1 hζ hg0 with hc | hc | hc
  · exact absurd (hw0_m.symm.trans hc) hw0_1
  · refine ⟨(g : ZMod p), ?_⟩
    unfold chi3F
    rw [if_neg hg0, if_neg (hc ▸ hζ1), if_pos hc]
  · refine ⟨((g : ZMod p)) ^ 2, ?_⟩
    have hg2 : ((g : ZMod p)) ^ 2 ≠ 0 := pow_ne_zero 2 hg0
    have hgm2 : (((g : ZMod p)) ^ 2) ^ m = ζ := by
      calc (((g : ZMod p)) ^ 2) ^ m = (((g : ZMod p)) ^ m) ^ 2 := by ring
        _ = (ζ ^ 2) ^ 2 := by rw [hc]
        _ = ζ ^ 3 * ζ := by ring
        _ = ζ := by rw [(zeta3_props hζ).1, one_mul]
    unfold chi3F
    rw [if_neg hg2, if_neg (hgm2 ▸ hζ1), if_pos hgm2]

lemma chi3F_mul (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (u v : ZMod p) : chi3F p ζ (u * v) = chi3F p ζ u * chi3F p ζ v := by
  by_cases hu : u = 0
  · subst hu; simp [chi3F]
  by_cases hv : v = 0
  · subst hv; simp [chi3F]
  have huv : u * v ≠ 0 := mul_ne_zero hu hv
  obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
  have hζ3 := (zeta3_props hζ).1
  set m := (p - 1) / 3
  have hmul_pow : (u * v) ^ m = u ^ m * v ^ m := mul_pow u v m
  unfold chi3F
  change (if u * v = 0 then (0 : EisensteinInt) else if (u * v) ^ m = 1 then ⟨1, 0⟩ else if (u * v) ^ m = ζ then ⟨0, 1⟩ else ⟨-1, -1⟩) =
    (if u = 0 then (0 : EisensteinInt) else if u ^ m = 1 then ⟨1, 0⟩ else if u ^ m = ζ then ⟨0, 1⟩ else ⟨-1, -1⟩) *
    (if v = 0 then (0 : EisensteinInt) else if v ^ m = 1 then ⟨1, 0⟩ else if v ^ m = ζ then ⟨0, 1⟩ else ⟨-1, -1⟩)
  rw [if_neg hu, if_neg hv, if_neg huv, hmul_pow]
  rcases pow_third_cases h1 hζ hu with cu | cu | cu <;>
    rcases pow_third_cases h1 hζ hv with cv | cv | cv
  · rw [cu, cv, mul_one, if_pos rfl]; decide
  · rw [cu, cv, one_mul, if_neg hζ1, if_pos rfl, if_pos rfl]; decide
  · rw [cu, cv, one_mul, if_pos rfl, if_neg hd1, if_neg hd2]; decide
  · rw [cu, cv, mul_one, if_neg hζ1, if_pos rfl, if_pos rfl]; decide
  · have e : ζ * ζ = ζ ^ 2 := by ring
    rw [cu, cv, e, if_neg hζ1, if_pos rfl, if_neg hd1, if_neg hd2]; decide
  · have e : ζ * ζ ^ 2 = 1 := by rw [← pow_succ', hζ3]
    rw [cu, cv, e, if_neg hζ1, if_pos rfl, if_neg hd1, if_neg hd2, if_pos rfl]; decide
  · rw [cu, cv, mul_one, if_neg hd1, if_neg hd2, if_pos rfl]; decide
  · have e : ζ ^ 2 * ζ = 1 := by rw [← pow_succ, hζ3]
    rw [cu, cv, e, if_neg hd1, if_neg hd2, if_neg hζ1, if_pos rfl, if_pos rfl]; decide
  · have e : ζ ^ 2 * ζ ^ 2 = ζ := by calc ζ ^ 2 * ζ ^ 2 = ζ ^ 3 * ζ := by ring
      _ = ζ := by rw [hζ3, one_mul]
    rw [cu, cv, e, if_neg hd1, if_neg hd2, if_neg hζ1, if_pos rfl]; decide

lemma chi3F_cube {ζ : ZMod p} (h1 : p % 3 = 1) {x : ZMod p} (hx : x ≠ 0) :
    chi3F p ζ (x ^ 3) = 1 := by
  have hm : 3 * ((p - 1) / 3) = p - 1 := by omega
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hpow : (x ^ 3) ^ ((p - 1) / 3) = 1 := by
    rw [← pow_mul, hm]
    exact ZMod.pow_card_sub_one_eq_one hx
  unfold chi3F
  rw [if_neg hx3, if_pos hpow]
  rfl

lemma chi3F_norm_eq_one {ζ : ZMod p} (h1 : p % 3 = 1) (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {u : ZMod p} (hu : u ≠ 0) : chi3F p ζ u * (chi3F p ζ u).conj = 1 := by
  obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
  unfold chi3F
  rw [if_neg hu]
  rcases pow_third_cases h1 hζ hu with cu | cu | cu
  · rw [cu, if_pos rfl]; decide
  · rw [cu, if_neg hζ1, if_pos rfl]; decide
  · rw [cu, if_neg hd1, if_neg hd2]; decide

lemma chi3F_conj_eq_inv (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {u : ZMod p} (hu : u ≠ 0) : (chi3F p ζ u).conj = chi3F p ζ u⁻¹ := by
  have hinv0 : u⁻¹ ≠ 0 := inv_ne_zero hu
  have hprod1 : chi3F p ζ u * chi3F p ζ u⁻¹ = 1 := by
    rw [← chi3F_mul h1 hζ1 hζ, mul_inv_cancel₀ hu, chi3F_one]
  have hprod2 := chi3F_norm_eq_one h1 hζ1 hζ hu
  have hne : chi3F p ζ u ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hprod2; exact zero_ne_one hprod2
  exact mul_left_cancel₀ hne (hprod2.trans hprod1.symm)

lemma sum_chi3F_eq_zero (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∑ u : ZMod p, chi3F p ζ u = 0 := by
  obtain ⟨u₀, hu₀⟩ := chi3F_zeta h1 hζ1 hζ
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, chi3F_zero] at hu₀; exact absurd hu₀ (by decide)
  have hshift : (⟨0, 1⟩ : EisensteinInt) * ∑ u : ZMod p, chi3F p ζ u =
      ∑ u : ZMod p, chi3F p ζ u := by
    calc (⟨0, 1⟩ : EisensteinInt) * ∑ u : ZMod p, chi3F p ζ u
        = ∑ u : ZMod p, chi3F p ζ (u₀ * u) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [chi3F_mul h1 hζ1 hζ, hu₀]
      _ = ∑ u : ZMod p, chi3F p ζ u :=
            Equiv.sum_comp (Equiv.mulLeft₀ u₀ hu₀_ne) (chi3F p ζ)
  have hdiff : ((⟨0, 1⟩ : EisensteinInt) - 1) * ∑ u : ZMod p, chi3F p ζ u = 0 := by
    linear_combination hshift
  exact (mul_eq_zero.mp hdiff).resolve_left (by decide)

/-- Number of cube roots in `ZMod p` via `1 + χ(z) + conj(χ(z))`. -/
lemma card_cube_roots_eq_chi3F (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (z : ZMod p) :
    (((Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = z)).card : ℤ) : EisensteinInt) =
      1 + chi3F p ζ z + (chi3F p ζ z).conj := by
  by_cases hz : z = 0
  · subst hz
    have hset : Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = 0) = {0} := by
      ext x; simp [pow_eq_zero_iff]
    rw [hset, Finset.card_singleton, chi3F_zero]
    simp
  · obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
    have hζ0 := (zeta3_props hζ).2.1
    have hζ3 := (zeta3_props hζ).1
    by_cases hcube : ∃ x₀ : ZMod p, x₀ ^ 3 = z
    · obtain ⟨x₀, hx₀⟩ := hcube
      have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hz (by rw [← hx₀, h0]; ring)
      have hchi : chi3F p ζ z = 1 := by rw [← hx₀]; exact chi3F_cube h1 hx₀0
      have hset : Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = z) =
          {x₀, ζ * x₀, ζ ^ 2 * x₀} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          have hq : (x * x₀⁻¹) ^ 3 = 1 := by
            rw [mul_pow, inv_pow, hx, hx₀, mul_inv_cancel₀ hz]
          have hfac : (x * x₀⁻¹ - 1) * (x * x₀⁻¹ - ζ) * (x * x₀⁻¹ - ζ ^ 2) = 0 := by
            linear_combination hq - (x * x₀⁻¹) ^ 2 * hζ + (x * x₀⁻¹) * (hζ + hζ3) - hζ3
          rcases mul_eq_zero.mp hfac with h12 | h3'
          · rcases mul_eq_zero.mp h12 with h1' | h2'
            · left; exact (mul_inv_eq_one₀ hx₀0).mp (sub_eq_zero.mp h1')
            · right; left
              have := sub_eq_zero.mp h2'
              calc x = (x * x₀⁻¹) * x₀ := by rw [mul_assoc, inv_mul_cancel₀ hx₀0, mul_one]
                _ = ζ * x₀ := by rw [this]
          · right; right
            have := sub_eq_zero.mp h3'
            calc x = (x * x₀⁻¹) * x₀ := by rw [mul_assoc, inv_mul_cancel₀ hx₀0, mul_one]
              _ = ζ ^ 2 * x₀ := by rw [this]
        · rintro (rfl | rfl | rfl)
          · exact hx₀
          · rw [mul_pow, hζ3, one_mul, hx₀]
          · calc (ζ ^ 2 * x₀) ^ 3 = (ζ ^ 3) ^ 2 * x₀ ^ 3 := by ring
              _ = z := by rw [hζ3, one_pow, one_mul, hx₀]
      have hne1 : x₀ ≠ ζ * x₀ := fun h ↦ hζ1 (mul_right_cancel₀ hx₀0 (by simpa using h.symm))
      have hne2 : x₀ ≠ ζ ^ 2 * x₀ := fun h ↦ hd1 (mul_right_cancel₀ hx₀0 (by simpa using h.symm))
      have hne3 : ζ * x₀ ≠ ζ ^ 2 * x₀ := fun h ↦ hd2 (mul_right_cancel₀ hx₀0 h).symm
      have hcard : ({x₀, ζ * x₀, ζ ^ 2 * x₀} : Finset (ZMod p)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
          Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
      rw [hset, hcard, hchi]
      refine EisensteinInt.ext ?_ ?_ <;> simp
    · have hpow_ne_one : z ^ ((p - 1) / 3) ≠ 1 := by
        intro h1'
        have hp : p.Prime := Fact.out
        obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
        have hzp : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g := fun x ↦ by
          obtain ⟨k, rfl⟩ := hg x
          exact ⟨(k : ℤ), zpow_natCast g k⟩
        have hord : orderOf g = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hzp, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient, Nat.totient_prime hp]
        obtain ⟨k, hk⟩ := hg (Units.mk0 z hz)
        have hgk : (g : ZMod p) ^ k = z := by
          have := congrArg (Units.val : (ZMod p)ˣ → ZMod p) hk
          simpa [Units.val_pow_eq_pow_val] using this
        have h1u : g ^ (k * ((p - 1) / 3)) = 1 := by
          apply Units.ext
          rw [Units.val_pow_eq_pow_val, pow_mul, hgk, h1', Units.val_one]
        have hdvd : orderOf g ∣ k * ((p - 1) / 3) := orderOf_dvd_iff_pow_eq_one.mpr h1u
        have hm : orderOf g = 3 * ((p - 1) / 3) := by rw [hord]; omega
        rw [hm] at hdvd
        have hm0 : (p - 1) / 3 ≠ 0 := by have := hp.two_le; omega
        have h3k : 3 ∣ k := (mul_dvd_mul_iff_right hm0).mp hdvd
        obtain ⟨r, rfl⟩ := h3k
        exact hcube ⟨(g : ZMod p) ^ r, by rw [← pow_mul, mul_comm, hgk]⟩
      have hset : Finset.univ.filter (fun x : ZMod p ↦ x ^ 3 = z) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        exact fun hx ↦ hcube ⟨x, hx⟩
      rw [hset, Finset.card_empty]
      unfold chi3F
      rw [if_neg hz, if_neg hpow_ne_one]
      rcases pow_third_cases h1 hζ hz with cz | cz | cz
      · exact absurd cz hpow_ne_one
      · rw [cz, if_pos rfl]; decide
      · rw [cz, if_neg hd2]; decide

/-- The cubic Jacobi sum `J = ∑ u : ZMod p, chi3F p ζ (u * (1 - u))`. -/
def jacobi3 (p : ℕ) [NeZero p] (ζ : ZMod p) : EisensteinInt :=
  ∑ u : ZMod p, chi3F p ζ (u * (1 - u))

/-- Norm identity `|J(χ₃, χ₃)|² = p` via the elementary double-sum convolution `S(c) = ∑ χ(u) χ(c - u)`. -/
lemma jacobi3_norm_eq_prime (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (jacobi3 p ζ).norm = p := by
  have hp : p.Prime := Fact.out
  have hp7 : 7 ≤ p := by
    have hp2 := hp.two_le
    by_contra! hlt
    have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · exact absurd hp (by decide)
    · omega
    · exact absurd hp (by decide)
  let S : ZMod p → EisensteinInt := fun c ↦ ∑ u : ZMod p, chi3F p ζ u * chi3F p ζ (c - u)
  have hS0 : S 0 = 0 := by
    dsimp [S]
    have hterm : ∀ u : ZMod p, chi3F p ζ u * chi3F p ζ (0 - u) = (chi3F p ζ u).conj := by
      intro u
      by_cases hu : u = 0
      · subst hu; simp [chi3F_zero]
      · have hneg1 : chi3F p ζ (-1) = 1 := by
          have e : (-1 : ZMod p) = (-1) ^ 3 := by ring
          rw [e]; exact chi3F_cube h1 (by
            intro h0
            have : (1 : ZMod p) = 0 := by linear_combination -h0
            exact one_ne_zero this)
        have heq : 0 - u = (-1) * u := by ring
        rw [heq, chi3F_mul h1 hζ1 hζ, hneg1, one_mul, chi3F_conj_eq_inv h1 hζ1 hζ hu]
        have hu3 : chi3F p ζ (u ^ 3) = 1 := chi3F_cube h1 hu
        calc chi3F p ζ u * chi3F p ζ u
            = chi3F p ζ (u * u) := (chi3F_mul h1 hζ1 hζ u u).symm
          _ = chi3F p ζ (u ^ 3 * u⁻¹) := congrArg (chi3F p ζ) (by field_simp)
          _ = chi3F p ζ u⁻¹ := by rw [chi3F_mul h1 hζ1 hζ, hu3, one_mul]
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← conj_sum, sum_chi3F_eq_zero h1 hζ1 hζ, conj_zero]
  have hSc : ∀ {c : ZMod p}, c ≠ 0 → S c = (chi3F p ζ c) ^ 2 * jacobi3 p ζ := by
    intro c hc
    dsimp [S, jacobi3]
    rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ c hc)
      (fun u ↦ chi3F p ζ u * chi3F p ζ (c - u))]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have e : c - (Equiv.mulLeft₀ c hc) w = c * (1 - w) := by simp [Equiv.mulLeft₀_apply]; ring
    simp only [Equiv.mulLeft₀_apply] at e ⊢
    rw [e, chi3F_mul h1 hζ1 hζ, chi3F_mul h1 hζ1 hζ, chi3F_mul h1 hζ1 hζ]
    ring
  have hWay1 : ∑ c : ZMod p, S c * (S c).conj =
      (((p : ℤ) - 1 : ℤ) : EisensteinInt) * (jacobi3 p ζ * (jacobi3 p ζ).conj) := by
    have hterm : ∀ c : ZMod p, S c * (S c).conj =
        (if c = 0 then (0 : EisensteinInt) else 1) * (jacobi3 p ζ * (jacobi3 p ζ).conj) := by
      intro c
      by_cases hc : c = 0
      · rw [hc, if_pos rfl, hS0, conj_zero, mul_zero, zero_mul]
      · rw [if_neg hc, one_mul, hSc hc, EisensteinInt.conj_mul, EisensteinInt.conj_pow]
        have hnorm1 := chi3F_norm_eq_one h1 hζ1 hζ hc
        calc (chi3F p ζ c ^ 2 * jacobi3 p ζ) * ((chi3F p ζ c).conj ^ 2 * (jacobi3 p ζ).conj)
            = (chi3F p ζ c * (chi3F p ζ c).conj) ^ 2 * (jacobi3 p ζ * (jacobi3 p ζ).conj) := by ring
          _ = jacobi3 p ζ * (jacobi3 p ζ).conj := by rw [hnorm1, one_pow, one_mul]
    rw [Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.sum_mul]
    congr 1
    have hsum_ind : ∑ c : ZMod p, (if c = 0 then (0 : EisensteinInt) else 1) =
        ∑ c : ZMod p, (1 - if c = 0 then (1 : EisensteinInt) else 0) := by
      refine Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
    rw [hsum_ind, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      Finset.sum_ite_eq', nsmul_eq_mul, mul_one]
    simp only [Finset.mem_univ, if_true]
    refine EisensteinInt.ext ?_ ?_ <;> simp
  have hInner : ∀ a : ZMod p, ∑ d : ZMod p, chi3F p ζ (d + a) * (chi3F p ζ d).conj =
      (if a = 0 then (p : EisensteinInt) else 0) - 1 := by
    intro a
    by_cases ha : a = 0
    · subst ha
      rw [if_pos rfl]
      have hterm : ∀ d : ZMod p, chi3F p ζ (d + 0) * (chi3F p ζ d).conj =
          1 - if d = 0 then (1 : EisensteinInt) else 0 := by
        intro d
        by_cases hd : d = 0
        · subst hd; simp [chi3F_zero]
        · rw [if_neg hd, add_zero, sub_zero, chi3F_norm_eq_one h1 hζ1 hζ hd]
      rw [Finset.sum_congr rfl fun d _ ↦ hterm d, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, ZMod.card, Finset.sum_ite_eq', nsmul_eq_mul, mul_one]
      simp only [Finset.mem_univ, if_true]
    · rw [if_neg ha, zero_sub]
      have hterm : ∀ d : ZMod p, chi3F p ζ (d + a) * (chi3F p ζ d).conj =
          chi3F p ζ (1 + a * d⁻¹) - if d = 0 then 1 else 0 := by
        intro d
        by_cases hd : d = 0
        · subst hd; simp [chi3F_zero, chi3F_one]
        · rw [if_neg hd, sub_zero, chi3F_conj_eq_inv h1 hζ1 hζ hd, ← chi3F_mul h1 hζ1 hζ]
          congr 1; field_simp
      have hbij : ∑ d : ZMod p, chi3F p ζ (1 + a * d⁻¹) = 0 := by
        rw [← sum_chi3F_eq_zero h1 hζ1 hζ]
        exact Equiv.sum_comp ((Equiv.inv (ZMod p)).trans
          ((Equiv.mulLeft₀ a ha).trans (Equiv.addLeft 1))) (chi3F p ζ)
      rw [Finset.sum_congr rfl fun d _ ↦ hterm d, Finset.sum_sub_distrib, hbij, zero_sub,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
  have hWay2 : ∑ c : ZMod p, S c * (S c).conj =
      (((p : ℤ) - 1 : ℤ) : EisensteinInt) * (p : EisensteinInt) := by
    have hexp : ∀ c : ZMod p, S c * (S c).conj =
        ∑ u : ZMod p, ∑ v : ZMod p,
          chi3F p ζ u * (chi3F p ζ v).conj *
            (chi3F p ζ (c - u) * (chi3F p ζ (c - v)).conj) := by
      intro c
      dsimp [S]
      rw [conj_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [EisensteinInt.conj_mul]; ring
    rw [Finset.sum_congr rfl fun c _ ↦ hexp c, Finset.sum_comm]
    have hswap : ∀ u : ZMod p,
        ∑ c : ZMod p, ∑ v : ZMod p, chi3F p ζ u * (chi3F p ζ v).conj *
            (chi3F p ζ (c - u) * (chi3F p ζ (c - v)).conj) =
        ∑ v : ZMod p, chi3F p ζ u * (chi3F p ζ v).conj *
            ((if v - u = 0 then (p : EisensteinInt) else 0) - 1) := by
      intro u
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← hInner (v - u), ← Equiv.sum_comp (Equiv.subRight v)
        (fun d ↦ chi3F p ζ (d + (v - u)) * (chi3F p ζ d).conj)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp [Equiv.subRight]
      have e1 : c - v + (v - u) = c - u := by ring
      rw [e1]
    rw [Finset.sum_congr rfl fun u _ ↦ hswap u]
    have hsplit : ∀ u : ZMod p,
        ∑ v : ZMod p, chi3F p ζ u * (chi3F p ζ v).conj *
            ((if v - u = 0 then (p : EisensteinInt) else 0) - 1) =
        chi3F p ζ u * (chi3F p ζ u).conj * (p : EisensteinInt) -
          chi3F p ζ u * (∑ v : ZMod p, chi3F p ζ v).conj := by
      intro u
      have hterm : ∀ v : ZMod p,
          chi3F p ζ u * (chi3F p ζ v).conj *
              ((if v - u = 0 then (p : EisensteinInt) else 0) - 1) =
          (if v = u then chi3F p ζ u * (chi3F p ζ u).conj * (p : EisensteinInt) else 0) -
            chi3F p ζ u * (chi3F p ζ v).conj := by
        intro v
        by_cases hvu : v = u
        · subst hvu; rw [sub_self, if_pos rfl, if_pos rfl]; ring
        · rw [if_neg (sub_ne_zero.mpr hvu), if_neg hvu]; ring
      rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        ← Finset.mul_sum, conj_sum]
      simp only [Finset.mem_univ, if_true]
    rw [Finset.sum_congr rfl fun u _ ↦ hsplit u, sum_chi3F_eq_zero h1 hζ1 hζ, conj_zero]
    simp only [mul_zero, sub_zero, ← Finset.sum_mul]
    congr 1
    have hterm2 : ∀ u : ZMod p, chi3F p ζ u * (chi3F p ζ u).conj =
        1 - if u = 0 then (1 : EisensteinInt) else 0 := by
      intro u
      by_cases hu : u = 0
      · subst hu; simp [chi3F_zero]
      · rw [if_neg hu, sub_zero, chi3F_norm_eq_one h1 hζ1 hζ hu]
    rw [Finset.sum_congr rfl fun u _ ↦ hterm2 u, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, Finset.sum_ite_eq', nsmul_eq_mul, mul_one]
    simp only [Finset.mem_univ, if_true]
    refine EisensteinInt.ext ?_ ?_ <;> simp
  have heq := hWay1.symm.trans hWay2
  have hp1_ne : (((p : ℤ) - 1 : ℤ) : EisensteinInt) ≠ 0 := by
    intro h0
    have := congrArg EisensteinInt.a h0
    simp at this
    omega
  have hJJ := mul_left_cancel₀ hp1_ne heq
  rw [mul_conj] at hJJ
  simpa using congrArg EisensteinInt.a hJJ

/-- `-J(χ₃, χ₃) ∈ eisSet p` via the 3-cycle `σ(u) = (1 - u)⁻¹` on `ZMod p \ {0, 1, -ζ, -ζ²}`. -/
lemma neg_jacobi3_mem_eisSet (h1 : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : -jacobi3 p ζ ∈ eisSet p := by
  have hp : p.Prime := Fact.out
  obtain ⟨hζ3, hζ0, _⟩ := zeta3_props hζ
  obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
  let u₁ : ZMod p := -ζ
  let u₂ : ZMod p := -(ζ ^ 2)
  have hu₁0 : u₁ ≠ 0 := neg_ne_zero.mpr hζ0
  have hu₂0 : u₂ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hζ0)
  have hu₁1 : u₁ ≠ 1 := by
    intro h
    have h1' : ζ + 1 = 0 := by dsimp [u₁] at h; linear_combination -h
    have h01 : (1 : ZMod p) = 0 := by linear_combination hζ - ζ * h1'
    exact one_ne_zero h01
  have hu₂1 : u₂ ≠ 1 := by
    intro h
    have h1' : ζ ^ 2 = -1 := by linear_combination -h
    have : ζ = 0 := by linear_combination hζ - h1'
    exact hζ0 this
  have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hd2 (neg_inj.mp h).symm
  let σ : ZMod p → ZMod p := fun u ↦ (1 - u)⁻¹
  have hσ_cube : ∀ {u : ZMod p}, u ≠ 0 → u ≠ 1 → σ (σ (σ u)) = u := by
    intro u hu0 hu1
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    have hσ2 : σ (σ u) = 1 - u⁻¹ := by
      dsimp [σ]
      apply inv_eq_of_mul_eq_one_right
      field_simp
      ring
    dsimp [σ] at hσ2 ⊢
    rw [hσ2]
    ring_nf
    exact inv_inv u
  have hσ_u₁ : σ u₁ = u₁ := by
    dsimp [σ, u₁]
    apply inv_eq_of_mul_eq_one_right
    linear_combination -hζ
  have hσ_u₂ : σ u₂ = u₂ := by
    dsimp [σ, u₂]
    apply inv_eq_of_mul_eq_one_right
    linear_combination -ζ * hζ3 - hζ
  have hσ_fp_iff : ∀ {u : ZMod p}, u ≠ 0 → u ≠ 1 → σ u = u → u = u₁ ∨ u = u₂ := by
    intro u _ hu1 hfp
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    have hmul : (1 - u) * u = 1 := by
      calc (1 - u) * u = (1 - u) * σ u := by rw [hfp]
        _ = 1 := mul_inv_cancel₀ h1u
    have hfac : (u - u₁) * (u - u₂) = 0 := by
      dsimp [u₁, u₂]
      linear_combination -hmul + u * hζ + hζ3
    rcases mul_eq_zero.mp hfac with h1' | h2'
    · exact Or.inl (sub_eq_zero.mp h1')
    · exact Or.inr (sub_eq_zero.mp h2')
  let A : Finset (ZMod p) :=
    Finset.univ.filter (fun u : ZMod p ↦ u ≠ 0 ∧ u ≠ 1 ∧ u ≠ u₁ ∧ u ≠ u₂)
  have hA_mem : ∀ u ∈ A, σ u ∈ A := by
    intro u hu
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨hu0, hu1, huu₁, huu₂⟩ := hu
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
    refine ⟨inv_ne_zero h1u, ?_, ?_, ?_⟩
    · intro h
      have : 1 - u = 1 := inv_eq_one.mp h
      exact hu0 (by linear_combination -this)
    · intro h
      apply huu₁
      calc u = σ (σ (σ u)) := (hσ_cube hu0 hu1).symm
        _ = σ (σ u₁) := by rw [h]
        _ = u₁ := by rw [hσ_u₁, hσ_u₁]
    · intro h
      apply huu₂
      calc u = σ (σ (σ u)) := (hσ_cube hu0 hu1).symm
        _ = σ (σ u₂) := by rw [h]
        _ = u₂ := by rw [hσ_u₂, hσ_u₂]
  have hA_inv : ∀ u ∈ A, chi3F p ζ (σ u * (1 - σ u)) = chi3F p ζ (u * (1 - u)) := by
    intro u hu
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu.2.1.symm
    have hrel : σ u * (1 - σ u) = (-(1 - u)⁻¹) ^ 3 * (u * (1 - u)) := by
      dsimp [σ]
      field_simp
      ring
    have hnz : -(1 - u)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h1u)
    rw [hrel, chi3F_mul h1 hζ1 hζ, chi3F_cube h1 hnz, one_mul]
  have h3dvd := three_dvd_sum_of_order_three σ (fun u ↦ chi3F p ζ (u * (1 - u))) A
    hA_mem
    (fun u hu ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hσ_cube hu.1 hu.2.1)
    (fun u hu hfp ↦ by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hσ_fp_iff hu.1 hu.2.1 hfp with rfl | rfl
      · exact hu.2.2.1 rfl
      · exact hu.2.2.2 rfl)
    hA_inv
  obtain ⟨K, hK⟩ := h3dvd
  let B : Finset (ZMod p) := {0, 1, u₁, u₂}
  have hcompl : A = Finset.univ \ B := by
    ext u
    simp [A, B, not_or]
  have hBsum : ∑ u ∈ B, chi3F p ζ (u * (1 - u)) = 2 := by
    have hn0 : (0 : ZMod p) ∉ ({1, u₁, u₂} : Finset (ZMod p)) :=
      by simp [zero_ne_one, hu₁0.symm, hu₂0.symm]
    have hn1 : (1 : ZMod p) ∉ ({u₁, u₂} : Finset (ZMod p)) :=
      by simp [hu₁1.symm, hu₂1.symm]
    have hn2 : u₁ ∉ ({u₂} : Finset (ZMod p)) := by simp [hu₁₂]
    dsimp [B]
    rw [Finset.sum_insert hn0, Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
    have val1 : u₁ * (1 - u₁) = 1 := by dsimp [u₁]; linear_combination -hζ
    have val2 : u₂ * (1 - u₂) = 1 := by dsimp [u₂]; linear_combination -ζ * hζ3 - hζ
    rw [zero_mul, sub_self, mul_zero, val1, val2, chi3F_zero, chi3F_one]
    refine EisensteinInt.ext ?_ ?_ <;> simp
  have hJ_eq : jacobi3 p ζ = 2 + (3 : EisensteinInt) * K := by
    unfold jacobi3
    rw [← Finset.sum_sdiff (Finset.subset_univ B), ← hcompl, hK, hBsum]
    ring
  rw [eis_mem_set]
  refine ⟨by rw [EisensteinInt.norm_neg]; exact jacobi3_norm_eq_prime h1 hζ1 hζ, ?_, ?_⟩
  · rw [hJ_eq]; simp; omega
  · rw [hJ_eq]; simp

end CubicField
end DirectWeakBSD_EisensteinArith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/375c4e5139df5cd359360ac2f69d3700b87b3464/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H1.lean#L4530-L5486 (via LTS Wiki)
namespace DirectWeakBSD_CubicRecip

open scoped BigOperators
open Polynomial
open DirectWeakBSD_EisensteinArith
open DirectWeakBSD_EisensteinArith.EisensteinInt

/- ### 1. Cube-Root-of-Unity Map `eisUnit3` (`k ↦ ω ^ (k % 3)`) -/

def eisUnit3 (k : ℤ) : EisensteinInt :=
  if k % 3 = 0 then ⟨1, 0⟩ else if k % 3 = 1 then ⟨0, 1⟩ else ⟨-1, -1⟩

lemma eisUnit3_congr {k l : ℤ} (h : k % 3 = l % 3) : eisUnit3 k = eisUnit3 l := by
  unfold eisUnit3
  rw [h]

@[simp] lemma eisUnit3_zero : eisUnit3 0 = 1 := rfl

lemma eisUnit3_cases (k : ℤ) :
    eisUnit3 k = ⟨1, 0⟩ ∨ eisUnit3 k = ⟨0, 1⟩ ∨ eisUnit3 k = ⟨-1, -1⟩ := by
  unfold eisUnit3
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma eisUnit3_add (k l : ℤ) : eisUnit3 (k + l) = eisUnit3 k * eisUnit3 l := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hl : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2 := by omega
  unfold eisUnit3
  rcases hk with hk | hk | hk <;> rcases hl with hl | hl | hl
  · rw [if_pos (by omega), if_pos hk, if_pos hl]; decide
  · rw [if_neg (by omega), if_pos (by omega), if_pos hk, if_neg (by omega), if_pos hl]; decide
  · rw [if_neg (by omega), if_neg (by omega), if_pos hk, if_neg (by omega), if_neg (by omega)]
    decide
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos hk, if_pos hl]; decide
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hk, if_neg (by omega),
      if_pos hl]
    decide
  · rw [if_pos (by omega), if_neg (by omega), if_pos hk, if_neg (by omega), if_neg (by omega)]
    decide
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hl]
    decide
  · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hl]
    decide
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    decide

lemma eisUnit3_neg (k : ℤ) : eisUnit3 (-k) = (eisUnit3 k).conj := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  unfold eisUnit3
  rcases hk with hk | hk | hk
  · rw [if_pos (by omega), if_pos hk]; decide
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hk]; decide
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]; decide

lemma eisUnit3_mul_conj (k : ℤ) : eisUnit3 k * (eisUnit3 k).conj = 1 := by
  rcases eisUnit3_cases k with h | h | h <;> rw [h] <;> decide

lemma eisUnit3_pow (k : ℤ) (n : ℕ) : eisUnit3 k ^ n = eisUnit3 (k * (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← eisUnit3_add]
    exact eisUnit3_congr (by push_cast; ring_nf)

/- ### 2. Ring Homomorphism `eisHom : EisensteinInt →+* F` and Root Lift `eisLift` -/

def eisHom {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) : EisensteinInt →+* F where
  toFun z := (z.a : F) + (z.b : F) * W
  map_one' := by simp
  map_mul' z w := by
    simp only [EisensteinInt.mul_a, EisensteinInt.mul_b, Int.cast_sub, Int.cast_add, Int.cast_mul]
    linear_combination -(z.b : F) * (w.b : F) * hW
  map_zero' := by simp
  map_add' z w := by
    simp only [EisensteinInt.add_a, EisensteinInt.add_b, Int.cast_add]
    ring

lemma eisHom_apply {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (z : EisensteinInt) :
    eisHom W hW z = (z.a : F) + (z.b : F) * W := rfl

lemma eisHom_conj {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (z : EisensteinInt) :
    eisHom W hW z.conj = (z.a : F) - (z.b : F) - (z.b : F) * W := by
  rw [eisHom_apply, conj_a, conj_b]
  push_cast
  ring

lemma eisHom_intCast {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (n : ℤ) :
    eisHom W hW (n : EisensteinInt) = (n : F) := by
  rw [eisHom_apply, intCast_a, intCast_b, Int.cast_zero, zero_mul, add_zero]

lemma eisHom_natCast {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (n : ℕ) :
    eisHom W hW (n : EisensteinInt) = (n : F) :=
  map_natCast (eisHom W hW) n

lemma eisHom_mul_conj {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0)
    (z : EisensteinInt) :
    eisHom W hW z * eisHom W hW z.conj = ((z.norm : ℤ) : F) := by
  rw [← map_mul, mul_conj, eisHom_intCast]

lemma eisHom_unit3 {F : Type*} [CommRing F] (W : F) (hW : W ^ 2 + W + 1 = 0) (k : ℤ) :
    eisHom W hW (eisUnit3 k) = W ^ ((k % 3).toNat) := by
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  unfold eisUnit3
  rcases hk with hk | hk | hk
  · rw [hk, if_pos rfl]
    simp [eisHom_apply]
  · rw [hk, if_neg (by decide), if_pos rfl]
    simp [eisHom_apply]
  · rw [hk, if_neg (by decide), if_neg (by decide)]
    change ((-1 : ℤ) : F) + ((-1 : ℤ) : F) * W = W ^ 2
    push_cast
    linear_combination -hW

def eisIsRoot {F : Type*} [Field F] (W : F) (t : F) : Prop :=
  t = 0 ∨ t = 1 ∨ t = W ∨ t = W ^ 2

lemma eis_W_pow_three {F : Type*} [CommRing F] {W : F} (hW : W ^ 2 + W + 1 = 0) :
    W ^ 3 = 1 := by
  linear_combination (W - 1) * hW

lemma eisIsRoot_zero {F : Type*} [Field F] (W : F) : eisIsRoot W 0 := Or.inl rfl

lemma eisIsRoot_of_pow_three {F : Type*} [Field F] {W : F} (hW : W ^ 2 + W + 1 = 0) {t : F}
    (ht : t ^ 3 = 1) : eisIsRoot W t := by
  have hW3 := eis_W_pow_three hW
  have h : (t - 1) * (t - W) * (t - W ^ 2) = 0 := by
    linear_combination ht - t ^ 2 * hW + t * (hW + hW3) - hW3
  rcases mul_eq_zero.mp h with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact Or.inr (Or.inl (sub_eq_zero.mp h1))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h2)))
  · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h3)))

lemma eisIsRoot_of {F : Type*} [Field F] {W : F} (hW : W ^ 2 + W + 1 = 0) {t : F}
    (ht : t = 0 ∨ t ^ 3 = 1) : eisIsRoot W t := by
  rcases ht with rfl | ht
  · exact eisIsRoot_zero W
  · exact eisIsRoot_of_pow_three hW ht

noncomputable def eisLift {F : Type*} [Field F] (W : F) (t : F) : EisensteinInt := by
  classical
  exact if t = 1 then ⟨1, 0⟩ else if t = W then ⟨0, 1⟩ else if t = W ^ 2 then ⟨-1, -1⟩ else 0

section Lift
variable {F : Type*} [Field F] {W : F}

lemma eis_W_ne_zero (hW : W ^ 2 + W + 1 = 0) : W ≠ 0 := by
  rintro rfl
  simp at hW

lemma eis_W_ne_one (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) : W ≠ 1 := by
  rintro rfl
  apply h3
  linear_combination hW

lemma eis_W_sq_ne_one (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) : W ^ 2 ≠ 1 := by
  intro h1
  apply h3
  linear_combination -(W - 2) * hW + (W - 1) * h1

lemma eis_W_sq_ne_W (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) : W ^ 2 ≠ W := by
  intro h
  exact eis_W_ne_one hW h3 (mul_left_cancel₀ (eis_W_ne_zero hW) (by rw [mul_one, ← sq, h]))

lemma eisLift_one : eisLift W 1 = 1 := by
  unfold eisLift
  rw [if_pos rfl]
  rfl

lemma eisLift_W (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) : eisLift W W = ⟨0, 1⟩ := by
  unfold eisLift
  rw [if_neg (eis_W_ne_one hW h3), if_pos rfl]

lemma eisLift_W_sq (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) :
    eisLift W (W ^ 2) = ⟨-1, -1⟩ := by
  unfold eisLift
  rw [if_neg (eis_W_sq_ne_one hW h3), if_neg (eis_W_sq_ne_W hW h3), if_pos rfl]

lemma eisLift_zero (hW : W ^ 2 + W + 1 = 0) : eisLift W 0 = 0 := by
  have hW0 := eis_W_ne_zero hW
  unfold eisLift
  rw [if_neg zero_ne_one, if_neg hW0.symm, if_neg (pow_ne_zero 2 hW0).symm]

lemma eisLift_mul (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) {s t : F}
    (hs : eisIsRoot W s) (ht : eisIsRoot W t) :
    eisLift W (s * t) = eisLift W s * eisLift W t := by
  have hW3 := eis_W_pow_three hW
  have eWW : W * W = W ^ 2 := (sq W).symm
  have eWW2 : W * W ^ 2 = 1 := by rw [← pow_succ', hW3]
  have eW2W : W ^ 2 * W = 1 := by rw [← pow_succ, hW3]
  have eW2W2 : W ^ 2 * W ^ 2 = W := by
    calc W ^ 2 * W ^ 2 = W ^ 3 * W := by ring
      _ = W := by rw [hW3, one_mul]
  rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl
  · simp [eisLift_zero hW]
  · simp [eisLift_zero hW]
  · simp [eisLift_zero hW]
  · simp [eisLift_zero hW]
  · simp [eisLift_zero hW]
  · rw [mul_one, eisLift_one, mul_one]
  · rw [one_mul, eisLift_one, one_mul]
  · rw [one_mul, eisLift_one, one_mul]
  · simp [eisLift_zero hW]
  · rw [mul_one, eisLift_one, mul_one]
  · rw [eWW, eisLift_W hW h3, eisLift_W_sq hW h3]; decide
  · rw [eWW2, eisLift_one, eisLift_W hW h3, eisLift_W_sq hW h3]; decide
  · simp [eisLift_zero hW]
  · rw [mul_one, eisLift_one, mul_one]
  · rw [eW2W, eisLift_one, eisLift_W hW h3, eisLift_W_sq hW h3]; decide
  · rw [eW2W2, eisLift_W hW h3, eisLift_W_sq hW h3]; decide

lemma eisHom_lift (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) {t : F} (ht : eisIsRoot W t) :
    eisHom W hW (eisLift W t) = t := by
  rcases ht with rfl | rfl | rfl | rfl
  · rw [eisLift_zero hW, map_zero]
  · rw [eisLift_one, map_one]
  · rw [eisLift_W hW h3, eisHom_apply]; simp
  · rw [eisLift_W_sq hW h3, eisHom_apply]
    push_cast
    linear_combination -hW

lemma eisLift_cases (W t : F) :
    eisLift W t = 0 ∨ eisLift W t = ⟨1, 0⟩ ∨ eisLift W t = ⟨0, 1⟩ ∨
      eisLift W t = ⟨-1, -1⟩ := by
  unfold eisLift
  split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl rfl

lemma eisLift_hom (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) {u : EisensteinInt}
    (hu : u = 0 ∨ u = ⟨1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨-1, -1⟩) :
    eisLift W (eisHom W hW u) = u := by
  rcases hu with rfl | rfl | rfl | rfl
  · rw [map_zero, eisLift_zero hW]
  · rw [show (⟨1, 0⟩ : EisensteinInt) = 1 from rfl, map_one, eisLift_one]
  · have e : eisHom W hW ⟨0, 1⟩ = W := by rw [eisHom_apply]; simp
    rw [e, eisLift_W hW h3]
  · have e : eisHom W hW ⟨-1, -1⟩ = W ^ 2 := by
      rw [eisHom_apply]; push_cast; linear_combination -hW
    rw [e, eisLift_W_sq hW h3]

lemma eisLift_conj_of_mul_eq_one (hW : W ^ 2 + W + 1 = 0) (h3 : (3 : F) ≠ 0) {s t : F}
    (hs : s ^ 3 = 1) (ht : t ^ 3 = 1) (hst : s * t = 1) :
    eisLift W s = (eisLift W t).conj := by
  have h1 := eisLift_mul hW h3 (eisIsRoot_of_pow_three hW hs) (eisIsRoot_of_pow_three hW ht)
  rw [hst, eisLift_one] at h1
  have ht_norm : eisLift W t * (eisLift W t).conj = 1 := by
    rcases eisIsRoot_of_pow_three hW ht with rfl | rfl | rfl | rfl
    · rw [zero_pow (by norm_num)] at ht; exact absurd ht zero_ne_one
    · rw [eisLift_one]; decide
    · rw [eisLift_W hW h3]; decide
    · rw [eisLift_W_sq hW h3]; decide
  calc eisLift W s = eisLift W s * (eisLift W t * (eisLift W t).conj) := by rw [ht_norm, mul_one]
    _ = (eisLift W s * eisLift W t) * (eisLift W t).conj := by ring
    _ = (eisLift W t).conj := by rw [← h1, one_mul]

end Lift

/- ### 3. `MulChar` Wrapper `eisChi` Around `chi3F` and Exact Jacobi Sum `-jacobi3 p ζ = ⟨A, C⟩` -/

lemma eis_seven_le_of_mod_three_one (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) : 7 ≤ p := by
  have hprime : p.Prime := Fact.out
  have hp2 := hprime.two_le
  by_contra! hlt
  have : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl
  · omega
  · omega
  · exact absurd hprime (by decide)
  · omega
  · exact absurd hprime (by decide)

def eisChi (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : MulChar (ZMod p) EisensteinInt where
  toFun := chi3F p ζ
  map_one' := chi3F_one ζ
  map_mul' := chi3F_mul hp hζ1 hζ
  map_nonunit' x hx := by
    have hx0 : x = 0 := by rwa [isUnit_iff_ne_zero, not_not] at hx
    rw [hx0, chi3F_zero]

lemma chi3F_cases (p : ℕ) (ζ : ZMod p) (x : ZMod p) :
    chi3F p ζ x = 0 ∨ chi3F p ζ x = ⟨1, 0⟩ ∨ chi3F p ζ x = ⟨0, 1⟩ ∨
      chi3F p ζ x = ⟨-1, -1⟩ := by
  unfold chi3F
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

lemma eisHom_chi3F (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (x : ZMod p) :
    eisHom ζ hζ (chi3F p ζ x) = x ^ ((p - 1) / 3) := by
  have hp7 := eis_seven_le_of_mod_three_one p hp
  by_cases hx : x = 0
  · subst hx
    rw [chi3F_zero, map_zero, zero_pow (by omega)]
  · obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
    unfold chi3F
    rw [if_neg hx]
    rcases pow_third_cases hp hζ hx with cx | cx | cx
    · rw [cx, if_pos rfl]; simp [eisHom_apply]
    · rw [cx, if_neg hζ1, if_pos rfl]; simp [eisHom_apply]
    · rw [cx, if_neg hd1, if_neg hd2, eisHom_apply]
      push_cast
      linear_combination -hζ

lemma eisChi_pow_three (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) : eisChi p hp ζ hζ1 hζ ^ 3 = 1 := by
  refine MulChar.ext fun a ↦ ?_
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
  change chi3F p ζ a ^ 3 = 1
  have epow : chi3F p ζ a ^ 3 = chi3F p ζ a * chi3F p ζ a * chi3F p ζ a := by ring
  rw [epow, ← chi3F_mul hp hζ1 hζ, ← chi3F_mul hp hζ1 hζ]
  have e : (a : ZMod p) * a * a = (a : ZMod p) ^ 3 := by ring
  rw [e]
  exact chi3F_cube hp a.ne_zero

lemma eisChi_neg_one (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) :
    chi3F p ζ (-1) = 1 := by
  have e : (-1 : ZMod p) = (-1) ^ 3 := by ring
  rw [e]
  exact chi3F_cube hp (neg_ne_zero.mpr one_ne_zero)

lemma chi3F_neg (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (x : ZMod p) :
    chi3F p ζ (-x) = chi3F p ζ x := by
  rw [show (-x : ZMod p) = (-1) * x by ring, chi3F_mul hp hζ1 hζ, eisChi_neg_one p hp ζ, one_mul]

lemma chi3F_zeta_eq_unit3 (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    chi3F p ζ ζ = eisUnit3 (((p - 1) / 3 : ℕ) : ℤ) := by
  obtain ⟨hζ3, hζ0, _⟩ := zeta3_props hζ
  obtain ⟨hd1, hd2⟩ := zeta3_distinct hζ1 hζ
  set e := (p - 1) / 3
  have he_mod : ζ ^ e = ζ ^ (e % 3) := by
    have he : e = 3 * (e / 3) + e % 3 := (Nat.div_add_mod e 3).symm
    conv_lhs => rw [he]
    rw [pow_add, pow_mul, hζ3, one_pow, one_mul]
  have hmod : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by omega
  unfold chi3F eisUnit3
  rw [if_neg hζ0, he_mod]
  rcases hmod with hm | hm | hm
  · rw [hm, pow_zero, if_pos rfl, if_pos (by omega)]
  · rw [hm, pow_one, if_neg hζ1, if_pos rfl, if_neg (by omega), if_pos (by omega)]
  · rw [hm, if_neg hd1, if_neg hd2, if_neg (by omega), if_neg (by omega)]

lemma sum_pow_mul_pow_eq_zero (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 2 * e < p - 1) :
    ∑ x : ZMod p, x ^ e * (1 - x) ^ e = 0 := by
  have h1 : ∀ x : ZMod p, x ^ e * (1 - x) ^ e =
      ∑ m ∈ Finset.range (e + 1), ((-1) ^ m * (e.choose m : ZMod p)) * x ^ (e + m) := by
    intro x
    have e1 : (1 - x) = (-x + 1) := by ring
    rw [e1, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [one_pow, neg_pow, pow_add]
    ring
  rw [Finset.sum_congr rfl (fun x _ ↦ h1 x), Finset.sum_comm]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm' := Finset.mem_range.mp hm
  rw [← Finset.mul_sum, FiniteField.sum_pow_lt_card_sub_one (ZMod p) (e + m) (by
    rw [ZMod.card]; omega), mul_zero]

lemma jacobiSum_eisChi_eq (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (ζ : ZMod p) (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    jacobiSum (eisChi p hp ζ hζ1 hζ) (eisChi p hp ζ hζ1 hζ) = jacobi3 p ζ := by
  unfold jacobiSum jacobi3
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  exact (chi3F_mul hp hζ1 hζ x (1 - x)).symm

lemma eis_ac_zmod_ne_zero (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) :
    (A : ZMod p) ≠ 0 ∧ (C : ZMod p) ≠ 0 := by
  have hprime : p.Prime := Fact.out
  have hp7 := eis_seven_le_of_mod_three_one p hp
  have hpZ : (7 : ℤ) ≤ p := by exact_mod_cast hp7
  have hnorm0 := (eis_mem_set.mp hmem).1
  unfold EisensteinInt.norm at hnorm0
  simp only at hnorm0
  have hA3 : A % 3 = 1 := (eis_mem_set.mp hmem).2.1
  constructor
  · intro hA0
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd A p).mp hA0
    have hk0 : k ≠ 0 := by rintro rfl; simp at hA3
    have hk2 : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith
    have h4 : 4 * (p : ℤ) = 3 * (p : ℤ) ^ 2 * k ^ 2 + (2 * C - (p : ℤ) * k) ^ 2 := by
      linear_combination -4 * hnorm0
    have hp2_le : 3 * (p : ℤ) ^ 2 ≤ 3 * (p : ℤ) ^ 2 * k ^ 2 :=
      le_mul_of_one_le_right (by positivity) hk2
    nlinarith [sq_nonneg (2 * C - (p : ℤ) * k)]
  · intro hC0
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd C p).mp hC0
    by_cases hk0 : k = 0
    · subst hk0
      have hsq : A * A = (p : ℤ) := by linarith
      exact (Nat.prime_iff_prime_int.mp hprime).not_isSquare ⟨A, hsq.symm⟩
    · have hk2 : 1 ≤ k ^ 2 := by rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith
      have h4 : 4 * (p : ℤ) = (2 * A - (p : ℤ) * k) ^ 2 + 3 * (p : ℤ) ^ 2 * k ^ 2 := by
        linear_combination -4 * hnorm0
      have hp2_le : 3 * (p : ℤ) ^ 2 ≤ 3 * (p : ℤ) ^ 2 * k ^ 2 :=
        le_mul_of_one_le_right (by positivity) hk2
      nlinarith [sq_nonneg (2 * A - (p : ℤ) * k)]

lemma eis_exists_zeta_of_mem_eisSet (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) :
    ∃ ζ : ZMod p, ζ ≠ 1 ∧ ζ ^ 2 + ζ + 1 = 0 ∧ (A : ZMod p) + (C : ZMod p) * ζ = 0 := by
  have hp7 := eis_seven_le_of_mod_three_one p hp
  obtain ⟨_, hC0⟩ := eis_ac_zmod_ne_zero p hp hmem
  have hnorm : A ^ 2 - A * C + C ^ 2 = p := (eis_mem_set.mp hmem).1
  have hnormZ : (A : ZMod p) ^ 2 - (A : ZMod p) * (C : ZMod p) + (C : ZMod p) ^ 2 = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hnorm
    simpa using h
  let ζ : ZMod p := -(A : ZMod p) * (C : ZMod p)⁻¹
  have hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0 := by
    dsimp [ζ]
    rw [mul_comm (C : ZMod p), mul_assoc, inv_mul_cancel₀ hC0, mul_one, add_comm, neg_add_cancel]
  have hζ_sq : ζ ^ 2 + ζ + 1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hC0)
    rw [mul_zero]
    linear_combination ((C : ZMod p) * ζ - (A : ZMod p) + (C : ZMod p)) * hACζ + hnormZ
  have hζ1 : ζ ≠ 1 := by
    intro h1
    rw [h1] at hζ_sq
    have h30 : ((3 : ℕ) : ZMod p) = 0 := by linear_combination hζ_sq
    have hdvd := (ZMod.natCast_eq_zero_iff 3 p).mp h30
    have hprime : p.Prime := Fact.out
    have hp3 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp hdvd
    omega
  exact ⟨ζ, hζ1, hζ_sq, hACζ⟩

lemma eis_dvd_of_hom_eq_zero (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) {ζ : ZMod p}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0)
    {z : EisensteinInt} (hz : eisHom ζ hζ z = 0) :
    (⟨A, C⟩ : EisensteinInt) ∣ z := by
  obtain ⟨_, hC0⟩ := eis_ac_zmod_ne_zero p hp hmem
  have hnorm : A ^ 2 - A * C + C ^ 2 = p := (eis_mem_set.mp hmem).1
  have hnormZ : (A : ZMod p) ^ 2 - (A : ZMod p) * (C : ZMod p) + (C : ZMod p) ^ 2 = 0 := by
    have h := congrArg (Int.cast : ℤ → ZMod p) hnorm
    simpa using h
  rw [eisHom_apply] at hz
  have hbZ : ((z.b * A - z.a * C : ℤ) : ZMod p) = 0 := by
    push_cast
    linear_combination (z.b : ZMod p) * hACζ - (C : ZMod p) * hz
  have haZ : ((z.a * (A - C) + z.b * C : ℤ) : ZMod p) = 0 := by
    push_cast
    apply mul_left_cancel₀ hC0
    rw [mul_zero]
    linear_combination ((A : ZMod p) - (C : ZMod p)) * (C : ZMod p) * hz -
      ((A : ZMod p) - (C : ZMod p)) * (z.b : ZMod p) * hACζ + (z.b : ZMod p) * hnormZ
  obtain ⟨d, hd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hbZ
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp haZ
  have hconj0 : (⟨A, C⟩ : EisensteinInt).conj ≠ 0 := by
    intro h0
    have h1 := congrArg EisensteinInt.b h0
    simp only [conj_b, zero_b, neg_eq_zero] at h1
    rw [h1, Int.cast_zero] at hC0
    exact hC0 rfl
  refine ⟨⟨c, d⟩, ?_⟩
  apply mul_right_cancel₀ hconj0
  have hprod : z * (⟨A, C⟩ : EisensteinInt).conj =
      (⟨A, C⟩ : EisensteinInt) * ⟨c, d⟩ * (⟨A, C⟩ : EisensteinInt).conj := by
    have hπ : (⟨A, C⟩ : EisensteinInt) * (⟨A, C⟩ : EisensteinInt).conj = (p : EisensteinInt) := by
      rw [mul_conj, (eis_mem_set.mp hmem).1, Int.cast_natCast]
    have e : (⟨A, C⟩ : EisensteinInt) * ⟨c, d⟩ * (⟨A, C⟩ : EisensteinInt).conj =
        (p : EisensteinInt) * ⟨c, d⟩ := by
      calc (⟨A, C⟩ : EisensteinInt) * ⟨c, d⟩ * (⟨A, C⟩ : EisensteinInt).conj
          = ((⟨A, C⟩ : EisensteinInt) * (⟨A, C⟩ : EisensteinInt).conj) * ⟨c, d⟩ := by ring
        _ = (p : EisensteinInt) * ⟨c, d⟩ := by rw [hπ]
    rw [e]
    refine EisensteinInt.ext ?_ ?_
    · simp only [mul_a, conj_a, conj_b, natCast_a, natCast_b]
      linarith
    · simp only [mul_b, conj_a, conj_b, natCast_a, natCast_b]
      linarith
  exact hprod

/-- Exact determination of the cubic Jacobi sum: if `⟨A, C⟩ ∈ eisSet p` and `A + C ζ = 0` in
`ZMod p`, then `-jacobi3 p ζ = ⟨A, C⟩` (no sign or unit ambiguity). -/
theorem neg_jacobi3_eq_of_mem_eisSet (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) {A C : ℤ}
    (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p) {ζ : ZMod p} (hζ1 : ζ ≠ 1)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0) :
    -jacobi3 p ζ = ⟨A, C⟩ := by
  have hp7 := eis_seven_le_of_mod_three_one p hp
  have hprime : p.Prime := Fact.out
  have hhomJ : eisHom ζ hζ (-jacobi3 p ζ) = 0 := by
    rw [map_neg, ← jacobiSum_eisChi_eq p hp ζ hζ1 hζ, ← jacobiSum_ringHomComp]
    unfold jacobiSum
    have hcongr : ∑ x : ZMod p,
        ((eisChi p hp ζ hζ1 hζ).ringHomComp (eisHom ζ hζ)) x *
          ((eisChi p hp ζ hζ1 hζ).ringHomComp (eisHom ζ hζ)) (1 - x) =
        ∑ x : ZMod p, x ^ ((p - 1) / 3) * (1 - x) ^ ((p - 1) / 3) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [MulChar.ringHomComp_apply]
      change eisHom ζ hζ (chi3F p ζ x) * eisHom ζ hζ (chi3F p ζ (1 - x)) = _
      rw [eisHom_chi3F p hp ζ hζ1 hζ, eisHom_chi3F p hp ζ hζ1 hζ]
    rw [hcongr, sum_pow_mul_pow_eq_zero p ((p - 1) / 3) (by omega), neg_zero]
  obtain ⟨u, hu⟩ := eis_dvd_of_hom_eq_zero p hp hmem hζ hACζ hhomJ
  have hJmem := neg_jacobi3_mem_eisSet hp hζ1 hζ
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hprime.ne_zero
  have hunorm : u.norm = 1 := by
    have hn : (-jacobi3 p ζ).norm = (⟨A, C⟩ : EisensteinInt).norm * u.norm := by
      rw [hu, EisensteinInt.norm_mul]
    rw [(eis_mem_set.mp hJmem).1, (eis_mem_set.mp hmem).1] at hn
    exact mul_left_cancel₀ hp0 (by linarith)
  have hisu : IsUnit u := (norm_eq_one_iff_isUnit u).mp hunorm
  have hassoc : Associated (-jacobi3 p ζ) ⟨A, C⟩ :=
    ⟨hisu.unit⁻¹, by
      apply mul_right_cancel₀ (Units.ne_zero hisu.unit)
      rw [mul_assoc, Units.inv_mul, mul_one, IsUnit.unit_spec, ← hu]⟩
  exact eis_eq_of_associated hassoc
    (eis_mem_set.mp hJmem).2.1 (eis_mem_set.mp hJmem).2.2
    (eis_mem_set.mp hmem).2.1 (eis_mem_set.mp hmem).2.2

/- ### 4. Cubic Gauss Sum & Frobenius in Characteristic `q ≠ 3` -/

section Gauss
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K] [CharP K q]

lemma eis_natCast_ne_zero (hpq : p ≠ q) : ((p : ℕ) : K) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff K q p] at h
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm

lemma eis_isUnit_natCast (hpq : p ≠ q) : IsUnit ((q : ℕ) : ZMod p) := by
  rw [ZMod.isUnit_prime_iff_not_dvd (Fact.out : q.Prime)]
  intro h
  exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h).symm

/-- Cube of a cubic Gauss sum: `gaussSum χ ψ ^ 3 = p * jacobiSum χ χ`. -/
theorem eis_gaussSum_pow_three (χ : MulChar (ZMod p) K) (hχ3 : χ ^ 3 = 1) (hχ2 : χ ^ 2 ≠ 1)
    (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ ^ 3 = (p : K) * jacobiSum χ χ := by
  have hχ1 : χ ≠ 1 := by
    intro h; apply hχ2; rw [h, one_pow]
  have hχinv : χ ^ 2 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact hχ3
  have h1 := jacobiSum_mul_nontrivial (χ := χ) (φ := χ) (by rwa [← pow_two]) ψ
  rw [← pow_two, hχinv] at h1
  have hneg1 : χ (-1) = 1 := by
    have e : (-1 : ZMod p) = (-1) ^ 3 := by ring
    rw [e, map_pow, ← MulChar.pow_apply' _ (by norm_num), hχ3]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero))
  have hprod := gaussSum_mul_gaussSum_eq_card hχ1 hψ
  rw [ZMod.card] at hprod
  have hinv := mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ
  have hneg_inv : χ⁻¹ (-1) = 1 := by rw [MulChar.inv_apply', inv_neg_one, hneg1]
  rw [hneg_inv, one_mul] at hinv
  linear_combination -(gaussSum χ ψ * h1) + jacobiSum χ χ * hprod -
    jacobiSum χ χ * gaussSum χ ψ * hinv

theorem eis_gaussSum_frob (hpq : p ≠ q) (χ : MulChar (ZMod p) K) (ψ : AddChar (ZMod p) K) :
    (χ ^ q) ((q : ℕ) : ZMod p) * gaussSum χ ψ ^ q = gaussSum (χ ^ q) ψ := by
  have hu := eis_isUnit_natCast (p := p) (q := q) hpq
  rw [gaussSum_frob, AddChar.pow_mulShift]
  have h := gaussSum_mulShift (χ ^ q) ψ hu.unit
  rw [hu.unit_spec] at h
  exact h

theorem eis_gauss_one (hpq : p ≠ q) (hq : q % 3 = 1) (χ : MulChar (ZMod p) K)
    (hχ3 : χ ^ 3 = 1) (hχ2 : χ ^ 2 ≠ 1) (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    χ ((q : ℕ) : ZMod p) * (-(p : K) * (-jacobiSum χ χ)) ^ ((q - 1) / 3) = 1 := by
  have hχ1 : χ ≠ 1 := fun h ↦ hχ2 (by rw [h, one_pow])
  have hχq : χ ^ q = χ := by
    have e : q = 3 * (q / 3) + 1 := by omega
    calc χ ^ q = χ ^ (3 * (q / 3) + 1) := by rw [← e]
      _ = χ := by rw [pow_succ, pow_mul, hχ3, one_pow, one_mul]
  have hfrob := eis_gaussSum_frob hpq χ ψ
  rw [hχq] at hfrob
  have hg0 : gaussSum χ ψ ≠ 0 := gaussSum_ne_zero_of_nontrivial (by
    rw [ZMod.card]; exact eis_natCast_ne_zero hpq) hχ1 hψ
  have heq : -(p : K) * (-jacobiSum χ χ) = (p : K) * jacobiSum χ χ := by ring
  rw [heq, ← eis_gaussSum_pow_three χ hχ3 hχ2 ψ hψ, ← pow_mul]
  have e : 3 * ((q - 1) / 3) = q - 1 := by omega
  rw [e]
  apply mul_right_cancel₀ hg0
  have e2 : gaussSum χ ψ ^ q = gaussSum χ ψ ^ (q - 1) * gaussSum χ ψ := by
    rw [← pow_succ]; congr 1; omega
  rw [e2] at hfrob
  linear_combination hfrob

theorem eis_gauss_two (hpq : p ≠ q) (hq : q % 3 = 2) (χ : MulChar (ZMod p) K)
    (hχ3 : χ ^ 3 = 1) (hχ2 : χ ^ 2 ≠ 1) (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    ((p : K) * jacobiSum χ χ) ^ ((q + 1) / 3) = χ ((q : ℕ) : ZMod p) * (p : K) := by
  have hχ1 : χ ≠ 1 := fun h ↦ hχ2 (by rw [h, one_pow])
  have hχinv : χ ^ 2 = χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; rw [← pow_succ]; exact hχ3
  have hχq : χ ^ q = χ⁻¹ := by
    have e : q = 3 * (q / 3) + 2 := by omega
    calc χ ^ q = χ ^ (3 * (q / 3) + 2) := by rw [← e]
      _ = χ⁻¹ := by rw [pow_add, pow_mul, hχ3, one_pow, one_mul, hχinv]
  have hfrob := eis_gaussSum_frob hpq χ ψ
  rw [hχq] at hfrob
  have hneg1 : χ (-1) = 1 := by
    have e : (-1 : ZMod p) = (-1) ^ 3 := by ring
    rw [e, map_pow, ← MulChar.pow_apply' _ (by norm_num), hχ3]
    exact MulChar.one_apply (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero))
  have hprod := gaussSum_mul_gaussSum_eq_card hχ1 hψ
  rw [ZMod.card] at hprod
  have hinv := mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ
  have hneg_inv : χ⁻¹ (-1) = 1 := by rw [MulChar.inv_apply', inv_neg_one, hneg1]
  rw [hneg_inv, one_mul] at hinv
  have hq0 : ((q : ℕ) : ZMod p) ≠ 0 := (eis_isUnit_natCast (p := p) (q := q) hpq).ne_zero
  have hab : χ ((q : ℕ) : ZMod p) * χ⁻¹ ((q : ℕ) : ZMod p) = 1 := by
    rw [MulChar.inv_apply', ← map_mul, mul_inv_cancel₀ hq0, MulChar.map_one]
  rw [← eis_gaussSum_pow_three χ hχ3 hχ2 ψ hψ, ← pow_mul]
  have e : 3 * ((q + 1) / 3) = q + 1 := by omega
  rw [e, pow_succ]
  linear_combination -(gaussSum χ ψ ^ q * gaussSum χ ψ) * hab +
    χ ((q : ℕ) : ZMod p) * gaussSum χ ψ * hfrob -
    χ ((q : ℕ) : ZMod p) * gaussSum χ ψ * hinv + χ ((q : ℕ) : ZMod p) * hprod

end Gauss

/- ### 5. Cubic Residue Symbol `eisLam` / `eisEpsQ` Modulo Primes `q ≠ 3` -/

def eisLam (q : ℕ) {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (α : EisensteinInt) : K :=
  if q % 3 = 1 then (eisHom W hW α.conj ^ 2 * eisHom W hW α) ^ ((q - 1) / 3)
  else eisHom W hW α ^ ((q - 1) * ((q + 1) / 3))

lemma eis_mod_three {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3) : q % 3 = 1 ∨ q % 3 = 2 := by
  rcases (by omega : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2) with h0 | h1 | h2
  · exact absurd ((hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left
      (by decide)).symm hq3
  · exact Or.inl h1
  · exact Or.inr h2

lemma eis_exp_two {q : ℕ} (hq : q % 3 = 2) :
    (q - 1) * ((q + 1) / 3) * 3 + 1 = q * q := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 3 * k + 2 := ⟨q / 3, by omega⟩
  have e1 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
  have e2 : (3 * k + 2 + 1) / 3 = k + 1 := by omega
  rw [e1, e2]
  ring

lemma eis_W_pow_one {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (hq : q % 3 = 1) : W ^ q = W := by
  have e : q = 3 * (q / 3) + 1 := by omega
  calc W ^ q = W ^ (3 * (q / 3) + 1) := by rw [← e]
    _ = W := by rw [pow_succ, pow_mul, eis_W_pow_three hW, one_pow, one_mul]

lemma eis_W_pow_two {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (hq : q % 3 = 2) : W ^ q = -1 - W := by
  have e : q = 3 * (q / 3) + 2 := by omega
  calc W ^ q = W ^ (3 * (q / 3) + 2) := by rw [← e]
    _ = W ^ 2 := by rw [pow_add, pow_mul, eis_W_pow_three hW, one_pow, one_mul]
    _ = -1 - W := by linear_combination hW

lemma eisLam_one {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0) :
    eisLam q W hW 1 = 1 := by
  unfold eisLam
  split_ifs <;> simp

lemma eisLam_mul {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (α β : EisensteinInt) :
    eisLam q W hW (α * β) = eisLam q W hW α * eisLam q W hW β := by
  unfold eisLam
  split_ifs
  · rw [conj_mul, map_mul, map_mul]; ring
  · rw [map_mul]; ring

lemma eisLam_congr {q : ℕ} {K : Type*} [CommRing K] (W : K) (hW : W ^ 2 + W + 1 = 0)
    {α β : EisensteinInt}
    (h1 : eisHom W hW α = eisHom W hW β)
    (h2 : eisHom W hW α.conj = eisHom W hW β.conj) :
    eisLam q W hW α = eisLam q W hW β := by
  unfold eisLam
  rw [h1, h2]

section QSide
variable {q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q] (W : K) (hW : W ^ 2 + W + 1 = 0)

lemma eis_three_ne_zero (hq3 : q ≠ 3) : (3 : K) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K q 3] at h'
  exact hq3 ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_three).mp h')

lemma eis_intCast_pow (n : ℤ) : ((n : ℤ) : K) ^ q = n := by
  have h := map_intCast (frobenius K q) n
  rwa [frobenius_def] at h

lemma eis_intCast_pow_sub_one {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) : ((n : ℤ) : K) ^ (q - 1) = 1 := by
  have h0 : ((n : ℤ) : K) ≠ 0 := fun h ↦ hn ((CharP.intCast_eq_zero_iff K q n).mp h)
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  apply mul_right_cancel₀ h0
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1]
  exact eis_intCast_pow n

lemma eisHom_pow (z : EisensteinInt) :
    eisHom W hW z ^ q = (z.a : K) + (z.b : K) * W ^ q := by
  rw [eisHom_apply, add_pow_char, mul_pow, eis_intCast_pow, eis_intCast_pow]

lemma eisHom_pow_one (hq : q % 3 = 1) (z : EisensteinInt) :
    eisHom W hW z ^ q = eisHom W hW z := by
  rw [eisHom_pow, eis_W_pow_one W hW hq, eisHom_apply]

lemma eisHom_pow_two (hq : q % 3 = 2) (z : EisensteinInt) :
    eisHom W hW z ^ q = eisHom W hW z.conj := by
  rw [eisHom_pow, eis_W_pow_two W hW hq, eisHom_conj]
  ring

lemma eisHom_pow_sub_one (hq : q % 3 = 1) {z : EisensteinInt} (hz : eisHom W hW z ≠ 0) :
    eisHom W hW z ^ (q - 1) = 1 := by
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
  apply mul_right_cancel₀ hz
  rw [one_mul, ← pow_succ, Nat.sub_add_cancel hq1]
  exact eisHom_pow_one W hW hq z

lemma eisHom_pow_sq_sub_one (hq : q % 3 = 2) {z : EisensteinInt} (hz : eisHom W hW z ≠ 0) :
    eisHom W hW z ^ ((q - 1) * ((q + 1) / 3) * 3) = 1 := by
  apply mul_right_cancel₀ hz
  rw [one_mul, ← pow_succ, eis_exp_two hq, pow_mul, eisHom_pow_two W hW hq,
    eisHom_pow_two W hW hq, conj_conj]

omit [Fact q.Prime] in
lemma eisLam_periodic (u v k : ℤ) :
    eisLam q W hW ⟨u + q * k, v⟩ = eisLam q W hW ⟨u, v⟩ ∧
      eisLam q W hW ⟨u, v + q * k⟩ = eisLam q W hW ⟨u, v⟩ := by
  have hq0 : ((q : ℕ) : K) = 0 := CharP.cast_eq_zero K q
  constructor
  · apply eisLam_congr W hW
    · rw [eisHom_apply, eisHom_apply]; push_cast; rw [hq0]; ring
    · rw [eisHom_conj, eisHom_conj]; push_cast; rw [hq0]; ring
  · apply eisLam_congr W hW
    · rw [eisHom_apply, eisHom_apply]; push_cast; rw [hq0]; ring
    · rw [eisHom_conj, eisHom_conj]; push_cast; rw [hq0]; ring

lemma eisLam_intCast (hq3 : q ≠ 3) {n : ℤ} (hn : ¬ (q : ℤ) ∣ n) :
    eisLam q W hW (n : EisensteinInt) = 1 := by
  unfold eisLam
  rw [conj_intCast, eisHom_intCast]
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · rw [if_pos hq, ← pow_succ, ← pow_mul]
    have e : (2 + 1) * ((q - 1) / 3) = q - 1 := by omega
    rw [e]
    exact eis_intCast_pow_sub_one hn
  · rw [if_neg (by omega), pow_mul, eis_intCast_pow_sub_one hn, one_pow]

lemma eisLam_root (hq3 : q ≠ 3) (α : EisensteinInt) :
    eisLam q W hW α = 0 ∨ eisLam q W hW α ^ 3 = 1 := by
  have hq2 := (Fact.out : q.Prime).two_le
  unfold eisLam
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · rw [if_pos hq]
    have hm : (q - 1) / 3 ≠ 0 := by omega
    by_cases hT : eisHom W hW α = 0
    · left; rw [hT, mul_zero, zero_pow hm]
    by_cases hT' : eisHom W hW α.conj = 0
    · left; rw [hT', zero_pow (by norm_num), zero_mul, zero_pow hm]
    right
    rw [← pow_mul]
    have e : (q - 1) / 3 * 3 = q - 1 := by omega
    rw [e, mul_pow, ← pow_mul, mul_comm 2 (q - 1), pow_mul,
      eisHom_pow_sub_one W hW hq hT', eisHom_pow_sub_one W hW hq hT, one_pow, one_mul]
  · rw [if_neg (by omega)]
    have hm : (q - 1) * ((q + 1) / 3) ≠ 0 :=
      (Nat.mul_pos (by omega) (by omega)).ne'
    by_cases hT : eisHom W hW α = 0
    · left; rw [hT, zero_pow hm]
    right
    rw [← pow_mul]
    exact eisHom_pow_sq_sub_one W hW hq hT

lemma eisLam_conj_mul (hq3 : q ≠ 3) {α : EisensteinInt} (hα : ¬ (q : ℤ) ∣ α.norm) :
    eisLam q W hW α.conj * eisLam q W hW α = 1 := by
  have hN := eisHom_mul_conj W hW α
  unfold eisLam
  rw [conj_conj]
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · simp only [if_pos hq]
    rw [← mul_pow]
    have e1 : eisHom W hW α ^ 2 * eisHom W hW α.conj *
        (eisHom W hW α.conj ^ 2 * eisHom W hW α) =
        (eisHom W hW α * eisHom W hW α.conj) ^ 3 := by ring
    rw [e1, hN, ← pow_mul]
    have e : 3 * ((q - 1) / 3) = q - 1 := by omega
    rw [e]
    exact eis_intCast_pow_sub_one hα
  · simp only [if_neg (by omega : ¬ q % 3 = 1)]
    rw [← mul_pow, mul_comm (eisHom W hW α.conj), hN, pow_mul, eis_intCast_pow_sub_one hα,
      one_pow]

lemma eisLam_eq_zero (hq3 : q ≠ 3) {α : EisensteinInt} (hα : (q : ℤ) ∣ α.norm) :
    eisLam q W hW α = 0 := by
  have hq2 := (Fact.out : q.Prime).two_le
  have hN := eisHom_mul_conj W hW α
  rw [(CharP.intCast_eq_zero_iff K q α.norm).mpr hα] at hN
  unfold eisLam
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · rw [if_pos hq]
    have hm : (q - 1) / 3 ≠ 0 := by omega
    have e : eisHom W hW α.conj ^ 2 * eisHom W hW α =
        eisHom W hW α.conj * (eisHom W hW α * eisHom W hW α.conj) := by ring
    rw [e, hN, mul_zero, zero_pow hm]
  · rw [if_neg (by omega)]
    have hm : (q - 1) * ((q + 1) / 3) ≠ 0 := (Nat.mul_pos (by omega) (by omega)).ne'
    have hT : eisHom W hW α = 0 := by
      rcases mul_eq_zero.mp hN with h | h
      · exact h
      · have h2 := eisHom_pow_two W hW hq α.conj
        rw [conj_conj, h, zero_pow (by omega)] at h2
        exact h2.symm
    rw [hT, zero_pow hm]

end QSide

/- ### 6. Cubic Reciprocity Law for Primes `q ≠ 3` (`eisEpsQ`, `eisCubGood_prime`) -/

lemma eis_neg_pow_one {q : ℕ} [Fact q.Prime] {K : Type*} [CommRing K] (hq : q % 3 = 1)
    (x : K) : (-x) ^ ((q - 1) / 3) = x ^ ((q - 1) / 3) := by
  have hprime : q.Prime := Fact.out
  have hodd : q % 2 = 1 := hprime.eq_two_or_odd.resolve_left (by omega)
  have heven : Even ((q - 1) / 3) := ⟨(q - 1) / 6, by omega⟩
  exact heven.neg_pow x

lemma eis_neg_pow_two {q : ℕ} [Fact q.Prime] {K : Type*} [CommRing K] [CharP K q]
    (hq : q % 3 = 2) (x : K) : (-x) ^ ((q + 1) / 3) = x ^ ((q + 1) / 3) := by
  have hprime : q.Prime := Fact.out
  rcases hprime.eq_two_or_odd with rfl | hodd
  · have h20 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
    have hneg : -x = x := by linear_combination -x * h20
    rw [hneg]
  · have heven : Even ((q + 1) / 3) := ⟨(q + 1) / 6, by omega⟩
    exact heven.neg_pow x

theorem eis_recip_K (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p % 3 = 1) (hq3 : q ≠ 3)
    (hpq : p ≠ q) {A C : ℤ} (hmem : (⟨A, C⟩ : EisensteinInt) ∈ eisSet p)
    (ζ : ZMod p) (hζ1 : ζ ≠ 1) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hACζ : (A : ZMod p) + (C : ZMod p) * ζ = 0)
    {K : Type*} [Field K] [CharP K q] (W : K) (hW : W ^ 2 + W + 1 = 0)
    (ψ : AddChar (ZMod p) K) (hψ : ψ.IsPrimitive) :
    eisHom W hW (chi3F p ζ ((q : ℕ) : ZMod p)) = eisLam q W hW ⟨A, C⟩ := by
  have h3K : (3 : K) ≠ 0 := eis_three_ne_zero hq3
  let χK : MulChar (ZMod p) K := (eisChi p hp ζ hζ1 hζ).ringHomComp (eisHom W hW)
  have hχ3 : χK ^ 3 = 1 := by
    dsimp [χK]
    rw [MulChar.ringHomComp_pow, eisChi_pow_three p hp ζ hζ1 hζ, MulChar.ringHomComp_one]
  have hχ2 : χK ^ 2 ≠ 1 := by
    intro h
    obtain ⟨u, hu⟩ := chi3F_zeta hp hζ1 hζ
    have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, chi3F_zero] at hu; exact absurd hu (by decide)
    have h1 : (χK ^ 2) u = 1 := by
      rw [h]; exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hu0)
    rw [MulChar.pow_apply' _ two_ne_zero] at h1
    dsimp [χK] at h1
    rw [MulChar.ringHomComp_apply] at h1
    change (eisHom W hW (chi3F p ζ u)) ^ 2 = 1 at h1
    rw [hu, eisHom_apply] at h1
    simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add] at h1
    exact eis_W_sq_ne_one hW h3K h1
  have hJ : jacobiSum χK χK = -eisHom W hW ⟨A, C⟩ := by
    dsimp [χK]
    rw [jacobiSum_ringHomComp, jacobiSum_eisChi_eq p hp ζ hζ1 hζ,
      ← neg_jacobi3_eq_of_mem_eisSet p hp hmem hζ1 hζ hACζ, map_neg, neg_neg]
  have hpK : (p : K) = eisHom W hW ⟨A, C⟩ * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj := by
    rw [eisHom_mul_conj, (eis_mem_set.mp hmem).1, Int.cast_natCast]
  have hp0K : (p : K) ≠ 0 := eis_natCast_ne_zero hpq
  have hpq_ndvd : ¬ (q : ℤ) ∣ (p : ℤ) := by
    intro hd
    exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp
      (Int.natCast_dvd_natCast.mp hd)).symm
  rcases eis_mod_three (Fact.out : q.Prime) hq3 with hq | hq
  · have hg := eis_gauss_one hpq hq χK hχ3 hχ2 ψ hψ
    rw [hJ, neg_neg] at hg
    have hsign : (-(p : K) * eisHom W hW ⟨A, C⟩) ^ ((q - 1) / 3) =
        (eisHom W hW ⟨A, C⟩ ^ 2 * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) ^ ((q - 1) / 3) := by
      have e1 : -(p : K) * eisHom W hW ⟨A, C⟩ = -((p : K) * eisHom W hW ⟨A, C⟩) := by ring
      rw [e1, eis_neg_pow_one hq, hpK]
      congr 1; ring
    rw [hsign] at hg
    have hprod : (eisHom W hW (⟨A, C⟩ : EisensteinInt).conj ^ 2 * eisHom W hW ⟨A, C⟩) ^
          ((q - 1) / 3) *
        (eisHom W hW ⟨A, C⟩ ^ 2 * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) ^ ((q - 1) / 3) =
        1 := by
      rw [← mul_pow]
      have e : eisHom W hW (⟨A, C⟩ : EisensteinInt).conj ^ 2 * eisHom W hW ⟨A, C⟩ *
          (eisHom W hW ⟨A, C⟩ ^ 2 * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) =
          (eisHom W hW ⟨A, C⟩ * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) ^ 3 := by ring
      rw [e, ← hpK, ← pow_mul]
      have e2 : 3 * ((q - 1) / 3) = q - 1 := by omega
      rw [e2]
      exact_mod_cast eis_intCast_pow_sub_one (K := K) hpq_ndvd
    have hX0 : (eisHom W hW ⟨A, C⟩ ^ 2 * eisHom W hW (⟨A, C⟩ : EisensteinInt).conj) ^
        ((q - 1) / 3) ≠ 0 := right_ne_zero_of_mul_eq_one hg
    unfold eisLam
    rw [if_pos hq]
    apply mul_right_cancel₀ hX0
    exact hg.trans hprod.symm
  · have hg := eis_gauss_two hpq hq χK hχ3 hχ2 ψ hψ
    rw [hJ] at hg
    have hsign : ((p : K) * -eisHom W hW ⟨A, C⟩) ^ ((q + 1) / 3) =
        ((p : K) * eisHom W hW ⟨A, C⟩) ^ ((q + 1) / 3) := by
      have e1 : (p : K) * -eisHom W hW ⟨A, C⟩ = -((p : K) * eisHom W hW ⟨A, C⟩) := by ring
      rw [e1, eis_neg_pow_two hq]
    rw [hsign, hpK] at hg
    have hTq := eisHom_pow_two W hW hq ⟨A, C⟩
    rw [← hTq] at hg
    have hT0 : eisHom W hW ⟨A, C⟩ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hpK
      exact hp0K hpK
    have eL : (eisHom W hW ⟨A, C⟩ * eisHom W hW ⟨A, C⟩ ^ q * eisHom W hW ⟨A, C⟩) ^
          ((q + 1) / 3) =
        eisHom W hW ⟨A, C⟩ ^ ((q - 1) * ((q + 1) / 3)) * eisHom W hW ⟨A, C⟩ ^ (q + 1) := by
      have e1 : eisHom W hW ⟨A, C⟩ * eisHom W hW ⟨A, C⟩ ^ q * eisHom W hW ⟨A, C⟩ =
          eisHom W hW ⟨A, C⟩ ^ (q + 2) := by
        calc eisHom W hW ⟨A, C⟩ * eisHom W hW ⟨A, C⟩ ^ q * eisHom W hW ⟨A, C⟩
            = eisHom W hW ⟨A, C⟩ ^ q * eisHom W hW ⟨A, C⟩ ^ 2 := by ring
          _ = eisHom W hW ⟨A, C⟩ ^ (q + 2) := (pow_add _ q 2).symm
      rw [e1, ← pow_mul, ← pow_add]
      congr 1
      have hq1 : 1 ≤ q := (Fact.out : q.Prime).pos
      have hm : 3 * ((q + 1) / 3) = q + 1 := by omega
      have e2 : q + 2 = (q - 1) + 3 := by omega
      rw [e2, add_mul, hm]
    have eR : eisHom W hW ⟨A, C⟩ * eisHom W hW ⟨A, C⟩ ^ q =
        eisHom W hW ⟨A, C⟩ ^ (q + 1) := by
      rw [mul_comm, ← pow_succ]
    rw [eL, eR] at hg
    unfold eisLam
    rw [if_neg (by omega)]
    apply mul_right_cancel₀ (pow_ne_zero (q + 1) hT0)
    exact hg.symm

lemma eis_exists_W (q : ℕ) [Fact q.Prime] :
    ∃ W : AlgebraicClosure (ZMod q), W ^ 2 + W + 1 = 0 := by
  let P : (AlgebraicClosure (ZMod q))[X] := X ^ 2 + X + 1
  have hdeg2 : P.degree = 2 := by
    dsimp [P]
    compute_degree!
  obtain ⟨W, hW⟩ := IsAlgClosed.exists_root P (by rw [hdeg2]; decide)
  exact ⟨W, by simpa [P, Polynomial.IsRoot] using hW⟩

noncomputable def eisW (q : ℕ) [Fact q.Prime] : AlgebraicClosure (ZMod q) :=
  Classical.choose (eis_exists_W q)

lemma eisW_spec (q : ℕ) [Fact q.Prime] : eisW q ^ 2 + eisW q + 1 = 0 :=
  Classical.choose_spec (eis_exists_W q)

lemma eis_exists_primitiveChar (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    ∃ ψ : AddChar (ZMod p) (AlgebraicClosure (ZMod q)), ψ.IsPrimitive := by
  have : NeZero ((p : ℕ) : ZMod q) := ⟨by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)).mp h0).symm⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod q)) p
  exact ⟨_, AddChar.zmodChar_primitive_of_primitive_root p hζ⟩
end DirectWeakBSD_CubicRecip

namespace ShortHexagon

def Q (a b : ℤ) := a^2-a*b+b^2

lemma positive (a b : ℤ) (h : a = 0 → b = 0 → False) : 0 < Q a b := by
  unfold Q
  by_cases ha : a = 0
  · have hb := sq_pos_of_ne_zero (show b ≠ 0 from h ha)
    rw [ha]
    nlinarith
  nlinarith [sq_pos_of_ne_zero ha, sq_nonneg (a-2*b)]

lemma round_dot (d q : ℤ) (hq : 0 < q) :
    ∃ k : ℤ, -q ≤ d-2*k*q ∧ d-2*k*q ≤ q := by
  refine ⟨(d+q)/(2*q),?_⟩
  have hr := Int.emod_nonneg (d+q) (by omega : 2*q ≠ 0)
  have hs := Int.emod_lt_of_pos (d+q) (by omega : 0 < 2*q)
  rw [Int.emod_def] at hr hs
  rw [show 2*((d+q)/(2*q))*q = 2*q*((d+q)/(2*q)) by ring]
  omega

theorem short (p x : ℤ) (hp : 0 < p) :
    ∃ a b : ℤ, 0 < Q a b ∧ Q a b ≤ p ∧ p ∣ a-x*b := by
  have aux : ∀ m : ℕ, ∀ a b c d : ℤ,
      Q a b = m → a*d-b*c=p → p ∣ a-x*b → p ∣ c-x*d →
      ∃ u v : ℤ, 0 < Q u v ∧ Q u v ≤ p ∧ p ∣ u-x*v := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a b c d hm det h1 h2
      have ha := positive a b (by rintro rfl rfl; simp at det;omega)
      by_cases good : Q a b ≤ p
      · exact ⟨a,b,ha,good,h1⟩
      let D := 2*a*c-a*d-b*c+2*b*d
      obtain ⟨k,hl,hr⟩ := round_dot D (Q a b) ha
      let u := c-k*a
      let v := d-k*b
      have hu : u*(-b)-v*(-a)=p := by
        unfold u v
        linear_combination det
      have hn := positive u v (by intro h h';rw [h,h'] at hu;simp at hu;omega)
      have hd : 4*Q a b*Q u v = (D-2*k*Q a b)^2+3*p^2 := by
        rw [← det]
        unfold u v D Q
        ring
      have hsq : (D-2*k*Q a b)^2 ≤ Q a b ^ 2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]
      have ht : Q u v < Q a b := by
        apply lt_of_mul_lt_mul_left _ ha.le
        nlinarith only [hd,hsq,show p^2 < Q a b ^2 by
          exact pow_lt_pow_left₀ (lt_of_not_ge good) hp.le (by decide)]
      refine ih (Q u v).toNat (by omega) u v (-a) (-b) (by omega) hu ?_ ?_
      · rw [show u-x*v = (c-x*d)-k*(a-x*b) by unfold u v;ring]
        exact dvd_sub h2 (dvd_mul_of_dvd_right h1 _)
      · rw [show -a-x*(-b) = -(a-x*b) by ring]
        exact dvd_neg.mpr h1
  refine aux (p^2).toNat p 0 x 1 ?_ (by ring) (by simp) (by simp)
  simp [Q,Int.toNat_of_nonneg (sq_nonneg p)]

end ShortHexagon

namespace ShortCube
open DirectWeakBSD_EisensteinArith DirectWeakBSD_EisensteinArith.EisensteinInt
open DirectWeakBSD_CubicRecip

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    {W : K} (hW : W^2+W+1=0)

def expo (p : ℕ) := if p%3=1 then (p-1)/3 else (p+1)/3

lemma six (hp : 3 < p) (h9 : p%9=1 ∨ p%9=8) : 6 ∣ expo p := by
  have := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr (by omega)
  unfold expo
  split <;> omega

def good (p : ℕ) {W : K} (hW : W^2+W+1=0) (z : EisensteinInt) :=
  eisHom W hW z ^ expo p = eisHom W hW z.conj ^ expo p

omit [Fact p.Prime] [CharP K p] in
lemma good_six (h6 : 6 ∣ expo p) {z : EisensteinInt} (h : z^6 = z.conj^6) :
    good p hW z := by
  obtain ⟨k,hk⟩ := h6
  unfold good
  rw [hk,pow_mul,pow_mul,← map_pow,h,map_pow]

lemma from_lambda (h3 : p ≠ 3) {z : EisensteinInt} (hz : eisLam p W hW z = 1) :
    good p hW z := by
  unfold eisLam at hz
  unfold good expo
  split_ifs at hz ⊢ with h
  · have hy : eisHom W hW z.conj ≠ 0 := by
      intro hzero
      have hp := (Fact.out : p.Prime).two_le
      rw [hzero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_pow (by omega : (p-1)/3 ≠ 0)] at hz
      exact zero_ne_one hz
    have H := eisHom_pow_sub_one W hW h hy
    calc
      _ = (eisHom W hW z.conj)^(3*((p-1)/3)) * (eisHom W hW z)^((p-1)/3) := by
        rw [show 3*((p-1)/3) = p-1 by omega,H,one_mul]
      _ = (eisHom W hW z.conj)^((p-1)/3) *
           (eisHom W hW z.conj ^ 2 * eisHom W hW z)^((p-1)/3) := by
        rw [pow_mul,mul_pow,← mul_pow]
        ring
      _ = _ := by rw [hz,mul_one]
  · have h2 := (eis_mod_three (Fact.out : p.Prime) h3).resolve_left h
    rw [← eisHom_pow_two W hW h2 z,← pow_mul]
    conv_rhs => rw [show p*((p+1)/3) = ((p-1)*((p+1)/3)) + ((p+1)/3) by
      rw [← Nat.succ_mul,show (p-1).succ=p by omega]]
    rw [pow_add,hz,one_mul]

lemma source_factor (hp : 3 < p) (h6 : 6 ∣ expo p)
    (w : AlgebraicClosure (ZMod p)) (hw : w^2+w+1=0)
    (q : ℕ) (hq : q.Prime) (hlt : q < p)
    (hcu : ∃ t : ZMod q, (p : ZMod q) = t^3) :
    ∃ z : EisensteinInt, Prime z ∧ z ∣ (q : EisensteinInt) ∧ good p hw z := by
  have : Fact q.Prime := ⟨hq⟩
  have pack : ∀ z : EisensteinInt, z.norm = q → good p hw z →
      ∃ z : EisensteinInt, Prime z ∧ z ∣ (q : EisensteinInt) ∧ good p hw z := by
    intro z h hz
    refine ⟨z,eis_prime_of_norm hq h,⟨z.conj,?_⟩,hz⟩
    rw [mul_conj,h]
    simp
  by_cases h3 : q = 3
  · subst q
    apply pack ⟨1,-1⟩ (by decide)
    exact good_six hw h6 (by decide)
  rcases eis_mod_three hq h3 with hs|hi
  · obtain ⟨ζ,hζ1,hζ⟩ := exists_zeta3 hs
    obtain ⟨z,hm⟩ : ∃ z, z ∈ eisSet q := ⟨_,neg_jacobi3_mem_eisSet hs hζ1 hζ⟩
    obtain ⟨A,C⟩ := z
    apply pack ⟨A,C⟩ (eis_mem_set.mp hm).1
    obtain ⟨u,hu,heu,hac⟩ := eis_exists_zeta_of_mem_eisSet q hs hm
    obtain ⟨ψ,hψ⟩ := eis_exists_primitiveChar q p hlt.ne
    apply from_lambda hw (by omega)
    rw [← eis_recip_K q p hs (by omega) hlt.ne hm u hu heu hac w hw ψ hψ]
    obtain ⟨t,ht⟩ := hcu
    have ht0 : t ≠ 0 := by
      intro he
      simp only [he,zero_pow (by decide : (3:ℕ)≠0)] at ht
      have := (Nat.prime_dvd_prime_iff_eq hq (Fact.out : p.Prime)).mp (ZMod.natCast_eq_zero_iff p q |>.mp ht)
      omega
    rw [ht,chi3F_cube hs ht0,map_one]
  · refine ⟨q,eis_prime_natCast_of_mod_three_eq_two hq hi,dvd_refl _,?_⟩
    simp [good]

omit [Fact p.Prime] [CharP K p] in
lemma multiply {a b : EisensteinInt} (ha : good p hW a) (hb : good p hW b) :
    good p hW (a*b) := by
  unfold good at *
  rw [conj_mul,map_mul,map_mul,mul_pow,mul_pow,ha,hb]

omit [Fact p.Prime] [CharP K p] in
lemma flip {a : EisensteinInt} (ha : good p hW a) : good p hW a.conj := by
  unfold good at *
  rw [conj_conj,ha]

theorem small_norm (hp : 3 < p) (h6 : 6 ∣ expo p)
    (w : AlgebraicClosure (ZMod p)) (hw : w^2+w+1=0)
    (all : ∀ q : ℕ, q.Prime → q < p → ∃ t : ZMod q, (p : ZMod q) = t^3)
    (z : EisensteinInt) (hpos : 0 < z.norm) (hlt : z.norm < p) :
    good p hw z := by
  suffices hh : ∀ m : ℕ, ∀ u : EisensteinInt, u.norm = m → 0 < m → m < p → good p hw u by
    exact hh z.norm.toNat z (by omega) (by omega) (by omega)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro u hu hm hmp
    by_cases h : m = 1
    · have hunit := (norm_eq_one_iff_isUnit u).mp (by omega)
      apply good_six hw h6
      rcases unit_cases hunit with h|h|h|h|h|h <;> rw [h] <;> decide
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h
    have hl := lt_of_le_of_lt (Nat.le_of_dvd hm hd) hmp
    obtain ⟨v,hv,hvd,vg⟩ := source_factor hp h6 w hw q hq hl (all q hq hl)
    have hdv : v ∣ u * u.conj := by
      rw [mul_conj,hu,Int.cast_natCast]
      exact hvd.trans (map_dvd (Nat.castRingHom EisensteinInt) hd)
    have reduce (y : EisensteinInt) (hy : y.norm = m) (hvy : v ∣ y) : good p hw y := by
      obtain ⟨r,rfl⟩ := hvy
      rw [norm_mul] at hy
      have hh := norm_nonneg v
      have hr := norm_nonneg r
      have hnv : 1 < v.norm := by
        have hn := mt (norm_eq_one_iff_isUnit v).mp hv.not_isUnit
        have hz := EisensteinInt.norm_pos hv.ne_zero
        omega
      have hrp : 0 < r.norm := by
        by_contra! h
        rw [show r.norm = 0 by omega,mul_zero] at hy
        omega
      have hm' : r.norm < m := by nlinarith
      exact multiply hw vg (ih r.norm.toNat (by omega) r (by omega) (by omega) (by omega))
    rcases hv.dvd_or_dvd hdv with hvu|hvu
    · exact reduce u hu hvu
    · have := flip hw (reduce u.conj (by rw [norm_conj,hu]) hvu)
      simpa only [conj_conj] using this

open Polynomial

omit [Fact p.Prime] in
lemma missing (hp : 7 ≤ p) (hneq : W^2 ≠ W) :
    ∃ x : ℕ, ((x : K)+W) * ((x : K)+W^2) ≠ 0 ∧
      ((x : K)+W)^expo p ≠ ((x : K)+W^2)^expo p := by
  classical
  let L : K[X] := X + C W
  let R : K[X] := X + C (W^2)
  let s := (Finset.range p).image (fun n : ℕ => (n : K))
  have hs : s.card = p := by
    refine (Finset.card_image_of_injOn ?_).trans (Finset.card_range p)
    intro a ha b hb he
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    change (a : K) = (b : K) at he
    by_cases h : a ≤ b
    · have hdiv := (CharP.cast_eq_zero_iff K p (b-a)).mp (by rw [Nat.cast_sub h,he,sub_self])
      exact le_antisymm h (by by_contra! h';have := Nat.le_of_dvd (by omega : 0 < b-a) hdiv;omega)
    have hdiv := (CharP.cast_eq_zero_iff K p (a-b)).mp (by rw [Nat.cast_sub (by omega),he,sub_self])
    have := Nat.le_of_dvd (by omega : 0 < a-b) hdiv
    omega
  have he : expo p + 2 < p := by unfold expo;split <;> omega
  have he' : expo p ≠ 0 := by unfold expo;split <;> omega
  by_contra! h
  have hL : L ≠ 0 := X_add_C_ne_zero W
  have hR : R ≠ 0 := X_add_C_ne_zero _
  have bound (T : K[X]) (ht : T.natDegree = 1) (hz : T ≠ 0) :
      (L * R * T ^ expo p).degree < (s.card : WithBot ℕ) := by
    rw [degree_eq_natDegree (mul_ne_zero (mul_ne_zero hL hR) (pow_ne_zero _ hz)),
      natDegree_mul (mul_ne_zero hL hR) (pow_ne_zero _ hz),natDegree_mul hL hR,
      natDegree_pow,ht,hs]
    simp only [L,R,natDegree_X_add_C,mul_one,Nat.cast_lt]
    exact_mod_cast (show 1+1+expo p < p by omega)
  have heq : L * R * L ^ expo p = L * R * R ^ expo p := by
    apply eq_of_degrees_lt_of_eval_finset_eq s
      (bound L (natDegree_X_add_C _) hL) (bound R (natDegree_X_add_C _) hR)
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    simp only [L,R,eval_mul,eval_pow,eval_add,eval_X,eval_C]
    by_cases hx : ((i : K)+W)*((i : K)+W^2) = 0
    · simp [hx]
    rw [h i hx]
  have hid := congrArg (eval (-W)) (mul_left_cancel₀ (mul_ne_zero hL hR) heq)
  have hz : -W + W^2 ≠ 0 := by intro h';apply hneq;linear_combination h'
  simp [L,R,he'] at hid
  exact pow_ne_zero (expo p) hz hid.symm

lemma obstruction (hp : 7 ≤ p) (h9 : p%9=1 ∨ p%9=8)
    (all : ∀ q : ℕ, q.Prime → q < p → ∃ t : ZMod q, (p : ZMod q) = t^3) :
    False := by
  let K := AlgebraicClosure (ZMod p)
  obtain ⟨w,hw⟩ := eis_exists_W p
  have hw' : w^2 ≠ w := eis_W_sq_ne_W hw (eis_three_ne_zero (q:=p) (by omega))
  obtain ⟨x,hx,hneq⟩ := missing hp hw'
  obtain ⟨a,b,ha,hb,hline⟩ := ShortHexagon.short (p:ℤ) (x:ℤ) (by omega)
  let z : EisensteinInt := ⟨a,b⟩
  have hz : 0 < z.norm := ha
  have hl : z.norm ≤ p := hb
  have he : (a : K) = (x : K)*b := by
    have H := (CharP.intCast_eq_zero_iff K p _).mpr hline
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast] at H
    exact sub_eq_zero.mp H
  have hbn : (b : K) ≠ 0 := by
    intro hzero
    have haz : (a : K) = 0 := by rw [he,hzero,mul_zero]
    obtain ⟨u,hu⟩ := (CharP.intCast_eq_zero_iff K p _).mp haz
    obtain ⟨v,hv⟩ := (CharP.intCast_eq_zero_iff K p _).mp hzero
    have hid : z.norm = (p:ℤ)^2 * ShortHexagon.Q u v := by
      change a^2-a*b+b^2 = _
      rw [hu,hv]
      unfold ShortHexagon.Q
      ring
    have hpp : (0:ℤ) < (p:ℤ) := by omega
    have hu' : 0 < ShortHexagon.Q u v := pos_of_mul_pos_right (hid ▸ hz) (sq_nonneg _)
    have h₁ := Int.mul_le_mul_of_nonneg_left (show 1 ≤ ShortHexagon.Q u v by omega)
      (sq_nonneg (p:ℤ))
    nlinarith
  have left : eisHom w hw z = (b : K)*((x : K)+w) := by
    change (a : K)+(b : K)*w = _
    rw [he]
    ring
  have right : eisHom w hw z.conj = (b : K)*((x : K)+w^2) := by
    rw [eisHom_conj]
    change (a : K)-(b : K)-(b : K)*w = _
    rw [he]
    linear_combination -(b : K)*hw
  have hlt : z.norm < p := by
    apply lt_of_le_of_ne hl
    intro h
    have hm := eisHom_mul_conj w hw z
    rw [left,right,h,Int.cast_natCast,CharP.cast_eq_zero K p] at hm
    rw [mul_mul_mul_comm] at hm
    exact mul_ne_zero (mul_ne_zero hbn hbn) hx hm
  have hy := small_norm (p:=p) (by omega) (six (by omega) h9) w hw all z hz hlt
  unfold good at hy
  rw [left,right,mul_pow,mul_pow] at hy
  exact hneq (mul_left_cancel₀ (pow_ne_zero _ hbn) hy)

end ShortCube

theorem OMA.solution : OMA.R_mse_3587363_R1_H2_R1_H1_R2.H1 := by
  intro p j a hp hlarge _ _ _ _ _ _ h9 he
  have : Fact p.Prime := ⟨hp⟩
  have h3 : ¬3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  apply ShortCube.obstruction (p:=p) (by omega) (by omega)
  intro q hq hlt
  refine ⟨a,?_⟩
  have hd : q ∣ (p+j).factorial := Nat.dvd_factorial hq.pos (by omega)
  have hh := congrArg (Nat.cast : ℕ → ZMod q) he
  simpa only [Nat.cast_add,Nat.cast_pow,(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_add] using hh

