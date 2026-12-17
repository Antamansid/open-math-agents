import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R2

/-! Chain descent on affine residue classes with explicit kernel checks.
For n congruent to 2 mod 3 the odd predecessor is smaller, so strong
induction removes this entire class from the computational obligation.
The word realization and periodicity arguments adapt our earlier work
on this leaf, using the imported slope theorem of @ubuwaits. -/

open Function

namespace CollatzCycleDescent

def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def dropsBelow (bound : ℕ) : ℕ → ℕ → Bool
  | 0, x => x < bound
  | f + 1, x => (x < bound) || dropsBelow bound f (step x)

lemma dropsBelow_sound {bound fuel x : ℕ} (h : dropsBelow bound fuel x = true) :
    ∃ i ≤ fuel, step^[i] x < bound := by
  induction fuel generalizing x with
  | zero =>
    exact ⟨0, le_rfl, of_decide_eq_true h⟩
  | succ f ih =>
    simp only [dropsBelow, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, of_decide_eq_true h⟩
    · obtain ⟨i, hi, hlt⟩ := ih h
      exact ⟨i + 1, Nat.succ_le_succ hi, by simpa [iterate_succ_apply] using hlt⟩

def nextSlope (a b : ℕ) := if b%2=0 then a else 3*a

def tree : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, r, _, b, _ => dropsBelow r 300 b
  | k+1, r, p, b, a =>
    (decide (b < r) && decide (a ≤ p)) ||
    (tree k r (2*p) (step b) (nextSlope a b) &&
     tree k (r+p) (2*p) (step (b+a)) (nextSlope a (b+a)))

theorem next_eq (a b x : ℕ) :
    step (b + a*(2*x)) = step b + nextSlope a b*x := by
  rw [show a*(2*x)=2*(a*x) by ring]
  unfold nextSlope step
  by_cases h : b%2=0
  · rw [if_pos h,if_pos h,if_pos (by omega)]
    omega
  · rw [if_neg h,if_neg h,if_neg (by omega),mul_assoc]
    omega

theorem tree_sound (k r p b a : ℕ) (h : tree k r p b a = true)
    (x : ℕ) (hx : x < 2^k) : ∃ i, step^[i] (b+a*x) < r+p*x := by
  induction k generalizing r p a b x with
  | zero =>
    have ex : x=0 := by simp at hx; exact hx
    simp only [tree] at h
    obtain ⟨i,_,hi⟩ := dropsBelow_sound h
    exact ⟨i,by simpa [ex] using hi⟩
  | succ k ih =>
    rw [tree,Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨hu,hv⟩ := Bool.and_eq_true _ _ |>.mp h
      have hl := of_decide_eq_true hu
      have hh := Nat.mul_le_mul_right x (of_decide_eq_true hv)
      exact ⟨0, Nat.add_lt_add_of_lt_of_le hl hh⟩
    obtain ⟨h0,h1⟩ := Bool.and_eq_true _ _ |>.mp h
    rw [pow_succ] at hx
    have hl : x/2 < 2^k := by omega
    by_cases hpar : x%2=0
    · obtain ⟨i,hi⟩ := ih _ _ _ _ h0 (x/2) hl
      refine ⟨i+1,?_⟩
      rw [iterate_succ_apply, show b+a*x=b+a*(2*(x/2)) by rw [show 2*(x/2)=x by omega],
        next_eq, show p*x=2*p*(x/2) by rw [mul_comm 2 p,mul_assoc,show 2*(x/2)=x by omega]]
      exact hi
    · obtain ⟨i,hi⟩ := ih _ _ _ _ h1 (x/2) hl
      refine ⟨i+1,?_⟩
      have he (m t : ℕ) : m+t*x=m+t+t*(2*(x/2)) := by
        conv_lhs => rw [show x=1+2*(x/2) by omega]
        ring
      rw [iterate_succ_apply,he b a,next_eq,he r p,← mul_assoc p,mul_comm p 2]
      exact hi

theorem combine (k r p b a : ℕ)
    (h₁ : tree k r (2*p) (step b) (nextSlope a b) = true)
    (h₂ : tree k (r+p) (2*p) (step (b+a)) (nextSlope a (b+a)) = true) :
    tree (k+1) r p b a = true := by
  rw [tree,h₁,h₂]
  simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block0 : tree 16 4 6 2 3 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block1 : tree 11 7 192 10 243 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block2 : tree 8 103 1536 445 6561 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block3 : tree 8 871 1536 11177 19683 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block4 : tree 9 487 768 1390 2187 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block5 : tree 10 295 384 562 729 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block6 : tree 12 55 96 47 81 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block7 : tree 9 31 768 91 2187 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block8 : tree 8 415 1536 1777 6561 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block9 : tree 8 1183 1536 15173 19683 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block10 : tree 10 223 384 425 729 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block11 : tree 8 127 1536 1640 19683 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block12 : tree 8 895 1536 3827 6561 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block13 : tree 7 511 3072 9841 59049 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block14 : tree 7 2047 3072 118097 177147 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block15 : tree 8 1279 1536 16402 19683 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block16 : tree 9 319 768 911 2187 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block17 : tree 8 703 1536 3007 6561 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block18 : tree 8 1471 1536 18863 19683 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block19 : tree 11 79 192 101 243 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block20 : tree 10 175 384 334 729 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block21 : tree 9 367 768 1048 2187 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block22 : tree 8 751 1536 9638 19683 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block23 : tree 8 1519 1536 6493 6561 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block24 : tree 13 19 48 11 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block25 : tree 12 43 96 37 81 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block26 : tree 10 91 384 175 729 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block27 : tree 8 283 1536 3644 19683 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block28 : tree 8 1051 1536 4495 6561 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block29 : tree 9 667 768 1903 2187 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block30 : tree 11 187 192 238 243 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block31 : tree 15 13 12 10 9 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem checked : tree 17 4 3 4 3 = true :=
  (combine 16 4 3 4 3
    block0
    (combine 15 7 6 11 9
    (combine 14 7 12 17 27
    (combine 13 7 24 26 81
    (combine 12 7 48 13 81
    (combine 11 7 96 20 243
    block1
    (combine 10 103 192 395 729
    (combine 9 103 384 593 2187
    (combine 8 103 768 890 6561
    block2
    block3)
    block4)
    block5))
    block6)
    (combine 12 31 48 161 243
    (combine 11 31 96 242 729
    (combine 10 31 192 121 729
    (combine 9 31 384 182 2187
    block7
    (combine 8 415 768 3554 6561
    block8
    block9))
    block10)
    (combine 10 127 192 1457 2187
    (combine 9 127 384 2186 6561
    (combine 8 127 768 1093 6561
    block11
    block12)
    (combine 8 511 768 13121 19683
    (combine 7 511 1536 19682 59049
    block13
    block14)
    block15))
    (combine 9 319 384 1822 2187
    block16
    (combine 8 703 768 6014 6561
    block17
    block18))))
    (combine 11 79 96 202 243
    block19
    (combine 10 175 192 668 729
    block20
    (combine 9 367 384 2096 2187
    block21
    (combine 8 751 768 6425 6561
    block22
    block23))))))
    (combine 13 19 24 22 27
    block24
    (combine 12 43 48 74 81
    block25
    (combine 11 91 96 233 243
    (combine 10 91 192 350 729
    block26
    (combine 9 283 384 1619 2187
    (combine 8 283 768 2429 6561
    block27
    block28)
    block29))
    block30))))
    block31))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra0 : tree 13 3 48 2 27 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra1 : tree 8 27 1536 121 6561 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra2 : tree 8 795 1536 10205 19683 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra3 : tree 9 411 768 1174 2187 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra4 : tree 10 219 384 418 729 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra5 : tree 11 123 192 157 243 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra6 : tree 12 75 96 64 81 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra7 : tree 11 15 192 20 243 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra8 : tree 9 111 768 319 2187 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra9 : tree 8 495 1536 2119 6561 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra10 : tree 8 1263 1536 16199 19683 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra11 : tree 10 303 384 577 729 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra12 : tree 9 63 768 182 2187 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra13 : tree 8 447 1536 5741 19683 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra14 : tree 8 1215 1536 5194 6561 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra15 : tree 8 255 1536 3280 19683 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra16 : tree 7 1023 3072 59048 177147 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra17 : tree 7 2559 3072 49207 59049 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra18 : tree 8 639 1536 8201 19683 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra19 : tree 8 1407 1536 6014 6561 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra20 : tree 8 159 1536 2051 19683 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra21 : tree 8 927 1536 3964 6561 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra22 : tree 9 543 768 1549 2187 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra23 : tree 10 351 384 668 729 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra24 : tree 10 39 384 76 729 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra25 : tree 9 231 768 661 2187 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra26 : tree 8 615 1536 2632 6561 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra27 : tree 8 1383 1536 17738 19683 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra28 : tree 11 135 192 172 243 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra29 : tree 12 87 96 74 81 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra30 : tree 15 9 12 7 9 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem extra31 : tree 16 6 6 3 3 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem second : tree 17 3 3 3 3 = true :=
  (combine 16 3 3 3 3
    (combine 15 3 6 5 9
    (combine 14 3 12 8 27
    (combine 13 3 24 4 27
    extra0
    (combine 12 27 48 47 81
    (combine 11 27 96 71 243
    (combine 10 27 192 107 729
    (combine 9 27 384 161 2187
    (combine 8 27 768 242 6561
    extra1
    extra2)
    extra3)
    extra4)
    extra5)
    extra6))
    (combine 13 15 24 53 81
    (combine 12 15 48 80 243
    (combine 11 15 96 40 243
    extra7
    (combine 10 111 192 425 729
    (combine 9 111 384 638 2187
    extra8
    (combine 8 495 768 4238 6561
    extra9
    extra10))
    extra11))
    (combine 11 63 96 485 729
    (combine 10 63 192 728 2187
    (combine 9 63 384 364 2187
    extra12
    (combine 8 447 768 3827 6561
    extra13
    extra14))
    (combine 9 255 384 4373 6561
    (combine 8 255 768 6560 19683
    extra15
    (combine 7 1023 1536 39365 59049
    extra16
    extra17))
    (combine 8 639 768 5467 6561
    extra18
    extra19)))
    (combine 10 159 192 607 729
    (combine 9 159 384 911 2187
    (combine 8 159 768 1367 6561
    extra20
    extra21)
    extra22)
    extra23)))
    (combine 12 39 48 67 81
    (combine 11 39 96 101 243
    (combine 10 39 192 152 729
    extra24
    (combine 9 231 384 1322 2187
    extra25
    (combine 8 615 768 5264 6561
    extra26
    extra27)))
    extra28)
    extra29)))
    extra30)
    extra31)

theorem finite_descent {x : ℕ} (h₂ : 2 ≤ x) (hmax : x ≤ 393219)
    (hmod : x%3 ≠ 2) : ∃ i, step^[i] x < x := by
  by_cases he : x = 393219
  · subst x
    obtain ⟨i,_,hi⟩ := dropsBelow_sound (bound:=393219) (fuel:=300) (x:=393219)
      (by decide +kernel)
    exact ⟨i,hi⟩
  by_cases h : x%3 = 1
  · have hh := tree_sound 17 4 3 4 3 checked ((x-4)/3) (by omega)
    rwa [show 4+3*((x-4)/3)=x by omega] at hh
  · have hh := tree_sound 17 3 3 3 3 second ((x-3)/3) (by omega)
    rwa [show 3+3*((x-3)/3)=x by omega] at hh

end CollatzCycleDescent

open Finset Function

namespace CollatzCycleEquation

def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def oddPositions (n k : ℕ) : Finset ℕ :=
  (range k).filter (fun i => (step^[i] n) % 2 = 1)

def numerator (n : ℕ) (S : Finset ℕ) : ℕ :=
  3 ^ S.card * n + ∑ i ∈ S, 2 ^ i * 3 ^ (S.filter fun j => i < j).card

lemma numerator_insert_last {n k : ℕ} {S : Finset ℕ} (hS : S ⊆ range k) :
    numerator n (insert k S) = 3 * numerator n S + 2 ^ k := by
  have hn : k ∉ S := fun hk => (Nat.lt_irrefl k) (mem_range.mp (hS hk))
  have hl : (insert k S).filter (fun j => k < j) = ∅ := by
    apply eq_empty_iff_forall_notMem.2
    intro j hj
    obtain ⟨hj, hjk⟩ := mem_filter.mp hj
    rcases mem_insert.mp hj with rfl | hj
    · exact (lt_irrefl _) hjk
    · exact (not_lt_of_ge (mem_range.mp (hS hj)).le) hjk
  have hterm (i : ℕ) (hi : i ∈ S) :
      2 ^ i * 3 ^ ((insert k S).filter fun j => i < j).card =
      3 * (2 ^ i * 3 ^ (S.filter fun j => i < j).card) := by
    rw [filter_insert, if_pos (mem_range.mp (hS hi)), card_insert_of_notMem, pow_succ]
    · ring
    · exact fun hk => hn (mem_filter.mp hk).1
  unfold numerator
  rw [card_insert_of_notMem hn, sum_insert hn, hl, card_empty, pow_zero, mul_one,
    sum_congr rfl hterm, ← mul_sum, pow_succ]
  ring

lemma oddPositions_succ (n k : ℕ) :
    oddPositions n (k + 1) =
      if step^[k] n % 2 = 1 then insert k (oddPositions n k) else oddPositions n k := by
  simp only [oddPositions, range_add_one, filter_insert]

/-- Any integral solution of the affine word equation must realize the word. -/
theorem realizes {n k y : ℕ} {S : Finset ℕ} (hS : S ⊆ range k)
    (hy : 2 ^ k * y = numerator n S) :
    step^[k] n = y ∧ oddPositions n k = S := by
  induction k generalizing y S with
  | zero =>
    have hs : S = ∅ := subset_empty.mp (by simpa using hS)
    subst S
    exact ⟨by simpa [numerator] using hy.symm, by simp [oddPositions]⟩
  | succ k ih =>
    let U := S.erase k
    have hU : U ⊆ range k := by
      intro i hi
      obtain ⟨hne, his⟩ := mem_erase.mp hi
      have hir := mem_range.mp (hS his)
      exact mem_range.mpr (by omega)
    rw [pow_succ, Nat.mul_assoc] at hy
    by_cases hk : k ∈ S
    · have hSU : insert k U = S := insert_erase hk
      rw [← hSU, numerator_insert_last hU] at hy
      have hd : 2 ^ k ∣ 3 * numerator n U + 2 ^ k := ⟨2 * y, hy.symm⟩
      have hc : (2 ^ k).Coprime 3 := Nat.Coprime.pow_left k (by decide)
      obtain ⟨x, hx⟩ := hc.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left (dvd_refl _)).mpr hd)
      obtain ⟨hx', hword⟩ := ih hU hx.symm
      have hxy : 2 * y = 3 * x + 1 := by
        rw [hx, show 3 * (2 ^ k * x) + 2 ^ k = 2 ^ k * (3 * x + 1) by ring] at hy
        exact Nat.eq_of_mul_eq_mul_left (by positivity) hy
      have hpx : x % 2 = 1 := by omega
      constructor
      · rw [iterate_succ_apply', hx', step, if_neg (by omega)]
        omega
      · rw [oddPositions_succ, hx', if_pos hpx, hword, hSU]
    · have hSU : U = S := erase_eq_of_notMem hk
      rw [← hSU] at hy
      obtain ⟨hx', hword⟩ := ih hU hy
      have hpx : (2 * y) % 2 ≠ 1 := by omega
      constructor
      · rw [iterate_succ_apply', hx', step, if_pos (by omega)]
        omega
      · rw [oddPositions_succ, hx', if_neg hpx, hword, hSU]



end CollatzCycleEquation

open Finset Function

namespace CollatzCycleEquation

open OMA.R_Erdos1135_erdos_1135_R2

theorem step_eq (v : ℕ) :
    step v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2 := rfl

theorem finite_convergence {n : ℕ} (hpos : 0 < n) (hmax : n ≤ 393219) :
    ∃ i, step^[i] n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 1
    · exact ⟨0, h⟩
    by_cases hr : n%3 = 2
    · let m := (2*n-1)/3
      have hm : 0 < m ∧ m < n := by unfold m; omega
      have hs : step m = n := by
        unfold step m
        rw [if_neg (by omega)]
        omega
      obtain ⟨j,hj⟩ := ih m hm.2 hm.1 (by omega)
      cases j with
      | zero =>
        have he : n = 2 := hs.symm.trans (by rw [show m = 1 from hj]; rfl)
        exact ⟨1,by rw [he]; rfl⟩
      | succ j =>
        rw [iterate_succ_apply, hs] at hj
        exact ⟨j,hj⟩
    · obtain ⟨i, hi⟩ := CollatzCycleDescent.finite_descent (by omega : 2 ≤ n) hmax hr
      change step^[i] n < n at hi
      obtain ⟨j, hj⟩ := ih _ hi (shortcut_positive step_eq hpos i) (hi.le.trans hmax)
      exact ⟨j + i, by rwa [iterate_add_apply]⟩

private lemma iterate_one_le_two (i : ℕ) : step^[i] 1 ≤ 2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    have hp := shortcut_positive step_eq (by decide : 0 < 1) i
    rw [iterate_succ_apply']
    interval_cases step^[i] 1 <;> decide

private lemma period_mul {n k : ℕ} (h : step^[k] n = n) (t : ℕ) :
    step^[k * t] n = n := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.mul_succ, iterate_add_apply, h, ih]

theorem cycle_avoids_checked_range {B n k : ℕ} (hn : 2 < n) (hk : 0 < k)
    (hfix : step^[k] n = n)
    (hconv : ∀ x, 0 < x → x < B → ∃ j, step^[j] x = 1)
    (i : ℕ) : B ≤ step^[i] n := by
  by_contra! hsmall
  obtain ⟨j, hj⟩ := hconv _ (shortcut_positive step_eq (by omega) i) hsmall
  have hsum : step^[j + i] n = 1 := by rwa [iterate_add_apply]
  have hle : j + i ≤ k * (j + i) := le_mul_of_one_le_left (by omega) hk
  have hn' := period_mul hfix (j + i)
  have heq : k * (j + i) = (k * (j + i) - (j + i)) + (j + i) :=
    (Nat.sub_add_cancel hle).symm
  rw [heq, iterate_add_apply, hsum] at hn'
  exact (not_le_of_gt hn) (hn' ▸ iterate_one_le_two _)

theorem cycle_avoids_small {n k : ℕ} (hn : 2 < n) (hk : 0 < k)
    (hfix : step^[k] n = n) (i : ℕ) : 393220 ≤ step^[i] n :=
  cycle_avoids_checked_range hn hk hfix
    (fun _ hx hmax => finite_convergence hx (by omega)) i

theorem cycle_slope_bound {n k : ℕ} (hn : 2 < n) (hk : 0 < k)
    (hfix : step^[k] n = n) :
    2 ^ k * 393220 ^ (oddPositions n k).card ≤ 1179661 ^ (oddPositions n k).card := by
  have h := slope_upper 393220 (fun i => step^[i] n) (oddPositions n)
    (shortcut_rec step_eq n) (fun _ => rfl) (cycle_avoids_small hn hk hfix) k
  rw [hfix, mul_right_comm (2 ^ k) n] at h
  exact le_of_mul_le_mul_right h (by omega)

end CollatzCycleEquation

open CollatzCycleEquation

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H2_R2_H2_R2.H1 := by
  intro k n S hn hsub hk he
  obtain ⟨hfix,hword⟩ := realizes (n := n) (y:=n) hsub he
  have h := cycle_slope_bound (by omega : 2 < n) hk hfix
  rwa [hword] at h
