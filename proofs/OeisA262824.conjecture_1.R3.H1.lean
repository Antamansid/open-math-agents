import OMAReductions.R_OeisA262824_conjecture_1_R3

namespace ShortCube
-- Shifted bitmap approach following @Pixelstorm44, OeisA262824.conjecture_1.R2.
def spread (s : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (s <<< f k) ||| spread s f k

-- Bits relative to the first square of a block of length 2^k.
def sq : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, a =>
    let b := a + 2^k
    sq k a ||| (sq k b <<< (b*b - a*a))

def W : ℕ := sq 11 0 ||| (sq 8 2048 <<< 4194304)
def X : ℕ := spread W (fun i => i*i*i) 175
def Y : ℕ := spread X (fun i => 2*i*i*i) 139
def Z (m : ℕ) : ℕ := spread Y (fun i => m*i*i*i) 6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem bits :
    let b := (1:ℕ) <<< 5308416
    (Z 3 &&& Z 4 &&& Z 5 &&& Z 6) % b = b-1 := by decide +kernel
theorem squares (k a n : ℕ) (h : (sq k a).testBit n = true) :
    ∃ w : ℕ, n + a*a = w^2 := by
  induction k generalizing a n with
  | zero =>
    rw [sq,← pow_zero (2:ℕ),Nat.testBit_two_pow,decide_eq_true_eq] at h
    exact ⟨a,by rw [← h,zero_add,pow_two]⟩
  | succ k ih =>
    rw [sq,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih a n h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨w,hw⟩ := ih _ _ h.2
    have le : a*a ≤ (a+2^k)*(a+2^k) := Nat.mul_self_le_mul_self (Nat.le_add_right _ _)
    exact ⟨w,by omega⟩

theorem ws (n : ℕ) (h : W.testBit n = true) : ∃ w : ℕ, n = w^2 := by
  have H (a b : ℕ) (e : b = a*a)
      (U : (sq 8 a <<< b).testBit n = true) : ∃ w : ℕ, n = w^2 := by
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at U
    obtain ⟨w,hw⟩ := squares _ _ _ U.2
    exact ⟨w,by omega⟩
  rw [W,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · simpa using squares _ _ _ h
  exact H 2048 4194304 rfl h

theorem sound (s : ℕ) (f : ℕ → ℕ) (k n : ℕ) (h : (spread s f k).testBit n = true) :
    ∃ i < k, ∃ t : ℕ, s.testBit t = true ∧ t + f i = n := by
  induction k with
  | zero => simp [spread] at h
  | succ k ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨k,by omega,n-f k,h.2, Nat.sub_add_cancel h.1⟩
    obtain ⟨i,hi,t,ht,e⟩ := ih h
    exact ⟨i,by omega,t,ht,e⟩

theorem selected (m n b : ℕ) (hm : m ∈ ({3,4,5,6} : Finset ℕ)) (hn : n < b)
    (h : (Z 3 &&& Z 4 &&& Z 5 &&& Z 6) % (1 <<< b) = (1 <<< b)-1) :
    (Z m).testBit n = true := by
  rw [Nat.shiftLeft_eq,one_mul] at h
  have H := congrArg (fun s : ℕ => s.testBit n) h
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_and,
    decide_eq_true hn,Bool.true_and,Bool.and_eq_true] at H
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact H.1.1.1
  · exact H.1.1.2
  · exact H.1.2
  · exact H.2

theorem small : ∀ m ∈ ({3,4,5,6} : Finset ℕ), ∀ n : ℕ, n < 5308416 →
    ∃ w x y z : ℕ, z ≤ 5 ∧ n = w^2+x^3+2*y^3+m*z^3 := by
  intro m hm n hn
  have ht := selected m n _ hm hn bits
  obtain ⟨z,hz,t,h,e⟩ := sound Y (fun i => m*i*i*i) 6 n ht
  obtain ⟨y,_,u,hu,ey⟩ := sound X (fun i => 2*i*i*i) 139 t h
  obtain ⟨x,_,s,hs,ex⟩ := sound W (fun i => i*i*i) 175 u hu
  obtain ⟨w,hw⟩ := ws s hs
  exact ⟨w,x,y,z,by omega,by rw [← e,← ey,← ex,hw]; ring⟩
end ShortCube
theorem OMA.solution : OMA.R_OeisA262824_conjecture_1_R3.H1 := ShortCube.small
