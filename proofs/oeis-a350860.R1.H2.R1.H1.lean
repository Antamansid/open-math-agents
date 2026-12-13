import OMAReductions.R_oeis_a350860_R1_H2_R1

/-! A bit in position i represents an achievable sum i.
The large mask bounds the square roots by 1500 for existence only.
A separate small mask covers all possible roots for testing the eight exclusions. -/
namespace TwoBiquadrates
def layer (B d : ℕ) : ℕ → ℕ
  | 0 => B
  | k+1 => layer B d k ||| (B <<< ((k+1)^d))

def mark : List ℕ → ℕ
  | [] => 0
  | n::l => (1 <<< n) ||| mark l


def stripes : ℕ → ℕ
  | 0 => 1
  | k+1 => stripes k ||| (stripes k <<< (16*2^k))

def good := layer (layer (layer (layer 1 2 1500) 2 1500) 4 63) 4 63
def gaps := [23,44,71,79,184,519,599,4024]
def little := layer (layer (layer (layer 1 2 63) 2 63) 4 7) 4 7

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 10000 in
theorem check : (good ||| mark gaps ||| stripes 20) % (1 <<< 16777216) =
    (1 <<< 16777216)-1 := by decide +kernel

theorem upper : ∀ i ∈ gaps, little.testBit i = false := by decide +kernel


theorem decode (B d k n : ℕ) (p : 0 < d) :
    (layer B d k).testBit n = true ↔ ∃ x ≤ k, ∃ t, B.testBit t = true ∧ n=t+x^d := by
  induction k with
  | zero =>
    rw [layer]
    simp [Nat.zero_pow p]
  | succ k ih =>
    rw [layer,Nat.testBit_or,Bool.or_eq_true,ih,Nat.testBit_shiftLeft,
      Bool.and_eq_true_iff,decide_eq_true_eq]
    constructor
    · rintro (⟨x,l,t,h,e⟩|⟨a,b⟩)
      · exact ⟨x,by omega,t,h,e⟩
      · exact ⟨k+1,le_rfl,_,b,by omega⟩
    · rintro ⟨x,l,t,h,e⟩
      rcases l.eq_or_lt with g|g
      · right
        subst x
        exact ⟨by omega,by rwa [e,Nat.add_sub_cancel]⟩
      · exact Or.inl ⟨x,by omega,t,h,e⟩

theorem runs (a b n : ℕ) :
    (layer (layer (layer (layer 1 2 a) 2 a) 4 b) 4 b).testBit n = true ↔
      ∃ w ≤ b, ∃ x ≤ b, ∃ y ≤ a, ∃ z ≤ a, n=w^4+x^4+y^2+z^2 := by
  have one (i : ℕ) : (1:ℕ).testBit i = true ↔ i=0 := by
    rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]
  simp only [decode _ 4 _ _ (by decide),decode _ 2 _ _ (by decide),one]
  constructor
  · rintro ⟨w,hw,u,⟨x,hx,v,⟨y,hy,r,⟨z,hz,t,ht,f⟩,g⟩,e⟩,h⟩
    exact ⟨w,hw,x,hx,y,hy,z,hz,by omega⟩
  · rintro ⟨w,hw,x,hx,y,hy,z,hz,h⟩
    exact ⟨w,hw,_,⟨x,hx,_,⟨y,hy,_,⟨z,hz,0,rfl,rfl⟩,rfl⟩,rfl⟩,by omega⟩

theorem marks (l : List ℕ) (n : ℕ) : (mark l).testBit n = true → n ∈ l := by
  induction l with
  | nil => simp [mark]
  | cons i l ih =>
    rw [mark,Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
      decide_eq_true_eq]
    rintro (h|h)
    · exact List.mem_cons.mpr (Or.inl h.symm)
    · exact List.mem_cons.mpr (Or.inr (ih h))

theorem stripe (k n : ℕ) : (stripes k).testBit n = true → 16 ∣ n := by
  induction k generalizing n with
  | zero =>
    rw [stripes,show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow,decide_eq_true_eq]
    rintro rfl
    simp
  | succ k ih =>
    rw [stripes,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
      Bool.and_eq_true_iff,decide_eq_true_eq]
    rintro (h|⟨l,h⟩)
    · exact ih n h
    · have a := dvd_add (ih _ h) (dvd_mul_right 16 (2^k))
      rwa [Nat.sub_add_cancel l] at a


theorem bit_full (v N n : ℕ) (h : v % (1 <<< N) = (1 <<< N)-1) (l : n < N) :
    v.testBit n = true := by
  rw [Nat.shiftLeft_eq,one_mul] at h
  have t := congrArg (fun u : ℕ => u.testBit n) h
  change (v % 2^N).testBit n = (2^N-1).testBit n at t
  rwa [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true l,Bool.true_and] at t

theorem classify : ∀ n : ℕ, n < 16777216 → ¬ 16 ∣ n →
    ((¬∃ w x y z : ℕ, n=w^4+x^4+y^2+z^2) ↔ n ∈ [23,44,71,79,184,519,599,4024]) := by
  intro n hn div
  change _ ↔ n ∈ gaps
  constructor
  · intro non
    have t := bit_full _ _ _ check hn
    rw [Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at t
    rcases t with (h|h)|h
    · obtain ⟨w,_,x,_,y,_,z,_,e⟩ := (runs 1500 63 n).mp h
      exact (non ⟨w,x,y,z,e⟩).elim
    · exact marks _ _ h
    · exact (div (stripe _ _ h)).elim
  · intro inlist
    rintro ⟨w,x,y,z,e⟩
    have le : n ≤ 4024 := (by decide : ∀ a ∈ gaps, a ≤ 4024) n inlist
    have bw (i : ℕ) (u : i^4 ≤ n) : i ≤ 7 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 8 ≤ i by omega) 4
      omega
    have byz (i : ℕ) (u : i^2 ≤ n) : i ≤ 63 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 64 ≤ i by omega) 2
      omega
    have h := (runs 63 7 n).mpr ⟨w,bw w (by omega),x,bw x (by omega),y,byz y (by omega),
      z,byz z (by omega),e⟩
    change little.testBit n = true at h
    rw [upper n inlist] at h
    contradiction

end TwoBiquadrates

theorem OMA.solution : OMA.R_oeis_a350860_R1_H2_R1.H1 := by
  exact TwoBiquadrates.classify

