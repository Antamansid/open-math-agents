import OMAReductions.R_oeis_a338119_R2_H1_R1
import Mathlib

/-! A338119, compressed square masks and reconstruction. -/
open OMA.S_oeis_a338119
namespace FourCoverage
def holes : List ℕ := [1,15,22,23,27,31,36,37,38,183,193,223,237,254,279,283,285,310,311,325,331,343,349,358,359,379,381,389,399,421,429,430,436,447,463,465,471,475,479,483,503,511,513,516,523,541,547,553,555,556,557,559,563,565,566,598,599,603,604,611,625,631,639,645,647,649,651,661,663,4823,5439,5693,6133,6197,6267,6543,6575,6589,6869,7033,7443,7753,7823,7839,8003,8181,8205,8299,8503,8559,8583,8629,8651,8759,8853,8861,8869,8899,9193,9255,9263,9411,9571,9589,9645,9651,9707,9787,9833,9893,9981,10193,10299,10301,10323,10333,10435,10476,10501,10573,10785,10801,10813,10839]

def flags : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| flags xs

def skip : ℕ → ℕ
  | 0 => 5
  | i+1 => let m := skip i; m ||| (m <<< (8 <<< i))

def sq : ℕ → ℕ
  | 0 => 1
  | w+1 => sq w ||| (1 <<< ((w+1)^2))

def row (m : ℕ) : ℕ → ℕ
  | 0 => m
  | v+1 => row m v ||| (m <<< (2*(v+1)^2))

def block (d m : ℕ) : ℕ → ℕ
  | 0 => m <<< (d^2)
  | u+1 => block d m u ||| (row m (u+1) <<< (2*(u+1)^2+(d-(u+1))^2))

def full (m : ℕ) := block 2 m 2 ||| block 8 m 8 ||| block 32 m 32 |||
  block 128 m 128 ||| block 512 m 512

def want : ℕ := (1 <<< 1000001) - 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem covered : ((full (sq 1000) ||| skip 17 ||| flags holes) &&& want) = want := by
  decide +kernel


theorem leftshift {m d n : ℕ} (h : (m <<< d).testBit n = true) :
    d ≤ n ∧ m.testBit (n-d) = true := by
  simpa only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] using h

theorem single {n k : ℕ} (h : ((1:ℕ) <<< k).testBit n = true) : n = k := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at h
  simp_all [eq_comm]

theorem flags_sound {l : List ℕ} {n : ℕ} (h : (flags l).testBit n = true) : n ∈ l := by
  induction l with
  | nil => simp [flags] at h
  | cons a t ih =>
    rw [flags,Nat.testBit_or,Bool.or_eq_true] at h
    exact List.mem_cons.mpr (h.imp single ih)

theorem skip_sound {i n : ℕ} (h : (skip i).testBit n = true) : n%8 = 0 ∨ n%8 = 2 := by
  induction i generalizing n with
  | zero =>
    rw [skip,show 5 = ((1:ℕ) <<< 0) ||| (1 <<< 2) by decide,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h <;> have := single h <;> omega
  | succ i ih =>
    rw [skip,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ih h
    obtain ⟨hl,hh⟩ := leftshift h
    have := ih hh
    rw [Nat.shiftLeft_eq] at hl this
    omega

theorem sq_sound {w n : ℕ} (h : (sq w).testBit n = true) : ∃ t : ℕ, n = t^2 := by
  induction w with
  | zero =>
    exact ⟨0,single (k := 0^2) h⟩
  | succ w ih =>
    rw [sq,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim ih fun he => ⟨w+1,single he⟩

theorem row_sound {w u n : ℕ} (h : (row (sq w) u).testBit n = true) :
    ∃ v t : ℕ, v ≤ u ∧ n = 2*v^2+t^2 := by
  induction u with
  | zero =>
    obtain ⟨t,he⟩ := sq_sound h
    exact ⟨0,t,le_rfl,by simpa using he⟩
  | succ u ih =>
    rw [row,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨v,t,hv,he⟩ := ih h
      exact ⟨v,t,by omega,he⟩
    obtain ⟨hl,hh⟩ := leftshift h
    obtain ⟨t,he⟩ := sq_sound hh
    exact ⟨u+1,t,le_rfl,by omega⟩

theorem block_sound {w d u n : ℕ} (h : (block d (sq w) u).testBit n = true) :
    ∃ a v t : ℕ, a ≤ u ∧ v ≤ a ∧ n = 2*a^2+(d-a)^2+2*v^2+t^2 := by
  induction u with
  | zero =>
    rw [block] at h
    obtain ⟨hl,hh⟩ := leftshift h
    obtain ⟨t,he⟩ := sq_sound hh
    exact ⟨0,0,t,le_rfl,le_rfl,by simp; omega⟩
  | succ u ih =>
    rw [block,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨a,v,t,ha,hv,he⟩ := ih h
      exact ⟨a,v,t,by omega,hv,he⟩
    obtain ⟨hl,hh⟩ := leftshift h
    obtain ⟨v,t,hv,he⟩ := row_sound hh
    exact ⟨u+1,v,t,le_rfl,hv,by omega⟩


theorem reconstruct {n d k u v w : ℕ} (hk : 0 < k) (hd : 2*d = 4^k)
    (hu : u ≤ d) (hv : v ≤ u) (he : n = 2*u^2+(d-u)^2+2*v^2+w^2) : Rep n := by
  refine ⟨u+v,u-v,d-u,w,k,hk,by omega,?_⟩
  rw [he]
  nlinarith [congrArg (· ^ 2) (show u = u-v+v by omega),congrArg (· ^ 2) (show u+v = u-v+v+v by omega)]

theorem full_sound {n w : ℕ} (h : (full (sq w)).testBit n = true) : Rep n := by
  have use_block {d : ℕ} (k : ℕ) (hk : 0 < k) (hd : 2*d = 4^k)
      (hb : (block d (sq w) d).testBit n = true) : Rep n := by
    obtain ⟨u,v,t,hu,hv,he⟩ := block_sound hb
    exact reconstruct hk hd hu hv he
  simp only [full,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with (((h|h)|h)|h)|h
  · exact use_block 1 (by decide) (by decide) h
  · exact use_block 2 (by decide) (by decide) h
  · exact use_block 3 (by decide) (by decide) h
  · exact use_block 4 (by decide) (by decide) h
  · exact use_block 5 (by decide) (by decide) h

theorem finite_cover :
    ∃ T : Finset ℕ, T.card ≤ 124 ∧ (∀ n ∈ T, n ≤ 10839) ∧
      ∀ n : ℕ, n ≤ 1000000 → n ∈ S → n ∈ T := by
  refine ⟨holes.toFinset,?_,?_,?_⟩
  · decide +kernel
  · intro n hn
    have hh : holes.all (fun a => decide (a ≤ 10839)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hh n (List.mem_toFinset.mp hn))
  intro n hn hs
  obtain ⟨_,h0,h2,hbad⟩ := hs
  have hw : want.testBit n = true := by
    rw [want,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega)]
  have he := congrArg (fun m : ℕ => m.testBit n) covered
  simp only [Nat.testBit_and,hw,Bool.and_true,Nat.testBit_or,Bool.or_eq_true] at he
  rcases he with (hr|hsk)|hh
  · exact (hbad (full_sound hr)).elim
  · exact ((skip_sound hsk).elim h0 h2).elim
  · exact List.mem_toFinset.mpr (flags_sound hh)

end FourCoverage


theorem OMA.solution : OMA.R_oeis_a338119_R2_H1_R1.H1 := FourCoverage.finite_cover
