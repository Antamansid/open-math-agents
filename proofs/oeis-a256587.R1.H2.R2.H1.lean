import OMAReductions.R_oeis_a256587_R1_H2_R2
import Mathlib
/-!
Bounded-coordinate certificates for the weighted part of A256587.
The shift-union argument follows @Pixelstorm44, Left to Solve PR 32285.
-/
namespace SunCover
def value (i : ℕ) := (i+1)*(i+2)/4

def layer (count weight seed : ℕ) :=
  (List.range count).foldr (fun i acc => (seed <<< (weight*value i)) ||| acc) 0

def mask (a b c t : ℕ) := layer t c
  (layer (if b = 1 then 2048 else 1449) b
    (layer (if a = 1 then 2048 else 1449) a 1))

open OMA.R_oeis_a256587_R1 (fromLayer lastBit)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert0 : mask 1 1 2 12 % 2^1048576 = 2^1048576-1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert1 : mask 1 1 3 13 % 2^1048576 = 2^1048576-1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert2 : mask 1 1 4 12 % 2^1048576 = 2^1048576-1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert3 : mask 1 1 5 12 % 2^1048576 = 2^1048576-1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert4 : mask 1 1 6 15 % 2^1048576 = 2^1048576-1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert5 : mask 1 1 8 12 % 2^1048576 = 2^1048576-1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert6 : mask 1 1 9 13 % 2^1048576 = 2^1048576-1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem cert7 : mask 2 2 1 22 % 2^1048576 = 2^1048576-1 := by decide +kernel

lemma extract {a b c t n : ℕ} (hn : n < 1048576)
    (h : mask a b c t % 2^1048576 = 2^1048576-1) :
    ∃ i j k : ℕ, k < t ∧ n = a*value i+b*value j+c*value k := by
  have hh := congrArg (fun x : ℕ => x.testBit n) h
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
    decide_eq_true hn,Bool.true_and] at hh
  unfold mask layer at hh
  obtain ⟨k,hk,h1,h⟩ := fromLayer hh
  obtain ⟨j,_,h2,h⟩ := fromLayer h
  obtain ⟨i,_,h3,h⟩ := fromLayer h
  have := lastBit h
  exact ⟨i,j,k,hk,by omega⟩

end SunCover

open SunCover

theorem OMA.solution : OMA.R_oeis_a256587_R1_H2_R2.H1 := by
  intro ad had n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at had
  rcases had with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨i,j,k,hk,he⟩ := extract hn cert0
    exact ⟨i,j,k,by omega,by change n = 1*(value i+value j)+2*value k; rw [mul_add]; exact he⟩
  · obtain ⟨i,j,k,hk,he⟩ := extract hn cert1
    exact ⟨i,j,k,by omega,by change n = 1*(value i+value j)+3*value k; rw [mul_add]; exact he⟩
  · obtain ⟨i,j,k,hk,he⟩ := extract hn cert2
    exact ⟨i,j,k,by omega,by change n = 1*(value i+value j)+4*value k; rw [mul_add]; exact he⟩
  · obtain ⟨i,j,k,hk,he⟩ := extract hn cert3
    exact ⟨i,j,k,by omega,by change n = 1*(value i+value j)+5*value k; rw [mul_add]; exact he⟩
  · obtain ⟨i,j,k,hk,he⟩ := extract hn cert4
    exact ⟨i,j,k,by omega,by change n = 1*(value i+value j)+6*value k; rw [mul_add]; exact he⟩
  · obtain ⟨i,j,k,hk,he⟩ := extract hn cert5
    exact ⟨i,j,k,by omega,by change n = 1*(value i+value j)+8*value k; rw [mul_add]; exact he⟩
  · obtain ⟨i,j,k,hk,he⟩ := extract hn cert6
    exact ⟨i,j,k,by omega,by change n = 1*(value i+value j)+9*value k; rw [mul_add]; exact he⟩
  · obtain ⟨i,j,k,hk,he⟩ := extract hn cert7
    exact ⟨i,j,k,by omega,by change n = 2*(value i+value j)+1*value k; rw [mul_add]; exact he⟩
