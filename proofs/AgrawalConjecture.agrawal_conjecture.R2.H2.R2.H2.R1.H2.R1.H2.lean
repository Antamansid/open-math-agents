import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H2_R1

/-! Check both residue classes in 64 blocks of 512 pairs, using the kernel. -/

namespace PellGate
open OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H2_R1

def pass (p : ℕ) : Bool := p == 1093 || (2^(p-1)) % (p^2) != 1

def block (j : ℕ) : Bool :=
  (List.range 512).all fun k =>
    let i := 512*j+k
    pass (8*i+3) && pass (8*i+5)



set_option maxHeartbeats 3000000 in
lemma group0 : (List.range 8).all (fun t => block (0 + t)) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma group1 : (List.range 8).all (fun t => block (8 + t)) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma group2 : (List.range 8).all (fun t => block (16 + t)) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma group3 : (List.range 8).all (fun t => block (24 + t)) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma group4 : (List.range 8).all (fun t => block (32 + t)) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma group5 : (List.range 8).all (fun t => block (40 + t)) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma group6 : (List.range 8).all (fun t => block (48 + t)) = true := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma group7 : (List.range 8).all (fun t => block (56 + t)) = true := by decide +kernel

lemma checked (j : ℕ) (hj : j < 64) : block j = true := by
  have h : ∀ i < 8, (List.range 8).all (fun t => block (8*i + t)) = true := by
    intro i hi
    interval_cases i
    · exact group0
    · exact group1
    · exact group2
    · exact group3
    · exact group4
    · exact group5
    · exact group6
    · exact group7
  have ht := List.all_eq_true.mp (h (j/8) (by omega)) (j%8)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rwa [Nat.div_add_mod] at ht

lemma keep {p : ℕ} (h : pass p = true) (hp : 3 ≤ p)
    (hw : 2^(p-1) ≡ 1 [MOD p^2]) : p = 1093 := by
  have he : 2^(p-1) % (p^2) = 1 := by
    change 2^(p-1) % (p^2) = 1 % (p^2) at hw
    rwa [Nat.mod_eq_of_lt (by nlinarith : 1 < p^2)] at hw
  simpa [pass,he] using h

theorem finite : H2 := by
  intro p h h8 hw
  let j := p/4096
  let k := (p/8)%512
  have hj : j < 64 := by unfold j; omega
  have hk : k < 512 := Nat.mod_lt _ (by decide)
  have both : pass (8*(512*j+k)+3) = true ∧ pass (8*(512*j+k)+5) = true := by
    have := checked j hj
    rw [block,List.all_eq_true] at this
    exact Bool.and_eq_true_iff.mp (this k (List.mem_range.mpr hk))
  apply keep _ (by omega) hw
  unfold j k at both
  rcases h8 with h8|h8
  · rw [show 8*(512*(p/4096)+p/8%512)+3=p by omega] at both
    exact both.1
  · rw [show 8*(512*(p/4096)+p/8%512)+5=p by omega] at both
    exact both.2

end PellGate

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R2_H2_R2_H2_R1_H2_R1.H2 := PellGate.finite
