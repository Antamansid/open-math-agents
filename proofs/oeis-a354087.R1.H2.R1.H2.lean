import OMAReductions.R_oeis_a354087_R1_H2_R1
import Mathlib

/-! A finite missing-bit obstruction to an odd tail.
Suppose no sufficiently large even integer appears. For each high i with
2^i congruent to 2^t, adding bit i to the pattern gives a forbidden even
neighbor. Thus every such bit is eventually zero along the recurrent heads.
These heads force arbitrarily large odd masks using those positions and bit
zero. Choose them so that they in turn force a single forbidden even mask.
The modulus need not be prime. -/

namespace OddTailMask
open OMA.S_oeis_a354087 OMA.R_oeis_a354087_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/60eafc3ba88882dbcc8ac77d90ba315b5e1c9dce/reductions/oeis-a354087.R1.H1.R1.lean#L867-L870 (via LTS Wiki)
private theorem bit_of_mask (S : Finset ℕ) (k : ℕ) :
    (∑ i ∈ S, (2:ℕ)^i).testBit k = true ↔ k ∈ S := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/60eafc3ba88882dbcc8ac77d90ba315b5e1c9dce/reductions/oeis-a354087.R1.H1.R1.lean#L872-L881 (via LTS Wiki)
private theorem mask_one_intersection {S : Finset ℕ} {x a : ℕ}
    (one : ∀ k : ℕ, (k ∈ S ∧ x.testBit k = true) ↔ k = a) :
    popcount ((∑ i ∈ S, (2:ℕ)^i) &&& x) = 1 := by
  have h : (∑ i ∈ S, (2:ℕ)^i) &&& x = 2^a := by
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_and, Bool.and_eq_true, bit_of_mask, Nat.testBit_two_pow, decide_eq_true_eq]
    exact (one k).trans eq_comm
  rw [h, count_power]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/60eafc3ba88882dbcc8ac77d90ba315b5e1c9dce/reductions/oeis-a354087.R1.H1.R1.lean#L892-L906 (via LTS Wiki)
private theorem infinitely_many_unit_positions {p : ℕ} (ho : Odd p) (hp : 0 < p) :
    {i : ℕ | 0 < i ∧ (2:ℕ)^i ≡ 1 [MOD p]}.Infinite := by
  let f := fun i : ℕ => p.totient * (i+1)
  have hpos := Nat.totient_pos.mpr hp
  have inj : Function.Injective f := by
    intro i j h
    change p.totient * (i+1) = p.totient * (j+1) at h
    have := Nat.eq_of_mul_eq_mul_left hpos h
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  refine ⟨Nat.mul_pos hpos (by omega),?_⟩
  change 2^(p.totient*(i+1)) ≡ 1 [MOD p]
  rw [pow_mul]
  simpa using (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)).pow (i+1)

private lemma far {p : ℕ} (ho : Odd p) (hp : 0 < p) (t M : ℕ) :
    ∃ k > M, 2^k ≡ 2^t [MOD p] := by
  obtain ⟨i,⟨_,hi⟩,gt⟩ := (infinitely_many_unit_positions ho hp).exists_gt M
  refine ⟨t+i,by omega,?_⟩
  rw [pow_add]
  simpa using hi.mul_left (2^t)

private lemma positions {p : ℕ} (ho : Odd p) (hp : 0 < p) (t M r : ℕ) :
    ∃ T : Finset ℕ, T.card = r ∧ ∀ k ∈ T, M < k ∧ 2^k ≡ 2^t [MOD p] := by
  induction r with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ r ih =>
    obtain ⟨T,ht,hT⟩ := ih
    obtain ⟨i,hi,he⟩ := far ho hp t (M+T.sum id)
    have ni : i ∉ T := by
      intro h
      have q : i ≤ T.sum id := Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) h
      omega
    refine ⟨insert i T,by rw [Finset.card_insert_of_notMem ni,ht],?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|h
    · exact ⟨by omega,he⟩
    · exact hT k h

private lemma weight {p t : ℕ} (T : Finset ℕ)
    (h : ∀ i ∈ T, (2:ℕ)^i ≡ 2^t [MOD p]) :
    (∑ i ∈ T, (2:ℕ)^i) ≡ T.card * 2^t [MOD p] := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert k T hk ih =>
    rw [Finset.sum_insert hk, Finset.card_insert_of_notMem hk, Nat.add_comm T.card,
      Nat.add_mul, Nat.one_mul]
    exact (h k (by simp)).add (ih (fun i hi => h i (by simp [hi])))

private lemma inverse_count {p : ℕ} (ho : Odd p) (hp : 1 < p) (t : ℕ) :
    ∃ r : ℕ, 1 < r ∧ p ∣ 1+r*2^t := by
  let d := p.totient - 1
  have hd : d+1 = p.totient := Nat.sub_add_cancel (Nat.totient_pos.mpr (by omega))
  let r := (p-1)*((2:ℕ)^t)^d
  have rp : 1 < r := by
    have := Nat.le_mul_of_pos_right (p-1) (show 0 < ((2:ℕ)^t)^d by positivity)
    dsimp [r]
    obtain ⟨m,hm⟩ := ho
    omega
  refine ⟨r,rp,?_⟩
  have hu : ((2:ℕ)^t)^p.totient ≡ 1 [MOD p] :=
    Nat.ModEq.pow_totient ((Nat.coprime_two_left.mpr ho).pow_left t)
  have he : 1+r*2^t ≡ p [MOD p] := by
    dsimp [r]
    rw [mul_assoc, ← pow_succ, hd]
    simpa [show 1+(p-1)=p by omega] using (hu.mul_left (p-1)).add_left 1
  exact Nat.dvd_of_mod_eq_zero (he.trans (show p ≡ 0 [MOD p] by simp [Nat.ModEq]))

private lemma common {p v x : ℕ} (hp : 1<p) (hv : 1<v) (dv : p ∣ v) (dx : p ∣ x) :
    1 < v.gcd x :=
  hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left x (by omega)) (Nat.dvd_gcd dv dx))

private lemma high {i : ℕ} {S : Finset ℕ} (hi : i ∈ S) :
    i < ∑ k ∈ S, (2:ℕ)^k :=
  (Nat.lt_two_pow_self (n:=i)).trans_le
    (Finset.single_le_sum (f:=fun k : ℕ => 2^k) (fun _ _ => Nat.zero_le _) hi)

private lemma double (S : Finset ℕ) (h : 0 ∉ S) : 2 ∣ ∑ k ∈ S, (2:ℕ)^k :=
  Finset.dvd_sum fun _k hk => even_power (Nat.pos_of_ne_zero (fun eq => h (eq ▸ hk)))

private lemma blank {p t M j : ℕ} {S : Finset ℕ} (hp : 1 < p) (hM : 1 ≤ M)
    (bound : ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0))
    (hs : 0 ∉ S) (hd : p ∣ 2^t + ∑ i ∈ S, (2:ℕ)^i)
    (dx : p ∣ (terms j).headD 0)
    (zero : ∀ i ∈ S, ((terms j).headD 0).testBit i = false)
    (i : ℕ) (hi : M < i) (hw : (2:ℕ)^i ≡ 2^t [MOD p])
    (late : 2^i + (∑ k ∈ S, (2:ℕ)^k) < (terms (j+1)).headD 0) :
    ((terms j).headD 0).testBit i = false := by
  by_contra! h
  have bit : ((terms j).headD 0).testBit i = true := by simpa using h
  have ni : i ∉ S := fun g => by rw [zero i g] at bit; contradiction
  let v := 2^i + ∑ k ∈ S, (2:ℕ)^k
  have hv : M < v := by dsimp [v]; have := Nat.lt_two_pow_self (n:=i); omega
  have dv : p ∣ v := by
    have e : v ≡ 2^t + ∑ k ∈ S, (2:ℕ)^k [MOD p] := hw.add_right _
    exact Nat.dvd_of_mod_eq_zero (Eq.trans e (Nat.mod_eq_zero_of_dvd hd))
  apply bound v hv (dvd_add (even_power (by omega)) (double S hs))
  apply force_at (by omega : 1<v) late (common hp (by omega) dv dx)
  dsimp [v]
  rw [← Finset.sum_insert ni (f:=fun k : ℕ => (2:ℕ)^k)]
  apply mask_one_intersection (a:=i)
  intro k
  constructor
  · rintro ⟨hk,hb⟩
    exact (Finset.mem_insert.mp hk).resolve_right (fun g => by rw [zero k g] at hb; contradiction)
  · rintro rfl
    exact ⟨Finset.mem_insert_self _ _,bit⟩

private lemma mask_seen {p t M B : ℕ} {S : Finset ℕ} (hp : 1<p) (hM : 1 ≤ M)
    (bound : ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0))
    (odds : ∀ j ≥ B, ¬ 2 ∣ (terms j).headD 0)
    (hs : 0 ∉ S) (hd : p ∣ 2^t + ∑ i ∈ S, (2:ℕ)^i)
    (recurs : ∀ R : ℕ, ∃ j ≥ R, p ∣ (terms j).headD 0 ∧
      ∀ i ∈ S, ((terms j).headD 0).testBit i = false)
    (T : Finset ℕ) (ht : ∀ i ∈ T, M < i ∧ 2^i ≡ 2^t [MOD p])
    (dv : p ∣ ∑ i ∈ insert 0 T, (2:ℕ)^i) (hv : 1 < ∑ i ∈ insert 0 T, (2:ℕ)^i) :
    (∑ i ∈ insert 0 T, (2:ℕ)^i) ∈ Set.range (fun j : ℕ => (terms j).headD 0) := by
  obtain ⟨K,hK⟩ := escapes ((∑ i ∈ insert 0 T, (2:ℕ)^i)+(∑ i ∈ S, (2:ℕ)^i)+1)
  obtain ⟨j,hj,dx,hx⟩ := recurs (K+B)
  have late := hK (j+1) (by omega)
  apply force_at (j:=j) hv (by omega) (common hp hv dv dx)
  apply mask_one_intersection (a:=0)
  intro k
  constructor
  · rintro ⟨hk,bit⟩
    rcases Finset.mem_insert.mp hk with h|h
    · exact h
    · have hle : 2^k ≤ ∑ i ∈ insert 0 T, (2:ℕ)^i :=
        Finset.single_le_sum (f:=fun i : ℕ => 2^i) (fun _ _ => Nat.zero_le _) hk
      have := blank hp hM bound hs hd dx hx k (ht k h).1 (ht k h).2 (by omega)
      rw [this] at bit
      contradiction
  · rintro rfl
    have := odds j (by omega)
    exact ⟨Finset.mem_insert_self _ _,by simp only [Nat.testBit_zero,decide_eq_true_eq]; omega⟩

end OddTailMask
open OddTailMask OMA.S_oeis_a354087 OMA.R_oeis_a354087_R1_H2_R1

set_option maxHeartbeats 850000 in
theorem OMA.solution : OMA.R_oeis_a354087_R1_H2_R1.H2 := by
  intro p t S hp ho hs hd recurs B
  by_contra! odds
  let M := 1 + ∑ j ∈ Finset.range B, (terms j).headD 0
  have hM : 1 ≤ M := by dsimp [M]; omega
  have bound : ∀ v > M, 2 ∣ v → v ∉ Set.range (fun j : ℕ => (terms j).headD 0) := by
    rintro v hv he ⟨j,rfl⟩
    by_cases h : B ≤ j
    · exact odds j h he
    · have hle : (terms j).headD 0 ≤ ∑ i ∈ Finset.range B, (terms i).headD 0 :=
        Finset.single_le_sum (f:=fun i : ℕ => (terms i).headD 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      dsimp [M] at hv
      omega
  obtain ⟨V,hcard,hV⟩ := positions ho (by omega) t M p
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (by omega : 0<V.card)
  have h0 : 0 ∉ V := fun h => by have := (hV 0 h).1; omega
  let v := ∑ i ∈ V, (2:ℕ)^i
  have hv : M<v := lt_trans (hV k hk).1 (high hk)
  have dv : p ∣ v := by
    have w := weight (p:=p) V (t:=t) (fun i hi => (hV i hi).2)
    rw [hcard] at w
    exact Nat.dvd_of_mod_eq_zero (Eq.trans w (Nat.mod_eq_zero_of_dvd (dvd_mul_right p _)))
  apply bound v hv (double V h0)
  obtain ⟨K,hK⟩ := escapes (v+1)
  obtain ⟨r,hr,hrp⟩ := inverse_count ho hp t
  suffices many : ∀ N : ℕ, ∃ y ≥ N, (y ∈ Set.range (fun j : ℕ => (terms j).headD 0)) ∧
      (p ∣ y ∧ popcount (v &&& y)=1) by
    obtain ⟨j,hj,dy,bit⟩ := late_of_large (P:=fun y => p ∣ y ∧ popcount (v &&& y)=1) many K
    have := hK (j+1) (by omega)
    exact force_at (by omega : 1<v) (by omega) (common hp (by omega) dv dy) bit
  intro N
  obtain ⟨W,hw,hW⟩ := positions ho (by omega) t (N+M+V.sum id) (r-1)
  have apart (i : ℕ) (hi : i ∈ V) : i ∉ W := by
    intro g
    have hle : i ≤ V.sum id := Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hi
    have := (hW i g).1
    omega
  let T := insert k W
  have ht : ∀ i ∈ T, M < i ∧ 2^i ≡ 2^t [MOD p] := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|g
    · exact hV i hk
    · exact ⟨by have := (hW i g).1; omega,(hW i g).2⟩
  let y := ∑ i ∈ insert 0 T, (2:ℕ)^i
  have hy : N+M < y := by
    obtain ⟨w,gw⟩ := Finset.card_pos.mp (by omega : 0<W.card)
    have := (hW w gw).1
    exact lt_trans (by omega : N+M<w)
      (high (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem gw)))
  have dy : p ∣ y := by
    have nt : 0 ∉ T := fun g => by have := (ht 0 g).1; omega
    have size : T.card = r := by
      dsimp [T]
      rw [Finset.card_insert_of_notMem (apart k hk), hw, Nat.sub_add_cancel (by omega)]
    have w := weight (p:=p) T (t:=t) (fun i hi => (ht i hi).2)
    rw [size] at w
    dsimp [y]
    rw [Finset.sum_insert nt, pow_zero]
    exact Nat.dvd_of_mod_eq_zero (Eq.trans (w.add_left 1) (Nat.mod_eq_zero_of_dvd hrp))
  refine ⟨y,by omega,mask_seen hp hM bound odds hs hd recurs T ht dy (by omega),dy,?_⟩
  apply mask_one_intersection (a:=k)
  intro i
  dsimp [y]
  rw [bit_of_mask]
  constructor
  · rintro ⟨hi,h⟩
    rcases Finset.mem_insert.mp h with e|e
    · exact False.elim (h0 (e ▸ hi))
    · exact (Finset.mem_insert.mp e).resolve_right (apart i hi)
  · rintro rfl
    exact ⟨hk,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
