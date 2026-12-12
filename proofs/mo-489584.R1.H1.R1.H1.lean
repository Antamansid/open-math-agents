import OMAReductions.R_mo_489584_R1_H1_R1

/-! Difference multiplicity and strict correction at every tied prefix optimum. -/

open OMA.S_mo_489584 OMA.R_mo_489584_R1

-- Source: https://lefttosolve.com/p/mo-489584.R1.H1
-- Proofs of the difference bounds by @para1lel, desk notes 922857 and 923108.
-- Statements due to JetfiRex on MathOverflow, question 489584.
namespace CoinDistances

theorem no_three_equal_differences {S : Set ℕ} (hu : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a + D < c)
    {x y z d : ℕ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hd : 0 < d)
    (sx : x ∈ S) (sxd : x+d ∈ S) (sy : y ∈ S) (syd : y+d ∈ S)
    (sz : z ∈ S) (szd : z+d ∈ S) : False := by
  let step := x+y+d
  have extend {u : ℕ} (hyu : y < u) (su : u ∈ S) (sud : u+d ∈ S) :
      u+step ∈ S ∧ u+step+d ∈ S := by
    have shift {b : ℕ} (hbu : b < u) (sb : b ∈ S) (sbd : b+d ∈ S) : b+(u+d) ∈ S :=
      pair_forces hu sb sud sbd su (by omega) (by omega) (by omega) (by omega)
    have ux := shift (show x < u by omega) sx sxd
    have uy := shift hyu sy syd
    have ht : x+(y+(u+d)) ∈ S :=
      pair_forces hu sx uy sy ux (by omega) (by omega) (by omega) (by omega)
    have htd : (x+d)+(y+(u+d)) ∈ S :=
      pair_forces hu sxd uy syd ux (by omega) (by omega) (by omega) (by omega)
    constructor
    · simpa only [step, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht
    · simpa only [step, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htd
  have prog (n : ℕ) : z+n*step ∈ S ∧ z+n*step+d ∈ S := by
    induction n with
    | zero => simpa using And.intro sz szd
    | succ n ih =>
      have next := extend (show y < z+n*step by omega) ih.1 ih.2
      simpa only [Nat.succ_mul, ← Nat.add_assoc] using next
  have hstep : 0 < step := by dsimp [step]; omega
  obtain ⟨a, _, gap⟩ := hg (z+step)
  have hupper := Nat.lt_mul_div_succ a hstep
  have hlower := Nat.mul_div_le a step
  have hcoin := (prog (a/step+1)).1
  rw [Nat.mul_comm (a/step+1) step] at hcoin
  have hcontra := gap _ hcoin (by omega)
  rw [Nat.mul_add, Nat.mul_one] at hcontra
  omega

theorem no_two_equal_coin_differences {S : Set ℕ} (hu : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a + D < c)
    {x y d : ℕ} (hx : 0 < x) (hxy : x < y) (hd : 0 < d) (sd : d ∈ S)
    (sx : x ∈ S) (sxd : x+d ∈ S) (sy : y ∈ S) (syd : y+d ∈ S) : False := by
  have sp : x + (y+d) ∈ S :=
    pair_forces hu sx syd sxd sy (by omega) (by omega) (by omega) (by omega)
  have spd : (x + (y+d)) + d ∈ S :=
    pair_forces hu sp sd sxd syd (by omega) (by omega) (by omega) (by omega)
  exact no_three_equal_differences hu hg hx hxy (by omega) hd sx sxd sy syd sp spd

end CoinDistances


theorem OMA.solution : OMA.R_mo_489584_R1_H1_R1.H1 := by
  intro S pos gaps uni H
  let T := {a : ℕ | a ∈ S ∧ a ≤ H}
  refine ⟨?_,?_,?_⟩
  · intro x y z d xy yz hd hx hxd hy hyd hz hzd
    exact CoinDistances.no_three_equal_differences uni gaps (pos _ hx.1) xy yz hd
      hx.1 hxd.1 hy.1 hyd.1 hz.1 hzd.1
  · intro x y d xy hd sd hx hxd hy hyd
    exact CoinDistances.no_two_equal_coin_differences uni gaps (pos _ hx.1) xy hd
      sd.1 hx.1 hxd.1 hy.1 hyd.1
  intro v n vn top cap P L R l r ne eq opt
  have weaken (A : Multiset ℕ) (h : IsRep P n A) : IsRep S n A :=
    ⟨fun a ha => (h.1 a ha).1.1,h.2⟩
  obtain ⟨M,rep,best,unique⟩ := uni n (by omega)
  have short : M.card < L.card := by
    refine lt_of_le_of_ne (best L (weaken L l)) ?_
    intro e
    exact ne ((unique L (weaken L l) e.symm).trans
      (unique R (weaken R r) (eq.symm.trans e.symm)).symm)
  have existsBig : ∃ y ∈ M, v < y := by
    by_contra! h
    have old : IsRep P n M :=
      ⟨fun a ha => ⟨⟨rep.1 a ha,(h a ha).trans (vn.le.trans cap)⟩,h a ha⟩,rep.2⟩
    exact (not_le_of_gt short) (opt M old)
  obtain ⟨y,hy,large⟩ := existsBig
  have ys := rep.1 y hy
  have yn : y ≤ n := (Multiset.le_sum_of_mem hy).trans_eq rep.2
  obtain ⟨A,rfl⟩ := Multiset.exists_cons_of_mem hy
  have sum : y+A.sum = n := by simpa using rep.2
  have rem : IsRep P (n-y) A := by
    refine ⟨?_,by omega⟩
    intro a ha
    have le := Multiset.le_sum_of_mem ha
    exact ⟨⟨rep.1 _ (Multiset.mem_cons_of_mem ha),by omega⟩,by omega⟩
  rw [Multiset.card_cons] at short
  refine ⟨y,⟨ys,yn.trans cap⟩,large,yn,A,rem,short,?_⟩
  intro z hz vz zn diff B b
  have alt : IsRep S n (z ::ₘ B) := by
    refine ⟨?_,by rw [Multiset.sum_cons,b.2]; omega⟩
    intro a ha
    rcases Multiset.mem_cons.mp ha with rfl|ha
    · exact hz.1
    · exact (b.1 _ ha).1.1
  have e := best _ alt
  simp only [Multiset.card_cons] at e
  by_contra! h
  have same := unique _ alt (by simp only [Multiset.card_cons]; omega)
  have mem : z ∈ y ::ₘ A := same ▸ Multiset.mem_cons_self z B
  exact (not_le_of_gt vz) (rem.1 _ ((Multiset.mem_cons.mp mem).resolve_left diff)).2

