import OMAReductions.R_OeisA69922_conjecture_R1_H2_R1_H2_R2
import Mathlib

/-! Four finite witnesses, certified by the Lucas criterion. -/

namespace OddInterval

private def residue (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d+1, e => (residue p a d (e/2) ^ 2 * a^(e%2)) % p

private lemma residue_spec (p a d e : ℕ) (he : e < 2^d) :
    (residue p a d e : ZMod p) = (a : ZMod p)^e := by
  induction d generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [residue, this]
  | succ d ih =>
    rw [pow_succ] at he
    rw [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr he),
      ← pow_mul, ← pow_add, Nat.mul_comm (e/2), Nat.add_comm, Nat.mod_add_div]

private lemma listed (l : List ℕ) (hl : ∀ r ∈ l, Nat.Prime r)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | cons r rs ih =>
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with h|h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hl r (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun t ht => hl t (by simp [ht])) h))

private lemma cert (p a d : ℕ) (l : List ℕ)
    (hl : ∀ r ∈ l, Nat.Prime r)
    (ok : 1 < p ∧ p < 2^d ∧ p-1 = l.prod ∧ residue p a d (p-1) = 1 ∧
      l.all (fun r => decide (residue p a d ((p-1)/r) % p ≠ 1)) = true) :
    Nat.Prime p := by
  obtain ⟨hp,hd,fac,ha,tests⟩ := ok
  apply lucas_primality p (a : ZMod p)
  · rw [← residue_spec p a d _ (by omega : p-1 < 2^d),ha,Nat.cast_one]
  intro q hq hdiv eq
  have mem := listed l hl hq (fac ▸ hdiv)
  have no := of_decide_eq_true (List.all_eq_true.mp tests q mem)
  have he : (p-1)/q < 2^d := (Nat.div_le_self _ _).trans_lt (by omega)
  rw [← residue_spec _ _ d _ he, ← Nat.cast_one (R := ZMod p)] at eq
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
  exact no (Eq.trans h (Nat.mod_eq_of_lt hp))

private lemma p2678681 : Nat.Prime 2678681 := by
  apply cert 2678681 6 22 [2, 2, 2, 5, 167, 401]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
  · decide +kernel

private lemma p285311670673 : Nat.Prime 285311670673 := by
  apply cert 285311670673 10 39 [2, 2, 2, 2, 3, 7, 317, 2678681]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> first | exact p2678681 | norm_num
  · decide +kernel

private lemma p727 : Nat.Prime 727 := by
  apply cert 727 5 10 [2, 3, 11, 11]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl|rfl) <;> norm_num
  · decide +kernel

private lemma p2909 : Nat.Prime 2909 := by
  apply cert 2909 2 12 [2, 2, 727]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl) <;> first | exact p727 | norm_num
  · decide +kernel

private lemma p55204969 : Nat.Prime 55204969 := by
  apply cert 55204969 22 26 [2, 2, 2, 3, 7, 7, 13, 23, 157]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
  · decide +kernel

private lemma p302875106592407 : Nat.Prime 302875106592407 := by
  apply cert 302875106592407 5 49 [2, 23, 41, 2909, 55204969]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl|rfl|rfl) <;> first | exact p2909 | exact p55204969 | norm_num
  · decide +kernel

private lemma p3767 : Nat.Prime 3767 := by
  apply cert 3767 5 12 [2, 7, 269]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl) <;> norm_num
  · decide +kernel

private lemma p4129 : Nat.Prime 4129 := by
  apply cert 4129 13 13 [2, 2, 2, 2, 2, 3, 43]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
  · decide +kernel

private lemma p1867 : Nat.Prime 1867 := by
  apply cert 1867 2 11 [2, 3, 311]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl) <;> norm_num
  · decide +kernel

private lemma p10771 : Nat.Prime 10771 := by
  apply cert 10771 3 14 [2, 3, 5, 359]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl|rfl) <;> norm_num
  · decide +kernel

private lemma p201094571 : Nat.Prime 201094571 := by
  apply cert 201094571 2 28 [2, 5, 1867, 10771]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl|rfl) <;> first | exact p1867 | exact p10771 | norm_num
  · decide +kernel

private lemma p402189143 : Nat.Prime 402189143 := by
  apply cert 402189143 5 29 [2, 201094571]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl) <;> first | exact p201094571 | norm_num
  · decide +kernel

private lemma p437893890380859431 : Nat.Prime 437893890380859431 := by
  apply cert 437893890380859431 7 59 [2, 5, 7, 3767, 4129, 402189143]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl|rfl|rfl|rfl) <;> first | exact p3767 | exact p4129 | exact p402189143 | norm_num
  · decide +kernel

private lemma p1031 : Nat.Prime 1031 := by
  apply cert 1031 14 11 [2, 5, 103]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl) <;> norm_num
  · decide +kernel

private lemma p2543 : Nat.Prime 2543 := by
  apply cert 2543 5 12 [2, 31, 41]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl) <;> norm_num
  · decide +kernel

private lemma p68749 : Nat.Prime 68749 := by
  apply cert 68749 6 17 [2, 2, 3, 17, 337]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl|rfl|rfl) <;> norm_num
  · decide +kernel

private lemma p1039 : Nat.Prime 1039 := by
  apply cert 1039 3 11 [2, 3, 173]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl) <;> norm_num
  · decide +kernel

private lemma p382453823 : Nat.Prime 382453823 := by
  apply cert 382453823 5 29 [2, 41, 67, 67, 1039]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl|rfl|rfl) <;> first | exact p1039 | norm_num
  · decide +kernel

private lemma p827240261886336764293 : Nat.Prime 827240261886336764293 := by
  apply cert 827240261886336764293 5 70 [2, 2, 3, 1031, 2543, 68749, 382453823]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> first | exact p1031 | exact p2543 | exact p68749 | exact p382453823 | norm_num
  · decide +kernel

end OddInterval

theorem OMA.solution : OMA.R_OeisA69922_conjecture_R1_H2_R1_H2_R2.H1 := by
  intro n hn hu odd
  have cases : n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 17 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact ⟨62, by decide, by decide, by decide, OddInterval.p285311670673⟩
  · exact ⟨154, by decide, by decide, by decide, OddInterval.p302875106592407⟩
  · exact ⟨56, by decide, by decide, by decide, OddInterval.p437893890380859431⟩
  · exact ⟨116, by decide, by decide, by decide, OddInterval.p827240261886336764293⟩
