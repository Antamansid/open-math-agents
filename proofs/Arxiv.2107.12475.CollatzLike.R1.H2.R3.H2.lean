import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3

/-! Block linearization at precision twice the current ternary depth. -/

namespace TernaryTree

theorem per (d : ℕ) : 4^(3^d) ≡ 1 [MOD 3^(d+1)] := by
  induction d with
  | zero => decide
  | succ d ih =>
    have pp : 1 ≤ 4^(3^d) := Nat.succ_le_of_lt (by positivity)
    obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' pp).mp ih.symm
    have e : 4^(3^d) = 1+3^(d+1)*v := by omega
    rw [pow_succ 3 d,pow_mul,e]
    symm
    apply (Nat.modEq_iff_dvd' (show 1 ≤ (1+3^(d+1)*v)^3 from Nat.succ_le_of_lt (by positivity))).mpr
    refine ⟨v+3^(d+1)*v^2+3^(d+1)*3^d*v^3,?_⟩
    rw [show (1+3^(d+1)*v)^3 = 1 + 3^(d+1+1)*(v+3^(d+1)*v^2+3^(d+1)*3^d*v^3) by
      rw [pow_succ 3 (d+1),pow_succ 3 d]; ring]
    omega



theorem power_linear (h c w : ℕ) :
    (1+h*c)^w ≡ 1+h*c*w [MOD h*h] := by
  induction w with
  | zero => simp [Nat.ModEq]
  | succ w ih =>
    rw [pow_succ]
    refine (ih.mul_right _).trans ?_
    have e : (1+h*c*w)*(1+h*c) = 1+h*c*(w+1) + (h*h)*(c*c*w) := by ring
    rw [e]
    exact Nat.add_mul_mod_self_left _ _ _

theorem linear_block : ∀ b d w : ℕ,
    let h := 3^(d+1)
    let c := (4^(3^d)-1)/h
    4^(b+3^d*w) / h % h = (4^b / h + 4^b*c*w) % h := by
  intro b d w h c
  have pos : 0 < h := by unfold h; positivity
  have ge : 1 ≤ 4^(3^d) := Nat.succ_le_of_lt (by positivity)
  have dvd := (Nat.modEq_iff_dvd' ge).mp (per d).symm
  have base : 4^(3^d) = 1+h*c := by
    have e : h*c = 4^(3^d)-1 := Nat.mul_div_cancel' dvd
    omega
  have e : 4^(b+3^d*w) ≡ 4^b + h*(4^b*c*w) [MOD h*h] := by
    rw [pow_add 4 b,pow_mul 4,base,show 4^b + h*(4^b*c*w)=4^b*(1+h*c*w) by ring]
    exact (power_linear h c w).mul_left _
  have g : 4^(b+3^d*w) / h % h = (4^b+h*(4^b*c*w))/h % h := by
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self (4^b+h*(4^b*c*w))]
    exact congrArg (fun z => z / h) (show 4^(b+3^d*w)%(h*h)=(4^b+h*(4^b*c*w))%(h*h) from e)
  rw [g,Nat.add_mul_div_left _ _ pos]

end TernaryTree

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3.H2 := by
  exact TernaryTree.linear_block

