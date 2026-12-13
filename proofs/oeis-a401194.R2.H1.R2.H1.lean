import OMAReductions.R_oeis_a401194_R2_H1_R2
import Mathlib

/-!
Rational certificates for Heronian triangles. The linear equations for
the tangents are from PR 288773. The quadratic condition on c/d checks
the second bound without trial multiplication of the tangents.
-/
namespace TangentRatio

theorem certificate (p q : ℕ) (w : ∃ P Q a b h l t e c d : ℕ, P*Q = p*q ∧ 0 < Q ∧
        0 < b ∧ 0 < h ∧ 0 < t ∧ 0 < e ∧ 0 < d ∧ c ≤ d ∧
        b^2 * (c+d)^2 ≤ (a^2+b^2)*d^2 ∧ d*h*t ≤ c*P ∧
        b^2*e + h*Q = l*P ∧ h*(Q + l*t) = a^2*e) :
    ∃ k m area : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ p*q ∧
      p*q*k*m*(p*q+k+m) = area ^ 2 := by
  obtain ⟨P,Q,a,b,h,l,t,e,c,d,rfl',hq,hb,hh,ht,he,hd,hcd,hpoly,hcap,h1,h2⟩ := w
  rw [← rfl']
  have hm : h*t ≤ P := by
    apply Nat.le_of_mul_le_mul_left _ hd
    rw [← mul_assoc]
    exact hcap.trans (Nat.mul_le_mul_right P hcd)
  have heq : (a^2+b^2)*e = l*(P+h*t) := by
    rw [add_mul,← h2,mul_add h]
    calc
      _ = (b^2*e + h*Q) + l*(h*t) := by ring
      _ = _ := by rw [h1]; ring
  have ha : b^2 * (P+h*t)^2 ≤ (a^2+b^2) * P^2 := by
    have hu : (P+h*t)*d ≤ (c+d)*P := by nlinarith only [hcap]
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hd 2)
    calc
      _ = b^2 * ((P+h*t)*d)^2 := by ring
      _ ≤ b^2 * ((c+d)*P)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
      _ = b^2 * (c+d)^2 * P^2 := by ring
      _ ≤ _ := (Nat.mul_le_mul_right _ hpoly).trans_eq (by ring)
  let x := t*(b^2*e)
  let y := h*t*Q
  have hx : x ≤ P*Q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (a^2+b^2)*h by positivity)
    apply Nat.le_of_add_le_add_left (a := (a^2+b^2)*(b^2*e)*P)
    calc
      _ = b^2*((a^2+b^2)*e)*(P+h*t) := by unfold x; ring
      _ = l*(b^2*(P+h*t)^2) := by rw [heq]; ring
      _ ≤ l*((a^2+b^2)*P^2) := Nat.mul_le_mul_left l ha
      _ = (a^2+b^2)*(l*P)*P := by ring
      _ = _ := by rw [← h1]; ring
  have hy : y ≤ P*Q := Nat.mul_le_mul_right Q hm
  have hs : P*Q+x+y = P*(Q+l*t) := by
    calc
      _ = P*Q + t*(b^2*e + h*Q) := by unfold x y; ring
      _ = _ := by rw [h1]; ring
  have harea : P*Q*x*y*(P*Q+x+y) = (a*b*t*e*P*Q)^2 := by
    rw [hs]
    calc
      _ = b^2*t^2*e*P^2*Q^2*(h*(Q+l*t)) := by unfold x y; ring
      _ = _ := by rw [h2]; ring
  rcases le_total y x with h|h
  · exact ⟨x,y,_,by unfold y; positivity,h,hx,harea⟩
  · refine ⟨y,x,a*b*t*e*P*Q,by unfold x; positivity,h,hy,?_⟩
    rw [mul_right_comm (P*Q) y x,add_right_comm (P*Q) y x]
    exact harea

end TangentRatio
/-- Infinitely many strips. Factor a² and a²+1 independently.
The interval in Q/P has endpoints (a²-1)/(hv) and a²/(hv). -/
theorem TangentRatio.strip {P Q a u v h l : ℕ} (hQ : 0 < Q) (ha : 2 ≤ a)
    (hu : h*u = a^2) (hv : v*l = a^2+1)
    (hlo : a^2*P ≤ h*v*Q + P) (hhi : h*v*Q < a^2*P) :
    ∃ k m area : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ P*Q ∧
      P*Q*k*m*(P*Q+k+m) = area ^ 2 := by
  let t := u*P-v*Q
  let e := l*P-h*Q
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro h0; rw [h0,zero_mul] at hu; nlinarith)
  have he1 : h*(v*Q) < h*(u*P) := by rw [← mul_assoc,← mul_assoc,hu]; exact hhi
  have ht : 0 < t := Nat.sub_pos_of_lt (lt_of_mul_lt_mul_left he1 (Nat.zero_le _))
  have he2 : v*(h*Q) < v*(l*P) := by
    rw [← mul_assoc,← mul_assoc,hv,mul_comm v h]
    nlinarith
  have he : 0 < e := Nat.sub_pos_of_lt (lt_of_mul_lt_mul_left he2 (Nat.zero_le _))
  have hsum : e + h*Q = l*P := Nat.sub_add_cancel
    (le_of_mul_le_mul_left he2.le (show 0 < v by nlinarith))
  have hprod : t + v*Q = u*P := Nat.sub_add_cancel (le_of_mul_le_mul_left he1.le hh)
  have cap : h*t ≤ P := by
    have hh' := congrArg (h * ·) hprod
    rw [mul_add, ← mul_assoc, ← mul_assoc, hu] at hh'
    omega
  have lin : h*(Q+l*t) = a^2*e := by
    have h3 := congrArg (a^2 * ·) hsum
    have h4 := congrArg (h*l * ·) hprod
    nlinarith only [h3,h4,congrArg (· * (l*P)) hu,congrArg (· * (h*Q)) hv]
  exact TangentRatio.certificate P Q ⟨P,Q,a,1,h,l,t,e,1,1,rfl,hQ,by decide,hh,ht,he,
    by decide,le_rfl,by nlinarith,by simpa using cap,by simpa using hsum,lin⟩


theorem OMA.solution : OMA.R_oeis_a401194_R2_H1_R2.H1 := TangentRatio.certificate
