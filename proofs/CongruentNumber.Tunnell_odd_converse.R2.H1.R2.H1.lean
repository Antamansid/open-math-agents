import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R2_H1_R2
import Mathlib

/-! A rational point off the 2-torsion is equivalent to an oriented
integral quartic witness. Swapping the two factors gives the orientation
without using factorization in a quadratic extension. -/
namespace QuarticDescent

theorem extract (m : ℕ) (pos : 0 < m) :
    ∃ d u : ℕ, Squarefree d ∧ m=d*u^2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases ok : Squarefree m
    · exact ⟨m,1,ok,by simp⟩
    rw [Nat.squarefree_iff_prime_squarefree] at ok
    push Not at ok
    obtain ⟨p,hp,t,eq⟩ := ok
    have big : 1 < p*p := by have := hp.two_le; nlinarith
    have ht : 0<t := Nat.pos_of_ne_zero (fun e => by simp [e] at eq; omega)
    have lt : t < m := by rw [eq]; exact (lt_mul_iff_one_lt_left ht).mpr big
    obtain ⟨d,u,sd,eu⟩ := ih t lt ht
    exact ⟨d,p*u,sd,by rw [eq,eu]; ring⟩

theorem split_square (M D : ℕ) (pm : 0<M) (square : IsSquare (M*D)) :
    ∃ d u h : ℕ, Squarefree d ∧ M=d*u^2 ∧ D=d*h^2 := by
  obtain ⟨d,u,sd,eu⟩ := extract M pm
  obtain ⟨r,er⟩ := square
  have du : 0<u := Nat.pos_of_ne_zero (fun z => by simp [z] at eu; omega)
  have dp : 0<d := Nat.pos_of_ne_zero (fun z => by simp [z] at eu; omega)
  have dvd : u^2 ∣ r^2 := ⟨d*D,by rw [sq r,← er,eu]; ring⟩
  obtain ⟨s,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp dvd
  have ds : d*D = s^2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<u^2 by positivity)
    rw [eu] at er
    linear_combination er
  obtain ⟨h,eh⟩ := (sd.dvd_pow_iff_dvd (by decide : (2:ℕ)≠0)).mp
    (show d ∣ s^2 by rw [← ds]; exact dvd_mul_right _ _)
  refine ⟨d,u,h,sd,eu,Nat.eq_of_mul_eq_mul_left dp ?_⟩
  rw [ds,eh]
  ring

theorem divisor {n A B d D : ℕ} (co : A.Coprime B) (sd : Squarefree d)
    (eq : A^2 = (n*B)^2+D) (m : d ∣ A*B) (v : d ∣ D) : d ∣ n := by
  have db : d.Coprime B := by
    refine Nat.coprime_of_dvd fun p hp hd hb => ?_
    have pa : p ∣ A := hp.dvd_of_dvd_pow (by
      rw [eq]
      exact dvd_add (dvd_pow (dvd_mul_of_dvd_right hb n) (by decide)) (hd.trans v) :
      p ∣ A^2)
    exact hp.not_dvd_one ((Nat.dvd_gcd pa hb).trans (by rw [co.gcd_eq_one]))
  have da := db.dvd_of_dvd_mul_right m
  have t := (Nat.dvd_add_iff_left v).mpr
    (show d ∣ (n*B)^2+D by rw [← eq]; exact dvd_pow da (by decide))
  exact db.dvd_of_dvd_mul_right ((sd.dvd_pow_iff_dvd (by decide : (2:ℕ)≠0)).mp t)

theorem swap (d e u v w : ℕ) (eq : u^4=e^2*v^4+d*w^2) :
    (u^2+e*v^2)^4 = d^2*w^4 + e*(2*(u^2+e*v^2)*u*v)^2 := by
  have z : (u^2+e*v^2)*(u^2-e*v^2:ℤ) = (d:ℤ)*w^2 := by
    have ez : (u:ℤ)^4 = (e:ℤ)^2*v^4+(d:ℤ)*w^2 := by exact_mod_cast eq
    linear_combination ez
  zify
  linear_combination ((u:ℤ)^4-(e:ℤ)^2*v^4+(d:ℤ)*w^2)*z

theorem orient {n d e u v w : ℕ} (rep : n=d*e) (cl : n%8=5 ∨ n%8=7)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) (eq : u^4=e^2*v^4+d*w^2) :
    ∃ d e u v w : ℕ, n=d*e ∧ (d%8=5 ∨ d%8=7) ∧
      0 < u ∧ 0 < v ∧ 0 < w ∧ u^4 = e^2*v^4 + d*w^2 := by
  by_cases h : d%8=5 ∨ d%8=7
  · exact ⟨d,e,u,v,w,rep,h,hu,hv,hw,eq⟩
  have he : e%8=5 ∨ e%8=7 := by
    rw [rep,Nat.mul_mod] at cl
    have := Nat.mod_lt d (by decide : 0<8)
    have := Nat.mod_lt e (by decide : 0<8)
    interval_cases x : d%8 <;> omega
  exact ⟨e,d,u^2+e*v^2,w,2*(u^2+e*v^2)*u*v,by rw [rep,mul_comm],he,
    by positivity,hw,by positivity,swap d e u v w eq⟩

theorem positive_point (n : ℚ) (hn : 0 < n) (x y : ℚ) (hy : y ≠ 0)
    (eq : y^2=x^3-n^2*x) :
    ∃ a b : ℚ, n < a ∧ b^2=a^3-n^2*a := by
  have v : 0 < x * (x^2-n^2) := by nlinarith [sq_pos_of_ne_zero hy]
  rcases lt_or_ge 0 x with pos|neg
  · refine ⟨x,y,?_,eq⟩
    have less := pos_of_mul_pos_right v pos.le
    nlinarith
  have nx : x < 0 := lt_of_le_of_ne neg (by intro h; rw [h] at v; simp at v)
  have less : x^2-n^2 < 0 := by
    by_contra! h
    exact v.not_ge (mul_nonpos_of_nonpos_of_nonneg neg h)
  refine ⟨n^2/(-x),n^2*y/x^2,?_,?_⟩
  · rw [lt_div_iff₀ (by linarith : 0 < -x)]
    nlinarith [show 0 < n*(n+x) by
      exact mul_pos hn (by nlinarith)]
  · field_simp [nx.ne]
    linear_combination eq

theorem from_point (n : ℕ) (cl : n%8=5 ∨ n%8=7) (x y : ℚ) (hy : y ≠ 0)
    (eq : y^2=x^3-(n:ℚ)^2*x) :
    ∃ d e u v w : ℕ, n=d*e ∧ (d%8=5 ∨ d%8=7) ∧
      0 < u ∧ 0 < v ∧ 0 < w ∧ u^4 = e^2*v^4 + d*w^2 := by
  have pn : 0 < n := by omega
  obtain ⟨a,b,ha,hb⟩ := positive_point _ (by positivity) x y hy eq
  let A := a.num.natAbs
  let B := a.den
  have bp : 0 < B := a.den_pos
  have aa : 0 < a := lt_trans (by positivity) ha
  have nm : (A:ℚ) = a*B := by
    rw [Rat.mul_den_eq_num]
    rw [← Int.cast_natCast,show (A:ℤ)=a.num from Int.natAbs_of_nonneg (Rat.num_nonneg.mpr aa.le)]
  have ab : n*B < A := by
    have h : (n:ℚ)*B < (A:ℚ) := by rw [nm]; exact mul_lt_mul_of_pos_right ha (by positivity)
    exact_mod_cast h
  have ap : 0 < A := by omega
  let D := A^2 - (n*B)^2
  have dt := Nat.pow_lt_pow_left ab (by decide : (2:ℕ)≠0)
  have dp : 0 < D := by unfold D; omega
  have da : A^2=(n*B)^2+D := by unfold D; omega
  have square : IsSquare (A*B*D) := by
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨b*B^2,?_⟩
    have cast : (D:ℚ) = (A:ℚ)^2-((n:ℚ)*B)^2 := by
      unfold D
      rw [Nat.cast_sub dt.le]
      push_cast
      rfl
    push_cast
    rw [cast,nm]
    linear_combination -(B:ℚ)^4 * hb
  obtain ⟨d,u,h,sd,du,dh⟩ := split_square _ _ (by positivity) square
  obtain ⟨e,rep⟩ := divisor (show A.Coprime B from a.reduced) sd da
    (by rw [du]; exact dvd_mul_right _ _) (by rw [dh]; exact dvd_mul_right _ _)
  have up : 0 < u := Nat.pos_of_ne_zero (fun q => by simp [q] at du; simp [ap.ne',bp.ne'] at du)
  have hp : 0 < h := Nat.pos_of_ne_zero (fun q => by simp [q] at dh; omega)
  have pp : 0 < d := Nat.pos_of_ne_zero (fun q => by simp [q] at dh; omega)
  apply orient (u := d*u) (v := d*B) (w := d*B*h) rep cl
    (by positivity) (by positivity) (by positivity)
  have aa' := congrArg (fun z => z^2) du
  rw [rep,dh] at da
  have z : (d*u^2)^2 = ((d*e*B)^2+d*h^2)*B^2 := by
    rw [← aa',mul_pow,da]
  linear_combination d^2 * z

theorem point (n d e u v w : ℕ) (rep : n=d*e) (pos : 0<n)
    (hu : 0<u) (hv : 0<v) (hw : 0<w) (eq : u^4=e^2*v^4+d*w^2) :
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  have dp : 0<d := by rw [rep] at pos; exact Nat.pos_of_mul_pos_right pos
  have z : (u:ℚ)^4=(e:ℚ)^2*v^4+(d:ℚ)*w^2 := by exact_mod_cast eq
  rw [rep,Nat.cast_mul]
  refine ⟨(d:ℚ)*u^2/v^2,(d:ℚ)^2*u*w/v^3,by positivity,?_⟩
  field_simp
  linear_combination -z

theorem equivalence (n : ℕ) (cl : n%8=5 ∨ n%8=7) :
    ((∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x) ↔
    ∃ d e u v w : ℕ, n=d*e ∧ (d%8=5 ∨ d%8=7) ∧
      0 < u ∧ 0 < v ∧ 0 < w ∧ u^4 = e^2*v^4 + d*w^2) := by
  constructor
  · rintro ⟨x,y,hy,eq⟩
    exact from_point n cl x y hy eq
  · rintro ⟨d,e,u,v,w,rep,_,hu,hv,hw,eq⟩
    exact point _ _ _ _ _ _ rep (by omega) hu hv hw eq

end QuarticDescent

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_converse_R2_H1_R2.H1 := by
  exact QuarticDescent.equivalence

