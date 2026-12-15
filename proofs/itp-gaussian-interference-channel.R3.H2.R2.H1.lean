import OMAReductions.R_itp_gaussian_interference_channel_R3_H2_R2

import Mathlib

/-! Convexity, downward closure and the origin for the coded time-sharing region.
These ingredients are reused from the merged companion reduction and proof below. -/
namespace GridConverse
open OMA.S_itp_gaussian_interference_channel
open scoped Classical
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c53cbc75755d74137fc2e7630ebca919ddd4e7d/proofs/itp-gaussian-interference-channel.R1.H2.R2.H1.lean#L300-L335 (via LTS Wiki)
private theorem hk_convex : ∀ a b P₁ P₂ : ℝ,
    Convex ℝ {r : ℝ × ℝ | InGaussianHKRegion a b P₁ P₂ r.1 r.2} := by
  intro a b P₁ P₂ x hx y hy s t hs ht hst
  obtain ⟨hx1,hx2,m,w,c,p,C,P,hw,hws,hpos,hp,hP,x1,x2,x3,x4,x5,x6,x7⟩ := hx
  obtain ⟨hy1,hy2,n,v,d,q,D,Q,hv,hvs,hpos',hq,hQ,y1,y2,y3,y4,y5,y6,y7⟩ := hy
  let W := Fin.append (fun i => s * w i) (fun j => t * v j)
  have mix {a b c d : ℝ} (h : a ≤ b) (h' : c ≤ d) :
      s*a+t*c ≤ s*b+t*d := add_le_add (mul_le_mul_of_nonneg_left h hs) (mul_le_mul_of_nonneg_left h' ht)
  have power {a b M : ℝ} (h : a≤M) (h' : b≤M) : s*a+t*b≤M := by
    calc s*a+t*b ≤ s*M+t*M := mix h h'
         _ = M := by rw [← add_mul, hst, one_mul]
  refine ⟨add_nonneg (mul_nonneg hs hx1) (mul_nonneg ht hy1),
    add_nonneg (mul_nonneg hs hx2) (mul_nonneg ht hy2), m+n,W,
    Fin.append c d,Fin.append p q,Fin.append C D,Fin.append P Q,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Fin.forall_fin_add]
    simp only [W, Fin.append_left, Fin.append_right]
    exact ⟨fun i => mul_nonneg hs (hw i), fun j => mul_nonneg ht (hv j)⟩
  · simp only [W,Fin.sum_univ_add,Fin.append_left,Fin.append_right,← Finset.mul_sum,hws,hvs,mul_one,hst]
  · rw [Fin.forall_fin_add]
    simpa only [Fin.append_left,Fin.append_right] using And.intro hpos hpos'
  all_goals simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    W,Fin.sum_univ_add,Fin.append_left,Fin.append_right,mul_assoc,← Finset.mul_sum]
  · exact power hp hq
  · exact power hP hQ
  · exact mix x1 y1
  · exact mix x2 y2
  · convert mix x3 y3 using 1
    ring
  · convert mix x4 y4 using 1
    ring
  · convert mix x5 y5 using 1
    ring
  · convert mix x6 y6 using 1
    ring
  · convert mix x7 y7 using 1
    ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c53cbc75755d74137fc2e7630ebca919ddd4e7d/reductions/itp-gaussian-interference-channel.R1.H2.R2.lean#L33-L41 (via LTS Wiki)
theorem downward {a b P₁ P₂ : ℝ} {x y : ℝ × ℝ}
    (hx : InGaussianHKRegion a b P₁ P₂ x.1 x.2)
    (hy1 : 0 ≤ y.1) (hy2 : 0 ≤ y.2) (h1 : y.1 ≤ x.1) (h2 : y.2 ≤ x.2) :
    InGaussianHKRegion a b P₁ P₂ y.1 y.2 := by
  obtain ⟨_,_,m,w,c,p,C,P,hw,ht,hpos,hp,hP,b1,b2,b3,b4,b5,b6,b7⟩ := hx
  exact ⟨hy1,hy2,m,w,c,p,C,P,hw,ht,hpos,hp,hP,h1.trans b1,h2.trans b2,
    (add_le_add h1 h2).trans b3,(add_le_add h1 h2).trans b4,(add_le_add h1 h2).trans b5,
    (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2).trans b6,
    (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans b7⟩
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c53cbc75755d74137fc2e7630ebca919ddd4e7d/reductions/itp-gaussian-interference-channel.R1.H2.R2.lean#L73-L76 (via LTS Wiki)
private theorem zero_mem (a b : ℝ) {P₁ P₂ : ℝ} (hp : 0 ≤ P₁) (hP : 0 ≤ P₂) :
    InGaussianHKRegion a b P₁ P₂ 0 0 := by
  refine ⟨le_rfl, le_rfl, 1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, ?_⟩
  simp [log2,hp,hP]

theorem geometry : ∀ a b P Q : ℝ, 0 < P → 0 < Q →
    let S := {x : ℝ × ℝ | InGaussianHKRegion a b P Q x.1 x.2}
    Convex ℝ S ∧ (0,0) ∈ S ∧
      ∀ x ∈ S, 0 ≤ x.1 ∧ 0 ≤ x.2 ∧
        ∀ y : ℝ × ℝ, 0 ≤ y.1 → 0 ≤ y.2 → y.1 ≤ x.1 → y.2 ≤ x.2 → y ∈ S := by
  intro a b P Q hP hQ S
  refine ⟨hk_convex a b P Q,zero_mem a b hP.le hQ.le,?_⟩
  intro x hx
  change InGaussianHKRegion a b P Q x.1 x.2 at hx
  exact ⟨hx.1,hx.2.1,fun y => downward (x := x) (y := y) hx⟩

end GridConverse

theorem OMA.solution : OMA.R_itp_gaussian_interference_channel_R3_H2_R2.H1 := GridConverse.geometry
