import OMAReductions.R_oeis_a338119_R2_H1_R1
import Mathlib

/-! A338119, compressed square masks and reconstruction. -/
open OMA.S_oeis_a338119
namespace FourCoverage
theorem reconstruct {n d k u v w : ℕ} (hk : 0 < k) (hd : 2*d = 4^k)
    (hu : u ≤ d) (hv : v ≤ u) (he : n = 2*u^2+(d-u)^2+2*v^2+w^2) : Rep n := by
  refine ⟨u+v,u-v,d-u,w,k,hk,by omega,?_⟩
  rw [he]
  nlinarith [congrArg (· ^ 2) (show u = u-v+v by omega),congrArg (· ^ 2) (show u+v = u-v+v+v by omega)]


end FourCoverage
namespace FourCone

theorem transfer (n d k v w : ℕ) (r : ℤ)
    (hk : 0 < k) (hd : 2*d = 4^k)
    (he : 3*(n:ℤ) = 2*(d:ℤ)^2+r^2+6*(v:ℤ)^2+3*(w:ℤ)^2)
    (hmod : (d+r)%3 = 0)
    (hcone : 15*n ≤ 12*d^2 ∨ (3*(v:ℤ) ≤ d+r ∧ d+r ≤ 3*(d:ℤ))) :
    Rep n := by
  have hh : 3*(v:ℤ) ≤ d+r ∧ d+r ≤ 3*(d:ℤ) := by
    rcases hcone with h|h
    · have h' : (15:ℤ)*n ≤ 12*(d:ℤ)^2 := by exact_mod_cast h
      have ht : 5*r^2 + 30*(v:ℤ)^2 ≤ 2*(d:ℤ)^2 := by nlinarith [sq_nonneg (w:ℤ)]
      have hp : (3*(v:ℤ)-r)^2 ≤ (d:ℤ)^2 := by nlinarith [sq_nonneg (r+2*(v:ℤ))]
      constructor
      · nlinarith [Int.natCast_nonneg d]
      · nlinarith [sq_nonneg (v:ℤ),Int.natCast_nonneg d]
    · exact h
  let u := ((d+r)/3).toNat
  have hu : 3*(u:ℤ) = d+r := by unfold u; omega
  have hv : v ≤ u := by omega
  have hd' : u ≤ d := by omega
  apply FourCoverage.reconstruct (w := w) hk hd hd' hv
  zify [hd']
  rw [show r = 3*(u:ℤ)-d by omega] at he
  nlinarith



theorem reconstruct_signed (n d k v w : ℕ) (r : ℤ)
    (hk : 0 < k) (hd : 2*d = 4^k)
    (he : 3*(n:ℤ) = 2*(d:ℤ)^2+r^2+6*(v:ℤ)^2+3*(w:ℤ)^2)
    (hcone : 15*n ≤ 12*d^2 ∨ ((d+r)%3 = 0 ∧ 3*(v:ℤ) ≤ d+r ∧ d+r ≤ 3*(d:ℤ))) :
    Rep n := by
  rcases hcone with h|⟨hm,hc⟩
  · have hx : (3:ℤ) ∣ ((d:ℤ)+r)*(d-r) := by
      refine ⟨(d:ℤ)^2+2*(v:ℤ)^2+(w:ℤ)^2-n,?_⟩
      linarith
    have hp : Prime (3:ℤ) := by norm_num
    rcases hp.dvd_or_dvd hx with h₁|h₂
    · exact transfer n d k v w r hk hd he (Int.emod_eq_zero_of_dvd h₁) (Or.inl h)
    · apply transfer n d k v w (-r) hk hd _ _ (Or.inl h)
      · simpa only [neg_sq] using he
      · exact Int.emod_eq_zero_of_dvd h₂
  · exact transfer n d k v w r hk hd he hm (Or.inr hc)

end FourCone
theorem OMA.solution : OMA.R_oeis_a338119_R2_H1_R1.H2 := FourCone.reconstruct_signed
