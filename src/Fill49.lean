import Cuts49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open MX19.Estimate MX19.Estimate.Spec MX19.Bands23 MX19.Track23
open Real

open Tile
variable {H i d X j v R : ℕ} {B : ℝ} {r : ℤ}
namespace Frame
variable (s : Frame H i d)
def full (hi : i ∈ indices H) (hx : H ≤ X) (hX : X < 2*H)
    (a : Pair H i X R (firstCut H i d) j v r) (hr : r.natAbs*(Qs d).n ≤ 8*(N H i).n) :
    Lengths H i X d (firstCut H i d) j v (nextCut H i d j v) r s.b := by
  have hh := s.h
  have hp := zero_lt_one.trans hh
  have hx' : 0 < X := by have := s.big; omega
  have hX' : (X:ℝ) ≤ 2*H := by exact_mod_cast hX.le
  have hj := s.jp
  have hk := (K H i).pos
  have hq := (Qs d).pos
  have hn := (N H i).pos
  have hu := a.rpos
  have hj' : 0 < j := by have := a.left.big; omega
  have hv : 0 < v := by have := a.right.big; omega
  obtain ⟨hU,hA,hB,_⟩ := s.first_info
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := s.supports a
  have ha : 1 ≤ logb H X := by
    rw [← logb_self_eq_one hh]
    exact logb_le_logb_of_le hh hp (by exact_mod_cast hx)
  have hb : logb H X ≤ 1+ε := by
    have ht := logb_le_logb_of_le hh (by positivity) hX'
    rw [logb_mul (by norm_num) hp.ne',logb_self_eq_one hh] at ht
    linarith [s.tiny]
  have hc : logb H r.natAbs ≤ s.z+s.b-1/2+10*ε := by
    have ht : (r.natAbs:ℝ)*(Qs d).n ≤ 8*(N H i).n := by exact_mod_cast hr
    rw [show (N H i).n = (K H i).n * J H i from rfl,Nat.cast_mul,
      ← logb_le_logb hh (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      show (8:ℝ) = 2^3 by norm_num,logb_pow] at ht
    push_cast at ht
    have := s.Jh
    have := s.Kh
    have := s.tiny
    have := s.q.1
    unfold ε at *
    linarith
  have h := check s.box (h:=(H:ℝ)) (X:=(X:ℝ)) (J:=J H i) (C:=C H i j v)
      (P:=((j*v:ℕ):ℝ)) (U:=firstCut H i d) (r:=r.natAbs) (F:=(2:ℝ)^(nextCut H i d j v))
      ⟨hh,by positivity,by positivity,by unfold C; positivity,by positivity,by positivity,
      by positivity,by positivity,s.tiny,ha,hb,s.Jl,s.Jh,h₁,h₂,h₃,hB,hc,h₅⟩
  exact ⟨hi,by have := s.big; omega,hx',hX',hA,h₄,s.t,s.z,s.w,s.box,h.base,h.raw,h.rad,
    h.det,h.dual,h.main,by exact_mod_cast h.shift,by exact_mod_cast h.small,h.mass,
    by exact_mod_cast h.height,h.root,h.width,h.lower,h.col,by exact_mod_cast h.keep,
    by exact_mod_cast h.other,h.ramified⟩

theorem fits {W D : ℕ} (hi : i ∈ indices H) (hx : H ≤ X) (hX : X < 2*H) (hw : 0 < W)
    (κ : Key) {Q : Finset ℕ} (hq : ∀ q ∈ Q, 1 < q) :
    Fits H i hw X κ hq d D (firstCut H i d) (nextCut H i d) s.b := by
  intro r hr j _ v _ a
  have hr' : r.natAbs*(Qs d).n ≤ 8*(N H i).n := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact (rec_info hx).2.1
  exact ⟨s.full hi hx hX a hr'⟩
end Frame
end MX49
