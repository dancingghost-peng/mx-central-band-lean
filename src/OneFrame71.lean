import Single71
open Finset Filter
noncomputable section
namespace MX71
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {u : Bool} {h : ℤ}
open MX19
open MX48 (tile low)
variable {W l a b m : ℕ} {hw : 0 < W} {κ : Key} {x : Four} {t : ℕ}
open MX48 (rough cut)
open MX53 (Room few rough_prod)
open MX54 (high_room tlarge)
open MX55 (fiber_three size short_bound width_le)
open MX50 (width Divs)
variable {Q : Finset ℕ}
open MX48 (moduli bands band oriented Perm undo preserve invert)
open MX55 (active55 tileSum highTile activeTags)
open MX48 (slope vec)
open MX55 (routeT routeW routeB sorted55 perm55)

namespace Single
variable {B : ℝ} (w : Single H e)
include w
theorem make (s : MX49.Small H B) (hm : ∀ q ∈ Q, Thin H B q)
    (hq : ∀ q ∈ Q, 1 < q) (hd : d ∈ bands Q) :
    Nonempty (Frame H (oneBox e) d) := by
  obtain ⟨⟨u,v⟩,m,j⟩ := tile_mem.mp w.mem
  have hin := w.hi
  have ht : w.x.prod ≤ H := by omega
  obtain ⟨tot,lu⟩ := MX55.slopes ht w.mem
  have pu := (mem_filter.mp u).2.1
  have pv := (mem_filter.mp v).2.1
  have pm := (mem_filter.mp m).2.1
  have pj := (mem_filter.mp j).2.1
  have hs : 1 < w.x.prod := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le pm pj.le)
    (one_lt_mul_of_lt_of_le pu pv.le).le
  have lv := axisLow hs ht (mem_filter.mp v).2
  have lm := axisLow hs ht (mem_filter.mp m).2
  have lj := axisLow hs ht (mem_filter.mp j).2
  have le : MX48.slope w.x w.x.k ≤ MX48.slope w.x w.x.u + MX48.slope w.x w.x.v := by
    unfold MX48.slope
    rw [←add_div,←Real.log_mul (by positivity) (by positivity)]
    exact div_le_div_of_nonneg_right
      (log_le_log (by positivity) (by exact_mod_cast w.side.le))
      (log_pos (by exact_mod_cast hs : (1:ℝ)<w.x.prod)).le
  have step {a l : ℕ} (h : a ∈ roughAxis H l (2*l))
      (hz : 0 ≤ MX48.slope w.x a) (hz' : MX48.slope w.x a ≤ 1) :
      MX48.slope w.x a-2*MX49.ε ≤ logb H l ∧ logb H l ≤ MX48.slope w.x a := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp h).1
    exact s.drift w.lo w.hi (by omega) h₁ h₂ hz hz'
  have ju := step (l:=(oneBox e).j) j (by linarith) (by linarith)
  have mu := step (l:=(oneBox e).k.n) m (by linarith) (by linarith)
  have uu := step (l:=(MX48.low e).u) u (by linarith) (by linarith)
  have vu := step (l:=(MX48.low e).v) v (by linarith) (by linarith)
  have pos : 0 < (MX48.low e).u := by dsimp [MX48.low,MX48.row];positivity
  have pos' : 0 < (MX48.low e).v := by dsimp [MX48.low,MX48.row];positivity
  have hM : logb H (oneBox e).m.n = logb H (low e).u + logb H (low e).v := by
    change logb H ((↑((low e).u * (low e).v : ℕ)):ℝ) = _
    rw [Nat.cast_mul,logb_mul (by positivity) (by positivity)]
  have hε : 0 ≤ MX49.ε := by unfold MX49.ε;norm_num
  refine ⟨⟨s.big,s.tinyR,s.qlog hm hq hd,MX48.slope w.x w.x.u+MX48.slope w.x w.x.v,MX48.slope w.x w.x.j,
    MX48.slope w.x w.x.k,0,⟨by linarith,by linarith,le_rfl,lj,w.test,by linarith⟩,
    ju.1,ju.2,by linarith,by linarith,w.physical.2.1,?_,?_⟩⟩
  · rw [hM];linarith
  · rw [hM];linarith
end Single
end MX71
