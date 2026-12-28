import Perm71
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

structure Single (H : ℕ) (e : MX48.Ax) where
  x : Four
  mem : x ∈ tile H e
  lo : Labels.lower H < x.prod
  hi : x.prod ≤ H/2
  side : x.k < x.u*x.v
  test : routeT (slope x x.j + slope x x.k) (slope x x.j)

def oneBox (e : MX48.Ax) : Shape where
  k := ⟨(low e).k,by dsimp [low,MX48.row];positivity⟩
  j := (low e).j
  m := ⟨baseK e,by dsimp [baseK,low,MX48.row];positivity⟩
  jp := by dsimp [low,MX48.row];positivity

theorem direction (hx : x ∈ active55 H (H/2) e)
    (ha : routeT (slope x x.j + slope x x.k) (slope x x.j)) :
    Nonempty (Witness H e) ∨ Nonempty (Single H e) := by
  obtain ⟨hm,hl,ht⟩ := mem_filter.mp hx
  by_cases h : x.u*x.v ≤ x.k
  · left
    obtain ⟨he,_⟩ := MX55.slopes (by omega : x.prod ≤ H) hm
    obtain ⟨⟨u,v⟩,m,j⟩ := tile_mem.mp hm
    have pu := (mem_filter.mp u).2.1
    have pv := (mem_filter.mp v).2.1
    have pm := (mem_filter.mp m).2.1
    have pj := (mem_filter.mp j).2.1
    have hs : 1 < x.prod := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le pm pj.le)
      (one_lt_mul_of_lt_of_le pu pv.le).le
    have hb : slope x x.u + slope x x.v ≤ slope x x.k := by
      unfold MX48.slope
      rw [←add_div,←Real.log_mul (by positivity) (by positivity)]
      exact div_le_div_of_nonneg_right
        (log_le_log (by positivity) (by exact_mod_cast h))
        (log_pos (by exact_mod_cast hs : (1:ℝ)<x.prod)).le
    exact ⟨⟨x,hm,hl,ht,h,(MX66G.orient (by linarith) ha hb).1⟩⟩
  · exact Or.inr ⟨⟨x,hm,hl,ht,by omega,ha⟩⟩

namespace Single
variable (w : Single H e)
include w

theorem physical :
    FloorOK H (oneBox e) ∧ (oneBox e).m.n*(oneBox e).n.n ≤ H ∧
    (oneBox e).k.n ≤ 4*(oneBox e).m.n := by
  obtain ⟨⟨u,v⟩,k,j⟩ := tile_mem.mp w.mem
  have hu : (low e).u ≤ w.x.u ∧ w.x.u < 2*(low e).u := mem_Ico.mp (mem_filter.mp u).1
  have hv : (low e).v ≤ w.x.v ∧ w.x.v < 2*(low e).v := mem_Ico.mp (mem_filter.mp v).1
  have hk : (oneBox e).k.n ≤ w.x.k ∧ w.x.k < 2*(oneBox e).k.n := mem_Ico.mp (mem_filter.mp k).1
  have hj : (oneBox e).j ≤ w.x.j ∧ w.x.j < 2*(oneBox e).j := mem_Ico.mp (mem_filter.mp j).1
  have mm : (oneBox e).m.n ≤ w.x.u*w.x.v := Nat.mul_le_mul hu.1 hv.1
  have mh : w.x.u*w.x.v ≤ 4*(oneBox e).m.n :=
    (Nat.mul_le_mul hu.2.le hv.2.le).trans (by change _ ≤ 4*((low e).u*(low e).v);exact le_of_eq (by ring))
  have hl : (H:ℝ)/(logScale H)^20 < w.x.prod := Nat.lt_of_floor_lt w.lo
  have hx : w.x.prod ≤ 16*((oneBox e).m.n*((oneBox e).k.n*(oneBox e).j)) :=
    (Nat.mul_le_mul (Nat.mul_le_mul hk.2.le hj.2.le) mh).trans (le_of_eq (by ring))
  have hy : (oneBox e).m.n*((oneBox e).k.n*(oneBox e).j) ≤ w.x.prod :=
    (Nat.mul_le_mul mm (Nat.mul_le_mul hk.1 hj.1)).trans (by unfold Four.prod;rw [mul_comm])
  refine ⟨hl.le.trans ?_,hy.trans (w.hi.trans (Nat.div_le_self _ _)),hk.1.trans (w.side.le.trans mh)⟩
  exact_mod_cast hx
end Single
end MX71
