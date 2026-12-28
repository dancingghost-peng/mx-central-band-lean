import Reorder70
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

variable {e : MX48.Ax} {u : Bool}
def board (f : Frame H (box e u) d) (a b : Four) (hx : H ≤ X)
    (hL : 2*(L:ℝ) ≤ speed H) :=
  scene f (actual f X a.j b.j) hx (rad63 H (box e u) d L) (bandPrimes X L) (prime63 f hL X)

theorem link (f : Frame H (box e u) d) (a b : Four) (hx : H ≤ X)
    (hl : 0 < L) (hL : 2*(L:ℝ) ≤ speed H) :
    let s := board f a b hx hL
    trunc s (MX69.legs H X e a b u) = factor s * MX66G.raw s (part H X e a b u) := by
  intro s
  apply reorder
  intro c hc t ht p hp j hj
  have hlc : L ≤ c := (mem_Icc.mp (mem_filter.mp (show c ∈ bandPrimes X L from hc)).1).1
  obtain ⟨⟨lp,up⟩,rp,xp⟩ := partOK a b u hp
  obtain ⟨⟨_,uj⟩,bj,rj,_⟩ := bounds (show j ∈ core H X (box e u).j a.j b.j from hj)
  have hi : 1 < pk p*j := bj.trans_le (Nat.le_mul_of_pos_left _ ((box e u).k.pos.trans_le lp))
  have ht' : pn t ≤ 4*(box e u).n.n := (mem_Icc.mp ((MX69.physical f a b t ht).1)).2
  have hj' : pk p*j ≤ 4*(box e u).n.n :=
    (Nat.mul_le_mul up.le uj.le).trans (by unfold Shape.n;apply le_of_eq;ring)
  exact ⟨hl.trans_le hlc,fun hr hq h =>
    guard63 hr hlc hl rfl hq ht' hj' f.location.2.1 hi (MX53.rough_prod rp rj) xp h⟩

theorem scale (f : Frame H (box e u) d) (a b : Four) (hx : H ≤ X)
    (hl : 0 < L) (hL : 2*(L:ℝ) ≤ speed H) {D : ℝ}
    (h : (Real.log H)^600 * ‖MX66G.raw (board f a b hx hL) (part H X e a b u)‖ ≤
        D*((box e u).n.n:ℝ)^2) :
    (Real.log H)^600 * ‖trunc (board f a b hx hL) (MX69.legs H X e a b u)‖ ≤
        D*MX69.V (box e u) d := by
  have he := link f a b hx hl hL
  dsimp only at he
  rw [he,norm_mul,factor,norm_div,Complex.norm_natCast,Complex.norm_natCast,mul_left_comm]
  unfold MX69.V
  rw [mul_left_comm D]
  exact mul_le_mul_of_nonneg_left h (by positivity)
end MX70
