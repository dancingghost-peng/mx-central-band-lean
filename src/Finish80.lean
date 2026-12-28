import Sum80
import Pure80
import Control80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

variable {k : ℕ}
def atom (H X M N : ℕ) (B : ℝ) (k : ℕ) (hm : 0<M) : Kernel := fun q d p r =>
  mark q d p r * (packet (MX79.test H M hm) (q.lcm d)
    (pole X q d p r) (radius H M (q.lcm d) (gain H N B k))).re

def finiteSum (H X M N b : ℕ) (B : ℝ) (k : ℕ) (hm : 0<M) (Q : Finset ℕ) (c : ℕ → ℝ) :=
  grid H X N b Q c (atom H X M N B k hm)

theorem book (h : Stage H B) (hk : 0<k) (hs : Safe H k B)
    (w : Chart H X t M N b Q f) (hm : 0<M) (hq : Q ⊆ MX48.moduli H X B)
    (hc : ∀ q ∈ Q, |c q| ≤ 1) :
    |project H X M N b Q c - finiteSum H X M N b B k hm Q c| ≤
      (H:ℝ)*N / logScale H^(313:ℝ) := by
  have hi : admits H X N b Q (prim H X M) (atom H X M N B k hm) (2*per H M N B) :=
    fun q hq' d hd _ p hp r hr _ => atom_error h hk hs w hm
      (hq hq') (hq hd) (p_unit hp) (p_unit hr)
  have hp := per_pos h w.pos M
  exact (bound_grid w.window (by positivity) hi hc).trans
    ((mul_le_mul_of_nonneg_right (countV h hq) (by positivity)).trans (pay h w))

theorem finite_obstruction (B : ℝ) (sw : SW) (hk : 0<k) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f, ∃ hm : 0<M, Chart H X t M N b Q f ∧
        (H:ℝ)*N/logScale H^(313:ℝ) <
          finiteSum H X M N b B k hm Q (signQ X t (PrimeBand N b) f) := by
  filter_upwards [projected_obstruction B sw, stages B,safe B hk] with H he h hs
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,w,ha⟩ := he hx hu hq ht hd
  have hm : 0<M := (mem_Icc.mp w.top.1).1
  have hb := book h hk hs w hm hq (fun q _ => sign_unit X t (PrimeBand N b) f q)
  refine ⟨M,N,b,f,hm,w,?_⟩
  have hh := squeeze (N:=N) h.room 312 ha (y:=finiteSum H X M N b B k hm Q
    (signQ X t (PrimeBand N b) f)) (by rw [show (312:ℝ)+1=313 by norm_num]; exact hb)
  rw [show (312:ℝ)+1=313 by norm_num] at hh
  exact hh

end MX80

