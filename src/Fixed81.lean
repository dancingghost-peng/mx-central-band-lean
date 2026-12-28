import Range81
import Wide81
import Positive80
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

theorem upper_packet (h : Stage H B) (hk : 0<k) (hs : Safe H k B)
    (w : Chart H X t M N b Q f) (hm : 0<M) (hl : 0<l)
    (hU : radius H M l (gain H N B k) ≤ spanHz H N B k) (hl' : (l:ℝ) ≤ H*V H B^2) (z : ℕ) :
    |MX80.line H M l z - (l:ℝ)⁻¹*MX80.line H M 1 0 -
      (packet (MX79.test H M hm) l z (spanHz H N B k)).re| ≤
        2*per H M N B := by
  have hg := gain_pos h w.pos k
  have ha := hs hm w.pos hl hl'
  have hb := hs hm w.pos (by decide : 0<(1:ℕ))
    ((show ((1:ℕ):ℝ) ≤ (l:ℝ) by exact_mod_cast hl).trans hl')
  rw [Nat.cast_one] at hb
  rw [two_mul]
  exact (wide_real H hm hl z hU (radius_pos h.room hm hl hg)
    (radius_pos h.room hm (by decide) hg) (low_radius h w hk) k).trans (add_le_add ha hb)

theorem upper_atom (h : Stage H B) (hk : 0<k) (hs : Safe H k B)
    (w : Chart H X t M N b Q f) (hm : 0<M)
    (ha : q ∈ MX48.moduli H X B) (hb : d ∈ MX48.moduli H X B)
    (hp : p.Coprime q) (hr : r.Coprime d) :
    |weight H M (pulse X q d p r) -
      mark q d p r * (packet (MX79.test H M hm) (q.lcm d)
        (pole X q d p r) (spanHz H N B k)).re| ≤ 2*per H M N B := by
  have hq : 0<q := Nat.zero_lt_one.trans (MX48.moduli_gt H X B q ha)
  have hd : 0<d := Nat.zero_lt_one.trans (MX48.moduli_gt H X B d hb)
  have hx := (mem_filter.mp ha).2.2.1
  have hy := (mem_filter.mp hb).2.2.1
  rw [pulse_line hq hd hx hy hp hr,←mul_sub,abs_mul]
  have hv : |mark q d p r| ≤ 1 := by unfold mark;split <;> norm_num
  exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans
    (upper_packet h hk hs w hm (Nat.lcm_pos hq hd) (cut_size h w ha hb k) (lV h ha hb) _)



def fixedAtom (H X M N : ℕ) (B : ℝ) (k : ℕ) (hm : 0<M) : Kernel := fun q d p r =>
  mark q d p r * (packet (MX79.test H M hm) (q.lcm d)
    (pole X q d p r) (spanHz H N B k)).re

def fixedSum (H X M N b : ℕ) (B : ℝ) (k : ℕ) (hm : 0<M) (Q : Finset ℕ) (c : ℕ → ℝ) :=
  grid H X N b Q c (fixedAtom H X M N B k hm)

theorem fixed_book (h : Stage H B) (hk : 0<k) (hs : Safe H k B)
    (w : Chart H X t M N b Q f) (hm : 0<M) (hq : Q ⊆ MX48.moduli H X B)
    (hc : ∀ q ∈ Q, |c q| ≤ 1) :
    |project H X M N b Q c - fixedSum H X M N b B k hm Q c| ≤
      (H:ℝ)*N / logScale H^(313:ℝ) := by
  have hi : admits H X N b Q (prim H X M) (fixedAtom H X M N B k hm) (2*per H M N B) :=
    fun q hq' d hd _ p hp r hr _ => upper_atom h hk hs w hm
      (hq hq') (hq hd) (p_unit hp) (p_unit hr)
  have hp := per_pos h w.pos M
  exact (bound_grid w.window (by positivity) hi hc).trans
    ((mul_le_mul_of_nonneg_right (countV h hq) (by positivity)).trans (pay h w))

theorem fixed_obstruction (B : ℝ) (sw : SW) (hk : 0<k) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f, ∃ hm : 0<M, Chart H X t M N b Q f ∧
        (H:ℝ)*N/logScale H^(313:ℝ) <
          fixedSum H X M N b B k hm Q (signQ X t (PrimeBand N b) f) := by
  filter_upwards [projected_obstruction B sw, stages B,safe B hk] with H he h hs
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,w,ha⟩ := he hx hu hq ht hd
  have hm : 0<M := (mem_Icc.mp w.top.1).1
  have hb := fixed_book h hk hs w hm hq (fun q _ => sign_unit X t (PrimeBand N b) f q)
  refine ⟨M,N,b,f,hm,w,?_⟩
  have hh := squeeze (N:=N) h.room 312 ha (y:=fixedSum H X M N b B k hm Q
    (signQ X t (PrimeBand N b) f)) (by rw [show (312:ℝ)+1=313 by norm_num]; exact hb)
  rw [show (312:ℝ)+1=313 by norm_num] at hh
  exact hh
end MX81

