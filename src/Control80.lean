import Ledger80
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
def Safe (H k : ℕ) (B : ℝ) :=
  ∀ {M N l : ℕ}, ∀ hm : 0<M, 0<N → 0<l → (l:ℝ) ≤ H*V H B^2 →
    MX19.highFee (MX79.test H M hm) l (radius H M l (gain H N B k)) k * Z ≤ per H M N B

theorem safe (B : ℝ) (hk : 0<k) :
    ∀ᶠ H : ℕ in atTop, Safe H k B := by
  filter_upwards [stages B,uniform k] with H h he
  intro M N l hm hn hl hu
  have hg := gain_pos h hn k
  have hi := he hm hl hg
  rw [gain_eq h hn hk] at hi
  apply hi.trans
  unfold per
  have := eng h hn
  have := h.room.pos
  gcongr

theorem packet_error (h : Stage H B) (hk : 0<k) (hs : Safe H k B)
    (w : Chart H X t M N b Q f) (hm : 0<M) (hl : 0<l)
    (hl' : (l:ℝ) ≤ H*V H B^2) (z : ℕ) :
    |line H M l z - (l:ℝ)⁻¹*line H M 1 0 -
      (packet (MX79.test H M hm) l z (radius H M l (gain H N B k))).re| ≤
        2*per H M N B := by
  have hg := gain_pos h w.pos k
  have ha := hs hm w.pos hl hl'
  have hb := hs hm w.pos (by decide : 0<(1:ℕ))
    ((show ((1:ℕ):ℝ) ≤ (l:ℝ) by exact_mod_cast hl).trans hl')
  rw [Nat.cast_one] at hb
  rw [two_mul]
  exact (real_packet H hm hl z (radius_pos h.room hm hl hg)
    (radius_pos h.room hm (by decide) hg) (low_radius h w hk) k).trans (add_le_add ha hb)

theorem atom_error (h : Stage H B) (hk : 0<k) (hs : Safe H k B)
    (w : Chart H X t M N b Q f) (hm : 0<M)
    (ha : q ∈ MX48.moduli H X B) (hb : d ∈ MX48.moduli H X B)
    (hp : p.Coprime q) (hr : r.Coprime d) :
    |weight H M (pulse X q d p r) -
      mark q d p r * (packet (MX79.test H M hm) (q.lcm d)
        (pole X q d p r) (radius H M (q.lcm d) (gain H N B k))).re| ≤ 2*per H M N B := by
  have hq : 0<q := Nat.zero_lt_one.trans (MX48.moduli_gt H X B q ha)
  have hd : 0<d := Nat.zero_lt_one.trans (MX48.moduli_gt H X B d hb)
  have hx := (mem_filter.mp ha).2.2.1
  have hy := (mem_filter.mp hb).2.2.1
  rw [pulse_line hq hd hx hy hp hr,←mul_sub,abs_mul]
  have hv : |mark q d p r| ≤ 1 := by unfold mark;split <;> norm_num
  exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans
    (packet_error h hk hs w hm (Nat.lcm_pos hq hd) (lV h ha hb) _)

end MX80

