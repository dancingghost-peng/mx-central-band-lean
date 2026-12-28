import Set81
import Box81
import Mass80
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

def cap81 (H : ℕ) (B : ℝ) := gate H*V H B^2
def unitCost (H N : ℕ) (B : ℝ) := logScale H * cap81 H B / N
theorem pos_cost (h : Stage H B) (N : ℕ) : 0 ≤ unitCost H N B := by
  have hl := h.room.pos
  unfold unitCost cap81 gate;positivity

theorem coeff_bound (_hr : MX53.Room H) (hm : 0<M) (X q d : ℕ) (x : Trip)
    (ha : MX19.derivMass (MX79.test H M hm) 0 ≤ M*logScale H) :
    ‖coeff (MX79.test H M hm) X q d x‖ ≤
      (q.lcm d:ℝ)⁻¹*(M*logScale H) := by
  simp only [coeff,waves,norm_mul,Circle.norm_coe,mul_one,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (q.lcm d))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ ha
  simpa only [pow_zero,one_mul] using
    MX19.homogeneous (MX79.test H M hm) 0 ((x.2.2:ℝ)/(q.lcm d:ℝ))

def Mass (H : ℕ) := ∀ (M : ℕ) (hm : 0<M),
   MX19.derivMass (MX79.test H M hm) 0 ≤ M*logScale H

theorem mass : ∀ᶠ H : ℕ in atTop, Mass H := by
  obtain ⟨C,hc,he⟩ := mass_bound 0
  filter_upwards [MX53.room53,MX76.grow76.eventually (eventually_ge_atTop (2*C))] with H hr hl
  intro M hm
  apply (he hr hm).trans
  rw [pow_zero,one_mul,mul_right_comm 2 (M:ℝ) C,mul_comm (2*C)]
  exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)

theorem cost (h : Stage H B) (w : Chart H X t M N b Q f) (hm : 0<M)
    (ha : q ∈ box H B) (hb : d ∈ box H B) (hg : (q.gcd d:ℝ) ≤ gate H)
    (hh : Mass H) (x : Trip) :
    ‖coeff (MX79.test H M hm) X q d x‖ ≤ unitCost H N B := by
  have hl := h.room.pos
  have hn := w.pos
  have hi := Nat.lcm_pos (pos_q ha) (pos_q hb)
  have hw : (M:ℝ)*N ≤ H := by exact_mod_cast (w.scale.2.trans (Nat.div_le_self H 2))
  have ht : (M:ℝ)*N ≤ (q.lcm d:ℝ)*cap81 H B := hw.trans (box_volume ha hb hg)
  apply (coeff_bound h.room hm X q d x (hh M hm)).trans
  rw [unitCost,←div_eq_inv_mul,div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_left ht hl.le using 1 <;> ring

end MX81

