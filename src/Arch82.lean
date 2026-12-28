import Integral82
import ScaleCost82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

variable {a₀ a₁ : ℝ} {x : Trip}
theorem arch_bound (h : Stage H B) (w : Chart H X t M N b Q f) (hx : X<2*H)
    (hm : 0<M) (hh : Mass H) (hu : 0≤U) (ha : 0≤a₀) (hc : a₀<a₁)
    (ht : a₁≤height H B) (hp : N≤x.1) (hf : |(x.2.2:ℝ)|≤U) :
    ‖arch (MX79.test H M hm) X a₁ x - arch (MX79.test H M hm) X a₀ x‖ ≤
      (a₁-a₀)*cost82 H N B U := by
  have hn := w.pos
  have hl := h.room.pos
  have hd := sub_pos.mpr hc
  have hm' : (M:ℝ) ≤ H/N := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast w.scale.2.trans (Nat.div_le_self H 2)
  have ht' := (hh M hm).trans (mul_le_mul_of_nonneg_right hm' hl.le)
  have hz := slope_bound h hn hu
  have hh' := cap_one h
  have hs := stretch_one N hu
  apply (arch_lip (MX79.test H M hm) X x ha hc.le ht
    (fun y hy => freq_bound w hx hp hf (test_support hm hy))).trans
  rw [cost82,←mul_assoc (a₁-a₀) ((H:ℝ)/N*logScale H),mul_right_comm (a₁-a₀) ((H:ℝ)/N*logScale H)]
  have hi : 0 ≤ MX19.derivMass (MX79.test H M hm) 0 := by
    unfold MX19.derivMass
    exact integral_nonneg fun _ => norm_nonneg _
  exact mul_le_mul (mul_le_mul_of_nonneg_left hz hd.le) ht' hi (by positivity)

def jump (T : MX18.Test) (X : ℕ) (a c : ℝ) (x : Trip) :=
  arch T X c x - arch T X a x
def vector (T : MX18.Test) (X : ℕ) (a c D : ℝ) (x : Trip) :=
  jump T X a c x / (((c-a)*D:ℝ):ℂ)
def Slim (N : ℕ) (U : ℝ) (W : Trip → ℂ) :=
  ∀ x : Trip, N ≤ x.1 → |(x.2.2:ℝ)| ≤ U → ‖W x‖ ≤ 1

theorem vector_bound (h : Stage H B) (w : Chart H X t M N b Q f) (hx : X<2*H)
    (hm : 0<M) (hh : Mass H) (hu : 0≤U) (ha : 0≤a₀) (hc : a₀<a₁)
    (ht : a₁≤height H B) :
    Slim N U (vector (MX79.test H M hm) X a₀ a₁ (cost82 H N B U)) := by
  intro x hp hf
  have hz := mul_pos (sub_pos.mpr hc) (cost_pos h w.pos hu)
  rw [vector,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,div_le_iff₀ hz,one_mul]
  exact arch_bound h w hx hm hh hu ha hc ht hp hf

end MX82

