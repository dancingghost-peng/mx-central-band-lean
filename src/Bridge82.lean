import Freeze82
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

theorem pre_square (B : ℝ) (sw : SW) (hk : 4≤k) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f S W, S ∈ (PrimeBand N b).powerset ∧
        Chart H X t M N b Q f ∧
        let U := spanHz H N B k
        U < (N:ℝ)^2 ∧ Slim N U W ∧
        target H N < levy H N B U * whole H X N b B S U W := by
  filter_upwards [fixed_second B sw hk,stages B,mass] with H he h hh
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,hm,S,hS,w,hv,ha⟩ := he hx hu hq ht hd
  have hi := ha.trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (second_box h hq hm k S) (by positivity)) (by norm_num))
  rw [←mul_assoc] at hi
  obtain ⟨W,hw,hx'⟩ := frozen h w hu hm hh (span_pos h w.pos k).le S hi
  exact ⟨M,N,b,f,S,W,hS,w,hv,hw,hx'⟩

theorem levy_pos (h : Stage H B) (hn : 0<N) (hu : 0≤U) :
    0 < levy H N B U := by
  have h₁ := cost_pos h hn hu
  have h₂ := pot_pos h
  have h₃ := h.small.bigR
  have h₄ := cap_one h
  unfold levy height; positivity

end MX82

