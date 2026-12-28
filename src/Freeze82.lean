import Square82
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

theorem pick_path (T : MX18.Test) (h : Stage H B) (X N b : ℕ) (S : Finset ℕ) (U : ℝ)
    (hn : 0≤A) (he : A < fullSecond T H X N b (box H B) S U)
    (hd : 0<G) :
    ∃ a c : ℝ, 0≤a ∧ a<c ∧ c≤height H B ∧ A <
    (height H B*G)^2*whole H X N b B S U (vector T X a c G) := by
  have hr : 0<H := by have := h.room.big;omega
  have hc := cap_one h
  have hp : 0<height H B := by unfold height;positivity
  rw [raw_to_panel] at he
  have he' := (div_mul_cancel₀ A (pow_ne_zero 2 hp.ne')).trans_lt he
  obtain ⟨a,c,ha,hac,hc',hh⟩ := maximal81 T hr X N b S U
    (show 0 ≤ A/height H B^2 by positivity) he'
  refine ⟨a,c,ha,hac,hc',?_⟩
  rw [whole_identity _ _ _ _ _ _ _ _ _ _ G hac hd,mul_pow,mul_assoc] at hh
  have hv := sub_pos.mpr hac
  rw [mul_comm (A/_),mul_lt_mul_iff_right₀ (by positivity),div_lt_iff₀ (by positivity)] at hh
  exact hh.trans_eq (by ring)

def target (H N : ℕ) := ((H:ℝ)*N/logScale H^(313:ℝ))^2
def pot (H : ℕ) (B : ℝ) := 16*((H:ℝ)*V H B^2)
def levy (H N : ℕ) (B U : ℝ) := pot H B * (height H B * cost82 H N B U)^2

theorem pot_pos (h : Stage H B) : 0 < pot H B := by
  have := oneV h
  have := h.small.bigR
  unfold pot; positivity

theorem frozen (h : Stage H B) (w : Chart H X t M N b Q f) (hx : X<2*H)
    (hm : 0<M) (hh : Mass H) (hu : 0≤U) (S : Finset ℕ)
    (he : target H N < pot H B * fullSecond (MX79.test H M hm) H X N b (box H B) S U) :
    ∃ W, Slim N U W ∧ target H N < levy H N B U * whole H X N b B S U W := by
  have hp := pot_pos h
  rw [mul_comm,←div_lt_iff₀ hp] at he
  obtain ⟨a,c,ha,hac,ht,hh'⟩ := pick_path (MX79.test H M hm) h X N b S U
    (by unfold target;positivity) he (cost_pos h w.pos hu)
  refine ⟨_,vector_bound h w hx hm hh hu ha hac ht,?_⟩
  rwa [div_lt_iff₀ hp,mul_comm _ (pot H B),←mul_assoc] at hh'

end MX82

