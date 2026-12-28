import Cells80
import Thin80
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

theorem invoice (hr : MX53.Room H) (s : MX49.Small H B) (hx : H ≤ X) (hu : X < 2*H)
    (hs : Q ⊆ MX48.moduli H X B) (hw : Chart H X t M N b Q f)
    (hc : ∀ q ∈ Q, |c q| ≤ 1) :
    |remainder H X M N b Q c - project H X M N b Q c| ≤
      (H:ℝ)*N / logScale H^(312:ℝ) := by
  have hp : 1 ≤ (H:ℝ)^(3/5:ℝ) := Real.one_le_rpow s.bigR.le (by norm_num)
  have hn : (N:ℝ) ≤ MX48.cut H :=
    (Nat.cast_le.mpr hw.endpts.1).trans hw.endpts.2.2
  exact (aggregate hw.window hc).trans ((mul_le_mul_of_nonneg_left
    (fees hw.window.qs hp (moduli_card s hs)) (sq_nonneg _)).trans (room_cost hr hx hu hn))

theorem squeeze (hr : MX53.Room H) (n : ℝ) {x y : ℝ}
    (ha : (H:ℝ)*N/logScale H^(n:ℝ) < x)
    (hb : |x-y| ≤ (H:ℝ)*N/logScale H^((n:ℝ)+1)) :
    (H:ℝ)*N/logScale H^((n:ℝ)+1) < y := by
  have h := hr.pos
  have hh : 2 * ((H:ℝ)*N/logScale H^((n:ℝ)+1)) ≤ (H:ℝ)*N/logScale H^(n:ℝ) := by
    rw [Real.rpow_add h, Real.rpow_one,←div_div]
    have hu : 2 ≤ logScale H := by linarith [hr.large]
    rw [←mul_div_assoc,div_le_iff₀ h,mul_comm 2]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  linarith [(abs_le.mp hb).2]

theorem projected_obstruction (B : ℝ) (sw : SW) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f, Chart H X t M N b Q f ∧
        (H:ℝ)*N/logScale H^(312:ℝ) <
          project H X M N b Q (signQ X t (PrimeBand N b) f) := by
  filter_upwards [rows_obstruction B sw,MX53.room53,MX49.small B] with H he hr hs
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,hw,ha⟩ := he hx hu hq ht hd
  have hb := invoice hr hs hx hu hq hw (fun q _ => sign_unit X t (PrimeBand N b) f q)
  refine ⟨M,N,b,f,hw,?_⟩
  have hh := squeeze (N:=N) hr 311 (x:=remainder H X M N b Q (signQ X t (PrimeBand N b) f))
    (y:=project H X M N b Q (signQ X t (PrimeBand N b) f)) ha
    (by rw [show (311:ℝ)+1=312 by norm_num]; exact hb)
  rw [show (311:ℝ)+1=312 by norm_num] at hh
  exact hh

end MX80

