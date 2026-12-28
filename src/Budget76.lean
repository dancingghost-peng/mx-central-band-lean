import Beta76
import Signed76
import Rest76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

open MX73 (once goodV)
open MX75 (chosen)
open MX72 (switched)
variable {y z w a b i j : ℕ}

structure Scales (H l u Y w y W k Z r z : ℕ) (B : ℝ) : Prop where
  lp : 0 < l
  vp : 0 < H/(2*u)
  Yp : 1 < Y
  Ylog : 1 ≤ log Y
  Yw : Y ≤ w
  wy : w ≤ y
  yW : y ≤ W
  WZ : W ≤ Z
  cap : 2*H ≤ (Z+1)^r
  zp : 1 < z
  zlog : 1 ≤ log z
  zH : log H ≤ z
  cut : (W:ℝ) ≤ MX48.cut H
  orig : MX75.Band H l u (Y+1) Z B
  alpha : MX75.Band H (H/(2*u)) ((2*H/l)*w^(2*k)) (y+1) Z B
  len : W^(2*k) ≤ H
  beta : (↑(W^(2*k):ℕ):ℝ)*logScale H^128 ≤ MX74.floorSide H B

def priceA (H X l u Y w k z : ℕ) (B : ℝ) :=
  MX72.C0 H B * (MX75.budgetPhi z * (((↑(2*H/l:ℕ)):ℝ)/(↑(H/(2*u):ℕ):ℝ)) *
    MX75.eCost X Y w k) + 32*MX53.B^2*MX55.size H 7

def root (x : ℝ) := x^(1/16:ℝ)
def price16 (H X Y y W k r : ℕ) (B : ℝ) :=
  root (priceB H X y W k B ^15 * readCost X Y r)

theorem root_le {x y : ℝ} (h : 0 ≤ x) (hh : x^16 ≤ y) : x ≤ root y := by
  unfold root
  have he := Real.rpow_le_rpow (pow_nonneg h _) hh (by norm_num : (0:ℝ) ≤ 1/16)
  rw [←Real.rpow_natCast_mul h] at he
  norm_num at he
  exact he

theorem restored (ls : MX54.LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t l u Y w y W k Z r z : ℕ} {B : ℝ},
    H ≤ X → X < 2*H → t ≤ H/2 → Scales H l u Y w y W k Z r z B → ∀ Q : Finset ℕ,
    bill (good H X t B (chosen X y W)) X (clearQ Y Z Q) ≤ price16 H X Y y W k r B := by
  filter_upwards [beta76 ls sw] with H h
  intro X t l u Y w y W k Z r z B hx hu ht s Q
  have hy := s.Yw.trans s.wy
  have hyp := s.Yp.trans_le hy
  have hz := hyp.trans_le (s.yW.trans s.WZ)
  have hlog := s.Ylog.trans
    (log_le_log (by exact_mod_cast (show 0 < Y by have := s.Yp;omega)) (Nat.cast_le.mpr hy))
  apply root_le (reads_nn ..)
  exact h hx hu ht hyp hlog s.yW s.len s.beta s.cut s.Yp (by omega : 0 < Z)
    (hu.le.trans s.cap) (fun _ h => (mem_filter.mp h).2)

end MX76
