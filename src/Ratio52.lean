import Margin49
import Scale52
open Finset Filter
noncomputable section
namespace MX52
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real MX19.Estimate.Spec MX50
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}

def γ : ℝ := β/4
def order : ℕ := 10000000000000
def loss (H : ℕ) : ℝ := (H:ℝ)^(-200:ℝ)
theorem loss_pos (H : ℕ) : 0 ≤ loss H := by unfold loss; positivity
def Gap (H : ℕ) := 10*osc H ≤ (H:ℝ)^(-γ)*(H:ℝ)^β
theorem gap_eventually : ∀ᶠ H in atTop, Gap H := by
  have hg : 0 < 600*(β-γ-θ) := by unfold γ θ β;norm_num
  filter_upwards [slow_log hg 10 0,eventually_ge_atTop 2] with H hs hh
  rw [pow_zero,mul_one] at hs
  have hp : (0:ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  apply (mul_le_mul_of_nonneg_right hs (by unfold osc;positivity : 0 ≤ osc H)).trans
  unfold slack osc
  rw [←rpow_add hp,←rpow_add hp]; exact le_of_eq (by congr 1;ring)

theorem ratio (a : Pair H i X R (firstCut H i d) j v r)
    {b : ℝ} (h : Lengths H i X d (firstCut H i d) j v (nextCut H i d j v) r b)
    (hg : Gap H) {k : ℕ} (hk : k ∈ ks H i r) :
    osc H*(k*j*v:ℕ)/((Qs d).n*(2:ℝ)^nextCut H i d j v) ≤ (H:ℝ)^(-γ) := by
  have hq : 0 < ((Qs d).n:ℝ) := by exact_mod_cast (Qs d).pos
  have hc : ((k*j*v:ℕ):ℝ) ≤ 5*Tile.C H i j v := by
    unfold Tile.C
    rw [Nat.mul_assoc,Nat.cast_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (MX50.span hk).1.2) (by positivity)
  have hh := (div_lt_iff₀ hq).mp (cut_pair a h).2.1
  have ht : 0 ≤ Tile.C H i j v := by unfold Tile.C;positivity
  have ho : 0 ≤ osc H := by unfold osc;positivity
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  calc
    _ ≤ 2*(osc H*(5*Tile.C H i j v)) := by gcongr
    _ = 10*osc H*Tile.C H i j v := by ring
    _ ≤ (H:ℝ)^(-γ)*(H:ℝ)^β*Tile.C H i j v := mul_le_mul_of_nonneg_right hg ht
    _ = (H:ℝ)^(-γ)*(Tile.C H i j v*(H:ℝ)^β) := by ring
    _ ≤ (H:ℝ)^(-γ)*(2*(2:ℝ)^nextCut H i d j v*(Qs d).n) := by gcongr
    _ = _ := by ring

theorem price_power {m : ℕ} (hm : order ≤ m) (hh : (1:ℝ)<H) :
    (H:ℝ)*((H:ℝ)^8)^2*1*(H:ℝ)^2*((H:ℝ)^(-γ))^m ≤ loss H := by
  have hp := zero_lt_one.trans hh
  have he : (10000000000000:ℝ) ≤ m := by exact_mod_cast hm
  rw [show (H:ℝ)*((H:ℝ)^8)^2*1*(H:ℝ)^2 = (H:ℝ)^19 by ring,←rpow_mul_natCast hp.le,
      ←rpow_natCast,←rpow_add hp]
  apply rpow_le_rpow_of_exponent_le hh.le
  unfold γ β;push_cast;linarith
end MX52
