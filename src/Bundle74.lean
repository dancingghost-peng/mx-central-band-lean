import Edges74
import Zero74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

variable {e : ℕ × ℕ} {z : ℕ → ℕ → ℂ}
def wt (M d : ℕ) (z : ℕ → ℕ → ℂ) (e : ℕ × ℕ) (h : ℕ) :=
  z e.1 e.2 * (amp M (d*prod e) h / (↑(d*prod e):ℂ))

def packet (M d X : ℕ) (z : ℕ → ℕ → ℂ) (e : ℕ × ℕ) (u : ℕ × ℕ) :=
  ∑ h ∈ primitive d (prod e), wt M d z e h * wave d X e h u

theorem packet_eq (v : Valid d e) (M X : ℕ) (z : ℕ → ℕ → ℂ) (u : ℕ × ℕ) :
    z e.1 e.2 * chan M X d e.1 e.2 u = packet M d X z e u := by
  by_cases a : u.1.Coprime e.1 ∧ u.2.Coprime e.2
  · rw [chan,if_pos a,compact M d _ v.one v.two v.ne,mul_sum,packet]
    apply sum_congr rfl
    intro h _
    rw [wave,if_pos a,wt,mul_assoc];rfl
  simp only [packet,chan,wave,if_neg a,mul_zero,sum_const_zero]

theorem bundle_eq (a : Range d r P) (M X : ℕ) (z : ℕ → ℕ → ℂ) (u : ℕ × ℕ) :
    bundle M X d P z u = ∑ e ∈ edges P, packet M d X z e u := by
  apply Eq.trans (b:=∑ e ∈ edges P, z e.1 e.2 * chan M X d e.1 e.2 u)
  · rw [edges,sum_filter,sum_product,MX73.Shift.bundle]
    apply sum_congr rfl
    intro p _
    have eq : P.erase p = P.filter (fun q => q ≠ p) := by ext; simp [and_comm]
    rw [eq,sum_filter]
  exact sum_congr rfl fun e he => packet_eq (valid a he) M X z u

def scale (M d r : ℕ) := 2*(M:ℝ)^2/(d*r^2:ℝ)

theorem wt_bound (hd : 0 < d) (hm : d ≤ M) (a : Range d r P)
    (he : e ∈ edges P) (hz : ∀ p q, ‖z p q‖ ≤ 1) (h : ℕ) :
    ‖wt M d z e h‖ ≤ scale M d r * rate M (d*prod e) h := by
  have hr := a.pos
  have hM := hd.trans_le hm
  rw [wt,norm_mul,norm_div,Complex.norm_natCast]
  apply (mul_le_of_le_one_left (by positivity : 0 ≤ ‖amp M (d*prod e) h‖/(↑(d*prod e):ℝ))
    (hz e.1 e.2)).trans
  have hg : (d:ℝ)*r^2 ≤ (↑(d*prod e):ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left d (bounds a he).1
  apply (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hg).trans
  unfold scale rate
  exact le_of_eq (by field_simp)

end MX74
