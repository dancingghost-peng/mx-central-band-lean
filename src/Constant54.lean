import Row54
import Ram54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
open MX52 MX52A

def billK (H i d : ℕ) :=
  mid H i d^2*(10*(M H i).n/(Qs d).n)*(5*(Qs d).n*T H)
theorem constant_cost (c : Context H i d X) {h : ℤ} (hh : h ∈ modes54 H i d) :
    ‖∑ q ∈ block (Qs d).n, square (Qs d) (M H i) (cell H i hw X κ) X h q‖ ≤
      billK H i d := by
  obtain ⟨f⟩ := c.geom
  have hx := c.lo
  have hX := c.hi
  have hb := f.big
  have hu : h.natAbs ≤ H := by
    have ht := f.first_info.2.2.2.2
    have hm := (mode54 hh).2
    have hj := Jle f
    omega
  have hz : 0 < (h*X).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_pos (mode54 hh).1 (by omega)
  have hv : (h*X).natAbs ≤ H^8 := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul hu hX.le).trans ((show H*(2*H) ≤ H^3 by
      nlinarith [Nat.mul_le_mul_right (H^2) hb]).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hq (q : ℕ) (hq : q ∈ block (Qs d).n) : 0 < q ∧ q ≤ 5*(Qs d).n :=
    ⟨Nat.zero_lt_one.trans (digits f hq).1,(digits f hq).2.2⟩
  have he := ram_any _ hq (by decide : 0 < 1) hz
  simp only [mul_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at he
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun q hq => row_cost (X:=X) (hw:=hw) (κ:=κ) f c.ok c.divs hq h)).trans
  rw [←mul_sum,billK]
  have := (Qs d).pos
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left (c.divs _ hv)
    (by positivity : 0 ≤ 5*((Qs d).n:ℝ)))) (by positivity)

end MX54
