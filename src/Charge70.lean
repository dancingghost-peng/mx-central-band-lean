import Ram70
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

open MX18 MX19 MX19.Estimate MX49 Real
variable {i : Shape} {F : Finset UVJ} {h : ℤ}

def cost (H : ℕ) (i : Shape) (d : ℕ) :=
  fee H i d * (5*(Qs d).n*MX50.T H)

theorem charge (f : MX66G.Frame H i d) (dv : MX50.Divs H) (hF : F.card ≤ i.n.n)
    (hx : H ≤ X) (hu : X < 2*H) (hc : 0 < c) (hh : h ∈ shortModes H i d) :
    ‖centerSquare F i X d c h‖ ≤ cost H i d := by
  have hb := f.big
  have hm : 0 < h.natAbs ∧ h.natAbs ≤ H := by
    obtain ⟨hne,he⟩ := mem_erase.mp hh
    have := mem_Icc.mp he
    have ht := f.first_info.2.2.2.2
    have hj := Jle f
    omega
  have hz : 0 < (h*X).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_pos hm.1 (by omega)
  have hv : (h*X).natAbs ≤ H^8 := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul hm.2 hu.le).trans ((show H*(2*H) ≤ H^3 by
      nlinarith [Nat.mul_le_mul_right (H^2) hb]).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hq (q : ℕ) (hq : q ∈ MX69.modSet X d) : 0 < q ∧ q ≤ 5*(Qs d).n := by
    obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp hq).1
    have := f.location.1
    exact ⟨by omega,b⟩
  have he := MX50.ram_any _ hq (by decide : 0 < 1) hz
  simp only [mul_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at he
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun q ht => ram f dv hF ht hc h).trans
  rw [←mul_sum,cost]
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left (dv _ hv)
    (by positivity : 0 ≤ 5*((Qs d).n:ℝ)))) (by unfold fee;positivity)

def Tiny (H : ℕ) :=
  800 * Real.log H^1800 * (H:ℝ)^(13/100+3/10000:ℝ) ≤ (H:ℝ)^(49/100:ℝ)
theorem tiny : ∀ᶠ H in atTop, Tiny H :=
  grow (by norm_num : (13/100+3/10000:ℝ) < 49/100) 800 1800

theorem fee_bound (f : MX66G.Frame H i d) (ht : Tiny H) :
    Real.log H^600*(2*Real.log H^1200*(2*MX48.cut H*cost H i d)) ≤ MX69.V i d := by
  have hp := zero_lt_one.trans f.h
  have hq := (Qs d).pos
  have hQ : (H:ℝ)^(49/100:ℝ) ≤ (Qs d).n := by
    rw [←le_logb_iff_rpow_le f.h (by positivity)]
    exact (show (49/100:ℝ) ≤ 1/2-2*ε by unfold ε;norm_num).trans f.q.1
  have hc : 800*Real.log H^1800*(MX48.cut H*MX50.T H^3) ≤ (Qs d).n := by
    unfold MX48.cut MX50.T
    rw [←rpow_mul_natCast hp.le,←rpow_add hp,
      show (13/100:ℝ) + 1/10000*((3:ℕ):ℝ) = 13/100+3/10000 by norm_num]
    exact le_trans ht hQ
  calc
    _ = MX69.V i d * (800*Real.log H^1800*(MX48.cut H*MX50.T H^3)/(Qs d).n) := by
      rw [show 1800=600+1200 by decide,pow_add,cost,fee,MX69.V]
      field_simp
      <;> ring
    _ ≤ _ := mul_le_of_le_one_right (by unfold MX69.V;positivity)
      ((div_le_one (by positivity)).mpr hc)
end MX70
