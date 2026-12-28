import Support71
open Finset Filter
noncomputable section
namespace MX71
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {u : Bool} {h : ℤ} {t z : UVJ}

def lineCost (H : ℕ) (i : Shape) (d : ℕ) :=
  (i.m.n:ℝ)/(Qs d).n^2 * (MX50.T H^5 * (2*(H:ℝ)^(31/100:ℝ)))

theorem highN (f : Frame H i d) : (i.n.n:ℝ) ≤ (H:ℝ)^(62/100:ℝ) := by
  have hj := i.jp
  have hk := i.k.pos
  rw [show i.n.n=i.k.n*i.j from rfl,Nat.cast_mul,←logb_le_iff_le_rpow f.h (by positivity),
    logb_mul (by positivity) (by positivity)]
  have hz := f.Jh
  have hb := f.Kh
  have h := (MX57.lengths f.box).2.2.1
  unfold MX49.ε at *
  linarith

theorem fee (f : Frame H i d) (hn : n ≤ 4*i.n.n) :
    (i.m.n:ℝ)/(Qs d).n^2 * (MX50.T H^5 * √n) ≤ lineCost H i d := by
  have hp := zero_lt_one.trans f.h
  have hl : 0 ≤ MX50.T H := by unfold MX50.T; positivity
  unfold lineCost
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,←rpow_mul_natCast hp.le,
      show (31/100:ℝ)*((2:ℕ):ℝ)=62/100 by norm_num,show (2:ℝ)^2=4 by norm_num]
  exact le_trans (by exact_mod_cast hn : (n:ℝ) ≤ 4*i.n.n)
    (mul_le_mul_of_nonneg_left (highN f) (by norm_num))

def Saving (H : ℕ) :=
  8*Real.log H^1800*(H:ℝ)^(13/100+5/10000+31/100:ℝ) ≤ (H:ℝ)^(49/100:ℝ)

theorem eventualSaving : ∀ᶠ H in atTop, Saving H :=
  grow (by norm_num : (13/100+5/10000+31/100:ℝ) < 49/100) 8 1800

theorem expense (f : Frame H i d) (hs : Saving H) :
    Real.log H^600 * (2*Real.log H^1200 * (2*MX48.cut H *
      ((i.n.n:ℝ)*(i.n.n*lineCost H i d)))) ≤ MX69.V i d := by
  have hp := zero_lt_one.trans f.h
  have hq := (Qs d).pos
  have hQ : (H:ℝ)^(49/100:ℝ) ≤ (Qs d).n := by
    rw [←le_logb_iff_rpow_le f.h (by positivity)]
    exact (show (49/100:ℝ) ≤ 1/2-2*MX49.ε by unfold MX49.ε;norm_num).trans f.q.1
  have hc : 8*Real.log H^1800*(MX48.cut H*MX50.T H^5*(H:ℝ)^(31/100:ℝ)) ≤ (Qs d).n := by
    unfold MX48.cut MX50.T
    rw [←rpow_mul_natCast hp.le,←rpow_add hp,←rpow_add hp,
      show (13/100:ℝ)+1/10000*((5:ℕ):ℝ)+31/100=13/100+5/10000+31/100 by norm_num]
    exact le_trans hs hQ
  calc
    _ = MX69.V i d * (8*Real.log H^1800*(MX48.cut H*MX50.T H^5*(H:ℝ)^(31/100:ℝ))/(Qs d).n) := by
      rw [show 1800=600+1200 by decide,pow_add,lineCost,MX69.V]
      field_simp
      ring
    _ ≤ _ := mul_le_of_le_one_right (by unfold MX69.V;positivity)
      ((div_le_one (by positivity)).mpr hc)
end MX71
