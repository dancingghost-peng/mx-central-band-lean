import Triangle73
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

namespace Shift
variable {A : Finset ℕ} {M N p r : ℕ}


open MX54 (nearInt)
variable {h : ℕ}
theorem trivialG (w h T : ℕ) : ‖G w h T‖ ≤ T := by
  apply (norm_sum_le ..).trans
  simp [Circle.norm_coe]

theorem distance (hw : 0 < w) (hh : h ∈ (range w).erase 0) :
    0 < nearInt w h ∧ (nearInt w h:ℝ)/w ≤ ‖(𝐞 (-(h:ℝ)/w):ℂ)-1‖ := by
  obtain ⟨hn,hs⟩ := mem_erase.mp hh
  have hu := mem_range.mp hs
  have hb := MX54.denom (l:=1) (j:=h) hw (by simp [Nat.mod_eq_of_lt hu,hn])
  exact ⟨by unfold nearInt;omega,by simpa [Nat.mod_eq_of_lt hu] using hb⟩

theorem geo (hw : 0 < w) (hh : h ∈ (range w).erase 0) (T : ℕ) :
    ‖G w h T‖ ≤ 2*w/(nearInt w h:ℝ) := by
  let z : ℂ := 𝐞 (-(h:ℝ)/w)
  have he : G w h T = ∑ i ∈ range T, z^i := by
    apply sum_congr rfl
    intro i _
    unfold z
    rw [MX50.char_pow,show (i:ℝ)*(-h/w) = -(h*(i:ℝ))/w by ring]
  obtain ⟨hp,hb⟩ := distance hw hh
  have hu : ‖G w h T‖ * ((nearInt w h:ℝ)/w) ≤ 2 := by
    apply (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans
    change ‖G w h T‖ * ‖z-1‖ ≤ 2
    rw [he,←norm_mul,geom_sum_mul]
    apply (norm_sub_le ..).trans
    norm_num [norm_pow,z,Circle.norm_coe]
  rw [le_div_iff₀ (by positivity)]
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at hu
  exact hu

def bnd (M w h : ℕ) : ℝ := min (2*M^2:ℝ) (4*(w:ℝ)^2/(nearInt w h:ℝ)^2)
theorem decay (M : ℕ) (hw : 0 < w) (hh : h ∈ (range w).erase 0) :
    ‖amp M w h‖ ≤ bnd M w h := by
  rw [amp,norm_mul,norm_mul,Circle.norm_coe,one_mul]
  apply le_min
  · apply (mul_le_mul (trivialG ..) (trivialG ..) (norm_nonneg _) (Nat.cast_nonneg _)).trans
    push_cast;apply le_of_eq;ring
  have h := (distance hw hh).1
  apply (mul_le_mul (geo hw hh M) (geo hw hh (2*M)) (norm_nonneg _)
    (by positivity)).trans
  apply le_of_eq;ring

theorem oscillation (M c : ℕ) (hw : 0 < w) :
    ‖side M w c‖ ≤ ∑ h ∈ (range w).erase 0, bnd M w h := by
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro h hh
  rw [norm_mul,E,Circle.norm_coe,mul_one]
  exact decay M hw hh
end Shift
end MX73
