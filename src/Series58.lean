import Bands58
open Finset Filter
noncomputable section
namespace MX58
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX19.Family
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
open Real

variable {q R P A b M k s N Y B W : ℕ} {D : Finset ℕ} {Z : ℝ}
variable {S I : Finset ℕ} {T L F η V : ℝ} {v u : ℕ → ℂ}

open MeasureTheory FourierTransform
variable {χ : ℝ → ℂ} {sg : ℤ} {j : ℕ}

def cut (B : ℕ) (χ : ℝ → ℂ) (y : ℝ) := χ (y/Real.sqrt B)
def changeScale (B : ℕ) (t : ℝ) := (𝐞 (t*Real.log (Real.sqrt B)):ℂ)
def kernel (_W B : ℕ) (sg : ℤ) (m n c : ℕ) :=
  if c.Coprime B then kreis B c sg m n / (Real.sqrt B:ℂ) else 0

theorem scale_eq (hb : 0 < B) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    shiftTest χ t (y/Real.sqrt B) = changeScale B t * shiftTest (cut B χ) t y := by
  unfold shiftTest changeScale cut
  rw [Real.log_div hy.ne' (by positivity), show -(t*(Real.log y-Real.log (Real.sqrt B))) =
    t*Real.log (Real.sqrt B) + -(t*Real.log y) by ring, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

theorem restore_phase (t : ℝ) (m n : ℕ) :
    geometricSide W (fun i l c => if c.Coprime B then
      atCusp W B c sg i l / (Real.sqrt B:ℂ) else 0)
      (fun y => shiftTest χ t (y/Real.sqrt B)) m n =
    turn W B n * geometricSide W (kernel W B sg)
      (fun y => shiftTest χ t (y/Real.sqrt B)) m n := by
  unfold geometricSide
  rw [←tsum_mul_left]
  apply tsum_congr
  intro c
  by_cases h : 0 < c ∧ W ∣ c
  · by_cases e : c.Coprime B
    · simp only [kernel,if_pos h,if_pos e,atCusp]
      ring
    · simp [h,kernel,e]
  · simp [h]

/-- Scalar identity with the translation phase removed from both sides. for each index. No coefficient vectors or large shift occur here. -/
structure Trace (N B W : ℕ) (L η : ℝ) (χ : ℝ → ℂ) (sg : ℤ) where
  packet : ∀ j, Packet N L η χ sg j
  entry : ∀ (t : ℝ) (m n : ℕ), 0 < m → 0 < n →
    HasSum (fun j => (packet j).eval t m n)
      (geometricSide W (kernel W B sg) (fun y => shiftTest χ t (y/Real.sqrt B)) m n)

theorem contracted (a : Trace N B W L η χ sg) (h : Size N B W P A D S Z F L η)
    (v u : ℕ → ℂ) (t : ℝ) :
    HasSum (fun j => contract D S A v u ((a.packet j).eval t))
    (changeScale B t * contract D S A v u
      (geometricSide W (kernel W B sg) (shiftTest (cut B χ) t))) := by
  simp only [contract,mul_sum]
  apply hasSum_sum (f:=fun d j => ∑ l ∈ S, (v d * star (u l))* (a.packet j).eval t (A*d) l)
  intro d hd
  apply hasSum_sum (f:=fun l j => (v d * star (u l))* (a.packet j).eval t (A*d) l)
  intro l hl
  have hm := Nat.mul_pos h.ha (h.left.pos d hd)
  have hn := h.right.pos l hl
  have he : geometricSide W (kernel W B sg) (fun y => shiftTest χ t (y/Real.sqrt B)) (A*d) l =
      changeScale B t * geometricSide W (kernel W B sg) (shiftTest (cut B χ) t) (A*d) l := by
    unfold geometricSide
    rw [←tsum_mul_left]
    apply tsum_congr
    intro c
    split
    next hc =>
      have := hc.1
      dsimp only
      rw [scale_eq h.toLevel.bp (y:=Real.sqrt (((A*d:ℕ):ℝ)*l)/c) (by positivity)]
      ring
    next => simp
  rw [mul_left_comm,←he]
  exact (a.entry t _ _ hm hn).mul_left _

theorem trace_bound (a : Trace N B W L η χ sg) (h : Size N B W P A D S Z F L η)
    (hc : Controls χ sg V) (v u : ℕ → ℂ) (t : ℝ) :
    ‖contract D S A v u (geometricSide W (kernel W B sg) (shiftTest (cut B χ) t))‖ ≤
      (1+|t|)^208*(9216*L^12*ram A*V*budget P N Z F D S v u) := by
  have hb : HasSum (fun j : ℕ => (1/2:ℝ)^j) 2 := by
    convert hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  have e := (contracted a h v u t).norm_le_of_bounded
    (hb.mul_left (4608*L^12*ram A*V*(1+|t|)^208*budget P N Z F D S v u))
    (fun j => packet_bound h (a.packet j) hc t v u)
  rw [norm_mul,show ‖changeScale B t‖ = 1 from Circle.norm_coe _,one_mul] at e
  exact e.trans (le_of_eq (by ring))

end MX58
