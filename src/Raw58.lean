import Paid58
import Incoming58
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

open MX49
theorem prime_base {x y : ℕ} (hx : Nat.Prime x) (hy : Nat.Prime y) :
    Squarefree (Nat.lcm x y) := by
  by_cases h : x=y
  · subst y
    simpa using hx.squarefree
  have cp := (Nat.coprime_primes hx hy).mpr h
  rw [cp.lcm_eq_mul]
  exact (Nat.squarefree_mul cp).mpr ⟨hx.squarefree,hy.squarefree⟩

theorem make_level {x y c e d f w X J : ℕ} (hx : Nat.Prime x) (hy : Nat.Prime y)
    (hd : d ∣ c) (hf : f ∣ e) (hw : Squarefree w)
    (hb : (c*e).Coprime (w*Nat.lcm x y)) (hc : w.Coprime (Nat.lcm x y))
    (ha : X.Coprime (x*y)) (hp : 0 < X) (hj : J ∣ X) :
    let b := Nat.lcm (c*d) (e*f)
    let p := Nat.lcm x y
    0 < c → 0 < e → Level (b*(w*p)) b (w*p) p (X/J) := by
  intro b p hc₀ he₀
  have hd₀ := Nat.pos_of_dvd_of_pos hd hc₀
  have hf₀ := Nat.pos_of_dvd_of_pos hf he₀
  have hb₀ : 0 < b := Nat.lcm_pos (by positivity) (by positivity)
  have hu : 0 < w := Nat.pos_of_ne_zero hw.ne_zero
  have hp₀ : 0 < p := Nat.lcm_pos hx.pos hy.pos
  have hj₀ := Nat.pos_of_dvd_of_pos hj hp
  have db : b ∣ (c*e)*(c*e) := Nat.lcm_dvd
    (mul_dvd_mul (dvd_mul_right ..) (hd.trans (dvd_mul_right ..)))
    (mul_dvd_mul (dvd_mul_left ..) (hf.trans (dvd_mul_left ..)))
  refine ⟨rfl,(hb.mul_left hb).of_dvd_left db,
    (Nat.squarefree_mul hc).mpr ⟨hw,prime_base hx hy⟩,dvd_mul_left _ _,?_,by positivity,
    Nat.div_pos (Nat.le_of_dvd hp hj) hj₀⟩
  exact (ha.of_dvd_left (Nat.div_dvd_of_dvd hj)).of_dvd_right
    (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))

/-- Drappeau's scalar trace in the translated coordinates. The spectral coefficients
in each packet refer to the Atkin-Lehner chart, before its translation. -/
structure Raw (N B W : ℕ) (L η : ℝ) (χ : ℝ → ℂ) (sg : ℤ) where
  packet : ∀ j, Packet N L η χ sg j
  scalar : ∀ (t : ℝ) (m n : ℕ), 0 < m → 0 < n →
    HasSum (fun j => turn W B n * (packet j).eval t m n)
      (geometricSide W (fun i l c => if c.Coprime B then
        atCusp W B c sg i l / (Real.sqrt B:ℂ) else 0)
        (fun y => shiftTest χ t (y/Real.sqrt B)) m n)

def dephase (r : Raw N B W L η χ sg) : Trace N B W L η χ sg where
  packet := r.packet
  entry := by
    intro t m n hm hn
    have ht : turn W B n ≠ 0 := by
      intro h
      have := turn_unit W B n
      rw [h,norm_zero] at this
      exact zero_ne_one this
    have e := (r.scalar t m n hm hn).mul_left (turn W B n)⁻¹
    simpa only [restore_phase,inv_mul_cancel_left₀ ht] using e

theorem drappeau58 {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {N B W P A : ℕ} {D S : Finset ℕ} {Z F L η : ℝ}
      {sg : ℤ} (K : MX48.Scale),
      let ξ := center58 A Z F K P B
      Raw N B W L η (cutoff ξ) sg → Size N B W P A D S Z F L η →
      L ≤ (H:ℝ)^(δ/100) → (ξ^2)⁻¹ ≤ (H:ℝ)^16 → 80*π*ξ ≤ slack δ H →
      (sg=1 ∨ sg= -1) → ∀ (v u : ℕ → ℂ) (w : Plane),
      ‖auxSum W B A sg D S v u (modulate (phi K P) (w 0))‖ ≤
      freeCost w*(H:ℝ)^δ*Real.sqrt B*ram A*(1+((ξ^2)⁻¹)^(7/64:ℝ))*
        budget P N Z F D S v u := by
  filter_upwards [paid58 hd] with H ha
  intro N B W P A D S Z F L η sg K ξ r
  exact ha K (dephase r)

end MX58
