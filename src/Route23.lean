import Separate23
import HeckeSum19
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open scoped SchwartzMap RealInnerProductSpace

variable {q X : ℕ} {sgn : ℤ} {D S : Finset ℕ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def sheetCol (D : Finset ℕ) (F : Sheet) (m : ℕ) :=
  unitCol F (physical D F (m+3)) m

structure Transform23 (q X : ℕ) (sgn : ℤ) (D S : Finset ℕ) (F : Sheet)
    (a : ℕ → ℂ) (φ : Test) (m : ℕ) (μ : Measure Ω) where
  cutoff : ℝ → ℂ
  loc : ∀ d ∈ D, ∀ l ∈ S, Localisation q (X*d) l φ cutoff
  A : ℝ → Ω → ℕ → ℕ → ℂ
  fee : Plane → ℝ → Ω → ℝ
  entry : ∀ t, ∀ d ∈ D, ∀ l ∈ S,
      geometricSide q (klSigned sgn) (shiftTest cutoff t) (X*d) l =
        ∫ o, A t o (X*d) l ∂μ
  int : ∀ t, ∀ d ∈ D, ∀ l ∈ S, Integrable (fun o => A t o (X*d) l) μ
  br : ∀ (w : Plane) t o, Branch X D S (twistL (sheetCol D F m w) X t)
      (twistR (rightTwist a (w 1)) t) (A t o) (fee w t o)
  hf : ∀ w t, Integrable (fee w t) μ
  outer : ∀ w : Plane, Integrable
    (fun t => ‖𝓕 (modulate φ (w 0)).f t‖ * (∫ o, fee w t o ∂μ))

def Localisation.turn {q i j : ℕ} {φ : Test} {cut : ℝ → ℂ}
    (h : Localisation q i j φ cut) (a : ℝ) :
    Localisation q i j (modulate φ a) cut where
  E := h.E
  out := by
    intro c hc hp hd
    obtain ⟨h₁,h₂⟩ := h.out c hc hp hd
    exact ⟨by simp [modulate,h₁],h₂⟩
  inside := by
    intro c hc hp hd
    simp only [modulate]
    rw [mul_right_comm,h.inside c hc hp hd]
    

variable {F : Sheet} {a : ℕ → ℂ} {φ : Test} {m : ℕ}
namespace Transform23
variable (b : Transform23 q X sgn D S F a φ m μ)

def bill (w : Plane) := ∫ t : ℝ, ‖𝓕 (modulate φ (w 0)).f t‖ * (∫ o, b.fee w t o ∂μ)
def weighted (w : Plane) := snow w * (b.bill w/(1+‖w‖)^m)

theorem atom (hx : 0 < X) (hd : ∀ d ∈ D, 0 < d) (hs : ∀ l ∈ S, 0 < l)
    (w : Plane) : ‖atom23 q X sgn D S F a φ m w‖ ≤ b.bill w :=
  seven_bound sgn _ _ _ b.cutoff hx hd hs (norm_col D F m w)
    (fun d h l h' => (b.loc d h l h').turn (w 0)) b.A (b.fee w) b.entry
    b.int (b.br w) (b.hf w) (b.outer w)

theorem route (hx : 0 < X) (hd : ∀ d ∈ D, 0 < d) (hs : ∀ l ∈ S, 0 < l)
    (E : Finset ℕ) (out : ∀ c ∉ E, 0 < c → q ∣ c → φ.f (Real.log c) = 0)
    (hw : Integrable b.weighted) :
    ‖triple23 D S E F (entry23 q X sgn a φ)‖ ≤
       physical D F (m+3) * ∫ w : Plane, b.weighted w := by
  rw [separate23 q X sgn D S E F a φ m out,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hw.const_mul _)
  filter_upwards with w
  have ha : 0 < allowance (physical D F (m+3)) m w :=
    div_pos (physical_ge D F (m+3)).1 (by positivity)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  apply (mul_le_mul_of_nonneg_left (b.atom hx hd hs w) ha.le).trans
  exact le_of_eq (by rw [allowance,weighted,snow,pow_add]; field_simp)
end Transform23
end MX19
