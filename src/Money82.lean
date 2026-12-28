import Ready82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

variable {K : Finset Key} {F : Key → ℂ} {J : Finset ℕ}
variable {C D Y R S₀ : ℝ}

def l2 (K : Finset Key) (F : Key → ℂ) := ∑ a ∈ K, ‖F a‖^2
def restricted (K : Finset Key) (F : Key → ℂ) (m : ℕ) :=
  ∑ a ∈ K with (m:ℤ) ∣ a.2.2, ‖F a‖^2
def shiftFee (X : ℕ) (C D Y R S₀ : ℝ) :=
  C*S₀*(R*S₀ + Y)*(C+R*D)+X*S₀*Y*R
def tailFee (C D Y R S₀ : ℝ) :=
  C^2*D*S₀*Real.sqrt (R*(R*S₀+Y)) + D^2*Y*R
def theta : ℝ := 7/32
def abCost (X : ℕ) (C D Y R S₀ : ℝ) (J : Finset ℕ) (K : Finset Key) (F : Key → ℂ) :=
  (X:ℝ)^theta * (∑ m ∈ J, (m:ℝ)^theta *
    shiftFee X C D (Y/m) R S₀ * restricted K F m) + tailFee C D Y R S₀ * l2 K F

def Rated (N : ℕ) (U : ℝ) (J : Finset ℕ) (K : Finset Key) (F : Key → ℂ) :=
  l2 K F ≤ weightCost N U ∧
  (∑ m ∈ J, (m:ℝ)^theta * restricted K F m) ≤ (∑ m ∈ J, tau m) * weightCost N U

theorem rated (W : Trip → ℂ) (hi : Invoice X N b g S U (coeff82 W))
    (K : Finset Key) (J : Finset ℕ) (hj : ∀ m ∈ J, 0<m ∧ ∃ j : ℕ, m ∣ X^j) :
    Rated N U J K (weights X N b g S U W) := by
  refine ⟨?_,hi K J hj⟩
  have he := hi K {1} (by intro m hm;rw [mem_singleton] at hm;subst m;exact ⟨by decide,0,one_dvd _⟩)
  simpa [tau,l2,weights] using he

def raw (X N : ℕ) (C D Y R S₀ U : ℝ) (J : Finset ℕ) :=
  ((X:ℝ)^theta * shiftFee X C D Y R S₀ * (∑ m ∈ J, tau m) +
    tailFee C D Y R S₀) * weightCost N U

theorem pay_AB (hc : 0≤C) (hd : 0≤D) (hy : 0≤Y) (hr : 0≤R) (hs : 0≤S₀)
    (h : Rated N U J K F) (X : ℕ) (hj : ∀ m ∈ J, 0<m) :
    abCost X C D Y R S₀ J K F ≤ raw X N C D Y R S₀ U J := by
  unfold abCost raw
  rw [add_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_left h.1 (by unfold tailFee; positivity))
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left h.2 (by unfold shiftFee; positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  have he : Y/m ≤ Y := div_le_self hy (by exact_mod_cast hj m hm)
  rw [mul_comm ((m:ℝ)^theta),mul_assoc]
  have hl : 0 ≤ restricted K F m := by unfold restricted;positivity
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold shiftFee;gcongr

end MX82

