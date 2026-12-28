import Mellin19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

open MeasureTheory FourierTransform Real
open scoped FourierTransform
variable {q X : ℕ} {D S : Finset ℕ}

def pshift (p : Test) (Y t : ℝ) : Test where
  f u := (𝐞 (-(t*((Real.log Y+u)/2))):ℂ)*p.f u
  sm := by
    have hc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    have hp := p.sm
    simp only [fourierChar_apply]
    fun_prop
  cp := p.cp.mul_left (f:=fun u => (𝐞 (-(t*((Real.log Y+u)/2))):ℂ))

theorem twist_axis (p : Test) {Y : ℝ} (hy : 0 < Y) (r : ℕ) (a : ℤ) (t : ℝ) :
    twistR (axisWeight p Y r a) t = axisWeight (pshift p Y t) Y r a := by
  funext l
  by_cases hl : l = 0
  · simp [hl,twistR,axisWeight,Test.sample,Test.read]
  have he : Real.log Y + Real.log ((l:ℝ)/Y) = Real.log l := by
    rw [Real.log_div (by positivity) hy.ne']; ring
  simp only [twistR,axisWeight,Test.sample,Test.read,if_pos (show 0 < (l:ℝ)/Y by positivity),
    chi,pshift,he,opposite]
  ring

def unitsK (c : ℕ) := (range c).filter (fun z => z.Coprime c)
def invK (c z : ℕ) := (Nat.gcdA z c : ℝ)
def klSigned (sgn : ℤ) (m n c : ℕ) :=
  ∑ z ∈ unitsK c, (𝐞 (((sgn:ℝ)*m*z + (n:ℝ)*invK c z)/c):ℂ)

def seven (q X : ℕ) (sgn : ℤ) (D S : Finset ℕ) (v w : ℕ → ℂ) (φ : Test) :=
  contract D S X v w (modWeight q (klSigned sgn) (fun c => φ.f (Real.log c)))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
theorem seven_bound (sgn : ℤ) (v w : ℕ → ℂ) (φ : Test) (cutoff : ℝ → ℂ)
    (hx : 0 < X) (hd : ∀ d ∈ D, 0 < d) (hs : ∀ l ∈ S, 0 < l)
    (hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (loc : ∀ d ∈ D, ∀ l ∈ S, Localisation q (X*d) l φ cutoff)
    (A : ℝ → Ω → ℕ → ℕ → ℂ) (fee : ℝ → Ω → ℝ)
    (entry : ∀ t, ∀ d ∈ D, ∀ l ∈ S,
      geometricSide q (klSigned sgn) (shiftTest cutoff t) (X*d) l =
        ∫ o, A t o (X*d) l ∂μ)
    (int : ∀ t, ∀ d ∈ D, ∀ l ∈ S, Integrable (fun o => A t o (X*d) l) μ)
    (br : ∀ t o, Branch X D S (twistL v X t) (twistR w t) (A t o) (fee t o))
    (hf : ∀ t, Integrable (fee t) μ)
    (outer : Integrable (fun t => ‖𝓕 φ.f t‖ * (∫ o, fee t o ∂μ))) :
    ‖seven q X sgn D S v w φ‖ ≤ ∫ t, ‖𝓕 φ.f t‖ * (∫ o, fee t o ∂μ) := by
  let G := fun t => geometricSide q (klSigned sgn) (shiftTest cutoff t)
  let K := fun t i j => 𝓕 φ.f t * (chi t i * chi t j * G t i j)
  have hm (d : ℕ) (h₁ : d ∈ D) (l : ℕ) (h₂ : l ∈ S) :=
    local_mellin (Nat.mul_pos hx (hd d h₁)) (hs l h₂) (klSigned sgn) (loc d h₁ l h₂)
  rw [seven,contract_integral _ K (μ:=volume)
      (fun d h₁ l h₂ => (hm d h₁ l h₂).2) (fun d h₁ l h₂ => (hm d h₁ l h₂).1)]
  apply norm_integral_le_of_norm_le outer
  filter_upwards with t
  have he : contract D S X v w (K t) =
      𝓕 φ.f t * contract D S X (twistL v X t) (twistR w t) (G t) := by
    simp only [contract,mul_sum,twistL,twistR,star_mul,star_star,K]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro l _
    ring
  have ht : ∀ d ∈ D, ‖twistL v X t d‖ ≤ 1 := by
    intro d h
    simpa only [twistL,chi,norm_mul,Circle.norm_coe,mul_one] using
      (show ‖v d‖ * 1 ≤ 1 by simpa using hv d h)
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (spectral_assembly hx ht (A t) (fee t) (entry t) (int t) (br t) (hf t)) (norm_nonneg _)
end MX19
