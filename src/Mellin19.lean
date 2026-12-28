import Branches19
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

def modWeight (q : ℕ) (Kl : ℕ → ℕ → ℕ → ℂ) (g : ℕ → ℂ) (i j : ℕ) :=
  ∑' c : ℕ, if 0 < c ∧ q ∣ c then Kl i j c / (c:ℂ) * g c else 0

def arg (i j c : ℕ) := Real.sqrt ((i:ℝ)*j)/c
def shiftTest (cutoff : ℝ → ℂ) (t y : ℝ) :=
  cutoff y * (𝐞 (-(t * Real.log y)):ℂ)
def chi (t : ℝ) (d : ℕ) := (𝐞 (t*(Real.log d/2)):ℂ)
def twistL (v : ℕ → ℂ) (X : ℕ) (t : ℝ) (d : ℕ) := v d * chi t (X*d)
def twistR (w : ℕ → ℂ) (t : ℝ) (l : ℕ) := w l * star (chi t l)

theorem split_phase {i j c : ℕ} (hi : 0 < i) (hj : 0 < j) (hc : 0 < c)
    (t : ℝ) (cutoff : ℝ → ℂ) :
    chi t i * chi t j * shiftTest cutoff t (arg i j c) =
      cutoff (arg i j c) * (𝐞 (t*Real.log c):ℂ) := by
  have he : t*Real.log c = t*(Real.log i/2)+t*(Real.log j/2)+ -(t*Real.log (arg i j c)) := by
    rw [arg,Real.log_div (by positivity) (by positivity),Real.log_sqrt (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  rw [he,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,Circle.coe_mul,Circle.coe_mul]
  unfold chi shiftTest
  ring

structure Localisation (q i j : ℕ) (p : Test) (cutoff : ℝ → ℂ) where
  E : Finset ℕ
  out : ∀ c ∉ E, 0 < c → q ∣ c →
    p.f (Real.log c) = 0 ∧ cutoff (arg i j c) = 0
  inside : ∀ c ∈ E, 0 < c → q ∣ c →
    p.f (Real.log c) * cutoff (arg i j c) = p.f (Real.log c)

def osc (t : ℝ) (c : ℕ) := (𝐞 (t*Real.log c):ℂ)
def atom (q i j c : ℕ) (Kl : ℕ → ℕ → ℕ → ℂ) (cutoff : ℝ → ℂ) :=
  if 0 < c ∧ q ∣ c then Kl i j c / c * cutoff (arg i j c) else 0

theorem invert_test (p : Test) (c : ℕ) :
    (∫ t, 𝓕 p.f t * osc t c) = p.f (Real.log c) := by
  have hi : Integrable (𝓕 p.f) := (𝓕 p.sch).integrable
  conv_rhs => rw [← p.int.fourierInv_fourier_eq hi p.sm.continuous.continuousAt,
    Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq]
  simp only [osc,mul_neg,neg_neg,Circle.smul_def,smul_eq_mul,mul_comm]

theorem osc_int (p : Test) (c : ℕ) :
    Integrable (fun t => 𝓕 p.f t * osc t c) := by
  have hi : Integrable (𝓕 p.f) := (𝓕 p.sch).integrable
  have hc : Continuous (fun t => osc t c) := by
    simp only [osc,fourierChar_apply]
    fun_prop
  apply hi.norm.mono' (hi.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  filter_upwards with t
  simp [osc,Circle.norm_coe]

theorem local_mellin {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (Kl : ℕ → ℕ → ℕ → ℂ)
    {p : Test} {cutoff : ℝ → ℂ} (g : Localisation q i j p cutoff) :
    let A := fun t => 𝓕 p.f t * (chi t i * chi t j *
      geometricSide q Kl (shiftTest cutoff t) i j)
    Integrable A ∧ modWeight q Kl (fun c => p.f (Real.log c)) i j = ∫ t, A t := by
  let A := fun t => 𝓕 p.f t * (chi t i * chi t j *
      geometricSide q Kl (shiftTest cutoff t) i j)
  have he : A = fun t => ∑ c ∈ g.E,
       𝓕 p.f t * osc t c * atom q i j c Kl cutoff := by
    funext t
    unfold A geometricSide
    rw [tsum_eq_sum (s:=g.E)]
    · rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro c _
      unfold atom
      split
      · next h =>
        have hh := split_phase hi hj h.1 t cutoff
        change _ * (_ * (_ * shiftTest cutoff t (arg i j c))) = _
        unfold osc
        linear_combination (𝓕 p.f t * (Kl i j c / (c:ℂ))) * hh
      · ring
    · intro c hc
      split
      · next h =>
        change _ * shiftTest cutoff t (arg i j c) = _
        rw [shiftTest,(g.out c hc h.1 h.2).2]; ring
      · rfl
  change Integrable A ∧ _ = ∫ t, A t
  rw [he]
  have ht (c : ℕ) (_ : c ∈ g.E) := (osc_int p c).mul_const (atom q i j c Kl cutoff)
  refine ⟨integrable_finsetSum _ ht,?_⟩
  rw [modWeight,tsum_eq_sum (s:=g.E),integral_finsetSum _ ht]
  · apply sum_congr rfl
    intro c hc
    rw [integral_mul_const,invert_test,atom]
    split
    · next h =>
      linear_combination -(Kl i j c / (c:ℂ)) * (g.inside c hc h.1 h.2)
    · ring
  · intro c hc
    split
    · next h => rw [(g.out c hc h.1 h.2).1,mul_zero]
    · rfl
end MX19
