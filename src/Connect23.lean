import Route23
import Strip23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open scoped SchwartzMap RealInnerProductSpace

open ArithmeticFunction
namespace Strip23
variable (b : Strip23)

theorem block_to_seven (m : ℕ) :
    b.block = ∫ y : ℝ, ∑ s ∈ b.r.natAbs.divisors, (moebius s:ℂ) *
      ∫ w : Plane, (allowance (physical b.D (b.F y) (m+3)) m w:ℂ) *
        atom23 (s*b.P) b.X b.sgn b.D b.S (b.F y) b.A b.φ m w := by
  rw [b.integral_eq]
  apply integral_congr_ae
  filter_upwards with y
  exact to_seven (Int.natAbs_pos.mpr b.hr) (Nat.mul_pos b.hj b.hv)
    _ _ _ _ _ _ _ _ _ b.hk b.out

def levels := b.r.natAbs.divisors.filter (fun s => moebius s ≠ 0)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def Active (y : ℝ) :=
  ∃ d ∈ b.D, ∃ k ∈ b.K, (b.test d k).f y ≠ 0

theorem inactive (y : ℝ) (hn : ¬b.Active y) :
    primal23 b.r.natAbs b.P b.X b.sgn b.D b.S b.K (b.F y) b.A b.φ = 0 := by
  unfold primal23
  apply sum_eq_zero
  intro d hd
  apply sum_eq_zero
  intro l _
  apply sum_eq_zero
  intro k hk
  have he : (b.test d k).f y = 0 := by
    by_contra h
    exact hn ⟨d,hd,k,hk,h⟩
  have hu : b.F y d (pt (Real.log (k*b.P:ℕ)) (Real.log l)) = 0 := by
    change b.src.bump _ * ((b.test d k).f y * _) = 0
    rw [he,zero_mul,mul_zero]
  simp only [hu,mul_zero,ite_self]

/-- No data for squarefull s, no common bound on the bill, no
spectral estimates beyond the individual constructors. -/
structure Spectra (m : ℕ) (μ : Measure Ω) where
  hx : 0 < b.X
  hd : ∀ d ∈ b.D, 0 < d
  data : ∀ y : ℝ, b.Active y → ∀ s ∈ b.levels,
    Transform23 (s*b.P) b.X b.sgn b.D b.S (b.F y) b.A b.φ m μ
  integrable : ∀ y h s hs, Integrable (data y h s hs).weighted

variable {b} {m : ℕ}
open scoped Classical
def Spectra.price (t : b.Spectra m μ) (y : ℝ) :=
  if h : b.Active y then ∑ s ∈ b.levels.attach, ‖(moebius s.val:ℂ)‖ *
    (physical b.D (b.F y) (m+3) * ∫ w : Plane, (t.data y h s.val s.property).weighted w)
  else 0

theorem Spectra.bound (t : b.Spectra m μ) (hi : Integrable t.price) :
    ‖b.block‖ ≤ ∫ y : ℝ, t.price y := by
  rw [b.integral_eq]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with y
  unfold price
  split
  · rename_i h
    rw [invert_level (Int.natAbs_pos.mpr b.hr) (show 0 < b.P from Nat.mul_pos b.hj b.hv) _ _ _ _ _ _ _ _ b.hk]
    let G := fun s => (moebius s:ℂ) *
      triple23 b.D b.S (b.K.image (·*b.P)) (b.F y) (entry23 (s*b.P) b.X b.sgn b.A b.φ)
    have he : ∑ s ∈ b.r.natAbs.divisors, G s = ∑ s ∈ b.levels.attach, G s.val := by
      rw [sum_attach b.levels G,levels]
      symm
      apply sum_subset (filter_subset _ _)
      intro s hs hn
      have hz : moebius s = 0 := Classical.byContradiction fun he => hn (mem_filter.mpr ⟨hs,he⟩)
      simp [G,hz]
    change ‖∑ s ∈ b.r.natAbs.divisors, G s‖ ≤ _
    rw [he]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro s _
    unfold G
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (t.data y h s.val s.property).route t.hx t.hd b.hl _ _ (t.integrable _ _ _ _)
    intro c hc hc' hd
    obtain ⟨k,rfl⟩ := (dvd_mul_left b.P s.val).trans hd
    rw [mul_comm b.P k] at *
    exact b.out _ (fun hk => hc (mem_image_of_mem _ hk)) (Nat.pos_of_mul_pos_right hc')
  · rename_i h
    rw [b.inactive y h,norm_zero]
end Strip23
end MX19
