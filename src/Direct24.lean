import Joint24
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X P s r m : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z : ℝ}
variable {F : Sheet} {a : ℕ → ℂ} {φ : Test}
/-- One unmodulated (7) for arbitrary bounded left coefficients. No
measurability or integrability condition on a constructed bill is needed. -/
theorem seven_eight (v w : ℕ → ℂ) (cutoff : ℝ → ℂ)
    (dom : Domain X P s D S Y Z)
    (hv : ∀ d ∈ D, ‖v d‖ ≤ 1) (hw : ∀ l ∈ S, ‖w l‖ ≤ 1)
    (loc : ∀ d ∈ D, ∀ l ∈ S, Localisation (s*P) (X*d) l φ cutoff)
    (A : ℝ → Ω → ℕ → ℕ → ℂ)
    (entry : ∀ t, ∀ d ∈ D, ∀ l ∈ S,
      geometricSide (s*P) (klSigned sgn) (shiftTest cutoff t) (X*d) l =
        ∫ o, A t o (X*d) l ∂μ)
    (int : ∀ t, ∀ d ∈ D, ∀ l ∈ S, Integrable (fun o => A t o (X*d) l) μ)
    (sh : Shells μ) (e : Schedule m)
    (pieces : ∀ t o, ∃ fee, Input X P s r D S Y Z (e.raw 0 t (sh.j o)) e
      (sh.j o) t (twistL v X t) (twistR w t) (A t o) fee) :
    ‖seven (s*P) X sgn D S v w φ‖ ≤
      (sh.count*2*(e.B*e.H)*(2*target D X P r Y Z)*2^m) * lineMass φ m := by
  have hx := dom.hx
  have hd (i : ℕ) (h : i ∈ D) := (dom.left i h).1
  have hs (i : ℕ) (h : i ∈ S) := (dom.right i h).1
  let G := fun t => geometricSide (s*P) (klSigned sgn) (shiftTest cutoff t)
  let K := fun t i j => 𝓕 φ.f t * (chi t i * chi t j * G t i j)
  have hm (d : ℕ) (h₁ : d ∈ D) (l : ℕ) (h₂ : l ∈ S) :=
    local_mellin (Nat.mul_pos hx (hd d h₁)) (hs l h₂) (klSigned sgn) (loc d h₁ l h₂)
  rw [seven,contract_integral _ K (μ:=volume)
      (fun d h₁ l h₂ => (hm d h₁ l h₂).2) (fun d h₁ l h₂ => (hm d h₁ l h₂).1)]
  let R := 2*target D X P r Y Z
  let B := sh.count*2*(e.B*e.H)*R*2^m
  rw [lineMass,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((line_int φ m).const_mul B)
  filter_upwards with t
  have he : contract D S X v w (K t) =
      𝓕 φ.f t * contract D S X (twistL v X t) (twistR w t) (G t) := by
    simp only [contract,mul_sum,twistL,twistR,star_mul,star_star,K]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro l _
    ring
  have vt (i : ℕ) (h : i ∈ D) : ‖twistL v X t i‖ ≤ 1 := by
    simpa only [twistL,chi,norm_mul,Circle.norm_coe,mul_one] using hv i h
  have wt (l : ℕ) (h : l ∈ S) : ‖twistR w t l‖ ≤ 1 := by
    simpa only [twistR,chi,norm_mul,norm_star,Circle.norm_coe,mul_one] using hw l h
  let L := e.B*e.H*R*(2*(1+|t|))^m
  have hr : 0 ≤ R := (eight_nn ..).trans (compare8 D X P r dom.hy dom.hz)
  have h₀ := e.hh
  have h₁ := e.hb
  have hl : 0 ≤ L := by unfold L; positivity
  have hu : ‖contract D S X (twistL v X t) (twistR w t) (G t)‖ ≤ sh.count*2*L := by
    rw [contract_integral _ (A t) (entry t) (int t)]
    apply le_trans _ (mul_le_mul_of_nonneg_right sh.full.2 hl)
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (sh.full.1.mul_const L)
    filter_upwards with o
    obtain ⟨_,h⟩ := pieces t o
    have hb := h.make.bound dom (e.nn _ _) vt wt
    apply ((hb.1.bound hx vt).trans hb.2.2).trans
    rw [← mul_assoc]
    have hf : freq 0 t ≤ 2*(1+|t|) := by simp [freq]; linarith
    have hc := (e.cost 0 t (sh.j o)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (freq_ge 0 t)) hf m)
        (by positivity)) (by positivity))
    have hh := (mul_le_mul_of_nonneg_right hc (eight_nn D X P r Y Z)).trans
      (mul_le_mul_of_nonneg_left (compare8 D X P r dom.hy dom.hz) (by positivity))
    exact hh.trans (le_of_eq (by unfold L R Shells.price; ring))
  rw [he,norm_mul]
  apply (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans
  exact le_of_eq (by unfold B L; rw [mul_pow]; ring)

end Estimate
end MX19
