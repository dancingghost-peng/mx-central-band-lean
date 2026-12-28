import Tags83
import Halves83
import Paper83
open Finset Filter
noncomputable section
namespace MX83
open MX Real MX79
open MX80 MX81 MX82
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

open MX48 (moduli bands band Qs Ax tile low oriented Perm cut rough)
open MX77 (m0 n0 breadth)
open MX55 (active55 sorted55 perm55)
variable {e : Ax} {a₀ y₀ : Four}

open MX55 (size)
theorem pick_half (H X t : ℕ) (e : Ax) (Q : Finset ℕ)
    (h : size H 11 < ∑ q∈Q, |cell83 H X t q e|) :
    ∃ r : Bool, size H 11 / 2 < ∑ q∈Q, |halfCell H X t q e r| := by
  by_contra! hh
  have h₁ := hh true
  have h₂ := hh false
  have he : (∑ q∈Q, |cell83 H X t q e|) ≤
      (∑ q∈Q, |halfCell H X t q e true|) + ∑ q∈Q, |halfCell H X t q e false| := by
    rw [←sum_add_distrib]
    exact sum_le_sum (fun q _ => by rw [halves]; exact abs_add_le ..)
  linarith only [h,h₁,h₂,he]

theorem pick83 (B : ℝ) (sw : SW) (abl : Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → Q ⊆ moduli H X B → t ≤ H/2 →
    3*MX76.quota H B < ∑ q∈Q, |MX72.signed H X t q (MX78.outside H)| →
    ∃ e ∈ MX78.stayed H t, ∃ σ : Perm, ∃ y : Four, ∃ r : Bool,
      Setup H t B (oriented e σ) y ∧
      (∀ q, MX72.unitSum H X t q e = cell83 H X t q (oriented e σ)) ∧
      size H 11 / 2 < ∑ q∈Q, |halfCell H X t q (oriented e σ) r| := by
  filter_upwards [find_tag B sw (signed_input abl),stages B,
    MX77.wide.eventually (eventually_ge_atTop B)] with H h hs hb
  intro X t Q hx hu hq ht ha
  obtain ⟨e,he,⟨x,hx'⟩,h₁⟩ := h hx hu hq ht ha
  let σ := (perm55 x).symm
  have h₂ := setup83 hs hb he ht hx'
  have h₃ := fun q => exact_cell H X t q e σ
  simp only [h₃] at h₁
  obtain ⟨r,hr⟩ := pick_half _ _ _ _ _ h₁
  exact ⟨e,he,σ,sorted55 x,r,h₂,h₃,hr⟩

end MX83

