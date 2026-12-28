import Select79
import Focus79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

def signed (H X t M N b : ℕ) (Q : Finset ℕ) (f : ℕ → ℝ) :=
  cross H X M (PrimeBand N b) Q (signQ X t (PrimeBand N b) f)
theorem actual_square (B : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
    MX78.worst H X t Q = 0 ∨
    ∃ M N b f, Chart H X t M N b Q f ∧
      MX78.worst H X t Q ^ 2 ≤
        2 * normF (pad M) f * signed H X t M N b Q f + (H/logScale H^(250:ℝ))^2 ∧
      (signed H X t M N b Q f ≤ (H:ℝ)*N/logScale H^(310:ℝ) →
        MX78.worst H X t Q ≤ H/logScale H^(147:ℝ)) := by
  filter_upwards [environs 0,lower_gate] with H e hg
  intro X t Q hx hu hs ht
  by_cases hz : MX78.worst H X t Q = 0
  · exact Or.inl hz
  obtain ⟨M,N,b,f,h⟩ := select e.room hx ht hs hz
  have hN := hg.2.trans (Nat.cast_le.mpr h.lo.le)
  have hf := on_top e.room ht h.has h.hw h.top
  have hr (p : ℕ) (hp : p ∈ PrimeBand N b) : p.Prime := (mem_filter.mp hp).2
  have hl := (mem_Icc.mp h.top.1).2
  right
  refine ⟨M,N,b,f,h,?_⟩
  rw [h.value]
  exact ⟨focused e hx hu h.window hr h.hw.1 hl hf hg.1 hN,
    gain e hx hu h.window hr h.hw.1 hl hf hg.1 hN⟩

def drift (H X t : ℕ) (Q : Finset ℕ) :=
  ∑ q ∈ Q, |MX72.signed H X t q (MX78.outside H) - MX72.signed H X t q (MX78.stayed H t)|

theorem obstruction (B : ℝ) : ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
    2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
    ∃ M N b f, Chart H X t M N b Q f ∧
      (H:ℝ)*N/logScale H^(310:ℝ) < signed H X t M N b Q f := by
  filter_upwards [MX53.room53,actual_square B,MX78.transport B] with H h he ha
  intro X t Q hx hu hs ht hh
  have hp := h.pos
  have hd := ha hx hu hs ht
  have hz : H/logScale H^(147:ℝ) < MX78.worst H X t Q := by
    by_contra! hf
    have ht' : logScale H^(144:ℝ) * (H/logScale H^(147:ℝ)) = H/logScale H^(3:ℝ) := by
      rw [show (147:ℝ)=3+144 by norm_num,Real.rpow_add hp,←div_div,
        mul_div_cancel₀ _ (by positivity)]
    have hl : (H:ℝ)/logScale H^(3:ℝ) ≤ H/logScale H^(9/4:ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (Real.rpow_le_rpow_of_exponent_le h.oneL (by norm_num))
    unfold drift at hh
    linarith only [hd,hh,(mul_le_mul_of_nonneg_left hf
      (by positivity : 0 ≤ logScale H^(144:ℝ))).trans (ht'.le.trans hl)]
  rcases he hx hu hs ht with h0|⟨M,N,b,f,hc,_,hd'⟩
  · rw [h0] at hz
    exact False.elim (hz.not_ge (by positivity))
  exact ⟨M,N,b,f,hc,lt_of_not_ge (fun hi => hz.not_ge (hd' hi))⟩

end MX79

