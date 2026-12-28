import Size83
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
variable {x y z a₁ a₂ a₃ d₁ d₂ C C₀ ρ : ℝ}

theorem mark_constant {C : ℝ} (hc : 0≤C) : ∀ᶠ H : ℕ in atTop, Mark H C 1 := by
  have hx : Tendsto (fun H : ℕ => unitPow H 1) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000000)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hx.eventually (eventually_ge_atTop C),eventually_ge_atTop (1:ℕ)] with H hh hn
  exact ⟨by exact_mod_cast hn,hc,hh⟩

theorem mark_log (h : Stage H B) (ha : MX49.Small H A) :
    Mark H (logScale H^A) 1 := by
  have hb := h.small.big
  have hl := h.room.pos
  have hh := h.small.bigR
  refine ⟨by exact_mod_cast (show 1≤H by omega),by positivity,?_⟩
  rw [unitPow,←Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_rpow hl,Real.log_rpow (zero_lt_one.trans hh)]
  have he := ha.thin
  unfold MX49.ε at he
  linarith [h.room.one]

structure Budget (H : ℕ) (B C₀ C : ℝ) : Prop where
  stage : Stage H B
  hm : margin H B
  hw : widen H B^((100000:ℕ)+1) ≤ (MX77.y0 H:ℝ)
  num : Mark H ((36*16:ℝ)^2*1024) 1
  l : Mark H (logScale H ^7264) 1
  v : Mark H (V H B) 1
  c : Mark H C 1
  c0 : Mark H C₀ 1

theorem budgets (B : ℝ) (hc : 1 ≤ C) (hc₀ : 0 ≤ C₀) :
    ∀ᶠ H : ℕ in atTop, Budget H B C₀ C := by
  filter_upwards [stages B,margin_large B,widen_small 100000 B,
    mark_constant (by norm_num : 0 ≤ (36*16:ℝ)^2*1024),
    MX49.small (7264:ℝ),MX49.small (|B|+1),
    mark_constant (zero_le_one.trans hc),mark_constant hc₀] with H h hm hw he hl hv hC hC₀
  refine ⟨h,hm,hw,he,?_,mark_log h hv,hC,hC₀⟩
  rw [←Real.rpow_natCast]
  exact mark_log h (by norm_num;exact hl)

end MX83

