import Main58
import Cutoff49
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
variable {ξ : ℝ} {K : MX48.Scale}

def base (A : ℕ) (Z F : ℝ) (K : MX48.Scale) (P : ℕ) :=
  Real.sqrt (A*Z*F)/((K.n:ℝ)*P)
def center58 (A : ℕ) (Z F : ℝ) (K : MX48.Scale) (P B : ℕ) :=
  base A Z F K P / Real.sqrt B

theorem cut_scale (hb : 0 < B) (hξ : 0 < ξ) {y : ℝ} (hy : 0 < y) :
    cut B (cutoff (ξ/Real.sqrt B)) y = cutoff ξ y := by
  change lampTest.f (log (y/Real.sqrt B) - log (ξ/Real.sqrt B)) =
    lampTest.f (log y - log ξ)
  rw [log_div hy.ne' (by positivity),log_div hξ.ne' (by positivity)]
  congr 1
  ring

theorem scale_pos (h : Size N B W P A D S Z F L η) (K : MX48.Scale) :
    0 < base A Z F K P := by
  have := h.ha
  have := h.left.1
  have := h.right.1
  have := K.pos
  have := h.toLevel.pp
  unfold base
  positivity

def local58 (h : Size N B W P A D S Z F L η) (K : MX48.Scale)
    (d : ℕ) (hd : d ∈ D) (l : ℕ) (hl : l ∈ S) :
    Localisation W (A*d) l (phi K P) (cut B (cutoff (center58 A Z F K P B))) := by
  have ha := h.ha
  have hz := h.left.1
  have hf := h.right.1
  have hk := K.pos
  have hp := h.toLevel.pp
  have hm := Nat.mul_pos ha (h.left.pos d hd)
  have hn := h.right.pos l hl
  have hc : 0 < (K.n:ℝ)*P := by positivity
  have hξ := scale_pos h K
  have lo : base A Z F K P*((K.n:ℝ)*P) ≤ 2*Real.sqrt (((A*d:ℕ):ℝ)*l) := by
    rw [base,div_mul_cancel₀ _ hc.ne', Nat.cast_mul]
    apply le_trans _ (show Real.sqrt ((A:ℝ)*d*l) ≤ 2*Real.sqrt ((A:ℝ)*d*l) by
      linarith [Real.sqrt_nonneg ((A:ℝ)*d*l)])
    have := (h.left.2 d hd).1.le
    have := (h.right.2 l hl).1.le
    gcongr
  have hi : Real.sqrt (((A*d:ℕ):ℝ)*l) ≤ 2*(base A Z F K P*((K.n:ℝ)*P)) := by
    rw [base,div_mul_cancel₀ _ hc.ne',Nat.cast_mul]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    calc
      _ ≤ (A:ℝ)*(2*Z)*(2*F) := by
        have := (h.left.2 d hd).2
        have := (h.right.2 l hl).2
        gcongr
      _ = _ := by ring
  let r := localize hm hn W P hp K hξ lo hi
  have he (c : ℕ) (hc : 0 < c) := cut_scale h.toLevel.bp hξ
    (y:=arg (A*d) l c) (by unfold arg;positivity)
  refine ⟨r.E,?_,?_⟩
  · intro c h₁ h₂ h₃
    rw [center58,he c h₂]
    exact r.out c h₁ h₂ h₃
  · intro c h₁ h₂ h₃
    rw [center58,he c h₂]
    exact r.inside c h₁ h₂ h₃

theorem mode_mass (K : MX48.Scale) (P : ℕ) (w : Plane) :
    lineMass (modulate (phi K P) (w 0)) 208 ≤
      4^208*lineMass mother 208*(1+‖w‖)^208 := by
  have ht := translate_mass (phi K P) mother (-log ((K.n:ℝ)*P)) (fun _ => rfl) 208
  rw [←ht]
  obtain ⟨hi,he⟩ := poly_int (phi K P) 208 w
  apply le_trans _ he
  apply integral_mono (line_int _ _) hi
  intro t
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ 1+|t|)
      (le_add_of_nonneg_right (abs_nonneg (2*w 1+t))) 208) (norm_nonneg _)

theorem physical58 {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {N B W P A : ℕ} {D S : Finset ℕ} {Z F L η : ℝ}
      {sg : ℤ} (K : MX48.Scale),
      let ξ := center58 A Z F K P B
      Trace N B W L η (cutoff ξ) sg → Size N B W P A D S Z F L η →
      (ξ^2)⁻¹ ≤ (H:ℝ)^16 → 80*π*ξ ≤ slack δ H → (sg=1 ∨ sg= -1) →
      ∀ (v u : ℕ → ℂ) (w : Plane),
      ‖auxSum W B A sg D S v u (modulate (phi K P) (w 0))‖ ≤ Real.sqrt B *
        ((4^208*lineMass mother 208*(1+‖w‖)^208) *
          (9216*L^12*ram A*kernelFee δ H ((ξ^2)⁻¹)*budget P N Z F D S v u)) := by
  filter_upwards [original58 hd (by norm_num : (1:ℝ) ≤ 400) lampTest] with H ht
  intro N B W P A D S Z F L η sg K ξ a h h₁ h₂ hs v u w
  have hb := h.toLevel.bp
  have he : 0 < ξ := div_pos (scale_pos h K) (by positivity)
  have hf := fit_real he (inv_mul_cancel₀ (by positivity : ξ^2 ≠ 0)) h₁ h₂
  have ht' := ht a h hf ⟨-log ξ,fun _ => rfl⟩ (fun x => by simp [cutoff]) hs v u
    (modulate (phi K P) (w 0)) (fun d hd l hl => (local58 h K d hd l hl).turn _)
  apply ht'.trans
  have hrr := lower_ram h
  have hl := lower_L h
  have hy : 0 ≤ kernelFee δ H ((ξ^2)⁻¹) := by unfold kernelFee;positivity
  have hz : 0 ≤ budget P N Z F D S v u := by unfold budget;positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mode_mass K P w)
    (by positivity)) (by positivity)

end MX58
