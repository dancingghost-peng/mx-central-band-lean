import Det58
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

variable {a U z : ℕ} {E : Finset (ℕ × ℕ)}

def lineR (k U : ℕ) : ℝ := ((2*U/k+1:ℕ):ℝ)
def detBill (D : Finset ℕ) (b k U z : ℕ) :=
  min ((D.card:ℝ)*lineR k U^2)
      (lineR k U*(((2*U+1)*(2*z/(b*k)+1):ℕ):ℝ))

theorem projection (p : Plane58 a b k U z E D) (f : ℕ × ℕ → ℂ)
    (hf : ∀ x ∈ E, ‖f x‖ ≤ 1) :
    energy D (project a b k U E f) ≤ detBill D b k U z := by
  let g := fun d => fibre a b k U E d
  have hb (d : ℕ) : ((g d).card:ℝ) ≤ lineR k U := by
    unfold g lineR
    exact_mod_cast line_count p d
  have hc (d : ℕ) : ‖project a b k U E f d‖ ≤ ((g d).card:ℝ) := by
    apply (norm_sum_le ..).trans
    have ht : (∑ _x ∈ g d, (1:ℝ)) = ((g d).card:ℝ) := by simp
    rw [←ht]
    exact sum_le_sum (fun x hx => hf x (mem_filter.mp hx).1)
  have hr : 0 ≤ lineR k U := by unfold lineR;positivity
  unfold energy detBill
  apply le_min
  · apply (sum_le_sum (s:=D) (fun d _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((hc d).trans (hb d)) 2)).trans
    rw [sum_const,nsmul_eq_mul]
  · have hd (d : ℕ) : ‖project a b k U E f d‖^2 ≤ lineR k U * (g d).card := by
      rw [sq]
      exact mul_le_mul ((hc d).trans (hb d)) (hc d) (norm_nonneg _) hr
    apply (sum_le_sum (fun d _ => hd d)).trans
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ hr
    have ht : (∑ d ∈ D, ((g d).card:ℝ)) = (E.card:ℝ) := by
      have e := sum_fiberwise_of_maps_to (g:=fun x => (det a b k U x).toNat)
        (s:=E) (t:=D) p.inside (fun _ => (1:ℝ))
      simpa [g,fibre] using e
    rw [ht]
    exact_mod_cast box_count p

open MX49
theorem projected58 {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {N B W P A : ℕ} {D S : Finset ℕ} {Z F L η : ℝ}
      {sg : ℤ} (K : MX48.Scale),
      let ξ := center58 A Z F K P B
      Raw N B W L η (cutoff ξ) sg → Size N B W P A D S Z F L η →
      L ≤ (H:ℝ)^(δ/100) → (ξ^2)⁻¹ ≤ (H:ℝ)^16 → 80*π*ξ ≤ slack δ H →
      (sg=1 ∨ sg= -1) → ∀ {a b k U z : ℕ} {E : Finset (ℕ × ℕ)},
      Plane58 a b k U z E D → ∀ (f : ℕ × ℕ → ℂ) (u : ℕ → ℂ) (w : Plane),
      (∀ x ∈ E, ‖f x‖ ≤ 1) → (∀ l ∈ S, ‖u l‖ ≤ 1) →
      ‖auxSum W B A sg D S (project a b k U E f) u (modulate (phi K P) (w 0))‖ ≤
      freeCost w*(H:ℝ)^δ*Real.sqrt B*ram A*(1+((ξ^2)⁻¹)^(7/64:ℝ))*
        Real.sqrt ((1+Z/P)*detBill D b k U z*((1+F/N)*S.card)) := by
  filter_upwards [drappeau58 hd] with H ha
  intro N B W P A D S Z F L η sg K ξ r h hl ht hm hs a b k U z E p f u w hf hu
  have hb := projection p f hf
  have hc : energy S u ≤ S.card := by
    apply (sum_le_sum (s:=S) (fun l e => pow_le_pow_left₀ (norm_nonneg _) (hu l e) 2)).trans
    simp
  have hh := mother_nn
  have hw : 0 ≤ freeCost w := by unfold freeCost;positivity
  have hr := lower_ram h
  have hz := h.left.1
  have hy := h.right.1
  have he := energy_nn S u
  have hn := (energy_nn ..).trans hb
  apply (ha K r h hl ht hm hs (project a b k U E f) u w).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold budget shape
  exact Real.sqrt_le_sqrt (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_left hc (by positivity)) (by positivity) (by positivity))

end MX58
