import Switch67
open Finset Filter
noncomputable section
namespace MX67S
open MX67 MX58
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

theorem shift67 (a : Supply N B W A L η χ sg) (h : Size N B W P A D S Z F L η)
    (hc : Controls χ sg V) (v u : ℕ → ℂ) (t : ℝ) :
    ‖contract D S A v u (geometricSide W (kernel W B sg) (shiftTest (MX58.cut B χ) t))‖ ≤
    (1+|t|)^208*(9216*(4*L^25)*ram A*V*MX58.budget P N Z F D S v u) := by
  have e := switch_scalar a h hc v u t
  have eq : contract D S A v u (geometricSide W (kernel W B sg)
      (fun y => shiftTest χ t (y/Real.sqrt B))) = changeScale B t *
      contract D S A v u (geometricSide W (kernel W B sg) (shiftTest (MX58.cut B χ) t)) := by
    simp only [contract,mul_sum]
    apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro l hl
    have hm := Nat.mul_pos h.ha (h.left.pos d hd)
    have hn := h.right.pos l hl
    have he : geometricSide W (kernel W B sg) (fun y => shiftTest χ t (y/Real.sqrt B)) (A*d) l =
        changeScale B t * geometricSide W (kernel W B sg) (shiftTest (MX58.cut B χ) t) (A*d) l := by
      unfold geometricSide
      rw [←tsum_mul_left]
      apply tsum_congr
      intro c
      split
      next hc =>
        have := hc.1
        dsimp only
        rw [scale_eq h.toLevel.bp (y:=Real.sqrt (((A*d:ℕ):ℝ)*l)/c) (by positivity)]
        ring
      next => simp
    rw [he,mul_left_comm]
  rwa [eq,norm_mul,show ‖changeScale B t‖ = 1 from Circle.norm_coe _,one_mul] at e

theorem strip67 (a : Supply N B W A L η χ sg) (h : Size N B W P A D S Z F L η)
    (hc : Controls χ sg V) (v u : ℕ → ℂ) (φ : Test)
    (loc : ∀ d ∈ D, ∀ l ∈ S, Localisation W (A*d) l φ (MX58.cut B χ)) :
    ‖contract D S A v u (modWeight W (kernel W B sg) (fun c => φ.f (Real.log c)))‖ ≤
    lineMass φ 208 * (9216*(4*L^25)*ram A*V*MX58.budget P N Z F D S v u) := by
  let G := fun t => geometricSide W (kernel W B sg) (shiftTest (MX58.cut B χ) t)
  let K := fun t i l => 𝓕 φ.f t * (chi t i * chi t l * G t i l)
  have hm (d : ℕ) (h₁ : d ∈ D) (l : ℕ) (h₂ : l ∈ S) :=
    local_mellin (Nat.mul_pos h.ha (h.left.pos d h₁)) (h.right.pos l h₂) (kernel W B sg) (loc d h₁ l h₂)
  rw [contract_integral _ K (μ:=volume)
      (fun d h₁ l h₂ => (hm d h₁ l h₂).2) (fun d h₁ l h₂ => (hm d h₁ l h₂).1),lineMass,
    ←integral_mul_const]
  apply norm_integral_le_of_norm_le ((line_int φ 208).mul_const _)
  filter_upwards with t
  have he : contract D S A v u (K t) =
      𝓕 φ.f t * contract D S A (twistL v A t) (twistR u t) (G t) := by
    simp only [contract,mul_sum,twistL,twistR,star_mul,star_star,K]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro l _
    ring
  have ht := shift67 a h hc (twistL v A t) (twistR u t) t
  have eq : MX58.budget P N Z F D S (twistL v A t) (twistR u t) = MX58.budget P N Z F D S v u := by
    simp [MX58.budget,MX58.shape,MX58.energy,twistL,twistR,chi,Circle.norm_coe]
  rw [eq] at ht
  rw [he,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

theorem aux67 (a : Supply N B W A L η χ sg) (h : Size N B W P A D S Z F L η)
    (hc : Controls χ sg V) (v u : ℕ → ℂ) (φ : Test)
    (loc : ∀ d ∈ D, ∀ l ∈ S, Localisation W (A*d) l φ (MX58.cut B χ)) :
    ‖auxSum W B A sg D S v u φ‖ ≤ Real.sqrt B *
      (lineMass φ 208 * (9216*(4*L^25)*ram A*V*MX58.budget P N Z F D S v u)) := by
  rw [aux_transfer h.toLevel.bp,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (strip67 a h hc v u φ loc) (by positivity)

theorem original67 {δ : ℝ} (hd : 0 < δ) (hD : 1 ≤ V) (p : Test) :
    ∀ᶠ H : ℕ in atTop, ∀ {N B W P A : ℕ} {D S : Finset ℕ} {Z F L η R : ℝ}
      {χ : ℝ → ℂ} {sg : ℤ} {q : Test},
      Supply N B W A L η χ sg → Size N B W P A D S Z F L η →
      Fit q H δ V R → (∃ c, ∀ x, q.f x = p.f (x+c)) →
      (∀ x, χ (Real.exp x) = q.f x) → (sg=1 ∨ sg= -1) →
      ∀ (v u : ℕ → ℂ) (φ : Test),
      (∀ d ∈ D, ∀ l ∈ S, Localisation W (A*d) l φ (MX58.cut B χ)) →
      ‖auxSum W B A sg D S v u φ‖ ≤ Real.sqrt B *
        (lineMass φ 208 * (9216*(4*L^25)*ram A*kernelFee δ H R*MX58.budget P N Z F D S v u)) := by
  filter_upwards [controls hd hD p] with H hc
  intro N B W P A D S Z F L η R χ sg q a h hf hq he hs v u φ loc
  exact aux67 a h (hc q χ R hf hq he sg hs) v u φ loc

open MX49
theorem physical67 {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ {N B W P A : ℕ} {D S : Finset ℕ} {Z F L η : ℝ}
      {sg : ℤ} (K : MX48.Scale),
      let ξ := center58 A Z F K P B
      Supply N B W A L η (cutoff ξ) sg → Size N B W P A D S Z F L η →
      (ξ^2)⁻¹ ≤ (H:ℝ)^16 → 80*π*ξ ≤ slack δ H → (sg=1 ∨ sg= -1) →
      ∀ (v u : ℕ → ℂ) (w : Plane),
      ‖auxSum W B A sg D S v u (modulate (phi K P) (w 0))‖ ≤ Real.sqrt B *
        ((4^208*lineMass mother 208*(1+‖w‖)^208) *
          (9216*(4*L^25)*ram A*kernelFee δ H ((ξ^2)⁻¹)*MX58.budget P N Z F D S v u)) := by
  filter_upwards [original67 hd (by norm_num : (1:ℝ) ≤ 400) lampTest] with H ht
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
  have hz : 0 ≤ MX58.budget P N Z F D S v u := by unfold MX58.budget;positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mode_mass K P w)
    (by positivity)) (by positivity)

end MX67S
