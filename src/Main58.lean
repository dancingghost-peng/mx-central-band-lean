import Series58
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

def auxSum (W B A : ℕ) (sg : ℤ) (D S : Finset ℕ) (v u : ℕ → ℂ) (φ : Test) :=
  contract D S A v u (modWeight W
    (fun m n c => if c.Coprime B then kreis B c sg m n else 0)
    (fun c => φ.f (Real.log c)))

theorem aux_transfer (hb : 0 < B) (v u : ℕ → ℂ) (φ : Test) :
    auxSum W B A sg D S v u φ =
      (Real.sqrt B:ℂ)*contract D S A v u
        (modWeight W (kernel W B sg) (fun c => φ.f (Real.log c))) := by
  have hp : (Real.sqrt B:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  unfold auxSum contract
  simp only [mul_sum,modWeight]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro l _
  simp only [←tsum_mul_left]
  apply tsum_congr
  intro c
  unfold kernel
  by_cases h : 0 < c ∧ W ∣ c
  · by_cases h' : c.Coprime B
    · simp only [if_pos h,if_pos h',div_eq_mul_inv]
      calc
        _ = (v d * star (u l) * (kreis B c sg (A*d) l * (c:ℂ)⁻¹*φ.f (Real.log c))) *
            ((Real.sqrt B:ℂ)*(Real.sqrt B:ℂ)⁻¹) := by
              rw [mul_inv_cancel₀ hp,mul_one]
        _ = _ := by ring
    · simp [h,h']
  · simp [h]

theorem strip_bound (a : Trace N B W L η χ sg) (h : Size N B W P A D S Z F L η)
    (hc : Controls χ sg V) (v u : ℕ → ℂ) (φ : Test)
    (loc : ∀ d ∈ D, ∀ l ∈ S, Localisation W (A*d) l φ (cut B χ)) :
    ‖contract D S A v u (modWeight W (kernel W B sg) (fun c => φ.f (Real.log c)))‖ ≤
    lineMass φ 208 * (9216*L^12*ram A*V*budget P N Z F D S v u) := by
  let G := fun t => geometricSide W (kernel W B sg) (shiftTest (cut B χ) t)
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
  have ht := trace_bound a h hc (twistL v A t) (twistR u t) t
  have eq : budget P N Z F D S (twistL v A t) (twistR u t) = budget P N Z F D S v u := by
    simp [budget,shape,energy,twistL,twistR,chi,Circle.norm_coe]
  rw [eq] at ht
  rw [he,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)

theorem aux_bound (a : Trace N B W L η χ sg) (h : Size N B W P A D S Z F L η)
    (hc : Controls χ sg V) (v u : ℕ → ℂ) (φ : Test)
    (loc : ∀ d ∈ D, ∀ l ∈ S, Localisation W (A*d) l φ (cut B χ)) :
    ‖auxSum W B A sg D S v u φ‖ ≤ Real.sqrt B *
      (lineMass φ 208 * (9216*L^12*ram A*V*budget P N Z F D S v u)) := by
  rw [aux_transfer h.toLevel.bp,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (strip_bound a h hc v u φ loc) (by positivity)

theorem original58 {δ : ℝ} (hd : 0 < δ) (hD : 1 ≤ V) (p : Test) :
    ∀ᶠ H : ℕ in atTop, ∀ {N B W P A : ℕ} {D S : Finset ℕ} {Z F L η R : ℝ}
      {χ : ℝ → ℂ} {sg : ℤ} {q : Test},
      Trace N B W L η χ sg → Size N B W P A D S Z F L η →
      Fit q H δ V R → (∃ c, ∀ x, q.f x = p.f (x+c)) →
      (∀ x, χ (Real.exp x) = q.f x) → (sg=1 ∨ sg= -1) →
      ∀ (v u : ℕ → ℂ) (φ : Test),
      (∀ d ∈ D, ∀ l ∈ S, Localisation W (A*d) l φ (cut B χ)) →
      ‖auxSum W B A sg D S v u φ‖ ≤ Real.sqrt B *
        (lineMass φ 208 * (9216*L^12*ram A*kernelFee δ H R*budget P N Z F D S v u)) := by
  filter_upwards [controls hd hD p] with H hc
  intro N B W P A D S Z F L η R χ sg q a h hf hq he hs v u φ loc
  exact aux_bound a h (hc q χ R hf hq he sg hs) v u φ loc

end MX58
