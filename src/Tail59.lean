import Test59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {k P V B A : ℕ} {r b u : ℤ} {Y : ℝ}

theorem single_bound (p : Test) (hy : 0 < Y) (hk : 0 < k) (hp : 0 < P)
    (σ : ℝ) (u n : ℤ) (m : ℕ) {R : ℝ} (hr : 0 < R) (i : ℤ) (hi : R ≤ |(i:ℝ)|) :
    let c := ((k*P:ℕ):ℝ)/Y
    ‖freq p Y σ k P u n i‖ ≤ highFee p c R m*c*Y*zz i := by
  intro c
  have hc : 0 < c := by unfold c;positivity
  have he : freq p Y σ k P u n i =
      ((c:ℂ)⁻¹*𝓕 p.f (i/c)) * (move P σ u i * signedKl n i (k*P)) := by
    rw [freq,show (i:ℝ)/c = Y*i/((k*P:ℕ):ℝ) by unfold c; field_simp]
    unfold c
    rw [Complex.ofReal_div,Complex.ofReal_natCast,inv_div]
    ring
  rw [he,norm_mul,norm_mul (move ..),show ‖move P σ u i‖ = 1 from Circle.norm_coe _,one_mul]
  have h := high_single p hc hr m hi
  apply (mul_le_mul h (kl_trivial ..) (norm_nonneg _) ((norm_nonneg _).trans h)).trans
  exact le_of_eq (by rw [mul_assoc (highFee ..) c Y,show c*Y = ((k*P:ℕ):ℝ) from div_mul_cancel₀ _ hy.ne']; ring)

theorem tail (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (p : Ax) {Y y L R : ℝ} {k P : ℕ} (σ : ℝ) (u n : ℤ),
    0 < Y → 0 < k → 0 < P → p.Small L → 1 ≤ 2*y → y ≤ 5 →
    0 < R → ∀ J : Finset ℤ, (∀ i ∉ J, R ≤ |(i:ℝ)|) →
    let c := ((k*P:ℕ):ℝ)/Y
    let f := freq (p.test y) Y σ k P u n
    Summable f ∧ ‖(∑' i, f i) - ∑ i ∈ J, f i‖ ≤ C*c^2*L^2*(L*c/R)^m*Y := by
  obtain ⟨C,hc,h⟩ := line_mass (m+2)
  refine ⟨C*MX52.Z,mul_nonneg hc MX52.Z_nonneg,?_⟩
  intro p Y y L R k P σ u n hy hk hp hs ha hb hr J hj c f
  have hpos : 0 < c := by unfold c;positivity
  have hd := h (p.test y) hs.hl (by norm_num : (0:ℝ)<1) (test_data hs ha hb)
  have hf : 0 ≤ highFee (p.test y) c R m*c*Y := by
    have := derivMass_nonneg (p.test y) (m+2)
    unfold highFee;positivity
  have hu := high_cut (f:=f) J hf
    (fun i hi => single_bound (p.test y) hy hk hp σ u n m hr _ (hj i hi))
  refine ⟨hu.1,hu.2.trans ?_⟩
  rw [mul_right_comm _ Y]
  change highFee _ _ _ _ * c * MX52.Z * Y ≤ _
  apply mul_le_mul_of_nonneg_right _ hy.le
  simpa only [one_mul,inv_one,mul_one] using MX52.telescope (p.test y) m hpos hr hd

end MX59
