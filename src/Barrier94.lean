import Final93
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX94
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}
variable {d x : ℝ} {k : ℤ} {u v w : ℝ → ℂ}

def subgrowth (u : ℝ → ℂ) := ∀ A ε : ℝ, 0 < ε → ∃ s ≥ A, ‖u s‖^2 < ε*s^2
def flux (u v : ℝ → ℂ) (t : ℝ) :=
  (t * Inner.inner ℝ (u t) (v t) + 2 * ‖u t‖ ^ 2) / t^5

theorem mono_tail {a : ℝ} {g : ℝ → ℝ}
    (p : ∀ s ≥ a, ∃ d : ℝ, HasDerivAt g d s ∧ 0 ≤ d) :
    MonotoneOn g (Ici a) := by
  have b : DifferentiableOn ℝ g (Ici a) := fun s h =>
    (p s h).choose_spec.1.differentiableAt.differentiableWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Ici a) b.continuousOn (b.mono interior_subset)
  intro s h
  obtain ⟨d,r,t⟩ := p s (interior_subset h)
  rwa [r.deriv]

theorem flux_mono {a : ℝ} {q : ℝ → ℝ} (p : 1 ≤ a)
    (du : ∀ t, 0 < t → HasDerivAt u (v t) t)
    (dv : ∀ t, 0 < t → HasDerivAt v (q t • u t) t)
    (c : ∀ t ≥ a, 10 ≤ q t*t^2) : MonotoneOn (flux u v) (Ici a) := by
  apply mono_tail
  intro t ht
  have j := zero_lt_one.trans_le (p.trans ht)
  have x := (du t j).inner ℝ (dv t j)
  simp only [real_inner_smul_right,real_inner_self_eq_norm_sq] at x
  have b := (du t j).norm_sq
  refine ⟨((q t*t^2-10)*‖u t‖^2 + t^2*‖v t‖^2)/t^6,?_,by have := sub_nonneg.mpr (c t ht);positivity⟩
  convert! ((((hasDerivAt_id' t).mul x).add (b.const_mul 2)).div
    ((hasDerivAt_id' t).pow 5) (by change t ^ 5 ≠ 0;positivity)) using 1
  norm_num only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply]
  field_simp
  ring

theorem weightD {t : ℝ} (p : 0<t) (du : HasDerivAt u (v t) t) :
    HasDerivAt (fun s => s^4*‖u s‖^2) (2*t^8*flux u v t) t := by
  convert! (((hasDerivAt_id' t).pow 4).mul du.norm_sq) using 1
  unfold flux
  norm_num only [Pi.pow_apply,Pi.mul_apply,Pi.add_apply]
  field_simp
  ring

theorem sign {a : ℝ} (p : 1 ≤ a)
    (du : ∀ t, 0 < t → HasDerivAt u (v t) t)
    (m : MonotoneOn (flux u v) (Ici a)) (g : subgrowth u)
    (t : ℝ) (h : a ≤ t) : flux u v t ≤ 0 := by
  by_contra! e
  let ε := flux u v t / 6
  have he : 0 < ε := by unfold ε;positivity
  have b : MonotoneOn (fun s => s^4*‖u s‖^2 - 2*ε*s^6) (Ici t) := by
    apply mono_tail
    intro s hs
    have i := p.trans (h.trans hs)
    have j := zero_lt_one.trans_le i
    refine ⟨_,(weightD j (du s j)).sub (((hasDerivAt_id' s).pow 6).const_mul (2*ε)),?_⟩
    have z : 6*ε ≤ flux u v s := by
      rw [show 6*ε = flux u v t by unfold ε;ring]
      exact m h (h.trans hs) hs
    have r : s^5 ≤ s^8 := pow_le_pow_right₀ i (by decide)
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right z (show 0 ≤ s^8 by positivity),
      mul_le_mul_of_nonneg_left r he.le]
  have j := zero_lt_one.trans_le (p.trans h)
  obtain ⟨s,hs,k⟩ := g (2*t) ε he
  have d : t ≤ s := by linarith
  have r := b ((Set.mem_Ici.mpr le_rfl)) d d
  dsimp only at r
  have z := pow_le_pow_left₀ (by positivity : 0 ≤ 2*t) hs 6
  have w : 2*t^6 ≤ s^6 := by nlinarith [show 0 ≤ t^6 by positivity]
  nlinarith [mul_le_mul_of_nonneg_left w he.le, mul_lt_mul_of_pos_left k
    (show 0<s^4 from pow_pos (j.trans_le d) _), show 0≤t^4*‖u t‖^2 by positivity]

theorem compare {a : ℝ} {q : ℝ → ℝ} (p : 1 ≤ a)
    (du : ∀ t, 0 < t → HasDerivAt u (v t) t)
    (dv : ∀ t, 0 < t → HasDerivAt v (q t • u t) t)
    (c : ∀ t ≥ a, 10 ≤ q t*t^2) (g : subgrowth u)
    (y : ℝ) (hy : a ≤ y) : y^2*‖u y‖ ≤ a^2*‖u a‖ := by
  have z := sign p du (flux_mono p du dv c) g
  have m : MonotoneOn (fun s => -(s^4*‖u s‖^2)) (Ici a) := by
    apply mono_tail
    intro s hs
    have j := zero_lt_one.trans_le (p.trans hs)
    exact ⟨_,(weightD j (du s j)).neg,neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (z s hs))⟩
  apply le_of_sq_le_sq _ (by positivity)
  simpa only [mul_pow, ←pow_mul,neg_le_neg_iff,show 2*2=(4:ℕ) by decide] using m (Set.mem_Ici.mpr le_rfl) hy hy
end MX94
