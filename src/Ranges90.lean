import End90
open MeasureTheory Filter Real
open scoped Topology UpperHalfPlane ENNReal ContDiff Classical
noncomputable section
namespace MX90
open Finset MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
attribute [local irreducible] code32 origin32 key32
variable {N i j x y k : ℕ} {h : Bool} {s r : Seeds32} {U : ℝ} {sg : ℤ}

open MX48 MX53 MX89
set_option maxRecDepth 28000
def Walfisz : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ᶠ u : ℕ in atTop,
    ∀ d : ℕ, 2 ≤ d → (d:ℝ) ≤ log u ^ A →
      ∃ b : ℝ, ∀ r : ZMod d, IsUnit r →
        |(MX69.count u r:ℝ)-b| ≤ (u:ℝ)*C/(log u ^ A)

theorem sw (w : Walfisz) : MX79.SW := by
  obtain ⟨C,q⟩ := w (MX79.powerSW+1) (by norm_num [MX79.powerSW])
  have t : Tendsto (fun u : ℕ => log u) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [q,t.eventually (eventually_ge_atTop (max C 1))] with u f l
  obtain ⟨a,b⟩ := max_le_iff.mp l
  have h : 0 < log u := lt_of_lt_of_le zero_lt_one b
  intro d hd hu
  obtain ⟨M,hM⟩ := f d hd (hu.trans (Real.rpow_le_rpow_of_exponent_le b (by linarith)))
  refine ⟨M,fun r v => (hM r v).trans ?_⟩
  rw [rpow_add h,rpow_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ)≤u))
    (by positivity : 0 ≤ log u ^ MX79.powerSW)).trans (le_of_eq (by ring))

def IntervalBT : Prop :=
  ∀ x y d a : ℕ, 0 < x → 0 < d → d < y → 0 < a → a.Coprime d →
    (((Ioc x (x+y)).filter fun p => p.Prime ∧ p ≡ a [MOD d]).card : ℝ) ≤
      2*y / ((d.totient:ℝ)*log ((y:ℝ)/d))

theorem brun (g : IntervalBT) : MX87.Brun87 := by
  intro J d a v t z e c
  have h : Ico J (2*J) = Ioc (J-1) (J-1+J) := by
    ext p
    rw [mem_Ico,mem_Ioc]
    omega
  rw [h]
  exact g _ _ d a (by omega) t z e c

open MX54 (prim)
def Large : Prop := ∀ D Z : ℕ, 2≤D → 1≤Z → ∀ a : ℕ → ℂ,
    (∑ d ∈ Icc 1 D, (d:ℝ)/d.totient *
      ∑ χ ∈ prim d, ‖∑ n ∈ Icc 1 Z, a n * χ n‖^2) ≤
      ((D:ℝ)^2+Z-1) * ∑ n ∈ Icc 1 Z, ‖a n‖^2

theorem sieve (p : Large) : MX54.LS := by
  intro D Z a
  by_cases u : 1≤Z
  · by_cases v : 2≤D
    · refine le_trans ?_ ((p D Z v u a).trans ?_)
      · exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by decide) le_rfl)
          (fun i _ _ => by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [Icc_eq_empty_of_lt (lt_of_not_ge v),sum_empty]
    positivity
  simp [Icc_eq_empty_of_lt (lt_of_not_ge u)]

theorem from_sources (L : GeometryData) (D : RP) (K : Satake) (R : Articles)
    (ls : Large) (w : Walfisz) (abl : MX83.Positive83) (bt : IntervalBT)
    (pv : PV) (hb : HB)
    {base b η : ℝ} (hs : 0 < base) (hd : 0 < η) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ η → φ y = 1/2)
    (X : ℕ → ℕ) (shell : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (bounded : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (MX.coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) := by
  exact mx_zero (b:=b) L D K R (sieve ls) (sw w) abl (brun bt) pv hb hs hd φ flat X shell mask bad bounded
end MX90
