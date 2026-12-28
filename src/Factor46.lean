import Mon46
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
open DirichletCharacter
open scoped Real
variable {q m N b : ℕ} {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
def localTerm46 (B : Expansion45) (χ : Char45 q) (s : ℂ) (i : ℕ) :=
  B.c i * χ (B.residue q i) * mon46 (B.s i) (-s)
def localSum46 (B : Expansion45) (χ : Char45 q) (s : ℂ) :=
  ∑' i, localTerm46 B χ s i

theorem localAbs46 (fix : Fixed45 B) (pos : ∀ i, 0 < B.s i)
    (χ : Char45 q) {s : ℂ} (h : s.re < 0) :
    Summable fun i => ‖localTerm46 B χ s i‖ := by
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) ?_
    (fix.moment (neg_pos.mpr h))
  intro i
  rw [localTerm46,norm_mul,norm_mul,monReal46 (pos i),Complex.neg_re]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)) (by have := pos i; positivity)

theorem localTimes46 {D : Expansion45} (fix : Fixed45 B) (fix' : Fixed45 D)
    (u : ∀ i, 0 < B.s i) (v : ∀ i, 0 < D.s i)
    (χ : Char45 q) {s : ℂ} (h : s.re < 0) :
    localSum46 (B.times D) χ s = localSum46 B χ s * localSum46 D χ s := by
  unfold localSum46
  rw [tsum_mul_tsum_of_summable_norm (localAbs46 fix u χ h) (localAbs46 fix' v χ h)]
  rw [← Nat.pairEquiv.symm.tsum_eq (fun z : ℕ × ℕ =>
    localTerm46 B χ s z.1 * localTerm46 D χ s z.2)]
  refine tsum_congr fun i => ?_
  simp only [localTerm46,Expansion45.times,monTimes46 (u _) (v _),map_mul,
    Nat.pairEquiv_symm_apply]
  ring

def denom46 (p : ℕ) (z : ℂ) : Expansion45 :=
  ⟨fun i => z^i,fun i => ((p:ℝ)^i)⁻¹,fun q i => ((p:ZMod q)^i)⁻¹⟩

variable [Fact q.Prime]
theorem localInverse46 {p : ℕ} (hp : p.Prime) {z : ℂ} (hz : ‖z‖ < 1)
    (χ : Char45 q) {s : ℂ} (h : s.re < 0) :
    localSum46 (denom46 p z) χ s =
      (1-z*χ ((p:ZMod q)⁻¹)*mon46 p s)⁻¹ := by
  have a : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
  have b : ‖mon46 p s‖ ≤ 1 := by
    rw [monReal46 (by linarith)]
    exact Real.rpow_le_one_of_one_le_of_nonpos a h.le
  have ht : ‖z*χ ((p:ZMod q)⁻¹)*mon46 p s‖ < 1 := by
    rw [norm_mul,norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) b)
      (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)) hz)
  rw [localSum46,← tsum_geometric_of_norm_lt_one ht]
  refine tsum_congr fun i => ?_
  simp only [localTerm46,denom46,monInverse46,monPow46,neg_neg,mul_pow,← inv_pow,map_pow]

end Spec
end Estimate
end MX19
