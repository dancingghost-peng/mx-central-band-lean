import Primes44
import Kernel44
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
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}

open Module Module.End
/-- BB (6.2), Proposition 2 and (6.3) over Q. The coefficient sequence is
punctured at the finite ramified places. The kernels absorb the outer N. -/
structure Voronoi44 (p : ℕ) (a : ℕ → ℂ) where
  w : ℝ → ℝ
  normed : w 1 = 1
  bounded : ∀ x, |w x| ≤ 1
  R : ℕ → ℕ → ℂ
  K : ℕ → ℕ → ℕ → ℂ
  formula : ∀ᶠ q : ℕ in atTop, q.Prime → q%4 = 3 → q ≠ p →
    ∀ l : ℕ, 0 < l →
    orbital44 (p^l) q a w = ((p^l:ℕ):ℂ)*R l q + ∑' b, star (a b)*K l q b
  poles : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, q.Prime → q%4 = 3 → q ≠ p →
    ∀ l : ℕ, 0 < l → ‖R l q‖ ≤ C/q
  kernel : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ q : ℕ in atTop, q.Prime → q%4 = 3 → q ≠ p →
    ∀ l : ℕ, 0 < l → Bounds44 (K l q) q C δ

theorem residue44 {Q C : ℝ} (hu : 0 < Q) (c : 0 < C) (r : ℂ)
    (v : Q ≤ q) (e : ‖r‖ ≤ C/q) : Q^8 * ‖r‖ ≤ C * Q^7 := by
  calc
    _ ≤ Q^8 * (C/Q) := mul_le_mul_of_nonneg_left
      (e.trans (div_le_div_of_nonneg_left c.le hu v)) (by positivity)
    _ = _ := by field_simp

namespace Voronoi44
variable {a : ℕ → ℂ} (B : Voronoi44 p a)
theorem row (hp : p.Prime) (hz : a 0 = 0) (abs : absolute44 a) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ q ∈ aux44 (p^d), ‖row41 (p^d) q a (fun b => B.w (((b:ℝ)/((p:ℝ)^d)^8)^2))‖ ≤
      C*(((p:ℝ)^d)^7 + ((p:ℝ)^d)^((7:ℝ)+ε)) := by
  let δ := min (ε/17) 1
  have hd : 0 < δ := by unfold δ; positivity
  have d1 : δ ≤ 1 := min_le_right _ _
  have de : 17 * δ ≤ ε := by linarith [show δ ≤ ε/17 from min_le_left _ _]
  obtain ⟨C,hc,hK⟩ := B.kernel δ hd d1
  obtain ⟨A,ha,hR⟩ := B.poles
  have ma : 0 ≤ mass44 a δ := tsum_nonneg fun b => by positivity
  let T := C*2^((7:ℝ)+ε)*mass44 a δ
  have ht : 0 ≤ T := by unfold T;positivity
  refine ⟨A+T,by positivity,?_⟩
  obtain ⟨q₀,v⟩ := eventually_atTop.1 (((B.formula.and hR).and hK).and (eventually_gt_atTop p))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hp.one_lt).eventually
    (eventually_ge_atTop q₀),eventually_gt_atTop 0] with d hdq hd0
  intro q hq
  obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hq
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp h1
  obtain ⟨pr,h4⟩ := h2
  obtain ⟨⟨⟨fm,rs⟩,kn⟩,pq⟩ := v q (le_trans hdq lo)
  have neq : q ≠ p := ne_of_gt pq
  have key : ¬ q ∣ p^d := fun r => neq ((Nat.prime_dvd_prime_iff_eq pr hp).mp (pr.dvd_of_dvd_pow r))
  have pos : 0 < d*8 := by omega
  have h : 1 ≤ (q:ℝ) := by exact_mod_cast pr.one_le
  have ll : (p:ℝ)^d ≤ q := by exact_mod_cast lo
  have uu : (q:ℝ) ≤ 2*(p:ℝ)^d := by exact_mod_cast hi.le
  have u : 0 < (p:ℝ)^d := by have := hp.pos; positivity
  have l := rs pr h4 neq _ pos
  have m := (dual44 a hz abs hc h hd d1 de (kn pr h4 neq _ pos)).2
  have r := fm pr h4 neq _ pos
  have x := orbitalEq44 pr h4 key a B.w
  rw [Nat.cast_pow] at x
  rw [← x,← pow_mul,r]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_natCast,Nat.cast_pow,pow_mul]
  apply (add_le_add (residue44 u ha _ ll l) m).trans
  have f : C * (q:ℝ)^((7:ℝ)+ε) * mass44 a δ ≤ T * ((p:ℝ)^d)^((7:ℝ)+ε) := by
    calc
      _ ≤ C * (2*(p:ℝ)^d)^((7:ℝ)+ε) * mass44 a δ := by gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num) u.le];unfold T;ring
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht) (by positivity))
    (f.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) (by positivity)))
end Voronoi44

end Spec
end Estimate
end MX19
