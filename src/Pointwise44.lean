import Voronoi44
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
/-- m is the symmetric square degree. G is unscaled, evaluated on
rational ideals of norm b, and includes the omission of q multiples. -/
structure RawBB44 (p m : ℕ) (a : ℕ → ℂ) where
  w : ℝ → ℝ
  normed : w 1 = 1
  bounded : ∀ x, |w x| ≤ 1
  R : ℕ → ℕ → ℂ
  G : ℕ → ℕ → ℕ → ℂ
  voronoi : ∀ᶠ q : ℕ in atTop, q.Prime → q%4 = 3 → q ≠ p →
    ∀ l : ℕ, 0 < l →
    orbital44 (p^l) q a w =
      ((p^l:ℕ):ℂ)*(R l q + ∑' b, star (a b)*G l q b)
  residues : ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, q.Prime → q%4 = 3 → q ≠ p →
    ∀ l : ℕ, 0 < l → ‖R l q‖ ≤ C/((q:ℝ)-1)
  propOne : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ q : ℕ in atTop, q.Prime → q%4 = 3 → q ≠ p →
    ∀ l : ℕ, 0 < l → ∀ b : ℕ, 0 < b →
      ‖G l q b‖ ≤ C * (q:ℝ)^(((m:ℝ)-1)/2+δ) / ((p:ℝ)^l*b) ∧
      ((q:ℝ)^(2*m+1) ≤ ((p:ℝ)^l*b)^2 → ‖G l q b‖ ≤ C / ((p:ℝ)^l*b)^2)

theorem scaleKernel44 {b q N C δ r : ℝ} (hb : 1 ≤ b) (hq : 1 ≤ q)
    (hn : 1 ≤ N) (hc : 0 < C) (hm : m ≤ 15)
    (a : r ≤ C*q^(((m:ℝ)-1)/2+δ)/(N*b))
    (t : q^(2*m+1) ≤ (N*b)^2 → r ≤ C/(N*b)^2) :
    N*r ≤ C*q^((7:ℝ)+δ)/b ∧ (q^16 ≤ b → N*r ≤ C/b^2) := by
  have np : 0 < N := by linarith
  have bp : 0 < b := by linarith
  have e : ((m:ℝ)-1)/2+δ ≤ 7+δ := by
    have : (m:ℝ) ≤ 15 := by exact_mod_cast hm
    linarith
  constructor
  · refine (mul_le_mul_of_nonneg_left a np.le).trans ?_
    rw [← mul_div_assoc, mul_div_mul_left _ _ np.ne']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq e) hc.le) bp.le
  intro h
  have l : q^(2*m+1) ≤ (N*b)^2 := by
    calc
      _ ≤ q^(16*2) := pow_le_pow_right₀ hq (by omega)
      _ = (q^16)^2 := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (h.trans (le_mul_of_one_le_left bp.le hn)) _
  refine (mul_le_mul_of_nonneg_left (t l) np.le).trans ?_
  rw [← mul_div_assoc,mul_pow,sq N,mul_assoc,mul_div_mul_left _ _ np.ne']
  exact div_le_div_of_nonneg_left hc.le (by positivity)
    (le_mul_of_one_le_left (by positivity) hn)

def RawBB44.toVoronoi {a : ℕ → ℂ} (D : RawBB44 p m a)
    (hp : p.Prime) (hm : m ≤ 15) : Voronoi44 p a where
  w := D.w
  normed := D.normed
  bounded := D.bounded
  R := D.R
  K l q b := ((p^l:ℕ):ℂ) * D.G l q b
  formula := by
    filter_upwards [D.voronoi] with q h
    intro hq h₄ neq l hl
    rw [h hq h₄ neq l hl,mul_add,← tsum_mul_left]
    congr 1
    exact tsum_congr fun b => by ring
  poles := by
    obtain ⟨C,hc,u⟩ := D.residues
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [u] with q h
    intro hq h₄ neq l hl
    have z : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
    refine (h hq h₄ neq l hl).trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  kernel := by
    intro δ hd h1
    obtain ⟨C,hc,h⟩ := D.propOne δ hd h1
    refine ⟨C,hc,?_⟩
    filter_upwards [h] with q f
    intro hq h₄ neq l hl b hb
    obtain ⟨a,t⟩ := f hq h₄ neq l hl b hb
    rw [norm_mul,Complex.norm_natCast,Nat.cast_pow]
    exact scaleKernel44 (by exact_mod_cast hb) (by exact_mod_cast hq.one_le)
      (one_le_pow₀ (by exact_mod_cast hp.one_le)) hc hm a t

end Spec
end Estimate
end MX19
