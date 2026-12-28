import Table23
import Price23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18


namespace Bands23
variable (a : Bands23) {S D : Finset ℕ}

theorem axis_support {m n : ℕ} (hm : m ≤ n) (hj : ∀ i ∉ sides S, 2*(2:ℝ)^n ≤ |(i:ℝ)|)
    (i : ℤ) (hi : i ∉ intSet (shells S m)) : a.band.read (i/(2:ℝ)^m) = 0 := by
  by_cases hp : 0 < i
  · let l := i.toNat
    have he : (l:ℤ) = i := Int.toNat_of_nonneg hp.le
    have h' : (l:ℝ) = i := by rw [← Int.cast_natCast,he]
    rw [← h']
    by_contra hn
    have hs := a.support l (by omega) m hn
    have ha : i ∈ sides S := by
      by_contra hh
      have hq := hj _ hh
      rw [← h',abs_of_nonneg (by positivity)] at hq
      linarith [hs.2, pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hm]
    have hl : l ∈ S := by
      rcases mem_insert.mp ha with h|h
      · omega
      rcases mem_union.mp h with h|h <;> obtain ⟨d,hd,e⟩ := mem_image.mp h
      · rwa [show l = d by omega]
      · omega
    exact hi (mem_image.mpr ⟨l,mem_filter.mpr ⟨hl,hs⟩,he⟩)
  · have he : (i:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hp
    exact if_neg (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg he (by positivity)))

theorem shifted_norm (p : Test) (Y t x : ℝ) :
    ‖(pshift p.dual Y t).read x‖ = ‖p.read x‖ := by
  simp only [Test.read,pshift,Test.dual]
  split
  · simp only [norm_mul,Circle.norm_coe,one_mul,norm_star]
  · rfl

theorem amplitude (m : ℕ) (t : ℝ) (l : ℕ) (hl : 0 < l) :
    ‖(pshift a.band.dual (2^m) t).read (l/(2:ℝ)^m)‖ ≤ 1 := by
  have hp : 0 < (l:ℝ)/2^m := by positivity
  rw [shifted_norm,a.read _ hp,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  obtain ⟨h₁,h₂⟩ := a.range _ hp
  obtain ⟨h₃,h₄⟩ := a.range (2*(l/(2:ℝ)^m)) (by positivity)
  constructor <;> linarith

/-- Construct a physical box for the retained spectral level. The
cardinality bounds are maxima on the actual finite sets. -/
def box18 {level P r : ℕ} {Z : ℝ} (hd : ∀ d ∈ D, 0 < d ∧ (d:ℝ) ≤ 2*Z ∧ P.Coprime d)
    (hz : 0 < Z) (hr : 0 < r) (hP : 1 < P) (hc : P.Coprime r) (hp : P ∣ level)
    {m n : ℕ} (hm : m ≤ n) (hs : ∀ l ∈ S, 0 < l)
    (hj : ∀ i ∉ sides S, 2*(2:ℝ)^n ≤ |(i:ℝ)|)
    (L : ℕ) (hL : 4*(2:ℝ)^m*Z ≤ 2^L) (t : ℝ) :
    MX18.Box level P r (2^m) Z D (shells S m) (pshift a.band.dual (2^m) t) where
  N := ⌈4*(r:ℝ)*Z⌉₊
  L := L
  U := D.sup fun d => d.divisors.card
  W := (D ×ˢ shells S m).sup fun p => (p.1*p.2).divisors.card
  pos := ⟨by positivity,hz,hr⟩
  dvd := hp
  large := hP
  cr := hc
  hd d h := ⟨(hd d h).1,(hd d h).2.1,(hd d h).2.2,le_sup (f:=fun d : ℕ => d.divisors.card) h⟩
  hs l h := hs _ (mem_filter.mp h).1
  supp i hi := by
    apply norm_eq_zero.mp
    rw [shifted_norm,a.axis_support hm hj i hi,norm_zero]
  cap d h l h' := le_sup (f:=fun p : ℕ × ℕ => (p.1*p.2).divisors.card) (show (d,l) ∈ D ×ˢ shells S m from mem_product.mpr ⟨h,h'⟩)
  hN := Nat.le_ceil _
  hL := hL
end Bands23
end MX19
