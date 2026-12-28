import Literature82
import Mathlib.NumberTheory.EulerProduct.Basic
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

variable {Y ρ : ℝ}
def factor82 (ρ : ℝ) : ℕ →* ℝ where
  toFun n := (n:ℝ)^(-ρ)
  map_one' := by simp
  map_mul' m n := by rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
def euler82 (X : ℕ) (ρ : ℝ) :=
  ∏ p ∈ X.primeFactors with p.Prime, (1-factor82 ρ p)⁻¹

theorem factor_lt (hr : 0<ρ) {p : ℕ} (hp : p.Prime) : ‖factor82 ρ p‖ < 1 := by
  have ha : 1<(p:ℝ) := by exact_mod_cast hp.one_lt
  change ‖(p:ℝ)^(-ρ)‖ < 1
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_neg (by positivity)]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow ha hr)

theorem rank_finite (hx : 0<X) (hr : 0<ρ) (Y : ℝ) :
    ∑ m ∈ supportedDiv X Y, factor82 ρ m ≤ euler82 X ρ := by
  have he := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f:=factor82 ρ) (factor_lt hr) X.primeFactors).2
  let J := supportedDiv X Y
  have hsub (m : ℕ) (hm : m ∈ J) : m ∈ Nat.factoredNumbers X.primeFactors := by
    apply Nat.mem_factoredNumbers'.mpr
    intro p hp hd
    obtain ⟨_,j,hj⟩ := div_ok X Y m hm
    exact Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_of_dvd_pow (hd.trans hj),hx.ne'⟩
  let emb : ↥J → Nat.factoredNumbers X.primeFactors := fun m => ⟨m.1,hsub m m.2⟩
  have hi : Function.Injective emb := fun a b h => Subtype.ext (congrArg (fun z : Nat.factoredNumbers X.primeFactors => z.val) h)
  have hb := he.summable.sum_le_tsum (J.attach.image emb)
    (fun i _ => show 0≤factor82 ρ i.val from Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [he.tsum_eq,sum_image hi.injOn] at hb
  rw [←Finset.sum_attach (supportedDiv X Y) (factor82 ρ)]
  exact hb

theorem size_rank (hx : 0<X) (hr : 0<ρ) (hy : 1≤Y) :
    ((supportedDiv X Y).card:ℝ) ≤ (2*Y)^ρ * euler82 X ρ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (rank_finite hx hr Y) (by positivity))
  rw [mul_sum]
  apply le_trans (b:=∑ _m ∈ supportedDiv X Y, (1:ℝ))
  · simp
  apply sum_le_sum
  intro m hm
  have hp := (div_ok X Y m hm).1
  have hv : (m:ℝ) ≤ 2*Y :=
    (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hm).1).2).trans (Nat.floor_le (by positivity))
  change 1 ≤ (2*Y)^ρ * (m:ℝ)^(-ρ)
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,one_le_div (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hv hr.le

end MX82

