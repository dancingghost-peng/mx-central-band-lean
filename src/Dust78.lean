import Count78
import Shadow78
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}
variable {K : ℝ} {z : Row} {i : ℕ}

def debris (H X t : ℕ) (e : Ax) (K : ℝ) : Finset Mark :=
  (rows H X t e).sigma (fun z => edge H X t e z K)
theorem debris_sub (H X t : ℕ) (e : Ax) (K : ℝ) :
    FromRows (J H X t e) (debris H X t e K) :=
  fun _ ha => (mem_product.mp (mem_sigma.mp ha).1).1

theorem positions (ht : t<X) (e : Ax) (H : ℕ) (K : ℝ) :
    (debris H X t e K).image pos ⊆ Ico 1 X := by
  intro n hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  obtain ⟨hr,hp⟩ := mem_sigma.mp hx
  obtain ⟨ha,hb⟩ := support hr (mem_filter.mp hp).1
  exact mem_Ico.mpr ⟨(Nat.zero_le _).trans_lt ha,hb.trans_lt ht⟩

theorem midlow (hb : b ∈ J H X t e) : n0 e ≤ b.prod := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  simpa only [MX77.threeCol,Four.prod,mul_one] using (MX77.ranges (MX74.tile_of hx)).2.1

theorem total_edge (h : MX53.Room H) (hk : 0<K) (hy : K ≤ y0 H)
    (ht : t ≤ H/2) (X : ℕ) (e : Ax) :
    ((debris H X t e K).card:ℝ)*K ≤ 64 * MX53.B * H * logScale H := by
  have hn : 0 < (n0 e:ℝ) := by
    change 0 < ((2 ^ (e 2) * 2 ^ (e 1) * 2 ^ (e 0) : ℕ) : ℝ)
    positivity
  have hp := h.pos
  have hB := MX53.bp
  have he := harmonic_le_one_add_log H
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at he
  have hh : (∑ r ∈ Icc 1 t, (r:ℝ)⁻¹) ≤ 2*logScale H := by
    apply le_trans _ (he.trans (by linarith [h.lo,h.oneL]))
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    exact Icc_subset_Icc le_rfl (ht.trans (Nat.div_le_self _ _))
  apply le_of_mul_le_mul_right _ hn
  rw [debris,card_sigma,Nat.cast_sum,rows,sum_product,sum_mul,sum_mul]
  apply le_trans (b:=∑ _b ∈ J H X t e, (4:ℝ)*H*(2*logScale H))
  · apply sum_le_sum
    intro b hb
    rw [sum_mul,sum_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (4:ℝ)*H))
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    have hrp : 0 < (r:ℝ) := by exact_mod_cast (mem_Icc.mp hr).1
    have hi := small_edge hk hy (ht.trans (Nat.div_le_self _ _)) (z:=(b,r))
      (mem_product.mpr ⟨hb,hr⟩)
    rw [val,Nat.cast_mul,← mul_assoc] at hi
    rw [←div_eq_mul_inv,le_div_iff₀ hrp]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (midlow hb)) (by positivity)) hrp.le).trans hi
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (MX77.howmanyJ h ht X e) (by positivity)).trans
  ring_nf
  exact le_rfl
end MX78
