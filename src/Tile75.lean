import Rejoin75
import Join75
open Finset Filter
noncomputable section
namespace MX75
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags)
open MX73 (allowed primes liftD changes old price)
open MX74 (floorSide gap chargeTag Sieve)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t : ℕ} {P : Finset ℕ} {B : ℝ}

open MX54 (Ch prim LS)
open MX55 (barrier size)
open MX72 (keep D)
open MX48 (Ax)
variable {a b : ℕ → ℂ} {v q Y j : ℕ} {e : Ax} {Q : Finset ℕ}

variable {f g : (s : ℕ) → Ch s → ℂ}
open MX74 (I J m0 n0 number_zero step_mass weight period lowerWave upperWave)
open MX73.Shift (E)
variable {A C : Finset Two}

theorem project (ht : t ≤ H/2) (h : m0 e*n0 e ≤ H/2)
    (hm : (Y:ℝ)*logScale H^128 ≤ m0 e) (hn : (Y:ℝ)*logScale H^128 ≤ n0 e) (X : ℕ) :
    Axis H Y (4*m0 e) (I H X t e) ∧ Axis H Y (4*n0 e) (J H X t e) ∧
      (4*m0 e)*(4*n0 e) ≤ 8*H := by
  obtain ⟨hp,hq⟩ := MX74.lower e
  have hi : m0 e ≤ H/2 := (Nat.le_mul_of_pos_right _ hq).trans h
  have hj : n0 e ≤ H/2 := (Nat.le_mul_of_pos_left _ hp).trans h
  obtain ⟨h1,h2⟩ := MX74.two_cols ht X e
  refine ⟨⟨⟨by omega,by omega,hm.trans (Nat.cast_le.mpr (by omega))⟩,h1,?_⟩,
    ⟨⟨by omega,by omega,hn.trans (Nat.cast_le.mpr (by omega))⟩,h2,?_⟩,?_⟩
  · intro m hg
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
    obtain ⟨hl,hu⟩ := (MX74.ranges (MX74.tile_of hx)).1
    exact mem_Icc.mpr ⟨hp.trans_le hl,hu.le⟩
  · intro n hg
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
    obtain ⟨hl,hu⟩ := (MX74.ranges (MX74.tile_of hx)).2
    exact mem_Icc.mpr ⟨hq.trans_le hl,hu.le⟩
  rw [show (4*m0 e)*(4*n0 e) = 16*(m0 e*n0 e) by ring];omega

theorem size_le (h : MX53.Room H) {i j : ℕ} (hij : j ≤ i) :
    size H i ≤ size H j := by
  have := h.pos
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ h.oneL hij)

def oldConst := 4*lowConst + 1920*MX53.B^2
theorem old_pos : 0 ≤ oldConst := by
  have := MX53.bp;unfold oldConst lowConst;positivity

theorem each (ls : LS) (h : MX53.Room H) (hd : MX50.Divs H) (sw : MX54.PrimeSW H)
    (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2)
    (hs : Q ⊆ Icc 1 Y) (hc : ∀ q ∈ Q, X.Coprime q)
    (hy : Y ≤ H) (hf : (Y:ℝ)*logScale H^128 ≤ floorSide H B)
    (he : e ∈ centralTags H B) :
    (∑ q ∈ Q, |D H X t q e|) ≤ oldConst * size H 94 := by
  by_cases hg : (keep H X t e).Nonempty
  · obtain ⟨x,hx'⟩ := hg
    obtain ⟨σ,hσ⟩ := MX72.paired h he
    let f := MX48.oriented e σ
    let y := MX48.undo σ.symm x
    have h0 : y ∈ MX48.tile H f := (mem_filter.mp (MX71.reindex σ (mem_filter.mp hx').1)).1
    obtain ⟨a1,a2⟩ := hσ y h0
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := MX74.ranges h0
    obtain ⟨h5,h6⟩ := MX72.both_large h0
    have hM : floorSide H B ≤ m0 f := MX74.min_side a1 (Nat.zero_lt_of_lt h5) h2
    have hN : floorSide H B ≤ n0 f := MX74.min_side a2 (Nat.zero_lt_of_lt h6) h4
    have hmn : m0 f*n0 f ≤ H/2 := by
      apply (Nat.mul_le_mul h1 h3).trans
      change y.prod ≤ H/2
      rw [show y.prod = x.prod from MX48.preserve ..]
      exact (MX74.support hx').2.trans ht
    obtain ⟨ha,hb,area⟩ := project ht hmn (hf.trans hM) (hf.trans hN) X
    have hl := (MX74.support hx').1.le.trans (MX74.support hx').2
    simp_rw [MX74.rotate H X t _ e σ]
    apply (rejoin h hd sw hx hu ht (hs.trans (Icc_subset_Icc_right hy)) hc f).trans
    rw [oldConst,add_mul]
    apply add_le_add _ (dual ls h hy hs hl ha hb area)
    have := MX53.bp
    exact mul_le_mul_of_nonneg_left (size_le h (by decide)) (by unfold lowConst;positivity)
  simp only [D,not_nonempty_iff_eq_empty.mp hg,sum_empty,abs_zero,sum_const_zero]
  exact mul_nonneg old_pos (by unfold size;positivity)

end MX75
