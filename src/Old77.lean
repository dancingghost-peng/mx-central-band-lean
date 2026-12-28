import Corner77
import Slice77
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

open MX54 (LS Ch)
open MX75 (fare profile rate rate_nn minus rejoin oldConst lowConst size_le old_pos)
open MX74 (floorSide)
theorem window (ht : Labels.lower H ≤ t) (X : ℕ) (e : Ax) :
    profile H X t e = fun q χ => slice (I H X t e) (J H X t e) t q χ -
      slice (I H X t e) (J H X t e) (Labels.lower H) q χ := by
  funext q χ
  rw [profile,cols_sum (fun n => χ (n:ZMod q)),slice,slice,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  split_ifs <;> first | omega | simp

theorem dual (ls : LS) (h : MX53.Room H) (hu : Y ≤ H) (hs : Q ⊆ Icc 1 Y)
    (ht : Labels.lower H ≤ t) (hm : Axis H Y M (I H X t e)) (hn : Axis H Y N (J H X t e))
    (area : M*N ≤ 8*H) :
    fare H Q (profile H X t e) ≤ 1920*MX53.B^2*size H 94 := by
  rw [window ht]
  apply (minus ..).trans
  apply (add_le_add (sliced ls h hm hn hu hs _) (sliced ls h hm hn hu hs _)).trans
  have hp := h.pos
  have hr := rate_nn H
  calc
    _ = 10*logScale H^2*rate H*((M:ℝ)*N) := by ring
    _ ≤ 10*logScale H^2*rate H*(8*H) := mul_le_mul_of_nonneg_left (by exact_mod_cast area)
      (by positivity)
    _ = _ := by unfold size rate;field_simp;ring


theorem project (ht : t ≤ H/2) (h : Fit H B e)
    (hf : (Y:ℝ)*logScale H^128 ≤ floorSide H B) (X : ℕ) :
    Axis H Y (2*m0 e) (I H X t e) ∧ Axis H Y (8*n0 e) (J H X t e) ∧
      (2*m0 e)*(8*n0 e) ≤ 8*H := by
  obtain ⟨hp,hq,ha,hm,hn⟩ := h
  have hi : m0 e ≤ H/2 := (Nat.le_mul_of_pos_right _ hq).trans ha
  have hj : 2*n0 e ≤ H/2 := (Nat.mul_le_mul_right _ hp).trans ha
  obtain ⟨h1,h2⟩ := cols ht X e
  obtain ⟨h3,h4⟩ := sides H X t e
  refine ⟨⟨⟨by omega,by omega,(hf.trans hm).trans (Nat.cast_le.mpr (by omega))⟩,h1,
    h3.trans (Icc_subset_Icc_left (by omega))⟩,
    ⟨⟨by omega,by omega,(hf.trans hn).trans (Nat.cast_le.mpr (by omega))⟩,h2,h4⟩,?_⟩
  rw [show (2*m0 e)*(8*n0 e) = 16*(m0 e*n0 e) by ring];omega

theorem each (ls : LS) (h : MX53.Room H) (hd : MX50.Divs H) (sw : MX54.PrimeSW H)
    (hx : H ≤ X) (hu : X < 2*H) (ht : t ≤ H/2)
    (hs : Q ⊆ Icc 1 Y) (hc : ∀ q ∈ Q, X.Coprime q)
    (hy : Y ≤ H) (hf : (Y:ℝ)*logScale H^128 ≤ floorSide H B)
    (he : e ∈ centralTags H B) :
    (∑ q ∈ Q, |D H X t q e|) ≤ oldConst * size H 94 := by
  by_cases hg : (keep H X t e).Nonempty
  · obtain ⟨x,hx'⟩ := hg
    obtain ⟨σ,hσ⟩ := fits he ht hx'
    let f := MX48.oriented e σ
    obtain ⟨ha,hb,area⟩ := project ht hσ hf X
    have hl := (MX74.support hx').1.le.trans (MX74.support hx').2
    simp_rw [MX74.rotate H X t _ e σ]
    apply (rejoin h hd sw hx hu ht (hs.trans (Icc_subset_Icc_right hy)) hc f).trans
    rw [oldConst,add_mul]
    apply add_le_add _ (dual ls h hy hs hl ha hb area)
    have := MX53.bp
    exact mul_le_mul_of_nonneg_left (size_le h (by decide)) (by unfold lowConst;positivity)
  simp only [D,not_nonempty_iff_eq_empty.mp hg,sum_empty,abs_zero,sum_const_zero]
  exact mul_nonneg old_pos (by unfold size;positivity)


end MX77
