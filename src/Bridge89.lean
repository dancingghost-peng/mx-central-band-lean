import Cover89
import Table89
open Finset Filter Real
noncomputable section
namespace MX89
open MX MX19 MX48 MX53
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {H X q t l n d m p v i j r k N : ℕ} {Q S : Finset ℕ} {B Z : ℝ}

open MX88 (normQ)
def loss := Sfee 2 12 + (cost 6 + W 2)
def total := TC + (3 + loss)

theorem residual (a : Scale H) (hx : H ≤ X) (hu : X < 2*H) (ht : t≤H/2)
    (sp : ((MX78.spoiled (MX77.y0 H) X).card:ℝ) ≤ X * logScale H^(-(80:ℝ))) :
    bill H X (rest H X t) 2 ≤ loss*fee H := by
  have sub : rest H X t ⊆ Icc 1 (H/2) := by
    intro n hn
    obtain ⟨h,u⟩ := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hn).1).1
    exact mem_Icc.mpr ⟨by omega,u.trans ht⟩
  let D := damage H X t
  let S := rest H X t \ D
  have high (n : ℕ) (hn : n ∈ S) : logScale H^40 ≤ tau n := by
    obtain ⟨hn,hd⟩ := mem_sdiff.mp hn
    obtain ⟨hp,he⟩ := mem_sdiff.mp hn
    exact le_of_not_gt fun h => he (restored a hx ht hp hd h.le)
  have he := heavy a.room hx hu (sdiff_subset.trans sub) high
  have hd := sparse a.room hx hu (S:=D) (inter_subset_left ..) 2 (damaged a hx hu sp)
  rw [loss,add_mul]
  refine le_trans ?_ (add_le_add hd he)
  unfold bill
  have hs : rest H X t ⊆ D ∪ S := by
    intro n hn
    exact mem_union.mpr (or_iff_not_imp_left.mpr fun g => mem_sdiff.mpr ⟨hn,g⟩)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ =>
    mul_nonneg (sq_nonneg _) (show 0 ≤ price H X n from add_nonneg (tn _) (by positivity))))
  rw [sum_union (show Disjoint D S by exact disjoint_left.mpr fun n h hn => (mem_sdiff.mp hn).2 h)]

theorem residual_cost (a : Scale H) (hx : H ≤ X) (hu : X < 2*H) (ht : t≤H/2)
    (hq : Q ⊆ Icc 1 H) (hj : 1≤j) (hj' : j≤3)
    (sp : ((MX78.spoiled (MX77.y0 H) X).card:ℝ) ≤ X * logScale H^(-(80:ℝ))) :
    normQ Q (fun q => contribution H X t q j (rest H X t)) ≤ loss*fee H := by
  refine (MX88.nc Q (rest H X t) (fun n q => dz j n * residue X q n)).trans ?_
  refine le_trans ?_ (residual a hx hu ht sp)
  unfold bill
  apply sum_le_sum
  intro n hn
  have h := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hn).1).1
  have hh := a.room.big
  unfold normQ price
  simp only [abs_mul,abs_of_nonneg (dz_pos j n),←mul_sum]
  exact mul_le_mul (major_three hj hj' (by omega))
    ((residue_sum Q (by omega : n<X)).trans (add_le_add le_rfl (MX55.sum_phi a.room hq)))
    (sum_nonneg fun _ _ => abs_nonneg _) (sq_nonneg _)

theorem lower_roughness (B : ℝ) (sw : MX79.SW) (abl : MX83.Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t j : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → t ≤ H/2 → Q ⊆ moduli H X B → 1≤j → j≤3 →
    normQ Q (fun q => MX86.test H X t q (MX86.divRough (Zed H) j) -
      MX86.test H X t q (MX86.divRough (cut H) j)) ≤ (3 + loss)*fee H := by
  filter_upwards [scale,whole B sw abl,MX78.tiny_spoiled 80] with H a h w
  intro X t j Q hx hu ht hq hj hj'
  simp only [split_charge a]
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h a hx hu ht hq hj hj')
    (residual_cost a hx hu ht (hq.trans (MX55.small_moduli ..)) hj hj' (w X hx hu)))
  unfold normQ
  rw [←sum_add_distrib]
  exact sum_le_sum fun q _ => abs_add_le _ _

/-- One error budget uniform in every prefix, modulus subset, and common unit-class main term. -/
theorem transfer (B : ℝ) (sw : MX79.SW) (abl : MX83.Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t j : ℕ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → t ≤ H/2 → Labels.lower H ≤ t → Q ⊆ moduli H X B →
    1≤j → j≤3 → ∀ M : ℕ → ℕ → ℝ,
    normQ Q (fun q => MX86.test H X t q (MX86.divRough (cut H) j)) ≤
      freeBill H j Q M + total * fee H := by
  filter_upwards [scale,lower_roughness B sw abl] with H a h
  intro X t j Q hx hu ht hl hq hj hj' M
  rw [total,add_mul,←add_assoc]
  refine le_trans ?_ (add_le_add (via88 a hx hu ht hl hq hj hj' M)
    (h hx hu ht hq hj hj'))
  unfold normQ
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro q _
  exact le_trans (le_of_eq (by rw [sub_sub_cancel] :
    |MX86.test H X t q (MX86.divRough (cut H) j)| =
     |MX86.test H X t q (MX86.divRough (Zed H) j) -
        (MX86.test H X t q (MX86.divRough (Zed H) j) - MX86.test H X t q (MX86.divRough (cut H) j))|))
    (abs_sub _ _)
end MX89
#print axioms MX89.transfer
