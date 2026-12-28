import OneSpectrum71
open Finset Filter
noncomputable section
namespace MX71
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {u : Bool} {h : ℤ}
open MX19
open MX48 (tile low)
variable {W l a b m : ℕ} {hw : 0 < W} {κ : Key} {x : Four} {t : ℕ}
open MX48 (rough cut)
open MX53 (Room few rough_prod)
open MX54 (high_room tlarge)
open MX55 (fiber_three size short_bound width_le)
open MX50 (width Divs)
variable {Q : Finset ℕ}

namespace K1
def seg (H n a b : ℕ) := (roughAxis H n (2*n)).filter fun m => m ∈ Ico a b
def prods (H : ℕ) (e : MX48.Ax) (a b : Four) : Finset UV :=
  seg H (low e).u a.u b.u ×ˢ seg H (low e).v a.v b.v
def mult (D : Finset UV) (m : ℕ) : ℝ := ((D.filter fun p => pk p = m).card:ℝ)

theorem weights (a b : Four) {p : UV} (hp : p ∈ prods H e a b) :
    ((oneBox e).m.n ≤ pk p ∧ pk p ≤ 4*(oneBox e).m.n) ∧ rough (cut H) (pk p) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  have u := (mem_filter.mp h₁).1
  have v := (mem_filter.mp h₂).1
  have hu := mem_Ico.mp (mem_filter.mp u).1
  have hv := mem_Ico.mp (mem_filter.mp v).1
  refine ⟨⟨Nat.mul_le_mul hu.1 hv.1,(Nat.mul_le_mul hu.2.le hv.2.le).trans ?_⟩,
      rough_prod (mem_filter.mp u).2.2 (mem_filter.mp v).2.2⟩
  change 2*(low e).u*(2*(low e).v) ≤ 4*((low e).u*(low e).v)
  exact le_of_eq (by ring)

theorem card_prods (H : ℕ) (e : MX48.Ax) (a b : Four) :
    (prods H e a b).card ≤ (oneBox e).m.n := by
  have hc (n a b : ℕ) : (seg H n a b).card ≤ n := by
    have hs : seg H n a b ⊆ Ico n (2*n) := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
    have hl := card_le_card hs
    rw [Nat.card_Ico] at hl
    omega
  rw [prods,card_product]
  exact Nat.mul_le_mul (hc ..) (hc ..)

theorem fold_pk (D : Finset UV) (F : ℕ → ℝ) :
    (∑ p ∈ D, F (pk p)) = ∑ m ∈ D.image pk, mult D m * F m := by
  rw [←sum_fiberwise_of_maps_to (s:=D) (t:=D.image pk) (g:=pk) (fun _ h => mem_image_of_mem _ h)]
  apply sum_congr rfl
  intro m _
  rw [sum_congr rfl (g:=fun _ => F m) (fun p hp => by rw [(mem_filter.mp hp).2]),
    sum_const,nsmul_eq_mul]
  rfl

theorem mass (f : Frame H (oneBox e) d) (a b : Four) :
    let D := prods H e a b
    ∑ m ∈ D.image pk, mult D m ^ 2 ≤ MX53.B * (oneBox e).m.n := by
  intro D
  have he : ∑ m ∈ D.image pk, mult D m = (D.card:ℝ) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using (fold_pk D (fun _ => 1)).symm
  have hr : 4*H ≤ H^3 := by
    have := f.big
    rw [pow_succ];exact Nat.mul_le_mul_right H (by nlinarith)
  have hi : (oneBox e).m.n ≤ H :=
    (Nat.le_mul_of_pos_right _ (oneBox e).n.pos).trans f.vol
  apply le_trans (b:= ∑ m ∈ D.image pk, MX53.B * mult D m)
  · apply sum_le_sum
    intro m hm
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    obtain ⟨⟨hl,hu⟩,h⟩ := weights a b hp
    have ht := (oneBox e).m.pos.trans_le hl
    have hc : mult D (pk p) ≤ MX53.B := (Nat.cast_le.mpr (fiberK D ht)).trans
      (few f.h ht (by omega) h)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hc (by unfold mult;positivity)
  rw [←mul_sum,he]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_prods ..)) (by have := MX53.bp;positivity)
end K1
end MX71
