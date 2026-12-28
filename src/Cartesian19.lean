import Fringe19
import Hecke
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000

open MX
abbrev Two := ℕ × ℕ
def out (x : Four) : Two := (x.u,x.v)
def inn (x : Four) : Two := (x.k,x.j)
def times (p : Two) := p.1 * p.2
def glue (p q : Two) : Four := ⟨p.1,q.2,q.1,p.2⟩

def Rect (C : Finset Four) := ∀ x ∈ C, ∀ y ∈ C, glue (out x) (inn y) ∈ C
def Labelled (g : Grid) := ∀ x ∈ g.all, ∀ y ∈ g.all, g.label x = g.label y →
  glue (out x) (inn y) ∈ g.all ∧ g.label (glue (out x) (inn y)) = g.label x

theorem rect_cell {g : Grid} (h : Labelled g) (k : Key) : Rect (g.cell k) := by
  intro x hx y hy
  obtain ⟨ha,hk⟩ := mem_filter.mp hx
  obtain ⟨hb,hl⟩ := mem_filter.mp hy
  have eq := hk.trans hl.symm
  have he : g.label x = g.label y := congrArg Prod.fst eq
  obtain ⟨hm,hn⟩ := h _ ha _ hb he
  apply mem_filter.mpr
  refine ⟨hm,?_⟩
  rw [← hk]
  simp only [Grid.key,he,Prod.mk.injEq] at eq
  simp only [Grid.key,hn,he]
  simp only [glue,out,inn,eq.2.1.2,eq.2.2.1]

theorem rectangle {C : Finset Four} (hc : Rect C) (f : ℕ → ℝ) :
    ∑ x ∈ C, f x.prod =
      ∑ o ∈ C.image out, ∑ i ∈ C.image inn, f (times i * times o) := by
  rw [← sum_product (f:=fun x : Two × Two => f (times x.2*times x.1))]
  symm
  apply sum_bij (fun p _ => glue p.1 p.2)
  · intro p hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    obtain ⟨x,hx,h₁⟩ := mem_image.mp h₁
    obtain ⟨y,hy,h₂⟩ := mem_image.mp h₂
    rw [← h₁,← h₂]
    exact hc _ hx _ hy
  · intro p _ q _ h
    exact Prod.ext (congrArg out h) (congrArg inn h)
  · intro x hx
    exact ⟨(out x,inn x),mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩,rfl⟩
  · intro _ _; rfl

def Mset (C : Finset Four) := (C.image out).image times
def beta (C : Finset Four) (m : ℕ) := (((C.image out).filter fun o => times o = m).card:ℝ)
def diff (C : Finset Four) (X q m : ℕ) :=
  ∑ i ∈ C.image inn, residue X q (times i * m)
def pairSet (C : Finset Four) (Q : Finset ℕ) := Q ×ˢ Mset C
def energy (C : Finset Four) (X : ℕ) (Q : Finset ℕ) :=
  ∑ w ∈ pairSet C Q, (diff C X w.1 w.2)^2
def beta2 (C : Finset Four) := ∑ m ∈ Mset C, (beta C m)^2

theorem cell_eq {C : Finset Four} (hc : Rect C) {t : ℕ}
    (ht : ∀ x ∈ C, 1 ≤ x.prod ∧ x.prod ≤ t) (X q : ℕ) :
    signedRows C X q t = -(1:ℝ)/4 * ∑ m ∈ Mset C, beta C m * diff C X q m := by
  unfold signedRows
  rw [sum_congr rfl (g:=fun x => -(1:ℝ)/4 * residue X q x.prod)
    (fun x hx => if_pos (ht x hx)),← mul_sum,rectangle hc (residue X q)]
  congr 1
  rw [← sum_fiberwise_of_maps_to (s:=C.image out) (t:=Mset C) (g:=times)
    (fun _ h => mem_image_of_mem _ h)]
  apply sum_congr rfl
  intro m _
  rw [sum_congr rfl (g:=fun _ => diff C X q m)
    (fun i hi => by rw [(mem_filter.mp hi).2]; rfl),sum_const,nsmul_eq_mul]
  rfl

theorem first_square {C : Finset Four} (hc : Rect C) {t : ℕ}
    (ht : ∀ x ∈ C, 1 ≤ x.prod ∧ x.prod ≤ t) (X : ℕ) (Q : Finset ℕ) :
    ∑ q ∈ Q, |signedRows C X q t| ≤
      (1:ℝ)/4 * Real.sqrt (Q.card * beta2 C * energy C X Q) := by
  let f := fun w : ℕ × ℕ => beta C w.2
  let h := fun w : ℕ × ℕ => |diff C X w.1 w.2|
  calc
    _ ≤ 1/4 * ∑ w ∈ pairSet C Q, f w*h w := by
      rw [pairSet,sum_product,mul_sum]
      apply sum_le_sum
      intro q _
      rw [cell_eq hc ht,abs_mul,show |-(1:ℝ)/4| = 1/4 by norm_num]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro m _
      rw [abs_mul,abs_of_nonneg (show 0 ≤ beta C m by unfold beta; positivity)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.le_sqrt_of_sq_le
      apply (sum_mul_sq_le_sq_mul_sq (pairSet C Q) f h).trans
      simp only [f,h,sq_abs,pairSet,sum_product,sum_const,nsmul_eq_mul,beta2,energy,le_refl]
end MX19
