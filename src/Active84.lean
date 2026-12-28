import Box84

open Finset Filter
noncomputable section
namespace MX84
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d W : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

theorem permutation (x : Four) (X t q H : ℕ) :
    (if x.prod.Coprime X then
      if Labels.lower H < x.prod ∧ x.prod ≤ t then
        if 1≤x.prod ∧ x.prod ≤ t then -(1:ℝ)/4*residue X q x.prod else 0
      else 0 else 0) = -(1:ℝ)/4*interval83 H X t q x.prod := by
  unfold interval83
  split_ifs <;> first | rfl | omega | ring

theorem active84 (H X t q : ℕ) (e : Ax) (δ : Bool) (l : ℕ) (hw : 0<W) :
    layerCost H X t q e δ l =
      signedRows ((grid H X e δ l hw).active (Labels.lower H) t) X q t := by
  rw [signedRows,Grid.active]
  change _ = ∑ x ∈ (support H X e δ l).filter _, _
  rw [sum_filter,support,sum_filter,sum_image encode_inj.injOn]
  simp_rw [permutation _ X t q H]
  rw [←mul_sum,sum_product,layerCost]
  apply congrArg (fun s : ℝ => -(1:ℝ)/4 * s)
  apply sum_congr rfl
  intro p _
  rw [sum_product]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  simp only [encode,Four.prod,mul_one]
  rw [mul_assoc]

theorem full_label (H X : ℕ) (e : Ax) (δ : Bool) (l : ℕ) (hw : 0<W) :
    Labelled (grid H X e δ l hw) := by
  intro x hx y hy _
  obtain ⟨hm,_,_,hv,hu,_⟩ := supp_iff.mp hx
  obtain ⟨_,hp,hn,_,_,hj,hk⟩ := supp_iff.mp hy
  exact ⟨supp_iff.mpr ⟨hm,hp,hn,hv,hu,hj,hk⟩,rfl⟩

end MX84

