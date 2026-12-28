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

abbrev cell (H X : ℕ) (e : Ax) (δ : Bool) (l : ℕ) (hw : 0<W) (κ : Key) :=
  (grid H X e δ l hw).cell κ

theorem cell_iff :
    x ∈ cell H X e δ l hw κ ↔
    x ∈ support H X e δ l ∧ 0=κ.1 ∧
    digit W (m0 e) x.u = κ.2.1.1 ∧ digit W (jBase e) x.j = κ.2.1.2 ∧
    digit W (kBase e δ) x.k = κ.2.2.1 ∧ digit W 1 x.v = κ.2.2.2 := by
  rw [cell,Grid.cell,mem_filter]
  rcases κ with ⟨k,⟨a,b⟩,c,d⟩
  simp only [Grid.key,grid,Prod.mk.injEq,and_assoc]

theorem swap84 (hx : x ∈ cell H X e δ l hw κ) (hy : y ∈ cell H X e δ l hw κ) :
    (⟨x.u,y.j,x.k,x.v⟩ : Four) ∈ cell H X e δ l hw κ := by
  obtain ⟨ha,hb,hc,_,hd,he⟩ := cell_iff.mp hx
  obtain ⟨hm,_,hn,hv,hu,_,hk⟩ := supp_iff.mp ha
  obtain ⟨hf,_,_,hg,_⟩ := cell_iff.mp hy
  obtain ⟨_,hp,_,_,_,hj,_⟩ := supp_iff.mp hf
  exact cell_iff.mpr ⟨supp_iff.mpr ⟨hm,hp,hn,hv,hu,hj,hk⟩,hb,hc,hg,hd,he⟩

theorem independent84 (H X : ℕ) (e : Ax) (δ : Bool) (l : ℕ) (hw : 0<W) (κ : Key) :
    Independent (cell H X e δ l hw κ) := by
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  exact mem_image.mpr ⟨_,swap84 hx hy,rfl⟩

theorem live {z : Two} (hz : z ∈ (cell H X e δ l hw κ).image inn) :
    z.1 ∈ halfK H e δ ∧ z.2 ∈ jAxis H e ∧ (times z).Coprime X := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨_,hp,hn,_,_,hj,hk⟩ := supp_iff.mp (cell_iff.mp hx).1
  exact ⟨(mem_filter.mp hn).1,hp,Nat.coprime_mul_iff_left.mpr ⟨hk,hj⟩⟩

end MX84

