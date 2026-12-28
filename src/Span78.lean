import Change78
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

open MX77 (threeCol prod_eq ranges large)
open MX74 (tile_of support)
def first (H : ℕ) (e : Ax) (b : Four) := max (m0 e - 1) (Labels.lower H / b.prod)
def last (t : ℕ) (e : Ax) (b : Four) := min (2*m0 e - 1) (t / b.prod)
def interval (H t : ℕ) (e : Ax) (b : Four) := Ioc (first H e b) (last t e b)
def put (b : Four) (v : ℕ) : Four := ⟨b.u,b.j,b.k,v⟩

theorem proj_eq (x : Four) : (threeCol x).prod*x.v = x.prod := by
  simp [threeCol,Four.prod];ring

theorem bpos (hb : b ∈ J H X t e) : 0 < b.prod := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  have hh := (large (tile_of hx)).2
  simpa only [threeCol,Four.prod,mul_one] using (zero_lt_one.trans hh)

theorem mpos (hb : b ∈ J H X t e) : 1 < m0 e := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  have hv := (large (tile_of hx)).1
  have hl := (ranges (tile_of hx)).1
  have hh : m0 e ≠ 1 := by
    intro hm
    have hs := (mem_filter.mp (tile_mem.mp (tile_of hx)).1.2).1
    have : x.v < 2*m0 e := (mem_Ico.mp hs).2
    omega
  omega

theorem span (hb : b ∈ J H X t e) :
    v ∈ interval H t e b ↔
    v ∈ Ico (m0 e) (2*m0 e) ∧ Labels.lower H < b.prod*v ∧ b.prod*v ≤ t := by
  have hp := bpos hb
  have hm := mpos hb
  rw [interval,mem_Ioc,first,last,max_lt_iff,le_min_iff,mem_Ico,
    Nat.div_lt_iff_lt_mul hp,Nat.le_div_iff_mul_le hp,mul_comm v b.prod]
  omega

theorem safe (ht : t<X) (H : ℕ) (e : Ax) : Safe (J H X t e) X (first H e) (last t e) := by
  intro b hb v hv
  obtain ⟨_,ha,hb'⟩ := (span hb).mp hv
  exact mem_Ico.mpr ⟨by omega,by omega⟩

theorem row_iff (hb : b ∈ J H X t e) :
    put b v ∈ keep H X t e ↔ v ∈ interval H t e b ∧ rough (cut H) v ∧ v.Coprime X := by
  rw [span hb]
  have hm := mpos hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  have hw : (put (threeCol x) v).prod = (threeCol x).prod*v := by
    simp [put,threeCol,Four.prod];ring
  have hc := (mem_filter.mp hx).2
  rw [←proj_eq] at hc
  have he := (Nat.coprime_mul_iff_left.mp hc).1
  constructor
  · intro h
    obtain ⟨hs,hg⟩ := mem_filter.mp h
    obtain ⟨hh,ha⟩ := mem_filter.mp hs
    rw [hw,Nat.coprime_mul_iff_left] at hg
    rw [hw] at ha
    obtain ⟨hi,_,hr⟩ := mem_filter.mp (tile_mem.mp hh).1.2
    exact ⟨⟨hi,ha⟩,hr,hg.2⟩
  rintro ⟨⟨hi,ha⟩,hr,hg⟩
  obtain ⟨⟨a,_⟩,k,j⟩ := tile_mem.mp (tile_of hx)
  have hv := mem_Ico.mp hi
  apply mem_filter.mpr
  rw [hw,Nat.coprime_mul_iff_left]
  refine ⟨mem_filter.mpr ⟨tile_mem.mpr ⟨⟨a,mem_filter.mpr ⟨hi,?_,hr⟩⟩,k,j⟩,?_⟩,he,hg⟩
  · exact hm.trans_le hv.1
  rwa [hw]
end MX78
