import Exit76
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

open MX74 (support tile_of)
def oneCol (x : Four) : Four := ⟨1,1,1,x.v⟩
def threeCol (x : Four) : Four := ⟨x.u,x.j,x.k,1⟩
def joinCol (a b : Four) : Four := ⟨b.u,b.j,b.k,a.v⟩
def m0 (e : Ax) := (low e).v
def n0 (e : Ax) := (low e).k * (low e).j * (low e).u

def center (H : ℕ) (B : ℝ) (e : Ax) : Prop :=
  ∃ σ : Perm, ∀ y ∈ tile H (oriented e σ),
    Central H B y.v ∧ Central H B (y.k*y.j*y.u)
def centralTags (H : ℕ) (B : ℝ) := (MX72.singleTags H B).filter (center H B)
def outside (H : ℕ) (B : ℝ) := (MX72.singleTags H B).filter (fun e => ¬center H B e)
def I (H X t : ℕ) (e : Ax) := (keep H X t e).image oneCol
def J (H X t : ℕ) (e : Ax) := (keep H X t e).image threeCol

theorem prod_eq (x : Four) : x.prod = x.v * (x.k*x.j*x.u) := by
  unfold Four.prod;ring
theorem prod_cols (x : Four) : x.prod = (oneCol x).prod * (threeCol x).prod := by
  simp [oneCol,threeCol,Four.prod];ring
theorem ranges (h : x ∈ tile H e) :
    (m0 e ≤ x.v ∧ x.v < 2*m0 e) ∧
    (n0 e ≤ x.k*x.j*x.u ∧ x.k*x.j*x.u < 8*n0 e) := by
  obtain ⟨⟨a,b⟩,c,f⟩ := tile_mem.mp h
  obtain ⟨au,bu⟩ := mem_Ico.mp (mem_filter.mp a).1
  obtain ⟨ak,bk⟩ := mem_Ico.mp (mem_filter.mp c).1
  obtain ⟨aj,bj⟩ := mem_Ico.mp (mem_filter.mp f).1
  refine ⟨mem_Ico.mp (mem_filter.mp b).1,Nat.mul_le_mul (Nat.mul_le_mul ak aj) au,?_⟩
  exact (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt bk bj) bu).trans_eq
    (by change 2*(low e).k*(2*(low e).j)*(2*(low e).u) = 8*n0 e;unfold n0;ring)

theorem large (h : x ∈ tile H e) : 1 < x.v ∧ 1 < x.k*x.j*x.u := by
  obtain ⟨⟨a,b⟩,_,_⟩ := tile_mem.mp h
  exact ⟨(mem_filter.mp b).2.1,one_lt_mul_of_lt_of_le (MX72.both_large h).1
    (mem_filter.mp a).2.1.le⟩
theorem divisors (h : x ∈ tile H e) : MX48.rough (MX48.cut H) x.v ∧
    MX48.rough (MX48.cut H) (x.k*x.j*x.u) := by
  obtain ⟨⟨a,b⟩,c,f⟩ := tile_mem.mp h
  exact ⟨(mem_filter.mp b).2.2,MX53.rough_prod
    (MX53.rough_prod (mem_filter.mp c).2.2 (mem_filter.mp f).2.2) (mem_filter.mp a).2.2⟩

theorem combine {i j : Four} (hi : i ∈ I H X t e) (hj : j ∈ J H X t e)
    (h : Labels.lower H < i.prod*j.prod ∧ i.prod*j.prod ≤ t) :
    joinCol i j ∈ keep H X t e := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  obtain ⟨⟨_,v⟩,_⟩ := tile_mem.mp (tile_of hx)
  obtain ⟨⟨u,_⟩,k,j⟩ := tile_mem.mp (tile_of hy)
  have he : (joinCol (oneCol x) (threeCol y)).prod = (oneCol x).prod*(threeCol y).prod :=
    prod_cols (joinCol (oneCol x) (threeCol y))
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨tile_mem.mpr ⟨⟨u,v⟩,k,j⟩,by rw [he];exact h⟩,?_⟩
  have ha := (mem_filter.mp hx).2
  have hb := (mem_filter.mp hy).2
  rw [prod_cols] at ha hb
  rw [he]
  exact Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_iff_left.mp ha).1,
    (Nat.coprime_mul_iff_left.mp hb).2⟩

theorem cols_sum (f : ℕ → ℂ) (H X t : ℕ) (e : Ax) :
    (∑ x ∈ keep H X t e, f x.prod) =
    ∑ i ∈ I H X t e, ∑ j ∈ J H X t e,
      if Labels.lower H < i.prod*j.prod ∧ i.prod*j.prod ≤ t then f (i.prod*j.prod) else 0 := by
  rw [←sum_product (f:=fun u : Four × Four => if Labels.lower H < u.1.prod*u.2.prod ∧
    u.1.prod*u.2.prod ≤ t then f (u.1.prod*u.2.prod) else 0),←sum_filter]
  symm
  apply sum_bij (fun u _ => joinCol u.1 u.2)
  · intro u hu
    obtain ⟨hs,h⟩ := mem_filter.mp hu
    exact combine (mem_product.mp hs).1 (mem_product.mp hs).2 h
  · intro c hc b hb he
    have inv (z : Four × Four) (hz : z ∈ I H X t e ×ˢ J H X t e) :
        (oneCol (joinCol z.1 z.2),threeCol (joinCol z.1 z.2)) = z := by
      rcases z with ⟨i,j⟩
      obtain ⟨hi,hj⟩ := mem_product.mp hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hi
      obtain ⟨y,_,rfl⟩ := mem_image.mp hj
      rfl
    exact (inv c (mem_filter.mp hc).1).symm.trans
      ((congrArg (fun z => (oneCol z,threeCol z)) he).trans (inv b (mem_filter.mp hb).1))
  · intro x hx
    exact ⟨(oneCol x,threeCol x),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩,by
        simpa only [prod_cols x] using support hx⟩,rfl⟩
  intro u hu
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hu).1
  rcases u with ⟨i,j⟩
  obtain ⟨x,_,hi⟩ := mem_image.mp hi
  obtain ⟨y,_,hj⟩ := mem_image.mp hj
  change oneCol x = i at hi
  change threeCol y = j at hj
  subst i j
  exact congrArg f (prod_cols (joinCol (oneCol x) (threeCol y))).symm

end MX77
