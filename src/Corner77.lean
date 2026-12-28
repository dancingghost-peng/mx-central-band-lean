import Split77
import Small77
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

open MX74 (floorSide tile_of support)
theorem cols (ht : t ≤ H/2) (X : ℕ) (e : Ax) :
    admissible H (I H X t e) ∧ admissible H (J H X t e) := by
  have step (x : Four) (hx : x ∈ keep H X t e) :
      (oneCol x).prod ∈ MX72.roughs H ∧ (threeCol x).prod ∈ MX72.roughs H := by
    obtain ⟨ha,hb⟩ := large (tile_of hx)
    obtain ⟨ra,rb⟩ := divisors (tile_of hx)
    have he := (support hx).2.trans (ht.trans (Nat.div_le_self H 2))
    have hp := (Nat.zero_le _).trans_lt (support hx).1
    rw [prod_eq] at he hp
    simp only [oneCol,threeCol,Four.prod,one_mul,mul_one]
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.le,(Nat.le_of_dvd hp (dvd_mul_right _ _)).trans he⟩,ra⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hb.le,(Nat.le_of_dvd hp (dvd_mul_left _ _)).trans he⟩,rb⟩⟩
  constructor
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (step x hx).1
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact (step x hx).2

theorem sides (H X t : ℕ) (e : Ax) :
    (I H X t e).image Four.prod ⊆ Icc (m0 e) (2*m0 e) ∧
    (J H X t e).image Four.prod ⊆ Icc 1 (8*n0 e) := by
  constructor
  · intro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    simp only [oneCol,Four.prod,one_mul]
    have h := (ranges (tile_of hx)).1
    exact mem_Icc.mpr ⟨h.1,h.2.le⟩
  intro m hm
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  simp only [threeCol,Four.prod,mul_one]
  exact mem_Icc.mpr ⟨(large (tile_of hx)).2.le,(ranges (tile_of hx)).2.2.le⟩

structure Fit (H : ℕ) (B : ℝ) (e : Ax) : Prop where
  big : 2 ≤ m0 e
  pos : 0 < n0 e
  area : m0 e*n0 e ≤ H/2
  side1 : floorSide H B ≤ m0 e
  side2 : floorSide H B ≤ (↑(4*n0 e:ℕ):ℝ)

theorem fits (he : e ∈ centralTags H B) (ht : t ≤ H/2) (hx : x ∈ keep H X t e) :
    ∃ σ : Perm, Fit H B (oriented e σ) := by
  obtain ⟨σ,hσ⟩ := (mem_filter.mp he).2
  let f := oriented e σ
  let y := MX48.undo σ.symm x
  have h0 : y ∈ tile H f := (mem_filter.mp (MX71.reindex σ (mem_filter.mp hx).1)).1
  obtain ⟨h₁,h₂⟩ := hσ _ h0
  obtain ⟨ha,hb⟩ := large h0
  obtain ⟨⟨a,b⟩,c,d⟩ := ranges h0
  refine ⟨σ,show Fit H B f from ⟨?_,?_,?_,?_,?_⟩⟩
  · omega
  · omega
  · apply (Nat.mul_le_mul a c).trans
    rw [←prod_eq,show y.prod = x.prod from MX48.preserve ..]
    exact (support hx).2.trans ht
  · exact MX74.min_side h₁ (by omega) (by omega : y.v < 4*m0 f)
  · exact MX74.min_side h₂ (by omega) (by omega : y.k*y.j*y.u < 4*(4*n0 f))

end MX77
