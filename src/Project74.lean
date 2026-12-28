import Box74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

open MX48 (tile low high Ax)
open MX72 (keep D)
variable {e : Ax} {x : Four} {t : ℕ}

def I (H X t : ℕ) (e : Ax) := (keep H X t e).image inn
def J (H X t : ℕ) (e : Ax) := (keep H X t e).image out
theorem tile_of (hx : x ∈ keep H X t e) : x ∈ tile H e := (mem_filter.mp (mem_filter.mp hx).1).1
theorem support (hx : x ∈ keep H X t e) :
    Labels.lower H < x.prod ∧ x.prod ≤ t := (mem_filter.mp (mem_filter.mp hx).1).2

theorem project (ht : t ≤ H/2) (hx : x ∈ keep H X t e) :
    times (inn x) ∈ MX72.roughs H ∧ times (out x) ∈ MX72.roughs H := by
  have he := tile_of hx
  obtain ⟨⟨u,v⟩,k,j⟩ := tile_mem.mp he
  obtain ⟨ha,hb⟩ := MX72.both_large he
  have hh := (support hx).2.trans (ht.trans (Nat.div_le_self H 2))
  have hp : 0 < x.prod := (Nat.zero_le _).trans_lt (support hx).1
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha.le,(Nat.le_of_dvd hp (dvd_mul_right _ _)).trans hh⟩,
    MX53.rough_prod (mem_filter.mp k).2.2 (mem_filter.mp j).2.2⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hb.le,(Nat.le_of_dvd hp (dvd_mul_left _ _)).trans hh⟩,
    MX53.rough_prod (mem_filter.mp u).2.2 (mem_filter.mp v).2.2⟩⟩

theorem two_cols (ht : t ≤ H/2) (X : ℕ) (e : Ax) :
    admissible H (I H X t e) ∧ admissible H (J H X t e) := by
  constructor
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (project ht hx).1
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact (project ht hx).2

theorem combine {i j : Two} (hi : i ∈ I H X t e) (hj : j ∈ J H X t e)
    (h : Labels.lower H < times i * times j ∧ times i * times j ≤ t) :
    glue j i ∈ keep H X t e := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨tile_mem.mpr
    ⟨(tile_mem.mp (tile_of hy)).1,(tile_mem.mp (tile_of hx)).2⟩,h⟩,
    Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_mul_iff_left.mp (mem_filter.mp hx).2).1,
       (Nat.coprime_mul_iff_left.mp (mem_filter.mp hy).2).2⟩⟩

def stepD (H X t d p : ℕ) (e : Ax) := D H X t (d*p) e - D H X t d e / (p:ℝ)

theorem real_eq (H X t d p : ℕ) (e : Ax) :
    (stepD H X t d p e:ℂ) = rect (I H X t e) (J H X t e) X d p (Labels.lower H) t := by
  have he : (stepD H X t d p e:ℂ) = ∑ x ∈ keep H X t e, row X d p x.prod := by
    simp only [stepD,D,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_div,
      Complex.ofReal_natCast,row,sum_sub_distrib,sum_div]
  rw [he,rect,←sum_product (f:=fun u : Two × Two =>
    observe X d p (Labels.lower H) t (times u.1*times u.2))]
  simp only [observe,←sum_filter]
  symm
  apply sum_bij (fun u _ => glue u.2 u.1)
  · intro u hu
    obtain ⟨hs,h⟩ := mem_filter.mp hu
    exact combine (mem_product.mp hs).1 (mem_product.mp hs).2 h
  · intro u _ v _ h
    exact Prod.ext (congrArg inn h) (congrArg out h)
  · intro x hx
    exact ⟨(inn x,out x),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩,support hx⟩,rfl⟩
  intro u _;rfl

end MX74
