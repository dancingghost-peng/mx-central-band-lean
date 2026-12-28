import Rough48
import Window48
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H W X i d R : ℕ} {hw : 0 < W} {κ : Key} {Q : Finset ℕ} {hq : ∀ q ∈ Q, 1 < q}

theorem inn_info {a : Two} (ha : a ∈ (cell H i hw X κ).image inn) :
    (1 < a.1 ∧ rough (MX48.cut H) a.1) ∧ (1 < a.2 ∧ rough (MX48.cut H) a.2) ∧
    Inside (sizes H i).j a.2 ∧ times a ≤ 4*(N H i).n := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  have ht := tile_mem.mp ((lab H i).tag_mem (mem_filter.mp (mem_filter.mp hx).1).1).2
  obtain ⟨_,b,c,_⟩ := axes_span hx
  exact ⟨(mem_filter.mp ht.2.1).2,(mem_filter.mp ht.2.2).2,b,(product_span c b).2⟩

theorem short_cp {x y : ℕ} (hx : 1 < x) (h : rough (MX48.cut H) x)
    (hy : 0 < y) (hlim : y ≤ ⌊MX48.cut H⌋₊) : x.Coprime y := by
  apply Nat.coprime_of_dvd
  intro p hp ha hb
  have he := h p (Nat.mem_primeFactors.mpr ⟨hp,ha,by omega⟩)
  exact he.not_ge ((Nat.floor_le (by unfold MX48.cut; positivity : 0 ≤ MX48.cut H)) |>.trans'
    (by exact_mod_cast (Nat.le_of_dvd hy hb).trans hlim))

def narrow (H i d : ℕ) := 8*(N H i).n ≤ ⌊MX48.cut H⌋₊ * (Qs d).n
theorem rec_info {x : Rec} (hx : x ∈ records (cover H i hw X κ hq d) R) :
    ((R:ℤ) < x.r ∨ x.r < -(R:ℤ)) ∧ x.r.natAbs * (Qs d).n ≤ 8*(N H i).n ∧
      (1 < x.k ∧ rough (MX48.cut H) x.k) := by
  obtain ⟨hm,hf⟩ := mem_filter.mp hx
  obtain ⟨hq',hy⟩ := mem_sigma.mp hm
  have hl : ((Qs d).n+1)/2 ≤ x.1 := (mem_Icc.mp (mem_erase.mp hq').2).1
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_sigma.mp hy).2
  have h₁ : x.n ≤ 4*(N H i).n := (inn_info (mem_filter.mp ha).1).2.2.2
  have h₂ : x.k*x.j ≤ 4*(N H i).n := (inn_info (mem_filter.mp hb).1).2.2.2
  have he := (constraints hx).1
  rw [← Nat.cast_mul] at he
  have hu : (x.r*(x.1:ℤ)).natAbs ≤ 4*(N H i).n := by omega
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hu
  refine ⟨?_,?_,(inn_info (mem_filter.mp hb).1).1⟩
  · by_contra! hr
    have h₃ := mul_le_mul_of_nonneg_right hr.1 (Int.natCast_nonneg x.1)
    have h₄ := mul_le_mul_of_nonneg_right hr.2 (Int.natCast_nonneg x.1)
    rw [neg_mul] at h₄
    rw [mul_comm (R:ℤ),← Nat.cast_mul] at h₃ h₄
    exact hf (show x.n ≤ x.k*x.j+x.1*R ∧ x.k*x.j ≤ x.n+x.1*R from by omega)
  · have h₃ := Nat.mul_le_mul_left x.r.natAbs (show (Qs d).n ≤ 2*x.1 by omega)
    rw [mul_left_comm] at h₃
    omega

theorem rs_info (hn : narrow H i d)
    {r : ℤ} (hr : r ∈ (records (cover H i hw X κ hq d) R).image Rec.r) :
    ((R:ℤ)<r ∨ r < -(R:ℤ)) ∧ r.natAbs ≤ ⌊MX48.cut H⌋₊ := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  exact ⟨(rec_info hx).1, Nat.le_of_mul_le_mul_right ((rec_info hx).2.1.trans hn) (Qs d).pos⟩

def guarded (H i : ℕ) (hw : 0 < W) (X : ℕ) (κ : Key) (hq : ∀ q ∈ Q, 1 < q)
    (d R : ℕ) (hn : narrow H i d) : Window (cover H i hw X κ hq d) R :=
  {outer R with
    W := fun t => (N H i).val t.2.1 * (if t.2.2.Coprime t.1.natAbs then (K H i).val t.2.2 else 0)
    pos := by
      intro t _
      apply mul_nonneg (ContDiffBump.nonneg _)
      split
      · exact ContDiffBump.nonneg _
      · exact le_rfl
    major := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      have hr := rs_info (r:=x.r) (hw:=hw) (X:=X) (κ:=κ) (hq:=hq) (R:=R) hn (mem_image_of_mem _ hx)
      have hk := (rec_info hx).2.2
      have hc := short_cp hk.1 hk.2 (show 0 < x.r.natAbs by omega) hr.2
      change 1 ≤ (N H i).val x.n * (if x.k.Coprime x.r.natAbs then (K H i).val x.k else 0)
      rw [if_pos hc]
      exact (outer (h:=cover H i hw X κ hq d) R).major _ (mem_image_of_mem _ hx)}
end MX49
