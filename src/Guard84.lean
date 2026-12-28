import Geom84

open Finset Filter
noncomputable section
namespace MX84
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v l : ℕ} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

variable {Q : Finset ℕ} {hq : ∀ q ∈ Q,1 < q} {R : ℕ}
theorem bounds84 {z : Two} (hz : z ∈ (cell H X i.1 i.2 l hw κ).image inn) :
    times z ≤ 4*(ns i.1 i.2).n ∧ rough (MX48.cut H) z.1 := by
  obtain ⟨hn,hp,_⟩ := live hz
  have hk := (MX83.half_inside _ hn).2
  have hj : z.2 < 2*MX83.jBase i.1 := (mem_Ico.mp (mem_filter.mp hp).1).2
  refine ⟨?_,(MX83.k_limits (mem_filter.mp hn).1).2.2.2⟩
  exact (Nat.mul_le_mul hk.le hj.le).trans (by simp only [ns]; exact le_of_eq (by ring))

theorem rec84 {x : Rec} (hx : x ∈ records (cover H X i.1 i.2 l hw κ hq d) R) :
    ((R:ℤ) < x.r ∨ x.r < -(R:ℤ)) ∧ x.r.natAbs * (Qs d).n ≤ 8*(ns i.1 i.2).n ∧
      (0 < x.k ∧ rough (MX48.cut H) x.k) := by
  obtain ⟨hm,hf⟩ := mem_filter.mp hx
  obtain ⟨hq',hy⟩ := mem_sigma.mp hm
  have hl : ((Qs d).n+1)/2 ≤ x.1 := (mem_Icc.mp (mem_erase.mp hq').2).1
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_sigma.mp hy).2
  have h₁ : x.n ≤ 4*(ns i.1 i.2).n := (bounds84 (i:=i) (mem_filter.mp ha).1).1
  have h₂ : x.k*x.j ≤ 4*(ns i.1 i.2).n := (bounds84 (i:=i) (mem_filter.mp hb).1).1
  have he := (constraints hx).1
  rw [← Nat.cast_mul] at he
  have hu : (x.r*(x.1:ℤ)).natAbs ≤ 4*(ns i.1 i.2).n := by omega
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hu
  refine ⟨?_,?_,⟨(MX83.k_limits (mem_filter.mp (live (mem_filter.mp hb).1).1).1).1,(bounds84 (i:=i) (mem_filter.mp hb).1).2⟩⟩
  · by_contra! hr
    have h₃ := mul_le_mul_of_nonneg_right hr.1 (Int.natCast_nonneg x.1)
    have h₄ := mul_le_mul_of_nonneg_right hr.2 (Int.natCast_nonneg x.1)
    rw [neg_mul] at h₄
    rw [mul_comm (R:ℤ),← Nat.cast_mul] at h₃ h₄
    exact hf (show x.n ≤ x.k*x.j+x.1*R ∧ x.k*x.j ≤ x.n+x.1*R from by omega)
  · have h₃ := Nat.mul_le_mul_left x.r.natAbs (show (Qs d).n ≤ 2*x.1 by omega)
    rw [mul_left_comm] at h₃
    omega


theorem narrow84 (f : Geom84 H i d) : 8*(ns i.1 i.2).n ≤ ⌊MX48.cut H⌋₊*(Qs d).n := by
  have hh := f.h
  have hj := f.jp
  have hk := (ks i.1 i.2).pos
  have hq := (Qs d).pos
  have hq₀ := f.data.q.1
  have hg := (MXB72.lengths f.box).2.2.1
  have hs : 2*8*((ns i.1 i.2).n:ℝ)/(Qs d).n ≤ MX48.cut H := by
    rw [show (ns i.1 i.2).n = (ks i.1 i.2).n * MX83.jBase i.1 from rfl,Nat.cast_mul,MX48.cut,
      ← logb_le_iff_le_rpow hh (by positivity),logb_div (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity)]
    have ht : logb H (2*8) ≤ 4*ε := by
      rw [show (2:ℝ)*8=2^4 by norm_num,logb_pow];push_cast;linarith [f.tiny]
    rw [logb_mul (by norm_num) (by norm_num)] at ht
    have : logb H (ks i.1 i.2).n ≤ f.b+ε := f.data.Kh
    have := f.data.Jh
    unfold ε at *
    linarith
  have hcut : 1 ≤ MX48.cut H := one_le_rpow hh.le (by norm_num)
  have hu : MX48.cut H ≤ 2*(⌊MX48.cut H⌋₊:ℝ) := by
    have : (1:ℝ) ≤ ⌊MX48.cut H⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).mpr hcut
    linarith [Nat.lt_floor_add_one (MX48.cut H)]
  rw [div_le_iff₀ (by positivity)] at hs
  exact_mod_cast (show 8*((ns i.1 i.2).n:ℝ) ≤ (⌊MX48.cut H⌋₊:ℝ)*(Qs d).n by
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (Qs d).n)])

end MX84

