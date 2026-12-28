import Size60
import Row60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

theorem T_one {H : ℕ} (h : 0 < H) : 1 ≤ T H := by
  have : 1 ≤ (H:ℝ) := by exact_mod_cast h
  exact one_le_rpow this (by unfold eps; norm_num)

theorem fees {H : ℕ} (h : 0 < H) :
    speed H ≤ window H ∧ 1 ≤ window H ∧ window H ^211 ≤ T H := by
  have hh : 1 ≤ (H:ℝ) := by exact_mod_cast h
  have hp := zero_lt_one.trans_le hh
  unfold speed window T eps
  rw [←Real.rpow_mul_natCast hp.le]
  exact ⟨rpow_le_rpow_of_exponent_le hh (by norm_num),one_le_rpow hh (by norm_num),
    rpow_le_rpow_of_exponent_le hh (by norm_num)⟩

structure Lengths (H : ℕ) (Q K f z : ℝ) (s : Lane) : Prop where
  hu : 1 ≤ s.U
  hB : (s.B:ℝ) ≤ T H
  hY : s.Y ≤ T H*Q
  hK : (s.K.n:ℝ) ≤ Q
  hP : s.C*s.g ≤ T H*K*((H:ℝ)^z)^2
  hbase : (H:ℝ)^z ≤ s.J₁
  hleft : (s.g:ℝ) ≤ T H*(H:ℝ)^z
  hright : (s.U:ℝ)^2 ≤ T H*(H:ℝ)^z
  hbox : s.Z ≤ T H*(s.U*(H:ℝ)^z/s.g)
  hZ : 1+s.Z/s.P ≤ T H
  hA : (s.A:ℝ) ≤ T H*H
  hcY : s.C*s.B*s.Y ≤ (T H)^3*H*(s.U*(H:ℝ)^z/s.g)
  small : 3*(s.U:ℝ) ≤ T H*(H:ℝ)^f
  span : 5*(s.K.n:ℝ) ≤ (H:ℝ)^4

namespace Lane
variable (s : Lane) {H : ℕ} {Q K f z : ℝ}
def block (a : Physical H s) (r : Spectra H s) (n : Bool) (i : Dy (s.cut H))
    {w : Finset ℕ} (hw : w ⊆ s.mask) : Block H eps where
  r := s.box r a.big n i hw
  neg := n
  p := s.p
  Y := s.Y
  σ := s.σ
  u := s.u
  L := window H
  low := (fees a.big).2.1
  pos := s.posY
  freq := by
    change s.Y*MX60.base i/s.C ≤ _
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (top_base (s.cut_pos a.big) i) s.posY.le) s.posC.le).trans a.width
  jet := by
    intro x hx
    have v := a.jet x hx
    have h := (fees a.big).1
    exact ⟨(fees a.big).2.1,v.ha,v.hb,v.hd,v.hw,v.hu.trans h,v.hv.trans h,v.hs.trans h,v.ht.trans h⟩

theorem bounds (a : Physical H s) (r : Spectra H s) (d : Lengths H Q K f z s)
    (hq : 0 < Q) (hk : 0 < K) (n : Bool) (i : Dy (s.cut H))
    {w : Finset ℕ} (hw : w ⊆ s.mask) :
    Bounds (s.block a r n i hw) (T H) ((H:ℝ)^z) K Q s.g := by
  have hh := a.big
  refine ⟨T_one hh,by positivity,hk,hq,by exact_mod_cast s.hg,
    (fees hh).2.2,d.hB,d.hZ,d.hY,?_,d.hP,by exact_mod_cast d.hu,?_,?_,
    d.hleft,d.hright,d.hbox,d.hA,d.hcY⟩
  · have h : s.P ≤ s.levelN w := Nat.le_of_dvd (s.level hw).hn
      ((s.level hw).base.trans (dvd_mul_left ..))
    change s.C/(s.levelN w:ℝ) ≤ Q
    have hp : 0 < (s.levelN w:ℝ) := by exact_mod_cast (s.level hw).hn
    rw [C,div_le_iff₀ hp]
    gcongr
    exact d.hK
  · change (⌈s.Z⌉₊:ℝ) ≤ 4*s.Z
    have hz : 1/2 ≤ s.Z := base_half _
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ s.Z)]
  · have he := d.hbase
    rw [s.j₁,Nat.cast_mul] at he
    exact he
end Lane

end MX60
