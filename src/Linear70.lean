import Weight70
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

variable {i : Shape} {F : Finset UVJ}
def centerLine (F : Finset UVJ) (i : Shape) (X d c : ℕ) (h : ℤ) :=
  ∑ q ∈ MX69.modSet X d, ((Qs d).val q:ℂ) * ((MX69.B0 F q:ℂ)/(c*q).totient) *
    MX69.lin F q (atom i d X h q)

def strand (i : Shape) (X d n m : ℕ) (h : ℤ) :=
  ∑ q ∈ MX54.block (Qs d).n, MX54.row (Qs d) i.m m n X h q

theorem expand_line (F : Finset UVJ) (i : Shape) (X d c q : ℕ) (h : ℤ) :
    (if q.Coprime X then ((Qs d).val q:ℂ) * ((MX69.B0 F q:ℂ)/(c*q).totient) *
      MX69.lin F q (atom i d X h q) else 0) =
    ∑ t ∈ F, ∑ z ∈ F, linPiece i d X h (pn t) (pn z) c q := by
  by_cases hx : q.Coprime X
  · rw [if_pos hx,MX69.lin,mul_sum]
    apply sum_congr rfl
    intro t _
    rw [MX69.B0,Complex.ofReal_sum,Finset.sum_div,mul_sum,sum_mul]
    apply sum_congr rfl
    intro z _
    unfold linPiece
    split_ifs <;> first | (exfalso;tauto) | (push_cast;ring)
  simp [hx,linPiece]

theorem linear70 (F : Finset UVJ) (i : Shape) (X d : ℕ) (hc : c.Prime) (h : ℤ) :
    centerLine F i X d c h =
      ∑ t ∈ F, ∑ z ∈ F, ((c:ℂ)⁻¹ * strand i X d (pn t) (pn z*X) h +
        (c:ℂ)⁻¹ * ((c-1:ℕ):ℂ)⁻¹ * strand i X d (pn t) (pn z*X*c) h) := by
  rw [centerLine,MX69.modSet,sum_filter]
  simp_rw [expand_line, sum_comm (s:=(Qs d).span) (t:=F)]
  simp_rw [split_weight hc,sum_add_distrib,←mul_sum]
  rfl

def centerSquare (F : Finset UVJ) (i : Shape) (X d c : ℕ) (h : ℤ) :=
  ∑ q ∈ MX69.modSet X d, ((Qs d).val q:ℂ) * ((MX69.B0 F q:ℂ)/(c*q).totient) *
    ((MX69.B0 F q:ℂ)/q.totient) * MX69.unitTrace q (atom i d X h q)

def centralMode (F : Finset UVJ) (i : Shape) (X d c : ℕ) (h : ℤ) :=
  centerSquare F i X d c h - 2*centerLine F i X d c h

theorem finite_sum (F : Finset UVJ) (i : Shape) (X d c : ℕ) (W : Finset ℤ) :
    (∑ q ∈ MX69.modSet X d, ((Qs d).val q:ℂ) *
      middle F c q (fun y => ∑ h ∈ W, atom i d X h q y)) =
      ∑ h ∈ W, centralMode F i X d c h := by
  simp only [centralMode,centerSquare,centerLine,mul_sum,←sum_sub_distrib]
  rw [sum_comm (s:=W)]
  apply sum_congr rfl
  intro q _
  have hl : MX69.lin F q (fun y => ∑ h ∈ W, atom i d X h q y) =
      ∑ h ∈ W, MX69.lin F q (atom i d X h q) := by
    unfold MX69.lin
    rw [sum_comm (s:=W)]
    refine sum_congr rfl fun t ht => ?_
    by_cases he : (pn t).Coprime q <;> simp [he]
  rw [middle,hl,MX69.unitTrace,sum_comm (s:=MX19.units q)]
  simp only [mul_sum (s:=W),←sum_add_distrib]
  apply sum_congr rfl
  intro h _
  unfold MX69.unitTrace
  ring
end MX70
