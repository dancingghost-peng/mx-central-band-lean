import Pivot70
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

def modes (s : Scene) := (MX49.frequencies s.U).erase 0
def low (s : Scene) (q y : ℕ) :=
  ∑ h ∈ modes s, MX19.freqTerm s.M.test q (MX19.root s.X q y) h
def trunc (s : Scene) (F : Finset UVJ) :=
  ∑ c ∈ s.C, ∑ q ∈ mods s, (s.Q.val q:ℂ)*MX69.off F c q (low s q)

theorem unfold_low (s : Scene) (F : Finset UVJ) (c q : ℕ) :
    (s.Q.val q:ℂ)*MX69.off F c q (low s q) =
      ∑ t ∈ F, ∑ z ∈ F, ∑ h ∈ modes s,
        if Gate (pn t) (pk z.1) z.2 c q then wave s q (pn t) h else 0 := by
  simp only [MX69.off,mul_sum]
  refine sum_congr rfl fun t _ => sum_congr rfl fun z _ => ?_
  by_cases g : Gate (pn t) (pk z.1) z.2 c q
  · rw [if_pos (show (pn t).Coprime q ∧ pn z ≠ pn t ∧ pn z%(c*q)=pn t%(c*q) from g)]
    simp only [if_pos g,wave,low,mul_sum]
  · rw [if_neg (show ¬((pn t).Coprime q ∧ pn z ≠ pn t ∧ pn z%(c*q)=pn t%(c*q)) from g)]
    simp [g]

theorem reorder (P : Finset UV)
    (a : ∀ c ∈ s.C, ∀ t ∈ P ×ˢ s.S, ∀ p ∈ P, ∀ j ∈ s.S,
           Context s (pn t) (pk p) j c) :
    trunc s (P ×ˢ s.S) = factor s * MX66G.raw s P := by
  rw [trunc]
  simp_rw [unfold_low,sum_comm (s:=mods s) (t:=P ×ˢ s.S)]
  simp_rw [sum_comm (s:=mods s) (t:=modes s)]
  simp_rw [sum_comm (s:=s.C) (t:=P ×ˢ s.S)]
  conv_lhs =>
    rw [sum_comm]
    rw [sum_product]
  have legs : s.legs = s.S ×ˢ s.C ×ˢ modes s := rfl
  rw [MX66G.raw,source,sum_product]
  simp only [value,Scene.amplitude,legs,
    sum_product (s:=s.S),sum_product (s:=s.C),sum_product (s:=P ×ˢ s.S),mul_sum]
  simp_rw [sum_comm (s:=rt s) (t:=s.S),sum_comm (s:=rt s) (t:=s.C),
    sum_comm (s:=rt s) (t:=modes s)]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm (s:=s.S)]
  refine sum_congr rfl fun t ht => sum_congr rfl fun j hj =>
    sum_congr rfl fun c hc => sum_congr rfl fun h _ => ?_
  rw [← mul_sum]
  exact pivot (a c hc t ht p hp j hj) h
end MX70
