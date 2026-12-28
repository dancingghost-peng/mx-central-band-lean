import Link70
import Trunc70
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

open MX52A Real
variable {i : Shape} {e : MX48.Ax} {u : Bool}

theorem fifo {ι : Type} (S : Finset ι) {f g : ι → ℂ} {K : ℝ}
    (h : ∀ t ∈ S, ‖f t - g t‖ ≤ K) :
    ‖∑ t ∈ S, f t - ∑ t ∈ S, g t‖ ≤ S.card*K := by
  rw [←sum_sub_distrib,←nsmul_eq_mul,←sum_const]
  exact (norm_sum_le _ _).trans (sum_le_sum h)

theorem trim (s : Scene) (q y : ℕ) :
    MX19.partialHigh s.X q y s.M.test (MX49.frequencies s.U) = low s q y := by
  have h₀ (S : Finset ℤ) : S.erase 0 = S.filter (fun h => h ≠ 0) := by
    ext; simp [and_comm]
  simp only [MX19.partialHigh,low,modes,h₀]
  rw [sum_filter]
  apply sum_congr rfl
  intro h _
  by_cases hz : h = 0 <;> simp [hz]

theorem remainder (f : Frame H (box e u) d) (a b : Four) (hx : H ≤ X)
    (hL : 2*(poly H 1200:ℝ) ≤ speed H) (p : Prep H MX52.order) (F : Finset UVJ) :
    let s := board f a b hx hL
    ‖MX69.collect H X d (box e u) F MX69.off - trunc s F‖ ≤
    s.C.card*((mods s).card*(F.card*(F.card*firstLoss H))) := by
  intro s
  apply fifo s.C
  intro c _
  apply fifo (mods s)
  intro q hq
  rw [show s.Q = Qs d from rfl,←mul_sub,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (MX50.shape_le (Qs d) q)).trans
  unfold MX69.off
  apply fifo F
  intro t _
  apply fifo F
  intro z _
  split_ifs
  · rw [←trim]
    exact lowTail f p (show q ∈ MX69.modSet X d from hq) _
  simp only [sub_self,norm_zero]
  unfold firstLoss; positivity

theorem qtop (f : Frame H i d) : (Qs d).n ≤ H := by
  have hp := (Qs d).pos
  have h : ((Qs d).n:ℝ) ≤ (H:ℝ)^((1:ℝ)) := by
    rw [← logb_le_iff_le_rpow f.h (by positivity)]
    exact f.q.2.trans (by unfold MX49.ε; norm_num)
  rw [Real.rpow_one] at h
  exact_mod_cast h

theorem pcard (f : Frame H (box e u) d) (a b : Four) :
    (MX69.legs H X e a b u).card ≤ H := by
  rw [MX69.legs,card_product]
  have ht : (box e u).n.n ≤ H := (Nat.le_mul_of_pos_left _ (box e u).m.pos).trans f.vol
  exact (Nat.mul_le_mul (partSize ..) (coreSize ..)).trans ht

theorem cardC (hl : 0 < L) (hh : 1 ≤ (H:ℝ)) (hL : 2*(L:ℝ) ≤ speed H) :
    (bandPrimes X L).card ≤ H := by
  have h : 2*(L:ℝ) ≤ H := hL.trans (by
    unfold speed
    exact (rpow_le_rpow_of_exponent_le hh (by norm_num : (1/1000000000:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _))
  have hc : (bandPrimes X L).card ≤ 2*L :=
    (card_filter_le ..).trans (by rw [Nat.card_Icc];omega)
  exact hc.trans (by exact_mod_cast h)

theorem tail (f : Frame H (box e u) d) (a b : Four) (hx : H ≤ X)
    (hl₀ : 0 < poly H 1200) (hL : 2*(poly H 1200:ℝ) ≤ speed H) (p : Prep H MX52.order) :
    let F := MX69.legs H X e a b u
    let s := board f a b hx hL
    ‖MX69.collect H X d (box e u) F MX69.off - trunc s F‖ ≤ 1 := by
  intro F s
  have hp := zero_lt_one.trans f.h
  have hl : 0 ≤ firstLoss H := by unfold firstLoss;positivity
  have hc : s.C.card ≤ H := cardC hl₀ f.h.le hL
  have hq : (mods s).card ≤ 5*H := by
    have ht : (mods s).card ≤ 5*s.Q.n :=
      (card_filter_le ..).trans (by rw [MX48.Scale.span,Nat.card_Icc]; have := s.hQ;omega)
    exact ht.trans (Nat.mul_le_mul_left 5 (qtop f))
  have hf : F.card ≤ H := pcard f a b
  apply (remainder f a b hx hL p F).trans
  apply le_trans (b:=(H:ℝ)*((5*(H:ℝ))*(H*(H*firstLoss H))))
  · change (s.C.card:ℝ)*((mods s).card*(F.card*(F.card*firstLoss H))) ≤ _
    have hq' : ((mods s).card:ℝ) ≤ 5*H := by exact_mod_cast hq
    gcongr
  rw [firstLoss,Real.rpow_neg hp.le,show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hh : (4:ℝ) ≤ H := by exact_mod_cast f.big
  have h : (5:ℝ) ≤ (H:ℝ)^36 := (show (5:ℝ) ≤ 4^36 by norm_num).trans (by gcongr)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (H:ℝ)^4)]
end MX70
