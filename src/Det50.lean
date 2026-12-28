import Zero50
open Finset Filter
noncomputable section
namespace MX50
open MX MX18 MX19 MX19.Estimate MX48 MX49
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open Real
variable {H i X d R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}


def T (H : ℕ) := (H:ℝ)^(1/10000:ℝ)
def Divs (H : ℕ) := ∀ n : ℕ, n ≤ H^8 → (n.divisors.card:ℝ) ≤ T H
theorem divs : ∀ᶠ H in atTop, Divs H := small_divisors (by norm_num : (0:ℝ)<1/10000) 8
theorem discriminant (f : Frame H i d) (h : j ≠ v) (a : Axes H i X j) (b : Axes H i X v)
    {x : ℤ × ℤ} (hx : x ∈ plane (firstCut H i d)) : 0 < (Δ j v x).natAbs := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := in_plane hx
  have hl := f.first_info.2.2.2.1
  have ha := short_cp a.big a.rough h₁ (h₂.trans hl)
  have hb := short_cp b.big b.rough h₃ (h₄.trans hl)
  by_contra! ht
  have hz : x.1*v = x.2*j := sub_eq_zero.mp (show Δ j v x = 0 by omega)
  have he := congrArg Int.natAbs hz
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at he
  apply h
  exact Nat.dvd_antisymm (ha.dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left j x.2.natAbs))
    (hb.dvd_of_dvd_mul_left (he ▸ dvd_mul_left v x.1.natAbs))
theorem Jle (f : Frame H i d) : J H i ≤ H := by
  have := f.jp
  have hh := f.h
  have hp := zero_lt_one.trans hh
  exact_mod_cast (logb_le_logb hh (by positivity : (0:ℝ)<J H i) hp).mp
    (by rw [logb_self_eq_one hh]; linarith [f.Jh,(lengths f.box).1])
theorem sign_card (f : Frame H i d) (hs : Divs H) (hX : X < 2*H)
    (a : Axes H i X j) (b : Axes H i X v) {x : ℤ × ℤ} (hx : x ∈ plane (firstCut H i d)) :
    ((sign X j v x).natAbs.divisors.card:ℝ) ≤ T H := by
  have hu : firstCut H i d ≤ H := by have := f.first_info.2.2.2.2; have := Jle f; omega
  have hj : j ≤ 2*H := a.span.2.2.le.trans (Nat.mul_le_mul_left _ (Jle f))
  have hv : v ≤ 2*H := b.span.2.2.le.trans (Nat.mul_le_mul_left _ (Jle f))
  obtain ⟨_,hl,_,hl'⟩ := in_plane hx
  apply hs
  simp only [sign,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
  have h := Int.natAbs_sub_le (x.1*v) (x.2*j)
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at h
  exact (Nat.mul_le_mul hX.le (h.trans (Nat.add_le_add (Nat.mul_le_mul (hl.trans hu) hv)
    (Nat.mul_le_mul (hl'.trans hu) hj)))).trans (calc
      _ = 8*H^3 := by ring
      _ ≤ H^5*H^3 := by gcongr; exact (show 8 ≤ 4^5 by decide).trans (Nat.pow_le_pow_left f.big _)
      _ = _ := by ring)
theorem sharp (a : Pair H i X R U j v r) (hd : 4 ≤ (Qs d).n)
    {x : ℤ × ℤ} (hm : x ∈ plane U) :
    ∑ k ∈ ks H i r, ‖item H i X d j v r x k‖ ≤
      5000*(Qs d).n*(sign X j v x).natAbs.divisors.card / ((j*v:ℕ):ℝ) := by
  have hp : 1 < j*v := one_lt_mul_of_lt_of_le a.left.big a.right.big.le
  have hc : (j*v).Coprime (sign X j v x).natAbs := by
    simp only [sign,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    exact (a.left.cop.mul_left a.right.cop).mul_right (a.primitive hm)
  refine col_sharp x hd (by omega) ?_ hc
  by_contra! hh
  rw [Nat.eq_zero_of_le_zero hh,Nat.coprime_zero_right] at hc
  omega

end MX50
