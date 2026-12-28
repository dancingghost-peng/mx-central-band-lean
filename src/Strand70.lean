import Smooth70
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

open Real MX49 MX52 MX54
open MX19.Estimate.Spec
variable {i : Shape} {h : ℤ} {m : ℕ}
theorem strand70 (w : Weil42) :
    ∀ᶠ H : ℕ in atTop, ∀ {i : Shape} {d X n m : ℕ} {h : ℤ}, MX66G.Frame H i d →
    FloorOK H i → X < 2*H → i.n.n ≤ n → n ≤ 4*i.n.n →
    MX48.rough (MX48.cut H) n → n.Coprime X → 0 < m → m ≤ H^8 →
    h ∈ shortModes H i d →
    ‖strand i X d n m h‖ ≤
      (i.m.n:ℝ)/(Qs d).n^2 * (MX50.T H^5 * √n) := by
  have hic : ∀ᶠ H in atTop, Can H := interpolation
  filter_upwards [hic,MX53.room53,MX50.divs,regular,MX52.tight_eventually,
    grow (by norm_num : (501/1000:ℝ) < 53/100) 6 0] with H hi a dv hr ht hg
  intro i d X n m h f hf hx hn hu hnr hc hm hm' hh
  obtain ⟨hne,he⟩ := mem_erase.mp hh
  have := mem_Icc.mp he
  have hh' : h.natAbs ≤ freq H i d := by omega
  have hp := (Qs d).pos
  have hq : ((Qs d).n:ℝ) ≤ (H:ℝ)^(501/1000:ℝ) := by
    rw [← logb_le_iff_le_rpow f.h (by positivity)]
    exact f.q.2.trans (by unfold MX49.ε;norm_num)
  rw [pow_zero,mul_one] at hg
  have h₀ : 6*(Qs d).n ≤ n := by
    exact_mod_cast (le_trans (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 6))
      (hg.trans ((sandwich f).2.trans (Nat.cast_le.mpr hn))))
  have hs : 5*(Qs d).n < n := by omega
  have hn' := hu.trans (Nat.mul_le_mul_left 4 ((Nat.le_mul_of_pos_left _ i.m.pos).trans f.vol))
  have hn8 : n ≤ H^8 := by
    apply hn'.trans
    rw [pow_succ]
    exact Nat.mul_le_mul_right H ((show 4 ≤ 4^7 by decide).trans (Nat.pow_le_pow_left f.big _))
  have z : n.Coprime (-h*(X:ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    exact Nat.coprime_mul_iff_right.mpr ⟨short_cp (by omega) hnr (by omega)
      (hh'.trans f.first_info.2.2.2.1),hc⟩
  have hl : (1+log ↑(5*(Qs d).n))^2 ≤ MX50.T H :=
    (log_room a (show 5*(Qs d).n ≤ 25*H by omega)).trans
      ((pow_le_pow_right₀ a.oneL (by decide : 4 ≤ 400)).trans a.drift)
  have hb := weighted w (hi _ _ hp hs (by omega)) hs hp z (dv _ hn8) hm (dv _ hm') hl
    (jet70 f hf ht hr hx hn hh')
  have hq₀ := f.location.1
  have e (q : ℕ) (h : q ∈ block (Qs d).n) : 1 < q ∧ q < n := by
    obtain ⟨ha,hb⟩ := mem_Icc.mp h
    omega
  have hs' (q : ℕ) (hq' : q ∈ block (Qs d).n) :=
    row_identity (Qs d) i.m hq₀ (e q hq').1 (e q hq').2 m X h
  rw [strand,sum_congr rfl hs',←mul_sum,norm_mul,norm_div,norm_pow,
    Complex.norm_natCast,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hb (by positivity)
end MX70
