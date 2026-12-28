import Cover77
import Ends77
import Return77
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

open MX76 (Scales cubeless expense residual base decompose choose76 total framed from_box guard
  band_box quota environs price_quota totalU actual_u)
theorem central77 (wei : Weil42) (ls : MX54.LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t l u Y w y W k Z r z : ℕ} {B : ℝ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → t ≤ H/2 → Scales H l u Y w y W k Z r z B →
    Q ⊆ Icc l u → (∀ q∈Q,X.Coprime q) →(∀ q∈Q,cubeless q)→ (∀ q∈Q,logScale H/4 ≤ log q) →
    absolute H X t B Q ≤ expense H X l u Y w y W k r z B := by
  filter_upwards [MX53.room53, original75 wei ls sw, alpha75 wei ls sw,
    restored ls sw] with H h ho ha hb
  intro X t l u Y w y W k Z r z B Q hx hu ht s hq hc hd hg
  let S := base Y Z Q
  have hs : S ⊆ Q := filter_subset _ _
  have hf (q:ℕ) (g:q∈S) : residual Y Z q := (mem_filter.mp g).2
  have he : absolute H X t B Q = absolute H X t B S +
      absolute H X t B (Q.filter fun q=> ¬ residual Y Z q) :=
    (sum_filter_add_sum_filter_not Q (residual Y Z)
      (fun q => |MX72.signed H X t q (centralTags H B)|)).symm
  rw [he,expense]
  apply add_le_add _ (ho hx hu ht s.lp s.orig (decompose hq hc))
  have hy := s.Yw.trans s.wy
  have hw := s.wy.trans (s.yW.trans s.WZ)
  have hz := (s.Yp.trans_le (s.Yw.trans hw))
  have hh:=h.big
  have hr : u≤(Z+1)^r := s.orig.len.trans ((show H ≤ 2*H by omega).trans s.cap)
  apply (raw_rows (by omega : t<X) H B S).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add _ (all_tax h ht s.Yp (by omega : 0<Z) hr (hs.trans hq) hf
    (fun q hq' => hd q (hs hq')) (fun q hq' => hg q (hs hq')) s.zp s.zlog s.zH s.lp s.orig.len X B)
  apply (cover h hx hu ht s.lp (by have:=s.Yp;omega : 0<Y) hy hw s.WZ (hs.trans hq) hf B).trans
  apply add_le_add _ (hb hx hu ht s S)
  exact add_le_add_right (ha hx hu ht s.vp s.Yp s.Ylog s.Yw (Nat.lt_succ_of_le s.wy)
    s.zp s.zlog s.zH s.alpha ((Nat.cast_le.mpr (s.wy.trans s.yW)).trans s.cut) S) _

theorem actual77 (wei : Weil42) (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X B) →
    absolute H X t B (band (moduli H X B) d) ≤ total H X d B := by
  filter_upwards [MX53.room53,choose76 B,central77 wei ls sw] with H h g hc
  intro X t d hx hu ht hd
  have f := framed h rfl g
  obtain ⟨hl,hr⟩ := MX76.window h hd
  have sc := from_box f g g.tiny
    ((exp_le_exp.mpr (by linarith [f.nn] : logScale H/2-guard (logScale H) B ≤
      logScale H/2 - |B| * log (logScale H) - 1)).trans hl)
    (hr.trans (exp_le_exp.mpr (by linarith [f.nn] :
      logScale H/2 + |B| * log (logScale H) + 1 ≤ logScale H/2 + guard (logScale H) B)))
    (by positivity)
  apply hc hx hu ht sc (fun _ hh => (band_box hh).1) (fun _ hh => (band_box hh).2.1)
    (fun _ hh => (band_box hh).2.2.1)
  intro q hh
  have he := abs_le.mp ((band_box hh).2.2.2.trans
    (mul_le_mul_of_nonneg_right (le_abs_self B) (log_nonneg h.oneL)))
  linarith [f.nn,f.size,h.large]

theorem paid77 (wei : Weil42) (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X B) →
    absolute H X t B (band (moduli H X B) d) ≤ quota H B := by
  filter_upwards [environs B,choose76 B,actual77 wei ls sw B] with H e g a
  intro X t d hx hu ht hd
  exact (a hx hu ht hd).trans (price_quota e (totalU e hx hu (actual_u e.room g hd)))


theorem power77 (wei : Weil42) (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    d ∈ bands (moduli H X B) →
    absolute H X t B (band (moduli H X B) d) ≤ (H:ℝ) / logScale H^(9/4:ℝ) := by
  filter_upwards [environs B,choose76 B,actual77 wei ls sw B] with H e g a
  intro X t d hx hu ht hd
  have ha := (totalU e hx hu (actual_u e.room g hd)).le
  rw [Real.rpow_one,show (-9/4:ℝ) = -(9/4) by ring,Real.rpow_neg e.room.pos.le,←div_eq_mul_inv] at ha
  exact (a hx hu ht hd).trans ha

end MX77
