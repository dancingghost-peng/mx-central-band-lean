import Budget76
import Cover76
open Finset Filter
noncomputable section
namespace MX76
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags keep)
open MX75 (mass)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t Y v n m p q : ℕ} {P Q : Finset ℕ} {B : ℝ}

open MX72 (carrier pass)
variable {S : Finset Four} {x : Four}

open MX73 (once goodV)
open MX75 (chosen)
open MX72 (switched)
variable {y z w a b i j : ℕ}

def expense (H X l u Y w y W k r z : ℕ) (B : ℝ) :=
  (1/4)* (damage Y X + priceA H X l u Y w k z B + price16 H X Y y W k r B +
    taxCost H l u Y r z B) + 1/4*MX55.size H 22

theorem central76 (wei : Weil42) (ls : MX54.LS) (sw : MX69.SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t l u Y w y W k Z r z : ℕ} {B : ℝ} {Q : Finset ℕ},
    H ≤ X → X < 2*H → t ≤ H/2 → Scales H l u Y w y W k Z r z B →
    Q ⊆ Icc l u → (∀ q∈Q,X.Coprime q) →(∀ q∈Q,cubeless q)→ (∀ q∈Q,logScale H/4 ≤ log q) →
    absolute H X t B Q ≤ expense H X l u Y w y W k r z B := by
  filter_upwards [MX53.room53, MX75.original75 wei ls sw, MX75.alpha75 wei ls sw,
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

end MX76
