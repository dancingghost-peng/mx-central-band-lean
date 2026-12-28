import Heavy84
import Zero84
import SmallSW83

open Finset Filter
noncomputable section
namespace MX84
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d W : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

open MX48 (slope moduli_gt)
open MX50 (width)
theorem main84 (B : ℝ) (ls : MX54.LS) (sw : MX79.SW) (abl : Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ},
    H ≤ X → X < 2*H → t ≤ H/2 → d ∈ bands (moduli H X B) →
    3*MX76.quota H B <
      ∑ q∈band (moduli H X B) d, |MX72.signed H X t q (MX78.outside H)| →
    ∃ e ∈ MX78.stayed H t, ∃ σ : Perm, ∃ y : Four, ∃ δ : Bool,
      let f := oriented e σ
      Setup H t B f y ∧
      Lengths H f δ d (slope y y.u) (slope y y.j+slope y y.k) (slope y y.v) ∧
      ((H:ℝ)/logScale H^20 < 16 * (size3 f δ:ℝ) ∧ size3 f δ ≤ H) ∧
      (∀ q, MX72.unitSum H X t q e = halfCell H X t q f true + halfCell H X t q f false) ∧
      ∃ l ∈ layers, ∃ hw : 0 < width H, ∃ κ ∈ (grid H X f δ l hw).good (Labels.lower H) t,
      let hq := moduli_gt H X B
      size H 191 < total (cell H X f δ l hw κ) (band (moduli H X B) d) X t ∧
      (5:ℝ)/2*price H f δ d < cfee H X f δ l hw κ hq d + dfee H X f δ l hw κ hq d := by
  have hp : MX54.SW := MX54.exclude (MX69.old_intervals (MX83.sw69 sw))
  filter_upwards [heavy84 B sw abl,MX53.room53,hp] with H ha a hsw
  intro X t d hx hu ht hd hb
  obtain ⟨e,he,σ,y,δ,hy,hs,hv,hq,l,hl,hw,κ,hk,htot,hbig⟩ := ha hx hu ht hd hb
  refine ⟨e,he,σ,y,δ,hy,hs,hv,hq,l,hl,hw,κ,hk,htot,?_⟩
  have hz : zfee H X (oriented e σ) δ l hw κ (moduli_gt H X B) d ≤ price H (oriented e σ) δ d / 2 :=
    zero84 ls hsw a hy hv.2 hs.rate hx hu hw κ (moduli_gt H X B)
  linarith only [hbig,hz]

end MX84

