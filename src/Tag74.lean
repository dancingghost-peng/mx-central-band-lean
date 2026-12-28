import Tile74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

open MX48 (tile low high Ax)
open MX72 (keep D)
variable {e : Ax} {x : Four} {t : ℕ}

open MX19.Estimate.Spec
open MX48 (oriented Perm)
def due (H d r : ℕ) (e : Ax) :=
  MX53.B^2 * fee H (m0 e) (2*n0 e) d r + MX53.B^2 * fee H (2*m0 e) (2*n0 e) d r

theorem due_nn (H d r : ℕ) (e : Ax) : 0 ≤ due H d r e := by
  unfold due fee base eps;positivity

theorem cap74 (hb : 4 ≤ H) (ht : t ≤ H/2) (hx : x ∈ keep H X t e) :
    6*(2*m0 e)*(2*n0 e) ≤ H^3 := by
  obtain ⟨⟨h1,_⟩,h2,_⟩ := ranges (tile_of hx)
  have h := (Nat.mul_le_mul h1 h2).trans ((support hx).2.trans ht)
  have he : 12 ≤ H^2 := le_trans (by decide : 12 ≤ 4^2) (Nat.pow_le_pow_left hb 2)
  rw [show 6*(2*m0 e)*(2*n0 e) = 24*(m0 e*n0 e) by ring,show H^3 = H^2*H by ring]
  exact le_trans (by omega : 24*(m0 e*n0 e) ≤ 12*H) (Nat.mul_le_mul_right _ he)

theorem tag74 (W : Weil42) (a : MX53.Room H) (hs : MX50.Divs H)
    (hb : 4 ≤ H) (ht : t ≤ H/2) (win : Window H (m0 e) (2*n0 e) d r)
    (hp : Sieve X d r P) (hc : X.Coprime d) :
    (∑ p ∈ P, |stepD H X t d p e|) ≤ due H d r e := by
  by_cases h : (keep H X t e).Nonempty
  · obtain ⟨x,hx⟩ := h
    have win' : Window H (2*m0 e) (2*n0 e) d r := {win with
      m := win.m.trans (by omega)}
    obtain ⟨b,c⟩ := boxes ht (cap74 hb ht hx) X
    apply le_trans _ (add_le_add (box74 W a hs b win hp hc (Labels.lower H) t)
      (box74 W a hs c win' hp hc (Labels.lower H) t))
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro p _
    rw [←Real.norm_eq_abs,←Complex.norm_real,real_eq]
    apply le_trans _ (norm_add_le ..)
    apply le_of_eq
    congr 1
    unfold rect smallI largeI
    exact (sum_filter_add_sum_filter_not (I H X t e) (fun i => times i < 2*m0 e) _).symm
  have he := not_nonempty_iff_eq_empty.mp h
  simpa [stepD,D,he] using due_nn H d r e

theorem oriented74 (W : Weil42) (a : MX53.Room H) (hs : MX50.Divs H)
    (hb : 4 ≤ H) (ht : t ≤ H/2) (σ : Perm)
    (win : Window H (m0 (oriented e σ)) (2*n0 (oriented e σ)) d r)
    (hp : Sieve X d r P) (hc : X.Coprime d) :
    (∑ p ∈ P, |stepD H X t d p e|) ≤ due H d r (oriented e σ) := by
  have he (p : ℕ) : stepD H X t d p e = stepD H X t d p (oriented e σ) := by
    rw [stepD,rotate H X t (d*p) e σ,rotate H X t d e σ,stepD]
  simp_rw [he]
  exact tag74 W a hs hb ht win hp hc

end MX74
