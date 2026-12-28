import Square84
import Near84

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

def zfee (H X : ℕ) (e : Ax) (δ : Bool) (l : ℕ) (hw : 0<W) (κ : Key)
    (hq : ∀ q ∈ Q,1<q) (d : ℕ) :=
  ‖zeroMode (cover H X e δ l hw κ hq d) (ms e).test‖
def cfee (H X : ℕ) (e : Ax) (δ : Bool) (l : ℕ) (hw : 0<W) (κ : Key)
    (hq : ∀ q ∈ Q,1<q) (d : ℕ) :=
  ‖corrections (cover H X e δ l hw κ hq d) (ms e).test X‖
def dfee (H X : ℕ) (e : Ax) (δ : Bool) (l : ℕ) (hw : 0<W) (κ : Key)
    (hq : ∀ q ∈ Q,1<q) (d : ℕ) :=
  let h := cover H X e δ l hw κ hq d
  let R := radius H e δ d
  let a := outer (h:=h) R
  Real.sqrt ((((records h R).image Rec.key).card:ℝ) *
    (a.B^2 * enlarged h (ms e).test X R a.T a.W))

theorem bill84 (a : MX53.Room H) (hv : size3 e δ ≤ H) (hX : X < 2*H)
    (hq : ∀ q ∈ Q,1<q) (hc : ∀ q∈Q,X.Coprime q) (hr : logScale H^400 ≤ ratio H e δ d)
    (hk : κ∈(grid H X e δ l hw).good (Labels.lower H) t)
    (hh : size H 191 < total (cell H X e δ l hw κ) (band Q d) X t) :
    3*price H e δ d < zfee H X e δ l hw κ hq d + cfee H X e δ l hw κ hq d + dfee H X e δ l hw κ hq d := by
  have hu := first84 a hv hq hc hk hh
  have hn := (paired_le (d:=d) (l:=l) a hv hX hw κ hq (radius H e δ d)).trans (fee_le a hr le_rfl)
  change 4*price H e δ d < zfee H X e δ l hw κ hq d + cfee H X e δ l hw κ hq d +
    (‖paired (cover H X e δ l hw κ hq d) (ms e).test X (fun q u v => near q (radius H e δ d) u v)‖ +
      dfee H X e δ l hw κ hq d) at hu
  linarith only [hu,hn]

end MX84

