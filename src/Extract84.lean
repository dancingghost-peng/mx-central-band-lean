import Endpoint84
import Budget84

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

open MX50 (width)
def total (C : Finset Four) (Q : Finset ℕ) (X t : ℕ) :=
  ∑ q ∈ Q, |signedRows C X q t|

theorem from_layer (a : MX53.Room H) (hs : size3 e δ ≤ H) (l : ℕ) (hw : 0 < width H)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H)
    (hf : ∀ κ ∈ (grid H X e δ l hw).good (Labels.lower H) t,
      total ((grid H X e δ l hw).cell κ) Q X t ≤ size H 191) :
    (∑ q ∈ Q, |layerCost H X t q e δ l|) ≤
      (logScale H)^161 * size H 191 + 40*MX53.B^3*size H 18 := by
  have hpos := a.pos
  let g := grid H X e δ l hw
  let I := g.good (Labels.lower H) t
  have hv : (I.card:ℝ) ≤ logScale H^161 := by
    have ht' : I.card ≤ g.labels.card*(2*g.W)^4 := (card_le_card (filter_subset _ g.keys)).trans g.count
    apply le_trans (Nat.cast_le.mpr ht')
    change ((({0} : Finset ℕ).card * (2*width H)^4 : ℕ):ℝ) ≤ _
    rw [card_singleton,one_mul]
    push_cast
    exact MX53.fine a
  have hh : t < X := by have := a.big;omega
  apply le_trans (b:=(∑ q ∈ Q, ((∑ k ∈ I, |signedRows (g.cell k) X q t|) +
      |signedRows (g.fringe (Labels.lower H) t) X q t|)))
  · apply sum_le_sum
    intro q _
    rw [active84 H X t q e δ l hw,Grid.split]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_sum_le_sum_abs _ _) _)
  rw [sum_add_distrib,sum_comm]
  apply add_le_add _ ((g.endpoint_le Q (Labels.lower H) hh).trans (endpoint a hs l hw hx hX ht hq))
  apply le_trans (b:=∑ _k ∈ I, size H 191) (sum_le_sum hf)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hv (by unfold size;positivity)

theorem extract84 (a : MX53.Room H) (hy : Setup H t B e y) (hw : 0 < width H)
    (hx : H ≤ X) (hX : X < 2*H) (ht : t ≤ H/2) (hq : Q ⊆ Icc 1 H)
    (hc : size H 11/2 < ∑ q∈Q, |halfCell H X t q e δ|) :
    ∃ l ∈ layers, ∃ κ ∈ (grid H X e δ l hw).good (Labels.lower H) t,
      size H 191 < total ((grid H X e δ l hw).cell κ) Q X t := by
  by_contra! fail
  apply hc.not_ge
  apply le_trans (b:=∑ q ∈ Q, ∑ l∈layers, |layerCost H X t q e δ l|)
  · apply sum_le_sum
    intro q _
    rw [half_layers hy]
    exact abs_sum_le_sum_abs _ _
  rw [sum_comm]
  have hu := (volume83 hy ht δ).2
  apply le_trans (sum_le_sum (s:=layers)
    (fun l hl => from_layer a hu l hw hx hX ht hq (fail l hl)))
  rw [sum_const,nsmul_eq_mul,layers_count]
  exact size_price a

end MX84

