import Count84
import Price84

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
open MX53
variable {R : ℕ}
theorem paired_le (a : MX53.Room H) (hv : size3 e δ ≤ H) (hX : X < 2*H) (hw : 0 < W) (κ : Key)
    (hq : ∀ q ∈ Q, 1 < q) (R : ℕ) :
    ‖paired (cover H X e δ l hw κ hq d) (ms e).test X (fun q u v => near q R u v)‖ ≤ fee H R := by
  let C := cell H X e δ l hw κ
  let h := cover H X e δ l hw κ hq d
  let S := (C.image inn).image times
  have hc : ∀ n ∈ S, 1 < n ∧ n.Coprime X := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    exact ⟨(live_large ha).1,(live_large ha).2.1⟩
  have hs : S ⊆ (ns e δ).span := by
    intro n hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hn
    exact (inner_span ha).1.1
  have ha : h.qs ⊆ (Qs d).span := erase_subset _ _
  have hu := linear_total (ms e) (ns e δ) (Qs d) S h.qs hX hv hc hs ha
  have hb := zero_le_one.trans bp
  unfold paired fee
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hb) (by positivity))
  rw [mul_sum,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro q hh
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (MX50.shape_le (Qs d) q)).trans
  exact one_mod (ms e) h (smooth hq)
    (fun _ he => Nat.zero_lt_one.trans (live_large he).1) (fun _ he => few_inner a hv he) X R hh


end MX84

