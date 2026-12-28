import Match81
import Settle81
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

def paidTotal (T : MX18.Test) (H X N b : ℕ) (B : ℝ) (S : Finset ℕ) (U : ℝ) :=
  charge H B fun q d =>
    (keyTotal (commonD X N b (q.gcd d) S U) X q d (actualW T H X N q d B)).re

theorem rest_eq (T : MX18.Test) (X b : ℕ) (S : Finset ℕ) (U : ℝ)
    (h : Stage H B) (hn : 0<N) :
    rest81 T H X N b B S U = unitCost H N B ^2 * paidTotal T H X N b B S U := by
  rw [rest81,paidTotal,charge,charge,mul_sum]
  apply sum_congr rfl
  intro z hz
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  split
  · exact match_scaled T X b (pos_q ha) (pos_q hb) S U h hn
  rw [mul_zero]

def Invoice (X N b g : ℕ) (S : Finset ℕ) (U : ℝ) (W : Duo → ℂ) : Prop :=
  ∀ (K : Finset Key) (J : Finset ℕ), (∀ m ∈ J, 0<m ∧ ∃ j : ℕ, m ∣ X^j) →
    (∑ m ∈ J, (m:ℝ)^(7/32:ℝ) *
      ∑ a ∈ K with (m:ℤ) ∣ a.2.2, ‖push g g (commonD X N b g S U) W a‖^2) ≤
      (∑ m ∈ J, tau m) * weightCost N U

theorem projected81 (B : ℝ) (sw : SW) (hk : 8≤k) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f, ∃ hm : 0<M, ∃ S ∈ (PrimeBand N b).powerset,
        let U := spanHz H N B k
        let T := MX79.test H M hm
        Chart H X t M N b Q f ∧ U < (N:ℝ)^2 ∧
        ((H:ℝ)*N/logScale H^(313:ℝ))^2 < 32*((H:ℝ)*V H B^2 *
          (unitCost H N B ^2 * paidTotal T H X N b B S U)) ∧
        (∀ q ∈ box H B, ∀ d ∈ box H B, (q.gcd d:ℝ) ≤ gate H →
          Invoice X N b (q.gcd d) S U (actualW T H X N q d B)) ∧
        ∀ (g : ℕ) (W : Duo → ℂ), (∀ z ∈ commonD X N b g S U, ‖W z‖ ≤ 1) →
          Invoice X N b g S U W := by
  filter_upwards [zero_free B sw hk,stages B,mass] with H he h hh
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,hm,S,hS,w,hv,ha⟩ := he hx hu hq ht hd
  rw [rest_eq _ _ _ _ _ h w.pos] at ha
  have hall (g : ℕ) (W : Duo → ℂ)
      (hw : ∀ z ∈ commonD X N b g S (spanHz H N B k), ‖W z‖ ≤ 1) :
      Invoice X N b g S (spanHz H N B k) W :=
    fun K J hj => summed w.pos w.endpts.2.1 (span_pos h w.pos k).le
      (show commonD X N b g S (spanHz H N B k) ⊆ other X N b g g S (spanHz H N B k)
        from Finset.Subset.refl _) W hw K J hj
  refine ⟨M,N,b,f,hm,S,hS,w,hv,ha,?_,hall⟩
  intro q hq' d hd' hg
  exact hall _ _ (fun z _ => exact_norm h w hm hq' hd' hg hh z)

end MX81

