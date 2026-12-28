import Price81
import Join81
import Depth81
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

def rest81 (T : MX18.Test) (H X N b : ℕ) (B : ℝ) (S : Finset ℕ) (U : ℝ) :=
  charge H B fun q d => active T X N b q d S U

theorem partition (T : MX18.Test) (H X N b : ℕ) (B : ℝ) (S : Finset ℕ) (U : ℝ) :
    fullSecond T H X N b (box H B) S U =
      charge H B (fun q d => MX81.diag T X N b q d S U) + rest81 T H X N b B S U := by
  rw [rest81,charge,charge,←sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  unfold squareCell
  split
  · exact join_cell T X N b (pos_q ha) (pos_q hb) S U
  rw [add_zero]

theorem pay81 (h : Stage H B) (hn : 0<N) (hs : depth H B * U ≤ (N:ℝ)^2) :
    32*((H:ℝ)*V H B^2 * ((H:ℝ)*V H B^2*zeroBill H N B U)) ≤
      ((H:ℝ)*N/logScale H^(313:ℝ))^2 := by
  have hl := h.room.pos
  unfold zeroBill unitCost cap81 gate
  rw [show (600:ℝ)=↑(600:ℕ) by norm_num,Real.rpow_natCast,
    show (313:ℝ)=↑(313:ℕ) by norm_num,Real.rpow_natCast]
  rw [div_pow (↑H*↑N:ℝ),le_div_iff₀ (by positivity)]
  apply le_trans _ (show (H:ℝ)^2*(N:ℝ)^2 ≤ (H*N:ℝ)^2 by rw [mul_pow])
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (sq_nonneg (H:ℝ)))
  apply le_of_eq
  unfold depth
  field_simp
  <;> ring


theorem remove_zero (h : Stage H B) (w : Chart H X t M N b Q f) (hm : 0<M)
    (hh : Mass H) (hu : 0 ≤ U) (hv : U < (N:ℝ)^2) (S : Finset ℕ)
    (hs : depth H B * U ≤ (N:ℝ)^2)
    (hc : ((H:ℝ)*N/logScale H^(313:ℝ))^2 <
      16*((H:ℝ)*V H B^2 * fullSecond (MX79.test H M hm) H X N b (box H B) S U)) :
    ((H:ℝ)*N/logScale H^(313:ℝ))^2 <
      32*((H:ℝ)*V H B^2 * rest81 (MX79.test H M hm) H X N b B S U) := by
  rw [partition] at hc
  have ha := (le_abs_self _).trans (zero_all h w hm hh hu hv S)
  have hb := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ (H:ℝ)*V H B^2))
    (by norm_num : (0:ℝ) ≤ 32)).trans (pay81 h w.pos hs)
  linarith only [hc,hb]

theorem zero_free (B : ℝ) (sw : SW) (hk : 8≤k) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f, ∃ hm : 0<M, ∃ S ∈ (PrimeBand N b).powerset,
        Chart H X t M N b Q f ∧ spanHz H N B k < (N:ℝ)^2 ∧
        ((H:ℝ)*N/logScale H^(313:ℝ))^2 < 32*((H:ℝ)*V H B^2 *
          rest81 (MX79.test H M hm) H X N b B S (spanHz H N B k)) := by
  filter_upwards [fixed_second B sw (by omega : 4≤k),stages B,mass,widen_small k B,depth_event B]
    with H he h hh hl hp
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,hm,S,hS,w,hv,ha⟩ := he hx hu hq ht hd
  refine ⟨M,N,b,f,hm,S,hS,w,hv,remove_zero h w hm hh (span_pos h w.pos k).le hv S
    (shallow h w hk hl hp) ?_⟩
  exact ha.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (second_box h hq hm k S) (by positivity)) (by norm_num))

end MX81

