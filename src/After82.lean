import Literature82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

def capBill (e C₀ : ℝ) (H X N : ℕ) (B U : ℝ) (z : Block) (j : Index) :=
  (36 * gross H N B U)^2 * inputFee e C₀ X N U z j

theorem numeric82 (B : ℝ) (sw : SW) (hk : 24≤k) {e C₀ : ℝ} (hA : ABL e C₀)
    (hc : 0≤C₀) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f z j, Chart H X t M N b Q f ∧ z ∈ inputs H B ∧
        target H N ^ 2 < capBill e C₀ H X N B (spanHz H N B k) z j := by
  filter_upwards [dyadic82 B sw hk,stages B,margin_large B] with H he h hm
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,S,W,z,j,hS,w,hz,hw,hi,hs,hb⟩ := he hx hu hq ht hd
  have hp : 0<X := by have := h.room.big;omega
  have ha := invoke hA hc h hm hz hp (chart_two h w) (span_pos h w.pos k).le W hi _ j hs
  have hh := pow_lt_pow_left₀ hb (by unfold target;positivity) (by decide : 2 ≠ 0)
  rw [mul_pow] at hh
  exact ⟨M,N,b,f,z,j,w,hz,hh.trans_le (mul_le_mul_of_nonneg_left ha (sq_nonneg _))⟩

end MX82

