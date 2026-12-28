import Energy81
import Amplitude81
import Join81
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

def priceW (T : MX18.Test) (X q d : ℕ) (z : Duo) :=
  amp T X q d z.1 * conj (amp T X q d z.2)
def actualW (T : MX18.Test) (H X N q d : ℕ) (B : ℝ) (z : Duo) :=
  priceW T X q d z / ((unitCost H N B:ℂ)^2)

theorem paid_pos (h : Stage H B) (hn : 0<N) : 0<unitCost H N B := by
  have hl := h.room.pos
  have hv : 0 < V H B := lt_of_lt_of_le zero_lt_one (oneV h)
  unfold unitCost cap81 gate
  positivity

theorem exact_norm (h : Stage H B) (w : Chart H X t M N b Q f) (hm : 0<M)
    (ha : q ∈ box H B) (hb : d ∈ box H B) (hg : (q.gcd d:ℝ) ≤ gate H)
    (hh : Mass H) (z : Duo) :
    ‖actualW (MX79.test H M hm) H X N q d B z‖ ≤ 1 := by
  have hc (x : Trip) : ‖amp (MX79.test H M hm) X q d x‖ ≤ unitCost H N B := by
    have he := cost h w hm ha hb hg hh x
    rwa [factor,norm_mul,Circle.norm_coe,mul_one] at he
  have hp := paid_pos h w.pos
  rw [actualW,priceW,norm_div,norm_mul,Complex.norm_conj,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ (sq_pos_of_pos hp),one_mul,sq]
  exact mul_le_mul (hc _) (hc _) (norm_nonneg _) hp.le

theorem regroup (D : Finset Duo) (g : ℕ) (W : Duo → ℂ) (F : Key → ℂ) :
    (∑ z ∈ D, W z * F (rank g g z)) =
      ∑ a ∈ D.image (rank g g), push g g D W a * F a := by
  rw [←sum_fiberwise_of_maps_to (s:=D) (t:=D.image (rank g g)) (g:=rank g g)
    (fun z hz => mem_image_of_mem _ hz)]
  apply sum_congr rfl
  intro a _
  rw [push,chosen_eq,sum_mul]
  apply sum_congr rfl
  intro z hz
  rw [(mem_filter.mp hz).2]

end MX81

