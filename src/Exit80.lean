import Width80
import Transform80
import Colors80
open Finset Filter
noncomputable section
namespace MX80
open MX Real MX79
open ArithmeticFunction
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

variable {k : ℕ}

def Strict (H M N : ℕ) (B : ℝ) (k : ℕ) (Q : Finset ℕ) :=
  ∀ q ∈ Q, ∀ d ∈ Q, radius H M (q.lcm d) (gain H N B k) < (N:ℝ)^2

theorem red_obstruction (B : ℝ) (sw : SW) (hk : 4≤k) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f, ∃ hm : 0<M, ∃ S ∈ (PrimeBand N b).powerset,
        Chart H X t M N b Q f ∧ Strict H M N B k Q ∧
        (H:ℝ)*N/logScale H^(313:ℝ) <
          4*grid H X N b Q (signQ X t (PrimeBand N b) f) (mask S (sideKernel H X M N B k hm)) := by
  filter_upwards [finite_obstruction B sw (by omega : 0<k),stages B,widen_small k B] with H he h hl
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,hm,w,ha⟩ := he hx hu hq ht hd
  rw [exact_grid H k hm hq w (fun q _ => sign_unit X t (PrimeBand N b) f q)] at ha
  obtain ⟨S,hs,hb⟩ := choose_mask ha
  exact ⟨M,N,b,f,hm,S,hs,w,fun q h₁ d h₂ => strict_cut h w (hq h₁) (hq h₂) hk hl,hb⟩

end MX80

