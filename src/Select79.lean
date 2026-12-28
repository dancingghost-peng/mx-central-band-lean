import Locate79
import CS79
open Finset Filter
noncomputable section
namespace MX79
open MX Real
open MX53 (tau tn)
open MX76 (U Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B : ℝ} {c f : ℕ → ℝ}

structure Chart (H X t M N b : ℕ) (Q : Finset ℕ) (f : ℕ → ℝ) : Prop where
  pos : 0<N
  lo : MX77.y0 H < N
  endpts : N ≤ b ∧ b ≤ 2*N ∧ (b:ℝ) ≤ MX48.cut H
  hw : MX78.CoeffWindow H X t f (PrimeBand N b)
  has : (PrimeBand N b).Nonempty
  top : Live t M f
  window : Window H X (pad M) N (PrimeBand N b) Q
  scale : (H:ℝ)/(2*logScale H^20) < (M:ℝ)*N ∧ M*N ≤ H/2
  value : MX78.worst H X t Q = money X t (PrimeBand N b) Q f

theorem select (hr : MX53.Room H) (hx : H ≤ X) (ht : t ≤ H/2)
    (hs : Q ⊆ MX48.moduli H X B) (hn : MX78.worst H X t Q ≠ 0) :
    ∃ M N b f, Chart H X t M N b Q f := by
  obtain ⟨N,b,f,hN,hl,hu,hb,hf,he⟩ := (MX78.witness_max hr ht X Q).resolve_left hn
  change MX78.worst H X t Q = money X t (PrimeBand N b) Q f at he
  have hp : (PrimeBand N b).Nonempty := by
    by_contra! h
    apply hn
    rw [he]
    simp [money,inner,h]
  have ht' : ∃ m ∈ Icc 1 t, f m ≠ 0 := by
    by_contra! h
    apply hn
    rw [he,money]
    apply sum_eq_zero
    intro q _
    rw [inner,sum_eq_zero (fun m hm => by rw [h m hm,zero_mul]),abs_zero]
  obtain ⟨M,hm⟩ := anchor t f ht'
  have hv := where_live hf hm
  have hz := make_window hr hx ht hs (by omega : 0<N) hu hp hv
  exact ⟨M,N,b,f,by omega,hN,⟨hl,hu,hb⟩,hf,hp,hm,hz,actual_scale hr ht hp hz.ps hv,he⟩

end MX79

