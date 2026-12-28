import Least78
import Span78
open Finset Filter
noncomputable section
namespace MX78
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
variable {H d X M N k j D p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}
open MX77 (m0 n0 J bigAt colsAt freeCost y0 d0 breadth admissible)
open MX48 (cut rough)
variable {A : Finset Four} {a b : Four}

def pairs (H X t : ℕ) (e : Ax) (b : Four) :=
  ((primes H X) ×ˢ Icc 1 t).filter fun z =>
    bound z.2 z.1 ∧ z.2.Coprime X ∧ z.1*z.2 ∈ interval H t e b
def marked (H X t : ℕ) (e : Ax) (b : Four) :=
  (interval H t e b).filter (fun v => slice H X v = 1)
theorem pairs_mem {z : ℕ × ℕ} (hz : z ∈ pairs H X t e b) :
    z.1*z.2 ∈ marked H X t e b ∧ (z.1*z.2).minFac = z.1 := by
  obtain ⟨h,hb,hc,hv⟩ := mem_filter.mp hz
  obtain ⟨hp,hr⟩ := mem_product.mp h
  obtain ⟨hi,hs⟩ := (accept_iff (mem_filter.mp hp).2.1 (mem_Icc.mp hr).1 (X:=X) (H:=H)).mp
    ⟨hp,hb,hc⟩
  exact ⟨mem_filter.mpr ⟨hv,hs⟩,hi⟩

theorem record (hb : b ∈ J H X t e) (hv : v ∈ marked H X t e b) :
    (v.minFac,v/v.minFac) ∈ pairs H X t e b := by
  obtain ⟨hv,hs⟩ := mem_filter.mp hv
  obtain ⟨hi,_,ht⟩ := (span hb).mp hv
  have hl := (mpos hb).trans_le (mem_Ico.mp hi).1
  obtain ⟨hp,ha,hc⟩ := extraction hl hs
  have hp' : 0<v := by omega
  have ht' := (Nat.le_of_dvd (Nat.mul_pos (bpos hb) hp') (dvd_mul_left v b.prod)).trans ht
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨hp,mem_Icc.mpr ⟨Nat.div_pos (Nat.minFac_le hp') (Nat.minFac_pos _),
    (Nat.div_le_self _ _).trans ht'⟩⟩,ha,hc,?_⟩
  simpa only [Nat.mul_div_cancel' (Nat.minFac_dvd v)]

theorem mark_bij (hb : b ∈ J H X t e) (f : ℕ → ℝ) :
    (∑ v ∈ interval H t e b, slice H X v * f v) =
    ∑ z ∈ pairs H X t e b, f (z.1*z.2) := by
  have he (v : ℕ) : slice H X v * f v = if slice H X v=1 then f v else 0 := by
    unfold slice
    split <;> simp
  simp_rw [he]
  rw [← sum_filter]
  change ∑ v ∈ marked H X t e b, f v = _
  refine sum_bij' (fun v _ => (v.minFac,v/v.minFac)) (fun z _ => z.1*z.2) ?_ ?_ ?_ ?_ ?_
  · exact fun _ h => record hb h
  · exact fun _ h => (pairs_mem h).1
  · exact fun v _ => Nat.mul_div_cancel' (Nat.minFac_dvd v)
  · intro z hz
    have hp := (mem_filter.mp (mem_product.mp (mem_filter.mp hz).1).1).2.1
    rw [(pairs_mem hz).2,Nat.mul_div_cancel_left _ hp.pos]
  exact fun v _ => congrArg f (Nat.mul_div_cancel' (Nat.minFac_dvd v)).symm
end MX78
