import Pivot79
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

def localMean (q d p r : ℕ) := dens q d * delta (q.gcd d) p r * inv q * inv d
def fluct (X N b m q d : ℕ) := restrict X N b q d
  (fun p r => testPair X m q d p r - localMean q d p r)
theorem sub_pair (X H N b m q d : ℕ) (c : ℕ → ℝ) :
    (if ((q.gcd d:ℕ):ℝ) ≤ gate H then
        c q*c d*restrict X N b q d (testPair X m q d) else 0) -
        scalar H X N b q d c =
    if ((q.gcd d:ℕ):ℝ) ≤ gate H then c q*c d * fluct X N b m q d else 0 := by
  unfold scalar
  split
  · unfold fluct restrict numerator distinctSum
    simp only [mul_sum,sum_mul,←sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro r _
    unfold localMean
    split <;> ring
  simp

def traceRow (H X M N b q d : ℕ) :=
  ∑ m ∈ Icc 1 (pad M), curve H M m * fluct X N b m q d

def remainder (H X M N b : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ) :=
  ∑ q ∈ Q, ∑ d ∈ Q, if ((q.gcd d:ℕ):ℝ) ≤ gate H then
    c q*c d*traceRow H X M N b q d else 0

theorem exchange (H X M N b : ℕ) (Q : Finset ℕ) (c : ℕ → ℝ)
    (hc : ∀ q ∈ Q, X.Coprime q) :
    cross H X M (PrimeBand N b) Q c - samples H M * unitSum H X N b Q c =
    remainder H X M N b Q c := by
  rw [cross,rest,samples,sum_mul,←sum_sub_distrib]
  have he (m : ℕ) (hm : m ∈ Icc 1 (pad M)) :
      curve H M m * off X m (clean X (PrimeBand N b)) Q c (gate H) -
        curve H M m * unitSum H X N b Q c =
      ∑ q ∈ Q, ∑ d ∈ Q, curve H M m *
        (if ((q.gcd d:ℕ):ℝ) ≤ gate H then c q*c d*fluct X N b m q d else 0) := by
    rw [←mul_sub,turned X H N b m Q c hc,unitSum]
    simp only [←sum_sub_distrib,sub_pair,mul_sum]
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  by_cases hg : ((q.gcd d:ℕ):ℝ) ≤ gate H
  · simp only [if_pos hg,traceRow,mul_sum]
    exact sum_congr rfl fun m _ => mul_left_comm _ _ _
  simp [hg]

theorem rows_obstruction (B : ℝ) (sw : SW) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f, Chart H X t M N b Q f ∧
        (H:ℝ)*N/logScale H^(311:ℝ) <
          remainder H X M N b Q (signQ X t (PrimeBand N b) f) := by
  filter_upwards [centered_obstruction B sw] with H h
  intro X t Q hx hu hs ht hd
  obtain ⟨M,N,b,f,ha,hb⟩ := h hx hu hs ht hd
  exact ⟨M,N,b,f,ha,hb.trans_eq (exchange H X M N b Q _ ha.window.cp)⟩

end MX79

