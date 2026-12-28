import Flow58
import Normalizer58
open Finset Filter
noncomputable section
namespace MX58
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX19.Family
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
open Real

variable {q R P A b M k s N Y B W : ℕ} {D : Finset ℕ} {Z : ℝ}
variable {S I : Finset ℕ} {T L F η V : ℝ} {v u : ℕ → ℂ}

theorem ortho_mul {r s : ℕ → ℕ → ℂ} (h : Ortho I r) (g : Ortho I s) :
    Ortho I (rotate I r s) := by
  intro j hj k hk
  unfold rotate
  simp only [star_sum,sum_mul,mul_sum]
  rw [sum_comm]
  have e (b : ℕ) (hb : b ∈ I) :
      ∑ c ∈ I, ∑ i ∈ I, r i c*s c j * star (r i b*s b k) =
        s b j * star (s b k) := by
    rw [sum_eq_single_of_mem b hb]
    · calc
        _ = (∑ i ∈ I, r i b * star (r i b))*(s b j*star (s b k)) := by
          rw [sum_mul]
          apply sum_congr rfl
          intros;rw [star_mul];ring
        _ = _ := by rw [h _ hb _ hb,if_pos rfl,one_mul]
    · intro c hc ne
      calc
        _ = (∑ i ∈ I, r i c * star (r i b))*(s c j*star (s b k)) := by
          rw [sum_mul]
          apply sum_congr rfl
          intros;rw [star_mul];ring
        _ = _ := by rw [h _ hc _ hb,if_neg ne,zero_mul]
  apply Eq.trans _ (g j hj k hk)
  apply sum_congr rfl
  intro b hb
  rw [sum_comm]
  exact e b hb

/-- At a fixed spectral parameter, H is the matrix of incoming constant terms
in normalized cusp coordinates. p permutes the cusps by the normalizer. -/
structure Incoming (I : Finset ℕ) where
  H : ℕ → ℕ → ℂ
  left : Ortho I H
  right : Ortho I (fun i j => star (H j i))
  p : ℕ → ℕ
  onto : Set.BijOn p I I

def Incoming.act (a : Incoming I) :=
  rotate I (fun i j => a.H i (a.p j)) (fun i j => star (a.H j i))

theorem incoming_orth (a : Incoming I) : Ortho I a.act := by
  apply ortho_mul _ a.right
  intro j hj k hk
  change ∑ i ∈ I, a.H i (a.p j) * star (a.H i (a.p k)) = _
  rw [a.left _ (a.onto.1 hj) _ (a.onto.1 hk)]
  by_cases h : j=k
  · subst j; simp
  · rw [if_neg h,if_neg (fun e => h (a.onto.2.1 hj hk e))]


def fromIncoming (I : Finset ℕ) (f : Incoming I) (ρ : ℕ → ℕ → ℂ)
    (a : ∀ i, ERow N (L*T) (ρ i)) (id : ℕ → ℕ)
    (small : ∀ i ∈ I, id i < (a i).c)
    (inj : Set.InjOn (fun i => ((a i).c,(a i).c*((a i).m1*(a i).m2),id i)) ↑I) :
    Flow N L T := ⟨I,ρ,a,id,small,inj,f.act,incoming_orth f⟩

end MX58
