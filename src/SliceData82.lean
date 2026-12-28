import Bands82
import Exit82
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

def PaperSupport (X : ℕ) (R S₀ Y : ℝ) (sign : Bool) (K : Finset Key) : Prop :=
  ∀ a ∈ K, R < a.2.1 ∧ (a.2.1:ℝ) ≤ 2*R ∧
    S₀ < a.1 ∧ (a.1:ℝ) ≤ 2*S₀ ∧ a.2.2 ≠ 0 ∧
    |(a.2.2:ℝ)| ≤ Y ∧ decide (0<a.2.2) = sign ∧ a.2.1.Coprime a.1 ∧
    (a.2.1*a.1).Coprime X

theorem paper (hn : 2≤N) {K : Finset Key} (he : ∀ a ∈ K, Eligible X N U a)
    (j : Index) : PaperSupport X (rate N j.2.1) (rate N j.2.2)
      ((N:ℝ)^4*stretch N U) j.1 (strand K N j) := by
  intro a ha
  obtain ⟨hx,hj⟩ := mem_filter.mp ha
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := he a hx
  subst j
  obtain ⟨hs,ht⟩ := bounds_slot hn h₁ h₂
  obtain ⟨hr,hv⟩ := bounds_slot hn h₃ h₄
  exact ⟨hr,hv,hs,ht,h₅,h₆,rfl,h₇,h₈⟩

theorem chart_two (h : Stage H B) (w : Chart H X t M N b Q f) : 2≤N := by
  have hl := h.room.pos
  have he : 1 ≤ MX77.y0 H := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  have hh := w.lo
  omega

theorem dyadic82 (B : ℝ) (sw : SW) (hk : 24≤k) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f S W z j, S ∈ (PrimeBand N b).powerset ∧ Chart H X t M N b Q f ∧
        z ∈ inputs H B ∧
        let U := spanHz H N B k
        let K := strand (labels82 X N b z.1 S U) N j
        Slim N U W ∧ Invoice X N b z.1 S U (coeff82 W) ∧
        PaperSupport X (rate N j.2.1) (rate N j.2.2) ((N:ℝ)^4*stretch N U) j.1 K ∧
        target H N < 36 * gross H N B U * ‖five X z K (weights X N b z.1 S U W)‖ := by
  filter_upwards [common82 B sw hk,stages B] with H he h
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,S,W,z,hS,w,hz,hw,hi,ha,hb⟩ := he hx hu hq ht hd
  obtain ⟨j,hj⟩ := pick18 X N z (labels82 X N b z.1 S (spanHz H N B k))
    (weights X N b z.1 S (spanHz H N B k) W)
  refine ⟨M,N,b,f,S,W,z,j,hS,w,hz,hw,hi,paper (chart_two h w) ha j,?_⟩
  have hg := gross_pos h w.pos (span_pos h w.pos k).le
  exact hb.trans_le ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hg.le)
    (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

end MX82

