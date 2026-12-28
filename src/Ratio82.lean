import End82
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

def normalizedFee (H N : ℕ) (B U : ℝ) :=
  (36*16:ℝ)^2*1024*logScale H^7264 * V H B^20 * stretch N U^7 * (1+stretch N U) /
    ((H:ℝ)^2 * (N:ℝ)^2)

theorem exact_ratio (h : Stage H B) (hn : 0<N) (U : ℝ) :
    (36 * gross H N B U)^2 * weightCost N U =
      target H N ^ 2 * normalizedFee H N B U := by
  have hh := h.small.bigR
  have hl := h.room.pos
  unfold gross weightCost levy height pot cost82 target normalizedFee cap81 gate
  rw [show (600:ℝ) = ↑(600:ℕ) by norm_num,Real.rpow_natCast,
    show (313:ℝ) = ↑(313:ℕ) by norm_num,Real.rpow_natCast]
  field_simp
  <;> ring

def ratio82 (e C₀ ρ C : ℝ) (H X N : ℕ) (B U : ℝ) (z : Block) (j : Index) :=
  normalizedFee H N B U *
    loss e C₀ X (C82 z) (D82 z) (Y82 N U) (rate N j.2.1) (rate N j.2.2) *
    mix X N (top H B) (stretch N U) (divisorMajor ρ C X (Y82 N U))

theorem ratio_id (h : Stage H B) (hn : 0<N)
    (e C₀ ρ C U : ℝ) (X : ℕ) (z : Block) (j : Index) :
    finalBill e C₀ ρ C H X N B U z j = target H N ^ 2 * ratio82 e C₀ ρ C H X N B U z j := by
  unfold finalBill ratio82
  rw [←mul_assoc (target H N ^ 2),←mul_assoc (target H N ^ 2),←exact_ratio h hn]
  ring

theorem excess82 (B : ℝ) (sw : SW) (hk : 24≤k) {e C₀ ρ : ℝ}
    (hA : ABL e C₀) (hc : 0≤C₀) (hr : 0<ρ) :
    ∃ C : ℝ, 1≤C ∧
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f z j, Chart H X t M N b Q f ∧ z ∈ inputs H B ∧
        1 < ratio82 e C₀ ρ C H X N B (spanHz H N B k) z j := by
  obtain ⟨C,hC,hs⟩ := end82 B sw hk hA hc hr
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,stages B] with H he h
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,z,j,w,hz,hb⟩ := he hx hu hq ht hd
  rw [ratio_id h w.pos] at hb
  refine ⟨M,N,b,f,z,j,w,hz,?_⟩
  exact lt_of_not_ge fun he => hb.not_ge
    (mul_le_of_le_one_right (sq_nonneg _) he)

end MX82

