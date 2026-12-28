import Bill83
import Published83
open Finset Filter
noncomputable section
namespace MX83
open MX Real MX79
open MX80 MX81 MX82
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
theorem numeric83 (B : ℝ) (sw : SW) (hk : 24≤k) {e C₀ : ℝ} (hA : ABL83 e C₀)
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
  have ha := invoke83 hA hc h hm hz hp (chart_two h w) (span_pos h w.pos k).le W hi _ j hs
  have hh := pow_lt_pow_left₀ hb (by unfold target;positivity) (by decide : 2 ≠ 0)
  rw [mul_pow] at hh
  exact ⟨M,N,b,f,z,j,w,hz,hh.trans_le (mul_le_mul_of_nonneg_left ha (sq_nonneg _))⟩

theorem end83 (B : ℝ) (sw : SW) (hk : 24≤k) {e C₀ ρ : ℝ}
    (hA : ABL83 e C₀) (hc : 0≤C₀) (hr : 0<ρ) :
    ∃ C : ℝ, 1≤C ∧
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f z j, Chart H X t M N b Q f ∧ z ∈ inputs H B ∧
        target H N ^ 2 < finalBill e C₀ ρ C H X N B (spanHz H N B k) z j := by
  obtain ⟨C,hC,hs⟩ := small_divisors hr
  refine ⟨C,hC,?_⟩
  filter_upwards [numeric83 B sw hk hA hc,stages B,margin_large B] with H he h hm
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,z,j,w,hz,hb⟩ := he hx hu hq ht hd
  have hp : 0<X := by have := h.room.big;omega
  have hn := chart_two h w
  have hv := (span_pos h w.pos k).le
  have hy : 1≤Y82 N (spanHz H N B k) := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast w.pos)) (stretch_one N hv)
  obtain ⟨hd',_,hc',_⟩ := scales_final h hm hz
  have h₁ := (rate_range hn j.2.1).1
  have h₂ := (rate_range hn j.2.2).1
  have h₃ : 1 ≤ C82 z := hc'
  have h₄ : 1 ≤ D82 z := hd'
  refine ⟨M,N,b,f,z,j,w,hz,hb.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mix_bound h hm hu hn hv hz j _ (hs X _ hp hy))
      (by unfold MX82.loss;positivity)) (sq_nonneg _)

theorem excess83 (B : ℝ) (sw : SW) (hk : 24≤k) {e C₀ ρ : ℝ}
    (hA : ABL83 e C₀) (hc : 0≤C₀) (hr : 0<ρ) :
    ∃ C : ℝ, 1≤C ∧
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      2 * (H/logScale H^(9/4:ℝ)) < drift H X t Q →
      ∃ M N b f z j, Chart H X t M N b Q f ∧ z ∈ inputs H B ∧
        1 < ratio82 e C₀ ρ C H X N B (spanHz H N B k) z j := by
  obtain ⟨C,hC,hs⟩ := end83 B sw hk hA hc hr
  refine ⟨C,hC,?_⟩
  filter_upwards [hs,stages B] with H he h
  intro X t Q hx hu hq ht hd
  obtain ⟨M,N,b,f,z,j,w,hz,hb⟩ := he hx hu hq ht hd
  rw [ratio_id h w.pos] at hb
  refine ⟨M,N,b,f,z,j,w,hz,?_⟩
  exact lt_of_not_ge fun he => hb.not_ge
    (mul_le_of_le_one_right (sq_nonneg _) he)


def Analytic83 : Prop := ∃ C₀ : ℝ, 0≤C₀ ∧ ABL83 (1/100000) C₀

theorem drift83 (B : ℝ) (sw : SW) (abl : Analytic83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q : Finset ℕ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      drift H X t Q ≤ 2 * (H/logScale H^(9/4:ℝ)) := by
  obtain ⟨C₀,hc,hA⟩ := abl
  obtain ⟨C,hC,he⟩ := excess83 B sw (by decide : 24≤(100000:ℕ)) hA hc
    (by norm_num : (0:ℝ)<1/100000)
  filter_upwards [he,budgets B hC hc] with H h w
  intro X t Q hx hu hq ht
  by_contra! hd
  obtain ⟨M,N,b,f,z,j,hw,hz,hb⟩ := h hx hu hq ht hd
  apply hb.not_ge
  apply (ratio83 w hu hw hz j).trans
  exact Real.rpow_le_one_of_one_le_of_nonpos w.v.room (by norm_num)

end MX83

