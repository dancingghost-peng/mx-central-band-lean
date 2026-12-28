import Slice81
import Fibers81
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
variable {x y x' y' : Trip} {z z' : Trip × Trip} {D : Finset (Trip × Trip)}

def number (N m : ℕ) (U : ℝ) :=
  (4*(N:ℝ)^2 + 16*U*(N:ℝ)^2*tau m/m) * (8*(N:ℝ)^2*U)

theorem count_dvd (hb : b≤2*N) (hu : 0≤U) (hm : 0<m) (hm' : m ∣ X^j)
    (hd : ∀ z ∈ D, Pair X N b q d S U z)
    (hh : ∀ z ∈ D, (m:ℤ) ∣ delta81 q d z.1 z.2) :
    (D.card:ℝ) ≤ number N m U := by
  let Y := support X N b q d S U
  let F := fun a : ℕ × ℕ => 1+2*U*(m.gcd (diff a.1 a.2):ℝ)/m
  have he : ∑ a ∈ goodPairs N, F a ≤ 4*(N:ℝ)^2 + 16*U*(N:ℝ)^2*tau m/m := by
    simp only [F,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,←sum_div,←mul_sum]
    refine add_le_add (good_card N) ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (gap_count N hm) (by positivity : (0:ℝ) ≤ 2*U)).trans_eq
      (by ring)
  have hf : ∀ z ∈ D, forget z ∈ goodPairs N ×ˢ Y := by
    intro z hz
    exact mem_product.mpr ⟨in_range hb (hd z hz).l, row_iff.mpr (hd z hz).r⟩
  rw [count_map forget hf,sum_product]
  apply le_trans (b:=∑ a ∈ goodPairs N, ∑ _y ∈ Y, F a)
  · apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro y _
    exact one_slice hm hm' hd hh hu a.1 a.2 y
  simp only [sum_const,nsmul_eq_mul,←mul_sum]
  rw [mul_comm]
  have := tn m
  exact mul_le_mul he (count_support hb hu X q d S) (by positivity) (by positivity)

def rawPrice (N m : ℕ) (U : ℝ) :=
  2*(8*U*(16*(N:ℝ)^2*U^2)) + 2*(4*(1+2*U/N)*number N m U)

theorem add_push (D : Finset Duo) (q d : ℕ) (W : Duo → ℂ) (a : Key) :
    push q d D W a = push q d (D.filter twin) W a + push q d (D.filter (fun z => ¬twin z)) W a := by
  simp only [push,chosen_eq]
  have he (P : Duo → Prop) [DecidablePred P] :
      ((D.filter P).filter fun z => rank q d z=a) =
        ((D.filter fun z => rank q d z=a).filter P) := by
    ext i;simp only [mem_filter];tauto
  rw [he twin,he (fun z => ¬twin z),sum_filter_add_sum_filter_not]

theorem joint_energy (hn : 0<N) (hb : b≤2*N) (hu : 0≤U) (hm : 0<m) (hm' : m ∣ X^j)
    (hd : ∀ z ∈ D, Pair X N b q d S U z) (hh : ∀ z ∈ D, (m:ℤ) ∣ delta81 q d z.1 z.2)
    (W : Duo → ℂ) (hw : ∀ z ∈ D, ‖W z‖ ≤ 1) (K : Finset Key) :
    ∑ a ∈ K, ‖push q d D W a‖^2 ≤ rawPrice N m U := by
  let C := D.filter twin
  let F := D.filter fun z => ¬twin z
  have hC (z) (hz : z∈C) := hd z (mem_filter.mp hz).1
  have hF (z) (hz : z∈F) := hd z (mem_filter.mp hz).1
  have ha := (energy_basic hn hu hC W (fun z hz => hw z (mem_filter.mp hz).1) K).trans
    (mul_le_mul_of_nonneg_left (count_twins hb hu hC (fun z hz => (mem_filter.mp hz).2)) (by positivity))
  have hs := (energy_regular hn hu hF (fun z hz => (mem_filter.mp hz).2)
    W (fun z hz => hw z (mem_filter.mp hz).1) K).trans (mul_le_mul_of_nonneg_left
      (count_dvd hb hu hm hm' hF (fun z hz => hh z (mem_filter.mp hz).1)) (by positivity))
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ)≤2)))
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [add_push]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
  change (‖push q d C W a‖+‖push q d F W a‖)^2 ≤ _
  nlinarith [sq_nonneg (‖push q d C W a‖-‖push q d F W a‖)]

end MX81

