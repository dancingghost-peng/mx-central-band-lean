import Scale81
import Height81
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

def amount (N m : ℕ) (U : ℝ) :=
  (1024 * stretch N U^3*tau m)*(N:ℝ)^6*(1/m + 1/N)

theorem normalized (hn : 0<N) (hu : 0≤U) (hm : 0<m) :
    rawPrice N m U ≤ amount N m U :=
  scale_price hn hu hm (stretch_one N hu)
    (by linarith [stretch_mul hn U]) (add_le_add le_rfl
      (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)))

def weightCost (N : ℕ) (U : ℝ) :=
  1024 * stretch N U^3 * (N:ℝ)^6 * (1+stretch N U)

theorem weightCost_pos (N : ℕ) (hu : 0≤U) : 0 ≤ weightCost N U := by
  have := stretch_one N hu
  unfold weightCost; positivity

theorem per_divisor (hn : 0<N) (hb : b≤2*N) (hu : 0≤U) (hm : 0<m)
    (hm' : m ∣ X^j) (hd : D ⊆ other X N b q d S U)
    (hh : ∀ z ∈ D, (m:ℤ) ∣ delta81 q d z.1 z.2)
    (W : Duo → ℂ) (hw : ∀ z ∈ D, ‖W z‖ ≤ 1) (K : Finset Key) :
    (m:ℝ)^(7/32:ℝ) * (∑ a ∈ K, ‖push q d D W a‖^2) ≤ tau m * weightCost N U := by
  rcases D.eq_empty_or_nonempty with he|⟨z,hz⟩
  · have he' : ∀ a, push q d D W a = 0 := by simp [he,push,chosen_eq]
    simp only [he',norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      sum_const_zero,mul_zero]
    exact mul_nonneg (tn m) (weightCost_pos N hu)
  have hp : ∀ z ∈ D, Pair X N b q d S U z :=
    fun z hz => of_pair (mem_filter.mp (hd hz)).1
  have ha := (joint_energy hn hb hu hm hm' hp hh W hw K).trans (normalized hn hu hm)
  have hi := MX65.twist65 (b:=(m:ℝ)) (by exact_mod_cast hm) (by exact_mod_cast hn)
    (stretch_one N hu) (divisor_height hn hb (hd hz) (hh z hz))
  have ht := tn m
  have hr := stretch_one N hu
  apply (mul_le_mul_of_nonneg_left ha (by positivity : 0≤ (m:ℝ)^(7/32:ℝ))).trans
  unfold amount weightCost
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by ring)

def multiples (D : Finset Duo) (q d m : ℕ) :=
  D.filter fun z => (m:ℤ) ∣ delta81 q d z.1 z.2

theorem on_divisor (D : Finset Duo) (q d m : ℕ) (W : Duo → ℂ) (a : Key)
    (ha : (m:ℤ) ∣ a.2.2) :
    push q d (multiples D q d m) W a = push q d D W a := by
  simp only [push,chosen_eq,multiples]
  congr 1
  ext z
  simp only [mem_filter]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  rw [←h.2] at ha
  exact ha

theorem summed (hn : 0<N) (hb : b≤2*N) (hu : 0≤U)
    (hd : D ⊆ other X N b q d S U) (W : Duo → ℂ) (hw : ∀ z ∈ D, ‖W z‖ ≤ 1)
    (K : Finset Key) (J : Finset ℕ) (hj : ∀ m ∈ J, 0<m ∧ ∃ j : ℕ, m ∣ X^j) :
    (∑ m ∈ J, (m:ℝ)^(7/32:ℝ) *
      ∑ a ∈ K with (m:ℤ) ∣ a.2.2, ‖push q d D W a‖^2) ≤
      (∑ m ∈ J, tau m) * weightCost N U := by
  rw [sum_mul]
  apply sum_le_sum
  intro m hm
  obtain ⟨hp,j,hj⟩ := hj m hm
  have hs : multiples D q d m ⊆ D := filter_subset ..
  have ht := per_divisor hn hb hu hp hj (hs.trans hd) (fun z hz => (mem_filter.mp hz).2)
    W (fun z hz => hw z (hs hz)) (K.filter fun a => (m:ℤ) ∣ a.2.2)
  apply le_trans _ ht
  exact le_of_eq (congrArg (fun t : ℝ => (m:ℝ)^(7/32:ℝ)*t)
    (sum_congr rfl fun a ha => by rw [on_divisor _ _ _ _ _ _ (mem_filter.mp ha).2]))

end MX81

