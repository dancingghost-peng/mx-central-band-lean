import Dilate19
open Finset
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MX18
open scoped ContDiff

structure NewLevel (level : ℕ) where
  T : ℝ
  C : ℝ
  m : ℂ → ℂ
  I : Finset ℕ
  w : ℕ → ℝ
  ν : ℕ → ℝ
  eig : ℕ → ℕ → ℝ
  ht : 1 ≤ T
  hk : ContDiff ℝ ∞ (logKernel T)
  mg : MellinData (logKernel T) m C
  tr : FullTrace level (logKernel T) I (tracedWeight w ν T) eig (diagonalT T)
  hw : ∀ i ∈ I, 0 ≤ w i
  hν : ∀ i ∈ I, -(7/64)^2 ≤ ν i ∧ ν i ≤ T^2
  mul : ∀ i ∈ I, Forward level (eig i)

namespace NewLevel
variable {level P r x : ℕ} {D S : Finset ℕ} {Y Z V : ℝ} {p : Test}
  (f : NewLevel level)

def pointPrice (x : ℕ) :=
  (diagonalT f.T + realEntry level (logKernel f.T) x x) / floorT

theorem point (hx : 0 < x) :
    ∑ i ∈ f.I, f.w i * (f.eig i x)^2 ≤ f.pointPrice x := by
  rw [pointPrice,le_div_iff₀ floorT_pos,sum_mul]
  apply le_trans _ (f.tr.tr.point hx)
  apply sum_le_sum
  intro i hi
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (floor_le f.ht (f.hν i hi)) (f.hw i hi)) (sq_nonneg _)

def price (b : MX18.Box level P r Y Z D S p) (V : ℝ) :=
  (diagonalT f.T * (b.W * ((D.card:ℝ)*S.card*V^2)) +
   (D.card:ℝ)^2 * ((32*((b.L:ℝ)+1)*b.U*tauMax b.N*testCost p p.dual f.C)/P *
      (Y^2+4*r*Z*Y))) / floorT

def mixed (x : ℕ) (D S : Finset ℕ) (v w : ℕ → ℂ) :=
  ∑ i ∈ f.I, f.w i * |f.eig i x| * ‖col D v (f.eig i) * col S w (f.eig i)‖

def retainedPrice (b : MX18.Box level P r Y Z D S p) (x : ℕ) (V : ℝ) :=
  ∑ e ∈ (goodDiv level D).attach,
    Real.sqrt (f.pointPrice x * f.price (shrink b (good_pos e.property) (good_pos e.property)) V)

theorem retained (b : MX18.Box level P r Y Z D S p) (hx : 0 < x)
    (a : ℤ) (v : ℕ → ℂ) (hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (hV : ∀ l ∈ S, ‖p.read (l/Y)‖ ≤ V) :
    f.mixed x D S v (axisWeight p Y r a) ≤ f.retainedPrice b x V := by
  let w := axisWeight p Y r a
  let J := fun e i => joined (slice D e) (slice S e) (pull v e) (pull w e) (f.eig i)
  let E := goodDiv level D
  calc
    _ ≤ ∑ i ∈ f.I, ∑ e ∈ E.attach, f.w i * |f.eig i x| * ‖J e.val i‖ := by
      apply sum_le_sum
      intro i hi
      rw [multiply (f.mul i hi) (fun d h => (b.hd d h).1) b.hs, ← mul_sum]
      rw [sum_attach E (fun e => ‖J e i‖)]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (mul_nonneg (f.hw i hi) (abs_nonneg _))
    _ ≤ _ := by
      rw [sum_comm,retainedPrice]
      apply sum_le_sum
      intro e _
      have he := good_pos e.property
      let B := shrink b he he
      have hV' (l : ℕ) (hl : l ∈ slice S e.val) : ‖p.read (l/(Y/e.val))‖ ≤ V := by
        rw [div_div_eq_mul_div,mul_comm (l:ℝ),← Nat.cast_mul]
        exact hV _ (slice_mem hl)
      have h18 := moment18 B f.ht f.hk f.mg f.tr f.hw f.hν (a*e.val)
        (pull v e.val) (fun _ h => hv _ (slice_mem h)) hV'
      have hj : ∑ i ∈ f.I, f.w i * (‖J e.val i‖ * 1)^2 ≤ f.price B V := by
        simp only [J,w,pull_axis p b.pos.1 b.pos.2.2 he,mul_one,joined]
        exact h18
      apply Real.le_sqrt_of_sq_le
      simpa using spectral_pair f.I f.w (fun i => f.eig i x) (fun i => ‖J e.val i‖)
        (fun _ => 1) f.hw (f.point hx) hj
end NewLevel
end MX19
