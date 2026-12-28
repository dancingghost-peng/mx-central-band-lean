import Flow66
import Hit66
open Finset Filter
noncomputable section
namespace MX66P
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX59 MX58 MX66 MX66G MX66J
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000


def toOriginal {s : Scene} {H : ℕ} (p : Plain s H) : s.Original H :=
  fun i w hw => p i w hw (all_squarefree s i w hw)

theorem floorRate {Y N D : ℝ} {H : ℕ}
    (hp : 0 < MX66.poly H 1200) (hd : 0 ≤ D)
    (h : (MX66.poly H 1200:ℝ)*Y^2 ≤ D*N^4) :
    (Real.log H)^600 * Y ≤ Real.sqrt (2*D)*N^2 := by
  have hc : 1 ≤ (MX66.poly H 1200:ℝ) := by exact_mod_cast hp
  have he : Real.log H^1200 ≤ 2*(MX66.poly H 1200:ℝ) := by
    have := Nat.lt_floor_add_one (Real.log H^1200)
    unfold MX66.poly at *
    linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,←pow_mul,show 600*2=1200 by decide,mul_pow,Real.sq_sqrt (by positivity),
    ←pow_mul,show 2*2=4 by decide]
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans (by linarith)

/-- Uniform post-Cauchy numerator for the original dyadic label, with subintervals
on all three inner axes, retaining both ordered lifts and the actual auxiliary band. -/
theorem logProduct66 (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      let L := MX66.poly H 1200
      0 < L ∧ ∃ hl : 2*(L:ℝ) ≤ speed H,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Witness H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ bands Q)
        (hx : H ≤ X) (_ : X < 2*H) (a b : Four) (u : Bool),
      Nonempty (Frame H (box e u) d) ∧
      ∀ f : Frame H (box e u) d,
        let s := scene f (actual f X a.j b.j) hx (rad63 H (box e u) d L)
          (bandPrimes X L) (prime63 f hl X)
        Plain s H →
        (Real.log H)^600 * ‖raw s (part H X e a b u)‖ ≤ D*(s.N.n:ℝ)^2 := by
  obtain ⟨D,hd,h⟩ := product63 B
  refine ⟨Real.sqrt (2*D),by positivity,?_⟩
  filter_upwards [h,poly_range 1200] with H h h'
  refine ⟨h'.1,h'.2,?_⟩
  intro e Q d X w hm hq hb hx hu a b u
  obtain ⟨hf,he⟩ := h w hm hq hb hx hu h'.1 h'.2 a b u
  exact ⟨hf,fun f o => floorRate h'.1 hd (he f (toOriginal o))⟩


/-- Averaging over *all* auxiliary primes before the first dispersion.
The factor on the left is the number of primes, not the number coprime to q. -/
theorem first66 {ι : Type} {q : ℕ} [NeZero q] (c : ι → ℕ) [∀ i, NeZero (c i)]
    (I : Finset ι) (C : ℕ) (hc : ∀ i ∈ I, (c i).Prime ∧ c i ≤ 2*C)
    (y : ℕ → (ZMod q)ˣ) (b : ℕ → ℝ) (M : Finset ℕ)
    (a : (i : ι) → (ZMod (c i*q))ˣ → ℝ) (E : ℕ → ℝ)
    (he : ∀ i ∈ I, ∀ m ∈ M, E m =
      (∑ x ∈ MX65.fiber (MX65.down (c i) q) (y m), a i x) -
        (∑ g, a i g)/(q.totient:ℝ)) :
    (I.card:ℝ)*(∑ m ∈ M, b m * E m)^2 ≤
      (∑ m ∈ M, b m ^ 2) * ((2*C:ℝ)*∑ i ∈ I, ∑ m ∈ M, MX65.lifted (c i) q (y m) (a i)) := by
  have hf (i : ι) (hi : i ∈ I) : (∑ m ∈ M, b m * E m)^2 ≤
      (∑ m ∈ M, b m ^ 2) * ((2*C:ℝ)*∑ m ∈ M, MX65.lifted (c i) q (y m) (a i)) := by
    apply (sum_mul_sq_le_sq_mul_sq M b E).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    apply sum_le_sum
    intro m hm
    rw [he i hi m hm]
    apply (MX65.lift_square (hc i hi).1 (y m) (a i)).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hc i hi).2) (by unfold MX65.lifted;positivity)
  have h := sum_le_sum hf
  rw [sum_const,nsmul_eq_mul,←mul_sum,←mul_sum] at h
  exact h
end MX66P
