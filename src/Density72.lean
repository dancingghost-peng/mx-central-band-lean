import Harmonic72
import Mathlib.NumberTheory.Chebyshev
open Finset Filter
noncomputable section
namespace MX72
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX53 (Room)
open Real
variable {A : ℝ}

def bigP (H : ℕ) (x : ℝ) := (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ cut H < p)
def seg (H : ℕ) (x : ℝ) := (roughs H).filter (fun m : ℕ => 1 < m ∧ (m:ℝ) ≤ x)
def Y : ℝ := 128 * MX53.B

theorem bigP_bound (a : Room H) (ha : 0 ≤ A) :
    ((bigP H A).card:ℝ) ≤ 64*A/logScale H := by
  have hh : (2:ℝ) ≤ H := by exact_mod_cast a.big
  have hp : (0:ℝ) < H := by linarith
  have hl : logScale H ≤ 2*log H := by
    rw [logScale,log_mul (by norm_num) hp.ne']
    linarith [log_le_log (by norm_num) hh]
  have hx : (↑(bigP H A).card:ℝ)*(logScale H / 16) ≤ Chebyshev.theta A := by
    rw [←nsmul_eq_mul,←sum_const,Chebyshev.theta]
    apply le_trans (b:=∑ p ∈ bigP H A, log ↑p)
    · apply sum_le_sum
      intro p hm
      have he := (mem_filter.mp hm).2.2
      have h := log_lt_log (by unfold cut;positivity) he
      rw [cut,log_rpow hp] at h
      linarith [a.one]
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun p h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    exact fun p h _ => log_nonneg (by exact_mod_cast (mem_filter.mp h).2.one_lt.le)
  apply (le_div_iff₀ a.pos).mpr
  have he := hx.trans (Chebyshev.theta_le_log4_mul_x ha)
  have hu : log 4 ≤ 4 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith [mul_le_mul_of_nonneg_right hu ha]

theorem split_rough (H : ℕ) (A : ℝ) :
    seg H A ⊆ (roughs H).biUnion fun d : ℕ => (bigP H (A/d)).image (fun p : ℕ => d*p) := by
  intro n hn
  obtain ⟨he,h1,hx⟩ := mem_filter.mp hn
  obtain ⟨hh,hr⟩ := mem_filter.mp he
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h1.ne'
  have h := hr p (Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩)
  obtain ⟨d,rfl⟩ := hpn
  have hd : 0 < d := Nat.pos_of_ne_zero (right_ne_zero_of_mul (by omega : p*d ≠ 0))
  have hdiv : d ∣ p*d := dvd_mul_left _ _
  refine mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,
    (Nat.le_of_dvd (by omega) hdiv).trans (mem_Icc.mp hh).2⟩,rough_div hr hdiv (by omega)⟩,
    mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,?_⟩,hp,h⟩,mul_comm _ _⟩⟩
  exact Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by rw [←Nat.cast_mul];exact hx))

theorem density (a : Room H) (ha : 0 ≤ A) :
    ((seg H A).card:ℝ) ≤ Y*A/logScale H := by
  apply (Nat.cast_le.mpr (card_le_card (split_rough H A))).trans
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ d ∈ roughs H, 64*A/logScale H*(1/(d:ℝ)) := by
      apply sum_le_sum
      intro d _
      apply (Nat.cast_le.mpr card_image_le).trans
      apply (bigP_bound a (show 0 ≤ A/d by positivity)).trans
      apply le_of_eq;ring
    _ ≤ Y*A/logScale H := by
      have := a.pos
      rw [←mul_sum]
      exact (mul_le_mul_of_nonneg_left (harmonic a) (show 0 ≤ 64*A/logScale H by positivity)).trans
        (by unfold Y;apply le_of_eq;ring)
end MX72
