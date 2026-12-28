import Aux57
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

/-- Auxiliary part B may be non-squarefree. The large denominator P is protected. -/
structure Level (N B W P A : ℕ) : Prop where
  prod : N = B*W
  sep : B.Coprime W
  square : Squarefree W
  base : P ∣ W
  shift : A.Coprime P
  hn : 0 < N
  ha : 0 < A

namespace Level
variable (l : Level N B W P A)
include l
theorem wp : 0 < W := Nat.pos_of_dvd_of_pos (l.prod.symm ▸ dvd_mul_left W B : W ∣ N) l.hn
theorem bp : 0 < B := Nat.pos_of_dvd_of_pos (l.prod.symm ▸ dvd_mul_right B W : B ∣ N) l.hn
theorem pp : 0 < P := Nat.pos_of_dvd_of_pos l.base l.wp
theorem cusp : W.gcd (N/W) = 1 := by
  rw [l.prod,Nat.mul_div_cancel _ l.wp]
  exact l.sep.symm
theorem denominator : P ∣ N := l.prod.symm ▸ dvd_mul_of_dvd_right l.base B

theorem conductor {c : ℕ} (h : c^2 ∣ N) : c^2 ∣ B := by
  have hc : c.Coprime W := by
    rw [Nat.coprime_iff_gcd_eq_one]
    let g := c.gcd W
    have hg : g^2 ∣ W := by
      have hh := (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left c W) 2).trans h
      rw [l.prod] at hh
      exact ((l.sep.symm.of_dvd_left (Nat.gcd_dvd_right c W)).pow_left 2).dvd_of_dvd_mul_left hh
    rw [sq] at hg
    exact Nat.isUnit_iff.mp (l.square g hg)
  rw [l.prod] at h
  exact (hc.pow_left 2).dvd_of_dvd_mul_right h

theorem protect (hb : b ∣ N) : b.gcd A * P ≤ N := by
  have dg := (Nat.gcd_dvd_left b A).trans hb
  have hc := l.shift.of_dvd_left (Nat.gcd_dvd_right b A)
  exact Nat.le_of_dvd l.hn (hc.mul_dvd_of_dvd_of_dvd dg l.denominator)

theorem scaled (hq : 0 < q) (he : q*R=N) (hb : b ∣ R) (_hp : 0 < b)
    {x : ℝ} (hx : 0 ≤ x) (hc : (smallB b A:ℝ)*x ≤ Z) :
    (b:ℝ)/R * (1+x/q) ≤ 1+Z/P := by
  have hr : 0 < R := Nat.pos_of_mul_pos_left (he.symm ▸ l.hn : 0 < q*R)
  have pp := l.pp
  have hv : (b:ℝ) ≤ R := by exact_mod_cast Nat.le_of_dvd hr hb
  have hd : b ∣ N := he ▸ dvd_mul_of_dvd_right hb q
  have hgp : (b.gcd A:ℝ)*P ≤ (q:ℝ)*R := by
    exact_mod_cast ((l.protect hd).trans_eq he.symm)
  have eb : (b.gcd A:ℝ)*smallB b A = b := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left b A)
  rw [mul_add,mul_one]
  refine add_le_add ((div_le_one (by positivity)).mpr hv) ?_
  rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (b.gcd A:ℝ)*P * ((smallB b A:ℝ)*x) := by rw [←eb];ring
    _ ≤ (q:ℝ)*R*Z := mul_le_mul hgp hc (by positivity) (by positivity)
    _ = _ := by ring
end Level

def energy (D : Finset ℕ) (v : ℕ → ℂ) := ∑ d ∈ D, ‖v d‖^2
theorem energy_nn (D : Finset ℕ) (v : ℕ → ℂ) : 0 ≤ energy D v := by unfold energy; positivity
theorem pull_le (D : Finset ℕ) (v : ℕ → ℂ) (b : ℕ) :
    energy (slice D b) (pull v b) ≤ energy D v := by
  let t (n : ℕ) := b*n
  have h : (slice D b).image t ⊆ D := image_subset_iff.mpr (fun _ h => slice_mem h)
  have hi : Set.InjOn t ↑(slice D b) := by
    intro x hx y hy he
    by_cases hb : b=0
    · have hu : x ∈ slice D b := hx
      have hv : y ∈ slice D b := hy
      simp [slice,hb] at hu hv
      grind
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hb) he
  have g := sum_le_sum_of_subset_of_nonneg (f:=fun n => ‖v n‖^2) h (fun _ _ _ => sq_nonneg _)
  rw [sum_image hi] at g
  exact g

theorem cs {ι : Type*} (S : Finset ι) (v : ι → ℂ) :
    ‖∑ n ∈ S, v n‖^2 ≤ S.card*∑ n ∈ S, ‖v n‖^2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖v i‖)

end MX58
