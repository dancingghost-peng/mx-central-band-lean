import Slice58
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

theorem gcd_drop (hn : 0 < N) (hp : P ∣ N) (hs : A.Coprime P) (d : ℕ) :
    (A*d).gcd N * P ≤ N * d.gcd N := by
  let g := (A*d).gcd N
  have h : g ∣ N := Nat.gcd_dvd_right _ _
  have hx := Nat.pos_of_dvd_of_pos h hn
  have hl : g.gcd A * P ≤ N := Nat.le_of_dvd hn
    ((hs.of_dvd_left (Nat.gcd_dvd_right g A)).mul_dvd_of_dvd_of_dvd
      ((Nat.gcd_dvd_left _ _).trans h) hp)
  have hd := (cancel_old hx A d).1.mp (Nat.gcd_dvd_left _ _)
  have he : smallB g A ∣ N := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left g A)).trans h
  have he' := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right d hn) (Nat.dvd_gcd hd he)
  calc
    g * P = g.gcd A * P * smallB g A := by
      rw [mul_right_comm,show g.gcd A*smallB g A = g from Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    _ ≤ _ := Nat.mul_le_mul hl he'

theorem gcd_average (hn : 0 < N) (hp : P ∣ N) (hs : A.Coprime P) (hd : Band D Z) :
    ∑ d ∈ D, ((A*d).gcd N:ℝ)/N ≤ (2*Z/P)*N.divisors.card := by
  have h := levels (S:=D) (M:=⌊2*Z⌋₊) (P:=1) (by decide) hn (Nat.coprime_one_left N)
    (fun d hh => ⟨hd.pos d hh,Nat.le_floor (hd.2 d hh).2,one_dvd _⟩)
  rw [mul_one] at h
  have hp' := Nat.pos_of_dvd_of_pos hp hn
  have hz := hd.1
  have hh : ∑ d ∈ D, (d.gcd N:ℝ) ≤ (2*Z)*N.divisors.card := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ 2*Z))
      (Nat.cast_nonneg (α:=ℝ) N.divisors.card))
    exact_mod_cast h
  rw [div_mul_eq_mul_div]
  apply le_trans _ (div_le_div_of_nonneg_right hh (by positivity : (0:ℝ) ≤ P))
  rw [sum_div]
  apply sum_le_sum
  intro d _
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (N:ℝ)]
  exact_mod_cast gcd_drop hn hp hs d

/-- The corrected conductor condition of BK is c | M | N/c. Write M=c*m1*m2.
The coefficients in the final divisor sum include all unit-modulus twists and zeros. -/
structure ERow (N : ℕ) (C : ℝ) (ρ : ℕ → ℂ) where
  c : ℕ
  m1 : ℕ
  m2 : ℕ
  div : c^2*(m1*m2) ∣ N
  seed : ℕ → ℂ
  mag : ∀ n, 0 < n → ‖seed n‖ ≤ C
  coeff : ℕ → ℕ → ℕ → ℂ
  unit : ∀ n d u, ‖coeff n d u‖ ≤ 1
  formula : ∀ n, 0 < n → ρ n = seed n / ((Real.sqrt N * Real.sqrt (m1*m2:ℕ) : ℝ):ℂ) *
    ∑ d ∈ m2.divisors, if m1*d ∣ n then
      ((m1*d:ℕ):ℂ) * ∑ u ∈ (n/(m1*d)).divisors, coeff n d u else 0

variable {C : ℝ} {ρ : ℕ → ℂ}
namespace ERow
variable (r : ERow N C ρ)
theorem small (l : Level N B W P A) : r.c^2 ∣ B :=
  l.conductor ((dvd_mul_right ..).trans r.div)

def rep (hn : 0 < N) : Eisenstein (r.m1*r.m2) N C ρ := by
  have hq := Nat.pos_of_dvd_of_pos r.div hn
  have hm := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left hq)
  refine ⟨r.seed,fun n d u => if r.m1 ∣ d then r.coeff n (d/r.m1) u else 0,r.mag,?_,?_⟩
  · intro n d u
    split
    · apply r.unit
    simp
  intro n h
  rw [r.formula n h]
  congr 1
  let f := fun d : ℕ => if d ∣ n then (d:ℂ) * ∑ u ∈ (n/d).divisors,
    (if r.m1 ∣ d then r.coeff n (d/r.m1) u else 0) else 0
  change _ = ∑ d ∈ (r.m1*r.m2).divisors, f d
  have eq : ((r.m1*r.m2).divisors.filter fun d => r.m1 ∣ d) =
      r.m2.divisors.image (fun d => r.m1*d) := by
    ext d
    simp only [mem_filter,Nat.mem_divisors,mem_image]
    have h2 := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hq)
    constructor
    · rintro ⟨⟨hh,_⟩,z,rfl⟩
      exact ⟨z,⟨(Nat.mul_dvd_mul_iff_left hm).mp hh,h2.ne'⟩,rfl⟩
    · rintro ⟨z,⟨hz,_⟩,rfl⟩
      exact ⟨⟨Nat.mul_dvd_mul_left _ hz,(Nat.mul_pos hm h2).ne'⟩,dvd_mul_right ..⟩
  have ez : ∑ d ∈ (r.m1*r.m2).divisors, f d =
      ∑ d ∈ ((r.m1*r.m2).divisors.filter fun d => r.m1 ∣ d), f d := by
    symm
    apply sum_subset (filter_subset ..)
    intro d hd hd'
    have he : ¬r.m1 ∣ d := fun e => hd' (mem_filter.mpr ⟨hd,e⟩)
    simp [f,he]
  rw [ez,eq,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hm h)]
  apply sum_congr rfl
  intro d _
  simp only [f,if_pos (dvd_mul_right r.m1 d),Nat.mul_div_cancel_left _ hm]
end ERow

theorem continuous_column (r : ERow N C ρ) (hn : 0 < N) (hp : P ∣ N)
    (hs : A.Coprime P) (ha : 0 < A) (hd : Band D Z) (v : ℕ → ℂ) {U : ℝ}
    (ht : ∀ d ∈ D, ((A*d).divisors.card:ℝ) ≤ U) :
    ‖∑ d ∈ D, v d*ρ (A*d)‖^2 ≤ energy D v *
      ((C*N.divisors.card*U)^2*((2*Z/P)*N.divisors.card)) := by
  have hm := (dvd_mul_left (r.m1*r.m2) (r.c^2)).trans r.div
  have hc := (norm_nonneg _).trans (r.mag 1 (by decide))
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
  simp only [norm_mul]
  apply (sum_mul_sq_le_sq_mul_sq D (fun d => ‖v d‖) (fun d => ‖ρ (A*d)‖)).trans
  apply mul_le_mul_of_nonneg_left _ (energy_nn ..)
  apply le_trans _ (mul_le_mul_of_nonneg_left (gcd_average hn hp hs hd) (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro d h
  have e := eis_point (r.rep hn) (Nat.mul_pos ha (hd.pos d h)) (Nat.pos_of_dvd_of_pos hm hn) hn hm
  rw [←Real.sq_sqrt (by positivity : (0:ℝ) ≤ (((A*d).gcd N:ℝ)/N)),←mul_pow,Real.sqrt_div (by positivity)]
  apply pow_le_pow_left₀ (norm_nonneg _) (e.trans _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (divisors_le hm hn)) hc)
    (ht d h) (by positivity) (by positivity)) (by positivity)

end MX58
