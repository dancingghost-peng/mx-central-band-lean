import Harmonic54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
open MX52 MX52A

variable {x : Two} {q : ℕ}

theorem all_scales (f : Frame H i d) (a : Room H) :
    (Qs d).n ≤ (N H i).n ∧ (N H i).n ≤ H ∧ 10*(Qs d).n < (N H i).n := by
  have h : (10:ℝ) < ((N H i).n:ℝ)/(Qs d).n := by
    apply lt_of_lt_of_le _ (a.drift.trans (lower_rate f))
    exact lt_of_lt_of_le (by linarith [a.large]) (le_self_pow₀ a.oneL (by decide))
  have hh : 10*(Qs d).n < (N H i).n := by
    exact_mod_cast (lt_div_iff₀ (by exact_mod_cast (Qs d).pos : 0 < ((Qs d).n:ℝ))).mp h
  exact ⟨by omega,(Nat.le_mul_of_pos_left _ (M H i).pos).trans (MX53.volume f),hh⟩

theorem digits (f : Frame H i d) (h : q ∈ block (Qs d).n) :
    1 < q ∧ (Qs d).n ≤ 2*q ∧ q ≤ 5*(Qs d).n := by
  have ha := f.location.1
  have he := mem_Icc.mp h
  omega

theorem real_block (f : Frame H i d) :
    (Qs d).span.erase 1 = block (Qs d).n := by
  have hh : 1 ∉ block (Qs d).n := fun h => (lt_irrefl 1) (digits f h).1
  exact erase_eq_of_notMem hh

theorem pair_count (f : Frame H i d) :
    (((cell H i hw X κ).image inn).card:ℝ) ≤ 5*(N H i).n * B := by
  let S := (cell H i hw X κ).image inn
  have he : S.image times ⊆ (N H i).span := by
    intro n h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (live hx).2.2.2
  have hb : ((S.image times).card:ℝ) ≤ 5*(N H i).n :=
    by exact_mod_cast (card_le_card he).trans (span_card _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (zero_le_one.trans MX53.bp))
  rw [←nsmul_eq_mul,←sum_const]
  have h : (S.card:ℝ) = ∑ _x ∈ S, (1:ℝ) := by simp
  rw [h,←sum_fiberwise_of_maps_to (s:=S) (t:=S.image times) (g:=times)
    (fun x hx => mem_image_of_mem _ hx)]
  apply sum_le_sum
  intro n hn
  rw [sum_const,nsmul_eq_mul,mul_one]
  apply (MX53.fiber S n hn (fun x hx => Nat.zero_lt_one.trans (live hx).1)).trans
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  exact inn_tau f hx

theorem tlarge (a : Room H) : 1 ≤ T H := (one_le_pow₀ a.oneL).trans a.drift
theorem in_size (f : Frame H i d) (a : Room H) (h : x ∈ (cell H i hw X κ).image inn) :
    5*(Qs d).n < times x ∧ times x ≤ 5*(N H i).n ∧ times x ≤ 25*H := by
  have ht := mem_Icc.mp (live h).2.2.2
  have := all_scales f a
  omega

theorem phi_le (f : Frame H i d) (a : Room H) (hs : Divs H) (h : q ∈ block (Qs d).n) :
    1/(q.totient:ℝ) ≤ 2*T H/(Qs d).n := by
  have hh := digits f h
  have hp : 0 < q := by omega
  have hf := Nat.totient_pos.mpr hp
  have he : q ≤ q.divisors.card*q.totient := by
    calc
      _ = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient _).symm
      _ ≤ ∑ _ ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd hf (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by rw [sum_const,smul_eq_mul]
  have ht : q ≤ H^8 := by
    have := all_scales f a
    have hb := f.big
    have h₁ : 5*H ≤ H^3 := by nlinarith [Nat.mul_le_mul_right H (show 5 ≤ H^2 by nlinarith)]
    exact (show q ≤ H^3 by omega).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hq := (Qs d).pos
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul, mul_assoc]
  exact le_trans (by exact_mod_cast (hh.2.1.trans (Nat.mul_le_mul_left 2 he)) :
    ((Qs d).n:ℝ) ≤ 2*(q.divisors.card*(q.totient:ℝ))) (by gcongr; exact hs _ ht)

def mid (H i d : ℕ) := (5*(N H i).n*B)*(2*T H/(Qs d).n)
theorem center_le (f : Frame H i d) (a : Room H) (hs : Divs H) (h : q ∈ block (Qs d).n) :
    ‖(MX19.center (cell H i hw X κ) q:ℂ)‖ ≤ mid H i d := by
  have hp : 0 ≤ T H := zero_le_one.trans (tlarge a)
  rw [Complex.norm_real,Real.norm_eq_abs,MX19.center,abs_of_nonneg (sum_nonneg fun _ _ =>
    by split <;> positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pair_count (hw:=hw) (X:=X) (κ:=κ) f) (by positivity :
    0 ≤ 2*T H/(Qs d).n))
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x _
  split
  · exact phi_le f a hs h
  positivity

end MX54
