import Geom84

open Finset Filter
noncomputable section
namespace MX84
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v l : ℕ} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

variable {q : ℕ} {x : Two}
def mid84 (H : ℕ) (i : Ax × Bool) (d : ℕ) := (5*(ns i.1 i.2).n*B)*(2*T H/(Qs d).n)
def billK84 (H : ℕ) (i : Ax × Bool) (d : ℕ) :=
  mid84 H i d^2*(10*(ms i.1).n/(Qs d).n)*(5*(Qs d).n*T H)
def onePair84 (H : ℕ) (i : Ax × Bool) (d : ℕ) :=
  ((ms i.1).n:ℝ)/(Qs d).n^2 * (T H^5*√(5*(ns i.1 i.2).n))
def mass84 (_H : ℕ) (i : Ax × Bool) := 5*((ns i.1 i.2).n:ℝ)*B
def cross84 (H : ℕ) (i : Ax × Bool) (d : ℕ) := mass84 H i*(mass84 H i*onePair84 H i d)
theorem all_scales (f : Geom84 H i d) (a : Room H) :
    (Qs d).n ≤ (ns i.1 i.2).n ∧ (ns i.1 i.2).n ≤ H ∧ 10*(Qs d).n < (ns i.1 i.2).n := by
  have h : (10:ℝ) < ((ns i.1 i.2).n:ℝ)/(Qs d).n := by
    apply lt_of_lt_of_le _ (f.data.rate)
    exact lt_of_lt_of_le (by linarith [a.large]) (le_self_pow₀ a.oneL (by decide))
  have hh : 10*(Qs d).n < (ns i.1 i.2).n := by
    exact_mod_cast (lt_div_iff₀ (by exact_mod_cast (Qs d).pos : 0 < ((Qs d).n:ℝ))).mp h
  exact ⟨by omega,(Nat.le_mul_of_pos_left _ (ms i.1).pos).trans (f.vol),hh⟩

theorem digits (f : Geom84 H i d) (h : q ∈ block (Qs d).n) :
    1 < q ∧ (Qs d).n ≤ 2*q ∧ q ≤ 5*(Qs d).n := by
  have ha := f.qmin
  have he := mem_Icc.mp h
  omega

theorem real_block (f : Geom84 H i d) :
    (Qs d).span.erase 1 = block (Qs d).n := by
  have hh : 1 ∉ block (Qs d).n := fun h => (lt_irrefl 1) (digits f h).1
  exact erase_eq_of_notMem hh

theorem pair_count (f : Geom84 H i d) :
    (((cell H X i.1 i.2 l hw κ).image inn).card:ℝ) ≤ 5*(ns i.1 i.2).n * B := by
  let S := (cell H X i.1 i.2 l hw κ).image inn
  have he : S.image times ⊆ (ns i.1 i.2).span := by
    intro n h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (inner_span hx).1.1
  have hb : ((S.image times).card:ℝ) ≤ 5*(ns i.1 i.2).n :=
    by exact_mod_cast (card_le_card he).trans (span_card _)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (zero_le_one.trans MX53.bp))
  rw [←nsmul_eq_mul,←sum_const]
  have h : (S.card:ℝ) = ∑ _x ∈ S, (1:ℝ) := by simp
  rw [h,←sum_fiberwise_of_maps_to (s:=S) (t:=S.image times) (g:=times)
    (fun x hx => mem_image_of_mem _ hx)]
  apply sum_le_sum
  intro n hn
  rw [sum_const,nsmul_eq_mul,mul_one]
  apply (MX53.fiber S n hn (fun x hx => Nat.zero_lt_one.trans (live_large hx).1)).trans
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
  exact few_inner f.room f.vol hx

theorem in_size (f : Geom84 H i d) (a : Room H) (h : x ∈ (cell H X i.1 i.2 l hw κ).image inn) :
    5*(Qs d).n < times x ∧ times x ≤ 5*(ns i.1 i.2).n ∧ times x ≤ 25*H := by
  have ht := mem_Icc.mp (inner_span h).1.1
  have := all_scales f a
  omega

theorem phi_le (f : Geom84 H i d) (a : Room H) (hs : Divs H) (h : q ∈ block (Qs d).n) :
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

theorem center_le (f : Geom84 H i d) (a : Room H) (hs : Divs H) (h : q ∈ block (Qs d).n) :
    ‖(MX19.center (cell H X i.1 i.2 l hw κ) q:ℂ)‖ ≤ mid84 H i d := by
  have hp : 0 ≤ T H := zero_le_one.trans (tlarge a)
  rw [Complex.norm_real,Real.norm_eq_abs,MX19.center,abs_of_nonneg (sum_nonneg fun _ _ =>
    by split <;> positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (pair_count (hw:=hw) (X:=X) (κ:=κ) (l:=l) f) (by positivity :
    0 ≤ 2*T H/(Qs d).n))
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x _
  split
  · exact phi_le f a hs h
  positivity

structure Ctx84 (H : ℕ) (i : Ax × Bool) (d X : ℕ) : Prop where
  ok : Room H
  geom : Nonempty (Geom84 H i d)
  lo : H ≤ X
  hi : X < 2*H
  divs : Divs H
  reg : Regular H
  fine : Tight H
  ready : Can H
  weil : Spec.Weil42
  prep : Prep H MX52.order

theorem pair_crude (f : Geom84 H i d) (a : Room H) :
    (((cell H X i.1 i.2 l hw κ).image inn).card:ℝ) ≤ (H:ℝ)^2 := by
  apply (pair_count f).trans
  rw [mul_comm 5,mul_assoc,sq]
  exact mul_le_mul (by exact_mod_cast (all_scales f a).2.1) (high_room a).1
    (by unfold B;positivity) (by positivity)

theorem qcrude (f : Geom84 H i d) (a : Room H) :
    ((block (Qs d).n).card:ℝ) ≤ (H:ℝ)^2 ∧
    ∀ q ∈ block (Qs d).n, ((units q).card:ℝ) ≤ (H:ℝ)^2 := by
  have ht : 5*((Qs d).n:ℝ) ≤ (H:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith [(high_room a).2.1]) (by exact_mod_cast
      ((all_scales f a).1.trans (all_scales f a).2.1)) (by positivity) (by positivity)
  exact ⟨le_trans (by exact_mod_cast span_card (Qs d) :
    ((block (Qs d).n).card:ℝ) ≤ 5*(Qs d).n) ht,fun q h => le_trans (by
      rw [unit_card];exact_mod_cast ((Nat.totient_le q).trans (digits f h).2.2) :
      ((units q).card:ℝ) ≤ 5*(Qs d).n) ht⟩

theorem crude_center (f : Geom84 H i d) (a : Room H) {q : ℕ} (h : q ∈ block (Qs d).n) :
    ‖(MX19.center (cell H X i.1 i.2 l hw κ) q:ℂ)‖ ≤ (H:ℝ)^2 := by
  have hv := digits f h
  have hp : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  rw [Complex.norm_real,Real.norm_eq_abs,MX19.center,abs_of_nonneg (sum_nonneg fun _ _ =>
    by split <;> positivity)]
  apply le_trans _ (pair_crude (hw:=hw) (X:=X) (κ:=κ) (l:=l) f a)
  apply le_trans (b:= ∑ _x ∈ (cell H X i.1 i.2 l hw κ).image inn, (1:ℝ))
  · apply sum_le_sum
    intro x _
    split
    · exact one_div_le_one_div_of_le (by norm_num) hp |>.trans (by norm_num)
    norm_num
  simp

end MX84

