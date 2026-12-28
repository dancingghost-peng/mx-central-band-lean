import MergedB87

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v : ℕ} {l : Picks} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

open MX19.Estimate.Spec MX19.Bands23 MX19.Track23
structure Geom84 (H : ℕ) (i : Ax × Bool) (d : ℕ) where
  z : ℝ
  b : ℝ
  w : ℝ
  data : MX87B.Lengths87 H i.1 i.2 d z b w
  vol : MX83.size3 i.1 i.2 ≤ H
  lower : (H:ℝ)/logScale H^20 < 16 * (MX83.size3 i.1 i.2:ℝ)
  room : Room H

def cutoff84 (H : ℕ) (i : Ax × Bool) (d : ℕ) :=
  ⌊(Qs d).n*(H:ℝ)^α/(ms i.1).n⌋₊
def modes84 (H : ℕ) (i : Ax × Bool) (d : ℕ) := (frequencies (cutoff84 H i d)).erase 0
theorem mode84 {h : ℤ} (hh : h ∈ modes84 H i d) :
    0 < h.natAbs ∧ h.natAbs ≤ cutoff84 H i d := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hh
  have := mem_Icc.mp hm
  omega

namespace Geom84
variable (s : Geom84 H i d)
abbrev big := s.data.big
abbrev tiny := s.data.tiny
abbrev box := s.data.box
include s
theorem h : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by have := s.big;omega)
set_option linter.unusedSectionVars false in
theorem jp : 0 < MX83.jBase i.1 := MX87B.jp _
theorem qmin : 4 ≤ (Qs d).n := by
  have hh := s.h
  have hu : logb H 4 ≤ 2*ε := by
    rw [show (4:ℝ)=2*2 by norm_num,logb_mul (by norm_num) (by norm_num)]
    linarith [s.tiny]
  have hq := (Qs d).pos
  have hq₀ := s.data.q.1
  have ht : (4:ℝ) ≤ (Qs d).n := (logb_le_logb hh (by norm_num) (by positivity)).mp
    (by unfold ε at *; linarith)
  exact_mod_cast ht

theorem first_info :
    let U := cutoff84 H i d
    0 < U ∧ (U:ℝ)*(ms i.1).n ≤ (Qs d).n*(H:ℝ)^α ∧
    logb H U ≤ s.z+s.b-1/2+10*ε ∧ U ≤ ⌊MX48.cut H⌋₊ ∧ 2*U < MX83.jBase i.1 := by
  intro U
  have hh := s.h
  have hp := zero_lt_one.trans hh
  have hm := (ms i.1).pos
  have hq := (Qs d).pos
  have hj := s.jp
  have h₁ : 0 < U := by
    apply Nat.floor_pos.mpr
    rw [le_div_iff₀ (by positivity),one_mul]
    exact (Nat.cast_le.mpr s.data.mq).trans
      (le_mul_of_one_le_right (by positivity) (one_le_rpow hh.le (by unfold α; norm_num)))
  have h₂ : (U:ℝ)*(ms i.1).n ≤ (Qs d).n*(H:ℝ)^α :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have h₃ : logb H U ≤ s.z+s.b-1/2+10*ε := by
    rw [← logb_le_logb hh (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity),logb_rpow hp hh.ne'] at h₂
    have := s.data.q.2
    have : s.w-2*ε ≤ logb H (ms i.1).n := s.data.Ml
    have := s.box.total
    unfold ε α at *
    linarith
  obtain ⟨_,_,h₄,h₅,_⟩ := MXB72.lengths s.box
  refine ⟨h₁,h₂,h₃,?_,?_⟩
  · apply Nat.le_floor
    rw [MX48.cut,← logb_le_iff_le_rpow hh (by positivity)]
    unfold ε at *
    linarith
  · have h₆ : 2*(U:ℝ) < MX83.jBase i.1 := by
      by_contra! h
      have ht := logb_le_logb_of_le hh (by positivity) h
      rw [logb_mul (by norm_num) (by positivity)] at ht
      have := s.data.Jl
      have := s.tiny
      unfold ε at *
      linarith
    exact_mod_cast h₆


end Geom84

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v : ℕ} {l : Picks} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

variable {Q : Finset ℕ} {hq : ∀ q ∈ Q,1 < q} {R : ℕ}
theorem bounds84 {z : Two} (hz : z ∈ (cell H X i.1 i.2 l hw κ).image inn) :
    times z ≤ 4*(ns i.1 i.2).n ∧ rough (MX48.cut H) z.1 := by
  obtain ⟨hn,hp,_⟩ := live hz
  have hk := (MX87B.insideK _ hn).2
  have hj : z.2 < 2*MX83.jBase i.1 := (mem_Ico.mp (mem_filter.mp hp).1).2
  refine ⟨?_,(MX87B.klim (mem_filter.mp hn).1).2.2.2⟩
  exact (Nat.mul_le_mul hk.le hj.le).trans (by simp only [ns]; exact le_of_eq (by ring))

theorem rec84 {x : Rec} (hx : x ∈ records (cover H X i.1 i.2 l hw κ hq d) R) :
    ((R:ℤ) < x.r ∨ x.r < -(R:ℤ)) ∧ x.r.natAbs * (Qs d).n ≤ 8*(ns i.1 i.2).n ∧
      (0 < x.k ∧ rough (MX48.cut H) x.k) := by
  obtain ⟨hm,hf⟩ := mem_filter.mp hx
  obtain ⟨hq',hy⟩ := mem_sigma.mp hm
  have hl : ((Qs d).n+1)/2 ≤ x.1 := (mem_Icc.mp (mem_erase.mp hq').2).1
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_sigma.mp hy).2
  have h₁ : x.n ≤ 4*(ns i.1 i.2).n := (bounds84 (i:=i) (mem_filter.mp ha).1).1
  have h₂ : x.k*x.j ≤ 4*(ns i.1 i.2).n := (bounds84 (i:=i) (mem_filter.mp hb).1).1
  have he := (constraints hx).1
  rw [← Nat.cast_mul] at he
  have hu : (x.r*(x.1:ℤ)).natAbs ≤ 4*(ns i.1 i.2).n := by omega
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hu
  refine ⟨?_,?_,⟨(MX87B.klim (mem_filter.mp (live (mem_filter.mp hb).1).1).1).1,(bounds84 (i:=i) (mem_filter.mp hb).1).2⟩⟩
  · by_contra! hr
    have h₃ := mul_le_mul_of_nonneg_right hr.1 (Int.natCast_nonneg x.1)
    have h₄ := mul_le_mul_of_nonneg_right hr.2 (Int.natCast_nonneg x.1)
    rw [neg_mul] at h₄
    rw [mul_comm (R:ℤ),← Nat.cast_mul] at h₃ h₄
    exact hf (show x.n ≤ x.k*x.j+x.1*R ∧ x.k*x.j ≤ x.n+x.1*R from by omega)
  · have h₃ := Nat.mul_le_mul_left x.r.natAbs (show (Qs d).n ≤ 2*x.1 by omega)
    rw [mul_left_comm] at h₃
    omega


theorem narrow84 (f : Geom84 H i d) : 8*(ns i.1 i.2).n ≤ ⌊MX48.cut H⌋₊*(Qs d).n := by
  have hh := f.h
  have hj := f.jp
  have hk := (ks i.1 i.2).pos
  have hq := (Qs d).pos
  have hq₀ := f.data.q.1
  have hg := (MXB72.lengths f.box).2.2.1
  have hs : 2*8*((ns i.1 i.2).n:ℝ)/(Qs d).n ≤ MX48.cut H := by
    rw [show (ns i.1 i.2).n = (ks i.1 i.2).n * MX83.jBase i.1 from rfl,Nat.cast_mul,MX48.cut,
      ← logb_le_iff_le_rpow hh (by positivity),logb_div (by positivity) (by positivity),
      logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity)]
    have ht : logb H (2*8) ≤ 4*ε := by
      rw [show (2:ℝ)*8=2^4 by norm_num,logb_pow];push_cast;linarith [f.tiny]
    rw [logb_mul (by norm_num) (by norm_num)] at ht
    have : logb H (ks i.1 i.2).n ≤ f.b+ε := f.data.Kh
    have := f.data.Jh
    unfold ε at *
    linarith
  have hcut : 1 ≤ MX48.cut H := one_le_rpow hh.le (by norm_num)
  have hu : MX48.cut H ≤ 2*(⌊MX48.cut H⌋₊:ℝ) := by
    have : (1:ℝ) ≤ ⌊MX48.cut H⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).mpr hcut
    linarith [Nat.lt_floor_add_one (MX48.cut H)]
  rw [div_le_iff₀ (by positivity)] at hs
  exact_mod_cast (show 8*((ns i.1 i.2).n:ℝ) ≤ (⌊MX48.cut H⌋₊:ℝ)*(Qs d).n by
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) (Qs d).n)])

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v : ℕ} {l : Picks} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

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

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v : ℕ} {l : Picks} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

open MX19.Estimate.Spec MeasureTheory
variable {m : ℕ}
theorem first_ratio {m q : ℕ} (f : Geom84 H i d) (p : Prep H m) (hq : q ≤ 5*(Qs d).n) :
    (1:ℝ)*q/((ms i.1).n*(cutoff84 H i d:ℝ)) ≤ (H:ℝ)^(-gain) := by
  have hh := zero_lt_one.trans f.h
  have hm := (ms i.1).pos
  have hu := f.first_info.1
  have h₁ : (1:ℝ) ≤ cutoff84 H i d := by exact_mod_cast hu
  have h₂ : (Qs d).n*(H:ℝ)^α/(ms i.1).n < (cutoff84 H i d:ℝ)+1 :=
    Nat.lt_floor_add_one _
  have h₃ := (div_lt_iff₀ (by positivity)).mp h₂
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<(H:ℝ)^α)
  calc
    _ ≤ 5*((Qs d).n*(H:ℝ)^α) := by
      rw [←mul_assoc,one_mul];gcongr;exact_mod_cast hq
    _ ≤ 10*((ms i.1).n*(cutoff84 H i d:ℝ)) := by
      linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) (ms i.1).n)]
    _ ≤ (H:ℝ)^gain*((ms i.1).n*(cutoff84 H i d:ℝ)) := by gcongr;exact p.2.1
    _ = _ := by rw [mul_right_comm ((H:ℝ)^(-gain)),←rpow_add hh,show -gain+α = gain by unfold gain;ring]

theorem first_fee {q : ℕ} (f : Geom84 H i d) (p : Prep H m) (hl : 0 < q) (hq : q ≤ 5*(Qs d).n) :
    highFee (ms i.1).test q (cutoff84 H i d) m * Z ≤ firstLoss H := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hu := f.first_info.1
  have hl' : (1:ℝ) ≤ q := by exact_mod_cast hl
  have hq' : (q:ℝ) ≤ (H:ℝ)^3 := by
    have hr := (logb_le_iff_le_rpow hh (by exact_mod_cast (Qs d).pos : (0:ℝ)<(Qs d).n)).mp
      (le_trans f.data.q.2 (by unfold ε;norm_num : (1:ℝ)/2+2*ε ≤ 1))
    rw [rpow_one] at hr
    have hb : (4:ℝ) ≤ H := by exact_mod_cast f.big
    have ht : (5:ℝ) ≤ (H:ℝ)^2 := le_trans (by norm_num : (5:ℝ) ≤ 4^2) (by gcongr)
    rw [show (H:ℝ)^3 = (H:ℝ)^2*H by ring]
    apply le_trans (by exact_mod_cast hq : (q:ℝ) ≤ 5*(Qs d).n)
    gcongr
  have he := exact_mass (ms i.1) (m+2)
  have ha := derivMass_nonneg one.test (m+2)
  have hz := Z_nonneg
  have hm : ((ms i.1).n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (ms i.1).pos)
  have hb := fee_nonneg (ms i.1).test (by positivity : 0 < (q:ℝ))
    (by positivity : 0 < (cutoff84 H i d:ℝ)) m
  have hg := first_ratio f p hq
  have hc := p.2.2
  have hn : (10000000000000:ℝ) ≤ m := by exact_mod_cast p.1
  apply le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hb hl') hz)
  apply le_trans (telescope (ms i.1).test (L:=1) (Q:=(ms i.1).n) (C:=derivMass one.test (m+2))
    m (by positivity) (by positivity) (by rw [one_pow,mul_one,he]))
  apply le_trans (b:=(H:ℝ)*((H:ℝ)^3)^2*1*1^2*((H:ℝ)^(-gain))^m)
  · gcongr ?_ * ?_^2 * ?_ * _ * ?_^m
  rw [show (H:ℝ)*((H:ℝ)^3)^2*1*1^2 = (H:ℝ)^7 by ring,←rpow_mul_natCast hp.le,
      ←rpow_natCast,←rpow_add hp]
  apply rpow_le_rpow_of_exponent_le hh.le
  unfold gain α;push_cast;linarith

theorem one_osc (f : Geom84 H i d) : 1 ≤ MX52.osc H :=
  Real.one_le_rpow f.h.le (by unfold θ β;norm_num)

theorem tight_room (f : Geom84 H i d) (htight : Tight H) :
    (cutoff84 H i d:ℝ) * H ≤ MX52.osc H*(Qs d).n*(ns i.1 i.2).n := by
  have hp := zero_lt_one.trans f.h
  have hx : 0 < logScale H := log_pos (by linarith [f.h] : (1:ℝ) < 2*H)
  have hs := (div_le_iff₀ (pow_pos hx 20)).mp f.lower.le
  change (H:ℝ) ≤ 16 * ((↑((ms i.1).n * (ns i.1 i.2).n)):ℝ) * _ at hs
  rw [Nat.cast_mul] at hs
  calc
    _ ≤ (cutoff84 H i d:ℝ) * (16*((ms i.1).n*((ns i.1 i.2).n:ℝ))*(logScale H)^20) := by gcongr
    _ = ((cutoff84 H i d:ℝ)*(ms i.1).n)*(16*(logScale H)^20)*(ns i.1 i.2).n := by ring
    _ ≤ ((Qs d).n*(H:ℝ)^α)*(16*(logScale H)^20)*(ns i.1 i.2).n := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right f.first_info.2.1 (by positivity)) (by positivity)
    _ = (16*(logScale H)^20*(H:ℝ)^α)*(Qs d).n*(ns i.1 i.2).n := by ring
    _ ≤ _ := by gcongr; exact htight
variable {h : ℤ} {x : Two}
theorem actual_test (f : Geom84 H i d) (htight : Tight H) (a : Regular H)
    (hX : X < 2*H) (hx : x ∈ (cell H X i.1 i.2 l hw κ).image inn)
    (hl : h.natAbs ≤ cutoff84 H i d) :
    SmoothOne (test1 (Qs d) (ms i.1) (times x) X h) (T H) := by
  apply a
  all_goals
    let q := ((Qs d).n:ℝ)
    let b := (times x:ℝ)
    have ht := one_osc f
    have hp : 0 < MX52.osc H := by linarith
    have hq : 0 < q := by unfold q;exact_mod_cast (Qs d).pos
    have hl' : |(h:ℝ)| ≤ cutoff84 H i d := by exact_mod_cast (show |h| ≤ (cutoff84 H i d:ℤ) by rw [←Int.natCast_natAbs];exact_mod_cast hl)
    have hb : 0 < b := by unfold b;exact_mod_cast (Nat.zero_lt_one.trans (live_large hx).1)
    have hv : ((ns i.1 i.2).n:ℝ) ≤ 2*b := by
      have he := (mem_Icc.mp (inner_span hx).1.1).1
      unfold b;exact_mod_cast (show (ns i.1 i.2).n ≤ 2*times x by omega)
  · change |((ms i.1).n*h/q)/MX52.osc H| ≤ 16
    have hα : (H:ℝ)^α ≤ MX52.osc H := Real.rpow_le_rpow_of_exponent_le f.h.le
      (by unfold α θ β;norm_num)
    rw [abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hq,abs_of_nonneg (Nat.cast_nonneg _),
      div_le_iff₀ hp,div_le_iff₀ hq,mul_comm ((ms i.1).n:ℝ)]
    apply (mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg _)).trans
    apply f.first_info.2.1.trans
    rw [mul_comm (16*MX52.osc H)]
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le
  · change |(h*X/q/b)/MX52.osc H| ≤ 16
    have hx : (X:ℝ) ≤ 2*H := by exact_mod_cast hX.le
    rw [abs_div,abs_div,abs_div,abs_mul,abs_of_pos hp,abs_of_pos hb,abs_of_pos hq,
      show |(X:ℝ)| = (X:ℝ) from abs_of_nonneg (Nat.cast_nonneg X),div_le_iff₀ hp,div_le_iff₀ hb,div_le_iff₀ hq]
    apply (mul_le_mul hl' hx (by positivity) (by positivity)).trans
    have hh := tight_room f htight
    change _ ≤ MX52.osc H*q*(ns i.1 i.2).n at hh
    linarith [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ MX52.osc H*q),
      show 0 ≤ MX52.osc H*q*b by positivity]

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v : ℕ} {l : Picks} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

variable {q : ℕ}
theorem one_row (c : Ctx84 H i d X) {x y : Two} (hx : x ∈ (cell H X i.1 i.2 l hw κ).image inn)
    (hy : y ∈ (cell H X i.1 i.2 l hw κ).image inn) {h : ℤ} (hh : h ∈ modes84 H i d) :
    ‖∑ q ∈ block (Qs d).n, row (Qs d) (ms i.1) (times y) (times x) X h q‖ ≤ onePair84 H i d := by
  obtain ⟨f⟩ := c.geom
  have hn := in_size f c.ok hx
  have hm := in_size f c.ok hy
  have hc := (live_large hx).2
  have z : (times x).Coprime (-h*(X:ℤ)).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
    exact Nat.coprime_mul_iff_right.mpr ⟨short_cp (live_large hx).1 hc.2 (mode84 hh).1
      ((mode84 hh).2.trans f.first_info.2.2.2.1),hc.1⟩
  have ht : B ≤ T H := by
    have hL := c.ok.mul
    apply le_trans _ c.ok.drift
    have hb := MX53.bp
    exact le_trans (by nlinarith : B ≤ logScale H) (le_self_pow₀ c.ok.oneL (by decide))
  have hs := all_scales f c.ok
  have hu : (1+log ↑(5*(Qs d).n))^2 ≤ T H :=
    (log_room c.ok (show 5*(Qs d).n ≤ 25*H by omega)).trans
      ((pow_le_pow_right₀ c.ok.oneL (by decide : 4 ≤ 400)).trans c.ok.drift)
  have he := weighted c.weil (c.ready _ _ (Qs d).pos hn.1 hn.2.2) hn.1 (Qs d).pos z
    ((few_inner f.room f.vol hx).trans ht) (Nat.zero_lt_one.trans (live_large hy).1) ((few_inner f.room f.vol hy).trans ht)
    hu (actual_test f c.fine c.reg c.hi hx (mode84 hh).2)
  have hr (q : ℕ) (h₁ : q ∈ block (Qs d).n) :=
    row_identity (Qs d) (ms i.1) f.qmin (digits f h₁).1
      ((digits f h₁).2.2.trans_lt hn.1) (times y) X h
  rw [sum_congr rfl hr,←mul_sum,norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  unfold onePair84
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply he.trans
  have hT := tlarge c.ok
  gcongr
  exact_mod_cast hn.2.1

theorem row_cost (f : Geom84 H i d) (a : Room H) (hs : Divs H) (hq : q ∈ block (Qs d).n)
    (h : ℤ) :
    ‖square (Qs d) (ms i.1) (cell H X i.1 i.2 l hw κ) X h q‖ ≤
    mid84 H i d^2*(10*(ms i.1).n/(Qs d).n)*‖signedKl (h*X) 0 q‖ := by
  have hu := digits f hq
  have hp : 0 < q := by omega
  have ht := (Qs d).pos
  rw [square,const_sum hu.1,norm_mul,norm_mul,norm_pow,norm_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul _ _ (norm_nonneg _) (sq_nonneg _)
  · apply (mul_le_of_le_one_left (by positivity) (shape_le (Qs d) q)).trans
    exact pow_le_pow_left₀ (norm_nonneg _) (center_le f a hs hq) _
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (Nat.cast_nonneg _),
    MX49.scaling,norm_mul,Complex.norm_natCast,←div_eq_inv_mul]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (g_le _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg q)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hv : ((Qs d).n:ℝ) ≤ 2*q := by exact_mod_cast hu.2.1
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (ms i.1).n)]

theorem cross_cost (c : Ctx84 H i d X) {h : ℤ} (hh : h ∈ modes84 H i d) :
    ‖∑ q ∈ block (Qs d).n, linear (Qs d) (ms i.1) (cell H X i.1 i.2 l hw κ) X h q‖ ≤ cross84 H i d := by
  obtain ⟨f⟩ := c.geom
  let C := cell H X i.1 i.2 l hw κ
  let A := C.image inn
  have hc : (A.card:ℝ) ≤ mass84 H i := pair_count f
  have he : 0 ≤ onePair84 H i d := by unfold onePair84 T;positivity
  have hp : 0 ≤ mass84 H i := by unfold mass84 B;positivity
  have hs (q : ℕ) (hq : q ∈ block (Qs d).n) :=
    linear_pair (Qs d) (ms i.1) C X h (Nat.zero_lt_one.trans (digits f hq).1)
  change ‖∑ q ∈ block (Qs d).n, linear (Qs d) (ms i.1) C X h q‖ ≤ _
  rw [sum_congr rfl hs,sum_comm]
  apply (norm_sum_le _ _).trans
  unfold cross84
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (mul_nonneg hp he))
  rw [←nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hc he)
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun y hy => one_row c hx hy hh

theorem constant_cost (c : Ctx84 H i d X) {h : ℤ} (hh : h ∈ modes84 H i d) :
    ‖∑ q ∈ block (Qs d).n, square (Qs d) (ms i.1) (cell H X i.1 i.2 l hw κ) X h q‖ ≤
      billK84 H i d := by
  obtain ⟨f⟩ := c.geom
  have hx := c.lo
  have hX := c.hi
  have hb := f.big
  have hu : h.natAbs ≤ H := by
    have ht := f.first_info.2.2.2.2
    have hm := (mode84 hh).2
    have hj : MX83.jBase i.1 ≤ H := (Nat.le_mul_of_pos_left _ (kp i.1 i.2)).trans
      ((Nat.le_mul_of_pos_left _ (mp i.1)).trans f.vol)
    omega
  have hz : 0 < (h*X).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_pos (mode84 hh).1 (by omega)
  have hv : (h*X).natAbs ≤ H^8 := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact (Nat.mul_le_mul hu hX.le).trans ((show H*(2*H) ≤ H^3 by
      nlinarith [Nat.mul_le_mul_right (H^2) hb]).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hq (q : ℕ) (hq : q ∈ block (Qs d).n) : 0 < q ∧ q ≤ 5*(Qs d).n :=
    ⟨Nat.zero_lt_one.trans (digits f hq).1,(digits f hq).2.2⟩
  have he := ram_any _ hq (by decide : 0 < 1) hz
  simp only [mul_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at he
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun q hq => row_cost (X:=X) (hw:=hw) (κ:=κ) (l:=l) f c.ok c.divs hq h)).trans
  rw [←mul_sum,billK84]
  have := (Qs d).pos
  exact mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left (c.divs _ hv)
    (by positivity : 0 ≤ 5*((Qs d).n:ℝ)))) (by positivity)

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v : ℕ} {l : Picks} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

variable {q : ℕ} {Q : Finset ℕ}
theorem mix_bound (f : Geom84 H i d) (a : Room H) (hq : q ∈ block (Qs d).n) (y : ℕ) :
    ‖mixY (cell H X i.1 i.2 l hw κ) q y‖ ≤ 3*(H:ℝ)^4 := by
  have h := crude_center (X:=X) (hw:=hw) (κ:=κ) (l:=l) f a hq
  have hc := (Nat.cast_le (α:=ℝ)).mpr (card_filter_le ((cell H X i.1 i.2 l hw κ).image inn)
    (fun t => times t % q = y%q))
  have he : ((hits (cell H X i.1 i.2 l hw κ) q y).card:ℝ) ≤ (H:ℝ)^2 :=
    hc.trans (pair_crude (l:=l) f a)
  apply (norm_sub_le _ _).trans
  rw [norm_pow,norm_mul,norm_mul,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply le_trans (b:=((H:ℝ)^2)^2+2*H^2*((H:ℝ)^2))
  · gcongr
  exact le_of_eq (by ring)

theorem inner_tail (c : Ctx84 H i d X) (hw : 0 < W) (κ : Key)
    (hq : q ∈ block (Qs d).n) (y : ℕ) :
    ‖((Qs d).val q:ℂ)*high X q y (ms i.1).test * mixY (cell H X i.1 i.2 l hw κ) q y -
      ∑ h ∈ modes84 H i d, MX54.atom (Qs d) (ms i.1) (cell H X i.1 i.2 l hw κ) X h q y‖ ≤
    firstLoss H*(3*(H:ℝ)^4) := by
  obtain ⟨f⟩ := c.geom
  have hq' := digits f hq
  have hp : 0 < q := by omega
  have hu := f.first_info.1
  have he := (first_cut (ms i.1).test hp X y (by positivity : 0 < (cutoff84 H i d:ℝ))
    MX52.order _ (freq_out _)).trans (first_fee f c.prep hp hq'.2.2)
  have hsub : partialHigh X q y (ms i.1).test (frequencies (cutoff84 H i d)) =
      ∑ h ∈ modes84 H i d, freqTerm (ms i.1).test q (root X q y) h := by
    have h₀ (S : Finset ℤ) : S.erase 0 = S.filter (fun h => h ≠ 0) := by
      ext; simp [and_comm]
    simp only [partialHigh,modes84,h₀]
    rw [sum_filter]
    apply sum_congr rfl
    intro h _
    by_cases hz : h = 0 <;> simp [hz]
  simp only [MX54.atom,←sum_mul,←mul_sum,←hsub,←sub_mul,←mul_sub,norm_mul]
  exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (shape_le (Qs d) q)).trans he)
    (mix_bound (l:=l) f c.ok hq y) (norm_nonneg _) (by unfold firstLoss;positivity)

theorem tail (c : Ctx84 H i d X) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) :
    ‖corrections (cover H X i.1 i.2 l hw κ hq d) (ms i.1).test X -
      ∑ h ∈ modes84 H i d, single (Qs d) (ms i.1) (cell H X i.1 i.2 l hw κ) X h‖ ≤ 1 := by
  obtain ⟨f⟩ := c.geom
  have hc := qcrude f c.ok
  have hx := f.h
  have hp := zero_lt_one.trans hx
  rw [corr_expand (Qs d) _ _ _ (real_block f) rfl]
  unfold single
  rw [sum_comm (s:=modes84 H i d),←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have ht : 0 ≤ firstLoss H*(3*(H:ℝ)^4) := by unfold firstLoss;positivity
  apply le_trans (b:=(H:ℝ)^2*(H^2*(firstLoss H*(3*(H:ℝ)^4))))
  · apply le_trans _ (mul_le_mul_of_nonneg_right hc.1 (by positivity :
      0 ≤ (H:ℝ)^2*(firstLoss H*(3*(H:ℝ)^4))))
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro q hq'
    rw [sum_comm (s:=modes84 H i d),←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (hc.2 q hq') ht)
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun y _ => inner_tail c hw κ hq' y)
  have hh := (high_room c.ok).2.1
  rw [firstLoss,Real.rpow_neg hp.le,show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  field_simp
  nlinarith [le_self_pow₀ hx.le (by decide : 32 ≠ 0)]

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v : ℕ} {l : Picks} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

theorem small_k (f : Geom84 H i d) :
    16*(2*(cutoff84 H i d:ℝ))*billK84 H i d ≤ H := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hm := (ms i.1).pos
  have hj := f.jp
  have hk := (ks i.1 i.2).pos
  have hq := (Qs d).pos
  have hu := f.first_info.1
  have h₁ := f.first_info.2.2.1
  have hn : ((ns i.1 i.2).n:ℝ) = (ks i.1 i.2).n*(MX83.jBase i.1:ℝ) := by rw [←Nat.cast_mul];rfl
  have aux (c : ℝ) (hc : 0 < c) (hu : c ≤ 2^4) : logb H c ≤ 4*ε := by
    have he := logb_le_logb_of_le hh hc hu
    rw [logb_pow] at he
    push_cast at he
    linarith [f.tiny]
  have h₂ := aux 16 (by norm_num) (by norm_num)
  have h₃ := aux 5 (by norm_num) (by norm_num)
  have h₄ := aux 10 (by norm_num) (by norm_num)
  unfold billK84 mid84 B T
  rw [hn,← logb_le_logb hh (by positivity) hp]
  simp (disch := positivity) only [logb_mul,logb_div,logb_pow,
    logb_rpow_eq_mul_logb_of_pos,logb_self_eq_one hh]
  push_cast
  obtain ⟨_,_,hf,_,_⟩ := MXB72.lengths f.box
  have : logb H (ms i.1).n ≤ f.w := f.data.Mh
  have := f.data.Jh
  have : logb H (ks i.1 i.2).n ≤ f.b+ε := f.data.Kh
  have := f.data.q.1
  have := f.tiny
  have := f.box.total
  unfold ε at *
  linarith

theorem small_cross (f : Geom84 H i d) :
    16*(2*(cutoff84 H i d:ℝ))*cross84 H i d ≤ H := by
  have hh := f.h
  have hp := zero_lt_one.trans hh
  have hm := (ms i.1).pos
  have hj := f.jp
  have hk := (ks i.1 i.2).pos
  have hq := (Qs d).pos
  have hu := f.first_info.1
  have h₁ := f.first_info.2.2.1
  have hn : ((ns i.1 i.2).n:ℝ) = (ks i.1 i.2).n*(MX83.jBase i.1:ℝ) := by rw [←Nat.cast_mul];rfl
  have aux (c : ℝ) (hc : 0 < c) (hu : c ≤ 2^4) : logb H c ≤ 4*ε := by
    have he := logb_le_logb_of_le hh hc hu
    rw [logb_pow] at he
    push_cast at he
    linarith [f.tiny]
  have h₂ := aux 16 (by norm_num) (by norm_num)
  have h₃ := aux 5 (by norm_num) (by norm_num)
  have h₄ := aux 10 (by norm_num) (by norm_num)
  unfold cross84 mass84 onePair84 B T
  rw [hn,← logb_le_logb hh (by positivity) hp]
  simp (disch := positivity) only [sqrt_eq_rpow,logb_mul,logb_div,logb_pow,
    logb_rpow_eq_mul_logb_of_pos,logb_self_eq_one hh]
  push_cast
  obtain ⟨_,_,hf,_,_⟩ := MXB72.lengths f.box
  have : logb H (ms i.1).n ≤ f.w := f.data.Mh
  have := f.data.Jh
  have : logb H (ks i.1 i.2).n ≤ f.b+ε := f.data.Kh
  have := f.data.q.1
  have := f.tiny
  have := f.box.total
  unfold ε at *
  linarith

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
open Real MX52 MX52A
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 22000
variable {H W X d v : ℕ} {l : Picks} {i : Ax × Bool} {hw : 0 < W} {κ : Key}

variable {Q : Finset ℕ}
theorem corr_bound (c : Ctx84 H i d X) (hw : 0 < W) (κ : Key)
    (hq : ∀ q ∈ Q, 1 < q) :
    ‖corrections (cover H X i.1 i.2 l hw κ hq d) (ms i.1).test X‖ ≤ price H i.1 i.2 d/2 := by
  obtain ⟨f⟩ := c.geom
  have hv : (H:ℝ) ≤ price H i.1 i.2 d := by
    rw [price,cap,le_div_iff₀ (pow_pos c.ok.pos _)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ c.ok.oneL
      (by decide : 390 ≤ 400)).trans (f.data.rate)) (by positivity)
  let F := single (Qs d) (ms i.1) (cell H X i.1 i.2 l hw κ) X
  have he (h : ℤ) (hh : h ∈ modes84 H i d) :
      ‖F h‖ ≤ billK84 H i d + 2*cross84 H i d := by
    unfold F
    rw [single_split]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    exact add_le_add (constant_cost (l:=l) (hw:=hw) (κ:=κ) c hh) (mul_le_mul_of_nonneg_left (cross_cost (l:=l) (hw:=hw) (κ:=κ) c hh) (by norm_num))
  apply (norm_le_norm_sub_add _ (∑ h ∈ modes84 H i d, F h)).trans
  apply le_trans (add_le_add (tail (l:=l) c hw κ hq) ((norm_sum_le _ _).trans (sum_le_sum he)))
  rw [sum_const,nsmul_eq_mul,modes84,Tile.card_freq,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hv,small_k f,small_cross f,(high_room c.ok).2.1]

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87B
open MX84 (cap one_price)
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v u i j d W : ℕ} {l : Picks}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

variable {R : ℕ} {hq : ∀ q ∈ Q,1<q}
def protect84 (f : Geom84 H (e,δ) d) :
    Window (cover H X e δ l hw κ hq d) R :=
  {outer R with
    W := fun t => (ns e δ).val t.2.1 * (if t.2.2.Coprime t.1.natAbs then (ks e δ).val t.2.2 else 0)
    pos := by
      intro t _
      apply mul_nonneg (ContDiffBump.nonneg _)
      split
      · exact ContDiffBump.nonneg _
      · exact le_rfl
    major := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨hr,hu,hk,hrough⟩ := rec84 (i:=(e,δ)) hx
      have he := Nat.le_of_mul_le_mul_right (hu.trans (narrow84 f)) (Qs d).pos
      have hc : x.k.Coprime x.r.natAbs := by
        by_cases h : x.k=1
        · rw [h];exact Nat.coprime_one_left _
        exact MX49.short_cp (by omega) hrough (by omega) he
      change 1 ≤ (ns e δ).val x.n * (if x.k.Coprime x.r.natAbs then (ks e δ).val x.k else 0)
      rw [if_pos hc]
      exact (outer (h:=cover H X e δ l hw κ hq d) R).major _ (mem_image_of_mem _ hx)}

def guardedFee (H X : ℕ) (e : Ax) (δ : Bool) (l : Picks) (hw : 0<W) (κ : Key)
    (hq : ∀ q ∈ Q,1<q) (d : ℕ) :=
  let h := cover H X e δ l hw κ hq d
  let R := radius H e δ d
  let a := outer (h:=h) R
  Real.sqrt ((((records h R).image Rec.key).card:ℝ) *
    (a.B^2 * enlarged h (ms e).test X R a.T
      (fun t => (ns e δ).val t.2.1 * (if t.2.2.Coprime t.1.natAbs then (ks e δ).val t.2.2 else 0))))

theorem guard_energy (f : Geom84 H (e,δ) d) (hq : ∀ q ∈ Q, 1 < q) (hc : ∀ q∈Q, X.Coprime q) :
    energy (cell H X e δ l hw κ) X (band Q d) ≤ chargeWindow (ms e).test X (protect84 (X:=X) (l:=l) (hw:=hw) (κ:=κ) (hq:=hq) (R:=radius H e δ d) f) := by
  let c := cover H X e δ l hw κ hq d
  have hq' : ∀ q∈band Q d, 1<q ∧ X.Coprime q := fun q ht =>
    ⟨hq q (mem_filter.mp ht).1,hc q (mem_filter.mp ht).1⟩
  apply (enlarge c hq').trans
  have hp := smooth (d:=d) (κ:=κ) (hw:=hw) (H:=H) (X:=X) (e:=e) (δ:=δ) (l:=l) hq
  have he := congrArg Complex.re (poisson_first c _ hp X)
  rw [Complex.ofReal_re] at he
  rw [he]
  exact (charge_le c _ X (radius H e δ d) hp).trans
    (window_le _ _ (protect84 (X:=X) (l:=l) (hw:=hw) (κ:=κ) (hq:=hq) (R:=radius H e δ d) f) (independent84 H X e δ l hw κ))


theorem guard_first (f : Geom84 H (e,δ) d) (a:MX53.Room H) (hv:size3 e δ≤H) (hq:∀ q∈Q,1<q) (hc:∀ q∈Q,X.Coprime q)
    (hk : κ∈(grid H X e δ l hw).good (Labels.lower H) t)
    (hh : size H 191 < total (cell H X e δ l hw κ) (band Q d) X t) :
    4*price H e δ d < chargeWindow (ms e).test X (protect84 (X:=X) (l:=l) (hw:=hw) (κ:=κ) (hq:=hq) (R:=radius H e δ d) f) := by
  by_contra! fail
  have hu := rect_cell (full_label H X e δ l hw) κ
  have hcell (x:Four) (he:x∈cell H X e δ l hw κ) : 1≤x.prod ∧ x.prod ≤t := by
    have := (mem_filter.mp hk).2 x he
    omega
  have hi := first_square hu hcell X (band Q d)
  apply hh.not_ge
  apply hi.trans
  apply le_trans _ (one_price a (M:=m0 e) (N:=(ns e δ).n) hv (Qs d).pos)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  have hp : 0≤energy (cell H X e δ l hw κ) X (band Q d) := by
    unfold energy; exact sum_nonneg fun _ _ => sq_nonneg _
  have hl := a.pos
  exact mul_le_mul (mul_le_mul (MX50.q_count Q d) (beta_cost a X e δ l hw κ)
    (by unfold beta2;positivity) (by positivity)) ((guard_energy f hq hc).trans fail) hp (by positivity)


theorem guard_bill (f : Geom84 H (e,δ) d) (a : MX53.Room H) (hv : size3 e δ ≤ H) (hX : X < 2*H)
    (hq : ∀ q ∈ Q,1<q) (hc : ∀ q∈Q,X.Coprime q) (hr : logScale H^400 ≤ ratio H e δ d)
    (hk : κ∈(grid H X e δ l hw).good (Labels.lower H) t)
    (hh : size H 191 < total (cell H X e δ l hw κ) (band Q d) X t) :
    3*price H e δ d < zfee H X e δ l hw κ hq d + cfee H X e δ l hw κ hq d + guardedFee H X e δ l hw κ hq d := by
  have hu := guard_first f a hv hq hc hk hh
  have hn := (paired_le (d:=d) (l:=l) a hv hX hw κ hq (radius H e δ d)).trans (fee_le a hr le_rfl)
  change 4*price H e δ d < zfee H X e δ l hw κ hq d + cfee H X e δ l hw κ hq d +
    (‖paired (cover H X e δ l hw κ hq d) (ms e).test X (fun q u v => near q (radius H e δ d) u v)‖ +
      guardedFee H X e δ l hw κ hq d) at hu
  linarith only [hu,hn]


open MX48 (slope moduli_gt)
open MX50 (width)

end MX87B
end

section
open Finset Filter
noncomputable section
namespace MX87R
open MX85 (Frame root_le Valid volume85 smooth_square span_tauw scales)
open MX87B (Picks)
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
open Real

open MX83 (kBase jBase kStart)
variable {H i d t X W : ℕ} {l : MX87B.Picks} {e : Ax} {δ : Bool} {y : Four} {B : ℝ}
variable {hw : 0 < W} {κ : Key}

/-- The code is used only for scales. It does not give an old row with the same support. -/
def spec (e : Ax) (δ : Bool) : Ax :=
  ![0, e 0, (e 2 + e 1) + if δ then 1 else 0, e 3]
def code (e : Ax) (δ : Bool) : ℕ := Encodable.encode (spec e δ)

theorem dims_eq (H : ℕ) (e : Ax) (δ : Bool) : dims H (code e δ) = spec e δ := by
  have hn : ¬ ∃ pm, useful H (spec e δ) pm := by
    rintro ⟨pm,x,hx,_⟩
    obtain ⟨⟨hu,hv⟩,hk,hj⟩ := tile_mem.mp hx
    have hr (j : Fin 4) : MX48.vec x j ∈ roughAxis H (2^(oriented (spec e δ) pm j))
        (2*2^(oriented (spec e δ) pm j)) := by
      fin_cases j
      · exact hu
      · exact hj
      · exact hk
      · exact hv
    have ht := hr (pm 0)
    rw [oriented,Function.comp_apply,Equiv.symm_apply_apply] at ht
    change _ ∈ roughAxis H (2^0) (2*2^0) at ht
    have := (mem_Ico.mp (mem_filter.mp ht).1).2
    have := (mem_filter.mp ht).2.1
    omega
  rw [dims,MX48.σ,code,decode,chosen,dif_neg hn]
  rfl

structure Align (H i : ℕ) (e : Ax) (δ : Bool) : Prop where
  m : M H i = MX87B.ms e
  k : K H i = MX87B.ks e δ
  j : J H i = jBase e
  n : N H i = MX87B.ns e δ

theorem align (H : ℕ) (e : Ax) (δ : Bool) : Align H (code e δ) e δ := by
  have hm : (M H (code e δ)).n = (MX87B.ms e).n := by
    simp [M,sizes,dims_eq,MX48.low,MX48.row,spec,MX87B.ms,MX77.m0]
  have hk : (K H (code e δ)).n = (MX87B.ks e δ).n := by
    cases δ <;> simp [K,sizes,dims_eq,MX48.low,MX48.row,spec,MX87B.ks,kBase,kStart,pow_add]
    ring
  have hj : J H (code e δ) = jBase e := by simp [J,sizes,dims_eq,MX48.low,MX48.row,spec,jBase]
  have ext {a b : MX48.Scale} (he : a.n = b.n) : a = b := by
    cases a;cases b;congr
  exact ⟨ext hm,ext hk,hj,ext (congrArg₂ (·*·) hk hj)⟩

namespace Align
variable (s : Align H i e δ)
include s
theorem frame85 (g : MX87B.Geom84 H (e,δ) d) : Nonempty (MX85.Frame H i d) := by
  have a : MX87B.Lengths87 H e δ d g.z g.b g.w := g.data
  refine ⟨⟨a.big,a.tiny,a.q,0,g.z,g.b,g.w,a.box,?_,?_,?_,?_,?_,?_,⟨?_,?_⟩⟩⟩
  · rw [s.j];exact a.Jl
  · rw [s.j];exact a.Jh
  · rw [s.k];exact a.Kl
  · rw [s.k];exact a.Kh
  · rw [s.m,zero_add]
    exact le_trans (by unfold ε;linarith : g.w-4*ε ≤ g.w-2*ε) a.Ml
  · rw [s.m,zero_add];exact a.Mh
  · rw [s.m];exact a.mq
  · rw [MX50.rate,s.n];exact a.rate

theorem axis85 (hy : MX87B.Setup87 H t B e y) {j : ℕ}
    (hj : j ∈ shortAxis (MX87B.cell H X e δ l hw κ)) : Axes H i X j := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  obtain ⟨_,hp,hx⟩ := MX87B.live ha
  have hv : Inside (J H i) a.2 := by
    rw [s.j]; exact ⟨MX87B.jp _,mem_Ico.mp (mem_filter.mp hp).1⟩
  exact ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2,hv,(hy.prime _ hp).squarefree,
    Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hx⟩

theorem price85 (d : ℕ) : MX53.nearCap H i d = MX87B.price H e δ d := by
  rw [MX53.nearCap,MX50.rate,s.n];rfl

end Align
end MX87R
end

section
open Finset Filter
noncomputable section
namespace MX87R
open MX85 (Frame root_le Valid volume85 smooth_square span_tauw scales)
open MX87B (Picks)
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec MX52A MX52
open MXB72 (TinyDiv deltaH weightSq major major_pos reserve reserve_le offBound)
variable {H W X i d R t : ℕ} {l : Picks} {hw : 0 < W} {κ : Key} {Q : Finset ℕ}
variable {hq : ∀ q ∈ Q, 1 < q} {e : Ax} {δ : Bool} {B : ℝ} {y : Four}


theorem projected (a : Align H i e δ) (hy : MX87B.Setup87 H t B e y)
    (X : ℕ) (l : Picks) (R : ℕ) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) (d : ℕ) :
    Valid H i X d R (shortAxis (MX87B.cell H X e δ l hw κ))
      ((records (MX87B.cover H X e δ l hw κ hq d) R).image Rec.r) := by
  refine ⟨fun _ hj => a.axis85 hy hj,?_⟩
  rintro r hr
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  obtain ⟨hf,hb,_⟩ := MX87B.rec84 (i:=(e,δ)) hx
  rw [a.n]
  exact ⟨hf,hb⟩


end MX87R
end

section
open Finset Filter
noncomputable section
namespace MX87R
open MX85 (Frame root_le Valid volume85 smooth_square span_tauw scales)
open MX87B (Picks)
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 22000
open Real

open MX19.Estimate.Spec MX52A MX52
open MXB72 (TinyDiv deltaH weightSq major major_pos reserve reserve_le offBound)
variable {H W X i d R t : ℕ} {l : Picks} {hw : 0 < W} {κ : Key} {Q : Finset ℕ}
variable {hq : ∀ q ∈ Q, 1 < q} {e : Ax} {δ : Bool} {B : ℝ} {y : Four}


theorem real_root (w : Weil42) (f : MX85.Frame H i d) (a : Align H i e δ) (hr : MX53.Room H)
    (hs : TinyDiv H) (ht : Divs H) (hu : MXB72.Uniform H) (p : Prep H MX52.order)
    (hx : H ≤ X) (hX : X < 2*H) (hy : MX87B.Setup87 H t B e y)
    (l : Picks) (hw : 0 < W) (κ : Key) (hq : ∀ q ∈ Q, 1 < q) :
    MX87B.guardedFee H X e δ l hw κ hq d ≤ 2 * MX87B.price H e δ d := by
  let h := MX87B.cover H X e δ l hw κ hq d
  let rad := radius H i d 400
  have he : MX87B.radius H e δ d = rad := by
    unfold rad radius
    rw [a.n];rfl
  have s := projected a hy X l rad hw κ hq d
  have sm : Smooth h (M H i).test := by
    rw [a.m]
    exact MX87B.smooth hq
  have sqb := smooth_square w f hs ht hu p hx hX s (h:=h) rfl rfl sm hw κ hq
  have vol := volume85 s
  rw [a.n,a.k] at vol
  rw [a.m,a.n,a.k] at sqb
  have keys : (((records h rad).image Rec.key).card:ℝ) ≤
      400*MX50.rate H i d*(N H i).n*(K H i).n := by
    rw [a.n,a.k]
    exact (Nat.cast_le.mpr (card_le_card (MX87B.outer (h:=h) rad).incl)).trans vol
  have hm : (mult (MX87B.cell H X e δ l hw κ):ℝ) ≤ deltaH H := by
    apply Nat.le_floor_iff (by unfold deltaH; positivity) |>.mp
    apply Finset.sup_le
    intro n hn
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hn
    have hh := (MX87B.inner_span hx').1.1
    rw [←a.n] at hh
    exact Nat.le_floor (span_tauw f hs (scales f).2 hh _)
  rw [←a.price85 d]
  apply le_trans _ (root_le f hr)
  unfold MX87B.guardedFee
  rw [he]
  apply Real.sqrt_le_sqrt
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left sqb (sq_nonneg _)) (Nat.cast_nonneg _)).trans
  rw [weightSq,mul_assoc _ ((deltaH H)^2)]
  exact mul_le_mul keys (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2)
    (major_pos H i d)) (mul_nonneg (sq_nonneg _) (major_pos ..)) (by unfold MX50.rate; positivity)


end MX87R
end
section
noncomputable section
open Finset Filter
namespace MX87R
open MX MX19 MX48 MX83 MX87B
open MX55 (size)
open MX50 (width)
open scoped Classical FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 26000

theorem box87 (w : MX19.Estimate.Spec.Weil42) (ls : MX54.LS) (sw : MX79.SW) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ} {e : Ax} {δ : Bool} {y : Four} {z b v : ℝ},
    H ≤ X → X < 2*H → t ≤ H/2 → Setup87 H t B e y →
    Lengths87 H e δ d z b v →
    ((H:ℝ)/logScale H^20 < 16*(size3 e δ:ℝ) ∧ size3 e δ ≤ H) →
    ∀ l : Picks, (∑ q∈band (moduli H X B) d, |layerCost H X t q e δ l|) ≤
      (logScale H)^161 * size H 191 + 40*MX53.B^3*size H 18 := by
  have hp : MX54.SW := MX54.exclude (MX69.old_intervals (MX83.sw69 sw))
  filter_upwards [hp,MX53.room53,MX54.interpolation,MX50.divs,MX54.regular,
    MX52.tight_eventually,MX52A.prep (le_refl MX52.order),MXB72.tinyDiv,MXB72.uniform]
    with H hsw a hc hdiv hr htight hprep hs hu
  intro X t d e δ y z b v hx hX ht hy hlen hv l
  have hw : 0 < width H := Nat.ceil_pos.mpr (pow_pos a.pos _)
  have hq : band (moduli H X B) d ⊆ Icc 1 H := by
    intro q h
    have h₁ := mem_Icc.mp (mem_filter.mp (mem_filter.mp h).1).1
    exact mem_Icc.mpr ⟨by omega,h₁.2⟩
  apply from_layer a hv.2 l hw hx hX ht hq
  intro κ hk
  by_contra! htot
  let f : Geom84 H (e,δ) d := ⟨_,_,_,hlen,hv.2,hv.1,a⟩
  have ctx : Ctx84 H (e,δ) d X := ⟨a,⟨f⟩,hx,hX,hdiv,hr,htight,hc,w,hprep⟩
  have hz : cfee H X e δ l hw κ (moduli_gt H X B) d ≤ price H e δ d / 2 :=
    corr_bound (l:=l) ctx hw κ (moduli_gt H X B)
  have hcp : ∀ q ∈ moduli H X B, X.Coprime q := fun _ h => (mem_filter.mp h).2.2.1
  have hg := guard_bill f a hv.2 hX (moduli_gt H X B) hcp hlen.rate hk htot
  have hez : zfee H X e δ l hw κ (moduli_gt H X B) d ≤ price H e δ d / 2 :=
    zero84 ls hsw a hy hv.2 hlen.rate hx hX hw κ (moduli_gt H X B)
  obtain ⟨fa⟩ := (align H e δ).frame85 f
  have r := real_root (d:=d) w fa (align H e δ) a hs hdiv hu hprep hx hX hy l hw κ (moduli_gt H X B)
  linarith only [hg,hz,hez,r]
end MX87R
end
#print axioms MX87R.box87


