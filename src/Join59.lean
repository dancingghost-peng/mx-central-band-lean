import Phase59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {r V B I t z n X C k P u A₀ : ℤ}

structure Side (r V X C n : ℤ) where
  q : ℤ
  c : ℤ
  m : ℤ
  v : ℤ
  h : ℤ
  a : ℤ
  row : n = m+r*c*q
  root : q ∣ n*a-X*V
  nz : q ≠ 0
  per : C = m*v

def Side.realPart (s : Side r V X C n) := (s.h:ℝ)*X*V/(s.q*s.m:ℝ)
def Side.angle (s : Side r V X C n) := (s.h:ℝ)*s.a/s.q
def Side.num (s : Side r V X C n) := s.c*s.h*s.v

theorem Side.split (s : Side r V X C n) (hc : C ≠ 0) (hr : IsCoprime (r*V*B) C)
    (hn : IsCoprime n C) (hz : C ∣ n*z-r*V*B) (hi : C ∣ B*I-1) :
    ∃ w : ℤ, s.angle = s.realPart - (X:ℝ)*s.num*I*z/C+w := by
  have hb : s.m ≠ 0 := by intro h; simp [s.per,h] at hc
  have hd : s.m ∣ C := ⟨s.v,s.per⟩
  have he : IsCoprime r s.m :=
    (hr.of_isCoprime_of_dvd_right hd).of_isCoprime_of_dvd_left
      ((dvd_mul_right _ V).trans (dvd_mul_right _ B))
  obtain ⟨w,hw⟩ := one_aux s.h s.nz hb he s.row s.root (hd.trans hz)
    (hd.trans hi) (hn.of_isCoprime_of_dvd_right hd)
  refine ⟨w,?_⟩
  rw [angle,realPart,hw,num]
  have hb' : (s.m:ℝ) ≠ 0 := by exact_mod_cast hb
  have hc' : (C:ℝ) ≠ 0 := by exact_mod_cast hc
  have eq : (C:ℝ) = s.m*s.v := by exact_mod_cast s.per
  congr 2
  push_cast
  field_simp
  rw [eq]
  ring

theorem joined (x y : Side r V X (k*P) n) (hc : k*P ≠ 0)
    (hr : IsCoprime (r*V*B) (k*P)) (hn : n=k*A₀+r*V*B*t)
    (hu : P ∣ r*V*B*u-A₀) (hz : k*P ∣ (t+k*u)*z-1) (hi : k*P ∣ B*I-1) :
    (𝐞 (x.angle-y.angle):ℂ) =
      (𝐞 (((-X*(x.num-y.num)*I:ℤ):ℝ)*z/((k*P:ℤ):ℝ)):ℂ) *
      (𝐞 (x.realPart-y.realPart):ℂ) := by
  have hd := unit_reduce A₀ hn hu hz
  have he := (unit_iff A₀ hn hr hu).mpr (coprime_of_lift hz)
  obtain ⟨a,ha⟩ := x.split hc hr he hd hi
  obtain ⟨b,hb⟩ := y.split hc hr he hd hi
  rw [ha,hb,←Circle.coe_mul,←AddChar.map_add_eq_mul]
  refine Eq.trans ?_ (character_period _ (a-b))
  congr 2
  push_cast
  ring

theorem crt_line {r J J' b t₁ t₂ k T n : ℤ} (hr : r ≠ 0)
    (ht : ∀ z, T ∣ z ↔ t₁ ∣ z ∧ t₂ ∣ z)
    (hb : t₁ ∣ b) (he : r*t₂ ∣ J+r*b-J') :
    r*t₁ ∣ n-k*J ∧ r*t₂ ∣ n-k*J' ↔ ∃ t, n=k*(J+r*b)+r*T*t := by
  obtain ⟨l,hl⟩ := hb
  obtain ⟨m,hm⟩ := he
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have a : n-k*(J+r*b) = r*(t₁*(x-k*l)) := by linear_combination hx - k*r*hl
    have b' : n-k*(J+r*b) = r*(t₂*(y-k*m)) := by linear_combination hy - k*hm
    have hd := mul_left_cancel₀ hr (a.symm.trans b')
    obtain ⟨t,ht'⟩ := (ht _).mpr ⟨dvd_mul_right _ _,hd.symm ▸ dvd_mul_right t₂ (y-k*m)⟩
    exact ⟨t,by linear_combination a+r*ht'⟩
  · rintro ⟨t,ht'⟩
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := (ht _).mp (dvd_refl T)
    exact ⟨⟨k*l+i*t,by linear_combination ht' + k*r*hl+r*t*hi⟩,
      ⟨k*m+j*t,by linear_combination ht' + k*hm+r*t*hj⟩⟩

end MX59
