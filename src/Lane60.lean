import Bin60
import Mask60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

/-- Fixed CRT parameters of one pair of paths. v and j are J₂/g and J₁/g. -/
structure Lane where
  K : MX48.Scale
  Q : MX48.Scale
  M : MX48.Scale
  N : MX48.Scale
  J₁ : ℕ
  J₂ : ℕ
  g : ℕ
  j : ℕ
  v : ℕ
  P : ℕ
  r : ℤ
  A : ℕ
  V : ℕ
  B : ℕ
  c : ℕ
  e : ℕ
  b : ℤ
  b' : ℤ
  U : ℕ
  bandId : ℕ
  flip : Bool
  coeff : ℂ
  large₁ : 1 < J₁
  large₂ : 1 < J₂
  hg : 0 < g
  hj : 0 < j
  hv : 0 < v
  hp : 0 < P
  ha : 0 < A
  hV : 0 < V
  hb : 0 < B
  hc : 0 < c
  he : 0 < e
  hr : r ≠ 0
  hQ : 4 ≤ Q.n
  j₁ : J₁ = j*g
  j₂ : J₂ = v*g
  first : P = J₁*v
  last : P = J₂*j
  cp : (c*v).Coprime j
  sq : Squarefree P
  clean : (r.natAbs*(A*V)).Coprime P
  aux : B.Coprime P
  dc : c ∣ B
  de : e ∣ B
  left : (c:ℤ) ∣ b
  right : (e:ℤ) ∣ b'
  crt : (J₁:ℤ)+r*b = J₂+r*b'
  wt : ‖coeff‖ ≤ 1

namespace Lane
variable (s : Lane)
def R := s.r.natAbs*(s.A*s.V)
def a := s.c*s.v
def origin : ℤ := s.J₁+s.r*s.b
def σ := (s.b:ℝ)/(s.V*s.B)
def Y := (s.Q.n:ℝ)*s.c/(s.V*s.B)
def C := (s.K.n:ℝ)*s.P
def Z := MX60.base s.bandId
def n (k : ℕ) (t : ℤ) : ℤ := position k s.origin s.r s.V s.B t
def mask := primes s.R s.B
def good := s.K.span.filter fun k => k.Coprime s.B ∧ k.Coprime s.R
def mods := s.K.span.image (· * s.P)
def h (p : ℕ) : ℤ := direction s.flip ((p:ℤ)-s.U)
def lab (x : MX59.Pair) := label s.a s.e s.j s.U x
def D (x : MX59.Pair) : ℤ := (s.a:ℤ)*s.h x.1-((s.e*s.j:ℕ):ℤ)*s.h x.2
def axesSet := ((range (2*s.U+1)).erase s.U)
def E := (s.axesSet ×ˢ s.axesSet).filter fun x =>
  0 < det s.a s.e s.j s.U x ∧ Nat.log 2 (s.lab x) = s.bandId
def labels := s.E.image s.lab
def p (x : MX59.Pair) := axes s.K.n s.J₁ s.J₂ s.N.n s.Q.n s.r s.c s.e s.M.n
  (s.h x.1) (s.h x.2) ((s.A:ℝ)*s.V)
def sg (neg : Bool) : ℤ := direction neg (direction s.flip (-1))
def cut (H : ℕ) := ⌈5*s.C/s.Y*(H:ℝ)^(2/1000000000:ℝ)⌉₊

theorem posR : 0 < s.R := Nat.mul_pos (Int.natAbs_pos.mpr s.hr) (Nat.mul_pos s.ha s.hV)
theorem posY : 0 < s.Y := by
  have := s.Q.pos
  have := s.hV
  have := s.hb
  have := s.hc
  unfold Y;positivity
theorem posC : 0 < s.C := by
  have := s.K.pos
  have := s.hp
  unfold C;positivity
theorem cut_pos {H : ℕ} (hh : 0 < H) : 0 < s.cut H := by
  have := s.posC
  have := s.posY
  apply Nat.ceil_pos.mpr; positivity

theorem basic {k : ℕ} (hk : k ∈ s.K.span) : 0<k ∧ s.K.n ≤ 2*k ∧ k ≤ 5*s.K.n := by
  have := s.K.pos
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  omega

theorem level {w : Finset ℕ} (hw : w ⊆ s.mask) :
    Level (s.B*(factor w*s.P)) s.B (factor w*s.P) s.P s.A :=
  make_level hw s.posR s.hb s.hp s.ha s.sq s.clean s.aux
    (s.clean.of_dvd_left ((dvd_mul_right s.A s.V).trans (dvd_mul_left ..)))

theorem prime_sep : IsCoprime (s.r*(s.V:ℤ)*s.B) (s.P:ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_natCast,Nat.coprime_mul_iff_left]
  exact ⟨s.clean.of_dvd_left (Nat.mul_dvd_mul_left _ (dvd_mul_left ..)),s.aux⟩

def u : ℤ := Classical.choose (choose_shift s.prime_sep s.origin)
theorem solution : (s.P:ℤ) ∣ s.r*s.V*s.B*s.u-s.origin :=
  Classical.choose_spec (choose_shift s.prime_sep s.origin)

theorem sep {k : ℕ} (hk : k ∈ s.good) :
    IsCoprime (s.r*(s.V:ℤ)*s.B) ((k*s.P:ℕ):ℤ) := by
  have h := (mem_filter.mp hk).2
  have e := Int.isCoprime_iff_nat_coprime.mp s.prime_sep
  rw [Int.natAbs_natCast] at e
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_mul_iff_right]
  refine ⟨?_,e⟩
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.coprime_mul_iff_left]
  exact ⟨h.2.symm.of_dvd_left (Nat.mul_dvd_mul_left _ (dvd_mul_left ..)),h.1.symm⟩
end Lane

end MX60
