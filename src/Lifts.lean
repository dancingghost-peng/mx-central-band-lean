import Absolute
open Finset MeasureTheory
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Open Kloosterman indices at the actual level q₀. A canonical
representative on the z side prevents multiplicity from inverse lifts. -/
@[ext] structure UnitIndex (level : ℕ) where
  c : ℕ
  z : ℤ
  hc : 0 < c
  level_dvd : level ∣ c
  low : 0 ≤ z
  high : z < c
  unit : ∃ w : ℤ, z*w ≡ 1 [ZMOD (c:ℤ)]

namespace UnitIndex
variable {level : ℕ} (u : UnitIndex level)
def inv := Classical.choose u.unit
theorem unit_inv : u.z*u.inv ≡ 1 [ZMOD (u.c:ℤ)] := Classical.choose_spec u.unit

def U (r d : ℕ) (a : ℤ) := (r:ℤ)*d*u.z + a*u.c
def V (r e : ℕ) (a : ℤ) := (r:ℤ)*e*u.inv - a*u.c
def alpha (r d : ℕ) (a : ℤ) := (u.U r d a:ℝ) / (r*(u.c:ℝ))
def beta (r e : ℕ) (a : ℤ) := (u.V r e a:ℝ) / (r*(u.c:ℝ))

def point (r d e : ℕ) (a m n : ℤ) : Point :=
  ⟨u.U r d a - r*(u.c:ℤ)*m, u.V r e a - r*(u.c:ℤ)*n,u.z⟩

theorem on_lattice (r d e : ℕ) (a m n : ℤ) :
    Lift r u.c d e a (u.point r d e a m n) := by
  refine ⟨u.low,u.high,u.inv,u.unit_inv,?_,?_⟩
  · exact Int.modEq_iff_add_fac.mpr ⟨m,(sub_add_cancel _ _).symm⟩
  · exact Int.modEq_iff_add_fac.mpr ⟨n,(sub_add_cancel _ _).symm⟩

theorem phases (b : Scale) (d e : ℕ) (a m n : ℤ) :
    b.freq u.c (u.point b.r d e a m n).u = b.Y*(u.alpha b.r d a-m) ∧
    b.freq u.c (u.point b.r d e a m n).v = b.Y*(u.beta b.r e a-n) := by
  have hr := b.hr
  have hc := u.hc
  simp only [Scale.freq,point,alpha,beta]
  push_cast
  constructor <;> field_simp

end UnitIndex

abbrev SpectrumGrid (level : ℕ) := UnitIndex level × ℤ × ℤ

def grid (b : Scale) (P d e level : ℕ) (a : ℤ) (hl : P ∣ level) :
    Lattice b P d e a (SpectrumGrid level) where
  c i := i.1.c
  pt i := i.1.point b.r d e a i.2.2 i.2.1
  level i := ⟨i.1.hc,hl.trans i.1.level_dvd⟩
  lift i := i.1.on_lattice _ _ _ _ _ _
  inj := by
    rintro ⟨u,n,m⟩ ⟨v,n',m'⟩ h h'
    have he : u = v := UnitIndex.ext h (congrArg Point.z h')
    subst v
    have hu := congrArg Point.u h'
    have hv := congrArg Point.v h'
    have hr := b.hr
    have hc := u.hc
    have h0 : (b.r:ℤ)*u.c ≠ 0 := by positivity
    have hm : m = m' := mul_left_cancel₀ h0 (sub_right_inj.mp hu)
    have hn : n = n' := mul_left_cancel₀ h0 (sub_right_inj.mp hv)
    rw [hn,hm]
end MX18
