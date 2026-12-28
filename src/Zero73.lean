import Class73
import First73
import Fourier73
open Finset Filter
noncomputable section
namespace MX73
open MX MX19 MX19.Estimate 
open MX48 (moduli bands band oriented Perm undo preserve invert tile low cut rough)
open MX55 (active55 tileSum highTile activeTags size routeB routeT routeW sorted55 perm55)
open MX71 (fits hasSingle)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
variable {H d X q n k j c t : ℕ} {e : MX48.Ax} {x : Four}

open MX72 (keep D centralTags pack okP err)
open MX53 (Room tau tn)
open Real
variable {P V Q : Finset ℕ} {v w : ℕ} {B : ℝ}

namespace Shift
variable {A : Finset ℕ} {M N p r : ℕ}


variable {m i j y : ℕ}

def two (M X d p r i j : ℕ) :=
  cTri M (fun m => dev X d p i m * dev X d r j m)
def delta (M d p r y : ℕ) :=
  (side M (d*p*r) y - side M (d*p) y - side M (d*r) y + side M d y) /
    (↑(d*p*r):ℂ)

theorem eliminate (M : ℕ) (hd : 0 < d) (hp : 0 < p) (hr : 0 < r)
    (ha : (d*p).Coprime r) (hi : i.Coprime (d*p)) (hj : j.Coprime (d*r))
    (h1 : Nat.ModEq (d*p) (y*i) X) (h2 : Nat.ModEq (d*r) (y*j) X) :
    two M X d p r i j = delta M d p r y := by
  have he : two M X d p r i j = physical M (d*p*r) y - physical M (d*p) y/r -
      physical M (d*r) y/p + physical M d y/((p:ℂ)*r) := by
    simp only [two,cTri,interaction ha hi hj h1 h2,ind,physical,sum_add_distrib,
      sum_sub_distrib,←sum_div]
  have ef (w : ℕ) (hw : 0 < w) : side M w y = (w:ℂ)*physical M w y - 2*M^2 :=
    eq_sub_of_add_eq' (transform M y hw).symm
  rw [he,delta,ef _ (by positivity),ef _ (by positivity),ef _ (by positivity),ef d hd]
  push_cast
  have hD : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hP : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hR : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  <;> ring

theorem required (h : dev X d p i m ≠ 0) : Nat.ModEq d (m*i) X := by
  by_contra hh
  have h' : ¬Nat.ModEq (d*p) (m*i) X := fun h1 => hh (h1.of_dvd (dvd_mul_right ..))
  simp [dev,ind,h',hh] at h

def compatible (d i j : ℕ) := i.Coprime d ∧ j.Coprime d ∧ Nat.ModEq d i j

theorem outside (M : ℕ) (hx : X.Coprime d) (h : ¬ compatible d i j) :
    two M X d p r i j = 0 := by
  have hz (m : ℕ) : dev X d p i m * dev X d r j m = 0 := by
    by_contra hn
    have h1 := required (left_ne_zero_of_mul hn)
    have h2 := required (right_ne_zero_of_mul hn)
    have g1 : (m*i).Coprime d := h1.gcd_eq.trans hx
    have g2 : (m*j).Coprime d := h2.gcd_eq.trans hx
    exact h ⟨(Nat.coprime_mul_iff_left.mp g1).2,(Nat.coprime_mul_iff_left.mp g2).2,
      common_residue hx h1 h2⟩
  simp [two,cTri,hz]

def rep (X d p r i j : ℕ) :=
  if h : ∃ y, Nat.ModEq (d*p) (y*i) X ∧ Nat.ModEq (d*r) (y*j) X then h.choose else 0

theorem origin (X : ℕ) (hd : 0 < d) (hp : 0 < p) (hr : 0 < r)
    (ha : (d*p).Coprime r) (hi : i.Coprime p) (hj : j.Coprime r)
    (hu : compatible d i j) :
    let y := rep X d p r i j
    Nat.ModEq (d*p) (y*i) X ∧ Nat.ModEq (d*r) (y*j) X := by
  have h := lift_pair hd hp hr ha (Nat.coprime_mul_iff_right.mpr ⟨hu.1,hi⟩) hj hu.2.2 X
  simp only [rep,dif_pos h]
  exact h.choose_spec

def wave (M X d p r i j : ℕ) :=
  if compatible d i j then delta M d p r (rep X d p r i j) else 0

theorem exact_pair (M : ℕ) (hd : 0 < d) (hp : 0 < p) (hr : 0 < r)
    (hx : X.Coprime d) (ha : (d*p).Coprime r)
    (hi : i.Coprime p) (hj : j.Coprime r) :
    two M X d p r i j = wave M X d p r i j := by
  unfold wave
  split
  next hu =>
    obtain ⟨h1,h2⟩ := origin X hd hp hr ha hi hj hu
    exact eliminate M hd hp hr ha (Nat.coprime_mul_iff_right.mpr ⟨hu.1,hi⟩)
      (Nat.coprime_mul_iff_right.mpr ⟨hu.2.1,hj⟩) h1 h2
  next hu => exact outside M hx hu
end Shift
end MX73
