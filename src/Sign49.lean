import Profile49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
open Real MeasureTheory FourierTransform MX19.Estimate
open scoped FourierTransform SchwartzMap

def orient (neg : Bool) (z : ℂ) := if neg then star z else z
def vec (t Δ a b u w B D E F : ℝ) (neg : Bool) : V :=
  ![t,Δ,a,b,u,w,B,D,E,F,if neg then 1 else 0]
theorem char_add (x y : ℝ) : char25 x * char25 y = char25 (x+y) := by
  simp [char25,AddChar.map_add_eq_mul]
theorem char_star (x : ℝ) : star (char25 x) = char25 (-x) := (opposite x).symm
theorem combine_sign (t Δ a b u w B D E F L : ℝ) (neg : Bool) (z : Plane) :
    let s := exp (z 0)
    let h := exp (z 1)
    let t' := t+Δ*s
    (pad z:ℂ) * (orient neg (
      (one.bump (a*s+b*t):ℂ) * wave (L*u) (L*w) (L*B/s) (L*D/s) t t') *
      (char25 (-(L*E*h/s))*char25 (-(L*F*h)))) =
    fixed.eval L (vec t Δ a b u w B D E F neg,z) := by
  intro s h t'
  have sc (r : ℝ) : star (r:ℂ) = r := by simp
  have sg (r : ℝ) : star (g r) = gc r := rfl
  have sh (r : ℝ) : star (gc r) = g r := star_star (g r)
  rw [Profile.eval]
  simp only [fixed]
  have sm (a b : ℂ) : star (a*b) = star a*star b := by rw [star_mul,mul_comm]
  cases neg <;>
    simp [wave,orient,A,LHS,RHS,first,last,phase,q₂,nv,x,y,vec,s,h,t',
      sc,sg,sh,char_star,sm,Complex.ofReal_mul]
  all_goals
    simp only [mul_assoc]
    simp only [char_add]
    ring_nf
end MX49
