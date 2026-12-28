import Plane59
import Sign49
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
open MX49
namespace Sheet59
abbrev V := Fin 12 → ℝ
abbrev Dom := V × Plane
def x (z : Dom) := exp (z.2 0)
def y (z : Dom) := exp (z.2 1)
def q₂ (z : Dom) := z.1 11*z.1 0+z.1 1*x z
def nv (z : Dom) := z.1 2*x z+z.1 3*z.1 0
def first (z : Dom) := z.1 4*ρ (z.1 0)
def last (z : Dom) := z.1 5*ρ (q₂ z)
def LHS (z : Dom) := (1-z.1 10)*first z+z.1 10*last z
def RHS (z : Dom) := (1-z.1 10)*last z+z.1 10*first z
def phase (z : Dom) := (1-2*z.1 10)*(z.1 6/x z*ρ (z.1 0)-z.1 7/x z*ρ (q₂ z)) -
  z.1 8*y z/x z-z.1 9*y z
def A (z : Dom) : ℂ := ((pad z.2*one.bump (nv z)*(densityQ (z.1 0)*densityQ (q₂ z)):ℝ):ℂ)
theorem coords (i : Fin 12) : ContDiff ℝ ∞ (fun z : Dom => z.1 i) :=
  (contDiff_apply ℝ ℝ i).comp contDiff_fst
theorem xp : ContDiff ℝ ∞ x :=
  contDiff_exp.comp ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 0).contDiff.comp contDiff_snd)
theorem yp : ContDiff ℝ ∞ y :=
  contDiff_exp.comp ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 2) 1).contDiff.comp contDiff_snd)
theorem qp : ContDiff ℝ ∞ q₂ := ((coords 11).mul (coords 0)).add ((coords 1).mul xp)
theorem fp : ContDiff ℝ ∞ first := (coords 4).mul (ρ_smooth.comp (coords 0))
theorem lp : ContDiff ℝ ∞ last := (coords 5).mul (ρ_smooth.comp qp)
theorem ap : ContDiff ℝ ∞ A := by
  have hd : ContDiff ℝ ∞ densityQ := one.bump.contDiff.mul ρ_smooth
  have hn : ContDiff ℝ ∞ nv := ((coords 2).mul xp).add ((coords 3).mul (coords 0))
  exact Complex.ofRealCLM.contDiff.comp (((pad.contDiff.comp contDiff_snd).mul
    (one.bump.contDiff.comp hn)).mul ((hd.comp (coords 0)).mul (hd.comp qp)))
def fixed : Profile V where
  pars := Metric.closedBall 0 64
  box := Metric.closedBall 0 12
  ck := isCompact_closedBall _ _
  cb := isCompact_closedBall _ _
  A := A
  p := phase
  u := LHS
  v := RHS
  a := ap
  phase := by
    have h (z : Dom) : x z ≠ 0 := (exp_pos _).ne'
    exact ((((contDiff_const.sub (contDiff_const.mul (coords 10))).mul
      ((((coords 6).div xp h).mul (ρ_smooth.comp (coords 0))).sub
       (((coords 7).div xp h).mul (ρ_smooth.comp qp)))).sub
        (((coords 8).mul yp).div xp h)).sub ((coords 9).mul yp))
  one := ((contDiff_const.sub (coords 10)).mul fp).add ((coords 10).mul lp)
  two := ((contDiff_const.sub (coords 10)).mul lp).add ((coords 10).mul fp)
  g := g
  h := gc
def vec (t Δ a b u w B D E F ratio : ℝ) (neg : Bool) : V :=
  ![t,Δ,a,b,u,w,B,D,E,F,if neg then 1 else 0,ratio]
theorem combine_sign (t Δ a b u w B D E F ratio L : ℝ) (neg : Bool) (z : Plane) :
    let s := exp (z 0)
    let h := exp (z 1)
    let t' := ratio*t+Δ*s
    (pad z:ℂ) * (MX49.orient neg (
      (one.bump (a*s+b*t):ℂ) * MX49.wave (L*u) (L*w) (L*B/s) (L*D/s) t t') *
      (char25 (-(L*E*h/s))*char25 (-(L*F*h)))) =
    fixed.eval L (vec t Δ a b u w B D E F ratio neg,z) := by
  intro s h t'
  have sc (r : ℝ) : star (r:ℂ) = r := by simp
  have sg (r : ℝ) : star (g r) = gc r := rfl
  have sh (r : ℝ) : star (gc r) = g r := star_star (g r)
  rw [Profile.eval]
  simp only [fixed]
  have sm (a b : ℂ) : star (a*b) = star a*star b := by rw [star_mul,mul_comm]
  cases neg <;>
    simp [MX49.wave,MX49.orient,A,LHS,RHS,first,last,phase,q₂,nv,x,y,vec,s,h,t',
      sc,sg,sh,char_star,sm,Complex.ofReal_mul]
  all_goals
    simp only [mul_assoc]
    simp only [char_add]
    ring_nf

end Sheet59
end MX59
