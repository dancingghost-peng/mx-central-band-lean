import Final93
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX94
open MX91 ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {n : ℕ} {sf : Squarefree n} {l y : ℝ} {f : ℍ → ℂ}
variable {d x : ℝ} {k : ℤ} {u v w : ℝ → ℂ}

def freq (d : ℝ) (k : ℤ) : ℝ := k * (2*π) / d
def tone (d : ℝ) (k : ℤ) (x : ℝ) := Complex.exp (-(x:ℂ) * (freq d k * Complex.I))
def cf (d : ℝ) (k : ℤ) (u : ℝ → ℂ) := ∫ x in (0:ℝ)..d, tone d k x*u x
def coeff (d : ℝ) (k : ℤ) (R : ℂ → ℂ) (y : ℝ) := cf d k (fun x => R (pt40 x y))
theorem toneD (d : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (tone d k) ((-(freq d k * Complex.I))*tone d k x) x := by
  unfold tone
  simpa [mul_comm] using (((hasDerivAt_id' x).ofReal_comp.neg).mul_const
    ((freq d k:ℂ)*Complex.I)).cexp
theorem toneC (d : ℝ) (k : ℤ) : Continuous (tone d k) :=
  continuous_iff_continuousAt.mpr (fun x => (toneD d k x).continuousAt)
theorem toneN (d : ℝ) (k : ℤ) (x : ℝ) : ‖tone d k x‖ = 1 := by
  rw [tone,Complex.norm_exp];simp
theorem part (k : ℤ) (hd : 0 < d) (p : Function.Periodic u d)
    (j : ∀ x, HasDerivAt u (v x) x) (c : Continuous v) :
    cf d k v = (freq d k*Complex.I) * cf d k u := by
  have b : Continuous u := continuous_iff_continuousAt.mpr (fun x => (j x).continuousAt)
  have a := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=0) (b:=d) (toneC d k).continuousOn b.continuousOn (fun x _ => toneD d k x)
    (fun x _ => j x) ((continuous_const.mul (toneC d k)).intervalIntegrable 0 d)
    (c.intervalIntegrable 0 d)
  have e : tone d k d = 1 := by
    rw [tone,freq,← Complex.exp_int_mul_two_pi_mul_I (-k)]
    congr 1
    push_cast
    have dn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp

  have g : u d = u 0 := by simpa using p 0
  have h : tone d k 0 = 1 := by simp [tone]
  unfold cf
  rw [a,e,h,g,sub_self]
  simp_rw [mul_assoc,intervalIntegral.integral_const_mul]
  ring
theorem twice (k : ℤ) (hd : 0 < d) (p : Function.Periodic u d)
    (j : ∀ x, HasDerivAt u (v x) x) (dd : ∀ x, HasDerivAt v (w x) x) (c : Continuous w) :
    cf d k w = -((freq d k:ℂ)^2)*cf d k u := by
  have b : Continuous v := continuous_iff_continuousAt.mpr (fun x => (dd x).continuousAt)
  have pv : Function.Periodic v d := by
    intro x
    have e := (j (x+d)).scomp (h:=fun s => s+d) x ((hasDerivAt_id' x).add_const d)
    simp only [Function.comp_def,p _,one_smul] at e
    exact e.unique (j x)
  rw [part k hd pv dd c,part k hd p j b,← mul_assoc,← sq,mul_pow,Complex.I_sq]
  ring
end MX94
