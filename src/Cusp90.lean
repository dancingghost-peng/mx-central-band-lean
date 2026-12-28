import End43
import Mathlib.NumberTheory.ModularForms.QExpansion
open MeasureTheory Filter Real
open scoped Topology UpperHalfPlane ENNReal ContDiff Classical
noncomputable section
namespace MX90
open Finset MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
attribute [local irreducible] code32 origin32 key32
variable {N i j x y k : ℕ} {h : Bool} {s r : Seeds32} {U : ℝ} {sg : ℤ}
open CongruenceSubgroup ModularGroup ModularForm UpperHalfPlane
open scoped ModularForm MatrixGroups Manifold
variable {F : Field31} {l : ℕ → ℝ} {ν : ℝ}

abbrev CF (N k : ℕ) := CuspForm (Gamma0 N) (k:ℤ)
def a (g : CF N k) (n : ℕ) := (qExpansion 1 g).coeff n

theorem period (N : ℕ) : (1:ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T,Gamma0_mem.mpr (by simp [ModularGroup.T]),?_⟩
  ext i j
  change ((ModularGroup.T i j:ℤ):ℝ) = _
  fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.upperRightHom,ModularGroup.T]

theorem coeff (g : CF N k) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    a g n = (Real.exp (2*π*n*t):ℂ) *
      four31 (fun x => g (point38 x ht)) n := by
  rw [a,ModularFormClass.qExpansion_coeff_eq_intervalIntegral g one_pos (period N) n ht,
    Complex.ofReal_one,div_one,one_mul,four31,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  have p : (⟨(u:ℂ)+(t:ℂ)*Complex.I,by simpa using ht⟩:ℍ) = point38 u ht := by
    apply UpperHalfPlane.ext;apply Complex.ext <;> simp [point38]
  dsimp only
  rw [p,←mul_assoc]
  apply congrArg (· * g (point38 u ht))
  rw [Function.Periodic.qParam,Complex.ofReal_one,div_one,←Complex.exp_nat_mul,
    one_div,← Complex.exp_neg,tone31,Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  push_cast
  linear_combination -((n:ℂ)*2*π*t)*Complex.I_sq

theorem unlift {f : ℍ → ℂ} (sf : Squarefree N) (e : Even k) (c : AtCusps38 N true k f) :
    ∃ g : CF N k, ∀ z : ℍ, f z = (z.im:ℂ)^(k/2)*g z := by
  have : NeZero N := ⟨sf.ne_zero⟩
  obtain ⟨F,d,t⟩ := c.hol rfl
  let g : ℍ → ℂ := fun z => F z
  have slash (b : G33) (z : ℍ) : Slash33 true k b f z =
      (z.im:ℂ)^(k/2) * (g ∣[(k:ℤ)] b) z := by
    rw [Slash33,t,←mul_assoc,SL_slash_apply,ModularGroup.denom_apply,zpow_neg,zpow_natCast]
    obtain ⟨j,hj⟩ := e
    rw [show k = 2*j by omega,Nat.mul_div_cancel_left _ (by decide : 0 < 2),normalize38]
    simp only [hd33,g,div_eq_mul_inv]
    ring
  have sl (b : G33) (hb : b ∈ Gamma0 N) : g ∣[(k:ℤ)] b = g := by
    funext z
    apply mul_left_cancel₀ (pow_ne_zero (k/2) (Complex.ofReal_ne_zero.mpr z.im_pos.ne'))
    rw [← slash,Slash33,c.auto b hb,← mul_assoc,mul_comm (star _),unitphase33,one_mul]
    exact t z
  have zero (b : G33) : IsZeroAtImInfty (g ∣[(k:ℤ)] b) := by
    obtain ⟨C,T,w⟩ := c.tail b
    have tend : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
    change Tendsto _ atImInfty (𝓝 0)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (tend.const_div_atTop C)
    filter_upwards [tend.eventually (eventually_ge_atTop T),tend.eventually (eventually_ge_atTop 1)]
      with z hz h1
    have v := w z hz
    rw [slash,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos z.im_pos] at v
    apply (le_div_iff₀ z.im_pos).mpr
    apply le_trans _ v
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h1)) z.im_pos.le
  have md : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g :=
    fun z => MDifferentiableAt.comp z (DifferentiableAt.mdifferentiableAt (d _ z.im_pos)) z.mdifferentiable_coe
  refine ⟨{toFun := g, slash_action_eq' := ?_, holo' := md, zero_at_cusps' := ?_},t⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact sl b hb
  · intro q hq
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hq
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hq]
    exact fun b _ => zero b

def wt (k n : ℕ) := (n:ℝ)^(((k:ℝ)-1)/2)
theorem mult (k p n : ℕ) : wt k (p*n) = wt k p * wt k n := by
  unfold wt
  rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]

theorem square_wt (k : ℕ) {p : ℕ} (hp : 0 < p) :
    ((p:ℂ)^((k:ℤ)-1)) = (wt k p:ℂ)^2 := by
  rw [wt,← Complex.ofReal_natCast p,← Complex.ofReal_zpow,←Complex.ofReal_pow,←Real.rpow_mul_natCast (by positivity),
    ←Real.rpow_intCast]
  push_cast
  ring_nf

theorem ratio (e : Even k) (hx : 0 < x) :
    (Real.sqrt x:ℂ) * (↑(1/(x:ℝ)) : ℂ)^(k/2) * (wt k x:ℂ) = 1 := by
  have r : ((k/2:ℕ):ℝ) = (k:ℝ)/2 := by
    obtain ⟨j,hj⟩ := e
    rw [show k=2*j by omega,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    push_cast;ring
  rw [←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_mul,wt,Real.sqrt_eq_rpow,
    one_div (x:ℝ),inv_pow,← Real.rpow_natCast,←Real.rpow_neg (by positivity),r,
    ← Real.rpow_add (by positivity),← Real.rpow_add (by positivity),
    show 1/2+(-((k:ℝ)/2))+((k:ℝ)-1)/2 = 0 by ring] 
  simp

theorem converted (e : Even k) (g : CF N k) (u : ∀ z : ℍ,
    pull33 F z = (z.im:ℂ)^(k/2)*g z) (hx : 0 < x) :
    a g x = (Real.exp (2*π):ℂ) * (wt k x:ℂ) * scaled31 F x 1 := by
  have ht : 0 < 1/(x:ℝ) := by positivity
  have t : 2*π*x*(1/(x:ℝ)) = 2*π := by field_simp
  rw [coeff g x ht,t,scaled31,four31,four31,←mul_assoc,←intervalIntegral.integral_const_mul,
    ←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  have v : F y (1/x) = (↑(1/(x:ℝ)) : ℂ)^(k/2) * g (point38 y ht) := u (point38 y ht)
  dsimp only
  rw [v]
  linear_combination -((Real.exp (2*π):ℂ)*tone31 x y*g (point38 y ht))*(ratio e hx)

theorem v43 (p : ∀ N : ℕ, Squarefree N → ∀ k : ℕ, 2≤k → Even k → ∀ g : CF N k,
    (∀ n : ℕ, 0<n → n≤depth43 N k → a g n = 0) → g=0) : Valence43 := by
  intro N k sf hk e f u ne
  obtain ⟨g,eq⟩ := unlift sf e u
  by_contra! h
  apply ne
  have v : g=0 := by
    apply p N sf k hk e g
    intro n hn hD
    rw [coeff g n (by norm_num : (0:ℝ)<1)]
    suffices four31 (fun x => g (point38 x (by norm_num : (0:ℝ)<1))) n = coeff43 n f by
      rw [this,h n hn hD,mul_zero]
    rw [four31,coeff43]
    apply intervalIntegral.integral_congr
    intro x _
    have w : line38 f (by norm_num : (0:ℝ)<1) x =
        g (point38 x (by norm_num : (0:ℝ)<1)) := by
      simpa [line38,point38] using eq (point38 x (by norm_num : (0:ℝ)<1))
    dsimp only
    rw [w,mul_comm,tone31,ph43]
    congr 2
    ring
  funext z
  rw [eq,v]
  simp
end MX90
