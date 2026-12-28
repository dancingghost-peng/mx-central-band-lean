import Shell96
import Price96
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff MatrixGroups ComplexInnerProductSpace Classical
noncomputable section
namespace MX96
open ModularGroup
open scoped Modular Pointwise
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec CongruenceSubgroup
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 44000
variable {n N i x y : ℕ} {sf : Squarefree n} {l : ℝ} {f : ℍ → ℂ} {s : Seeds32} {h : Bool} {sg : ℤ}
attribute [local irreducible] code32 origin32 key32
open MX90


theorem smallFront {g : ℂ → ℂ} (v : Spectral42 g) (s : Seeds32) (N : ℕ) :
    Small s N false (fwd g) := by
  obtain ⟨C,hC⟩ := v.2.2
  refine ⟨8*|C|,by positivity,fun i hi _ => ?_⟩
  let u := (Tab s N false).ν i
  have hu : -(7/64)^2 ≤ u := (Tab s N false).admissible i hi
  let j := boxJ (Real.sqrt u)
  change ‖g (order u)‖ * ((2:ℝ)^j)^2 ≤ 8*|C| *(3/4:ℝ)^j
  have b := (hC (order u) (by linarith [imaginary hu])).trans (le_abs_self _)
  have eq : Real.sqrt u ≤ ‖order u‖ := by
    unfold order;split
    next hn => rw [Real.sqrt_eq_zero_of_nonpos hn.le];exact norm_nonneg _
    · simp [abs_of_nonneg (Real.sqrt_nonneg _)]
  have major : (2:ℝ)^boxJ (Real.sqrt u) ≤ 2*(1+‖order u‖) := by
    by_cases e : boxJ (Real.sqrt u) = 0
    · rw [e,pow_zero];linarith [norm_nonneg (order u)]
    have he := shell_low _ e
    rw [abs_of_nonneg (by positivity)] at he
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
    (show (1:ℝ)/2 ≤ 3/4 by norm_num) j) (by positivity : (0:ℝ) ≤ 8*|C|))
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_assoc,← pow_succ]
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 8))
  rw [mul_left_comm (8:ℝ)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) major 3).trans
    (by rw [mul_pow];norm_num)) (norm_nonneg _)

def waves (sg : ℤ) (e : ℂ) (G : ℝ → ℂ) :=
  ∃ v : ℝ, -(7/64)^2 ≤ v ∧ e = mult (order v) ∧ G = waveKernel sg (order v)
def hols (e : ℂ) (G : ℝ → ℂ) :=
  ∃ k : ℕ, 2 ≤ k ∧ Even k ∧ e = ((k:ℂ)-1)^2 ∧ G = holKernel k
structure CompactBessel : Prop where
  realAxis : ∀ sg : ℤ, sg=1 ∨ sg= -1 → Local (waves sg)
  weight : Local hols

theorem smallBack {H : ℝ → ℂ} (p : CompactBessel) (t : Geometric42 H)
    (z : sg=1 ∨ sg= -1) (s : Seeds32) (N : ℕ) (h : Bool) :
    Small s N h (back H sg h) := by
  cases h
  · obtain ⟨A,a,b⟩ := price (σ:=kernelSign sg) t (p.realAxis sg z)
    refine ⟨A,a,fun i hi e => ?_⟩
    let v := (Tab s N false).ν i
    have hv : -(7/64)^2 ≤ v := (Tab s N false).admissible i hi
    have o := (bk313_30.maass (1/4) (by norm_num) (by norm_num) sg z (order v) (imaginary hv)).ode
    have d := b ⟨v,hv,rfl,rfl⟩ o _ ((order_height v).resolve_left e)
    simp only [back,key,Bool.false_eq_true,if_false,true_or,if_true,norm_mul]
    split_ifs <;> simp only [norm_neg,norm_one,mul_one] <;> exact d
  · obtain ⟨A,a,b⟩ := price (σ:=1) t p.weight
    refine ⟨A,a,fun i hi _ => ?_⟩
    let k := (Tab s N true).k i
    have hk : 2 ≤ k ∧ Even k := (Tab s N true).admissible i hi
    have o := (bk313_30.hol (1/4) (by norm_num) (by norm_num) k hk.1 hk.2).ode
    by_cases e : sg=1
    · simp only [back,key,e,or_true,if_true,mul_one]
      exact b ⟨k,hk.1,hk.2,rfl,rfl⟩ o _ (weight_height hk.1)
    simp only [back,Bool.true_eq_false,e,or_self,if_false,norm_zero,zero_mul]
    positivity
end MX96
