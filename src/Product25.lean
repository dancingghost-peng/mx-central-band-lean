import Jets25
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
variable {f g : ℝ → E → ℂ}
theorem Jets.mul (hf : Jets K f) (hg : Jets K g) :
    Jets K (fun L x => f L x * g L x) := by
  refine ⟨fun L => (hf.1 L).mul (hg.1 L),fun n => ?_⟩
  choose A ha hA using hf.2
  choose B hb hB using hg.2
  refine ⟨∑ i ∈ range (n+1), (n.choose i:ℝ)*A i*B (n-i),
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity) (ha _)) (hb _),?_⟩
  intro L hl x hx
  apply (norm_iteratedFDeriv_mul_le (hf.1 L) (hg.1 L) x
    (by exact WithTop.coe_le_coe.mpr le_top : (n:ℕ∞ω) ≤ ∞)).trans
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have h := ha i
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (hA i L hl x hx)
    (Nat.cast_nonneg (n.choose i))) (hB (n-i) L hl x hx) (norm_nonneg _) (by positivity)).trans
  rw [show L^n = L^i*L^(n-i) by rw [← pow_add,Nat.add_sub_of_le hi']]
  exact le_of_eq (by ring)

def char25 (x : ℝ) : ℂ := 𝐞 x
theorem char_line : BoundedLine char25 := by
  have hs : ContDiff ℝ ∞ char25 := by
    have hc : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    unfold char25
    simp only [fourierChar_apply]
    fun_prop
  refine ⟨hs,fun n => ⟨‖iteratedFDeriv ℝ n char25 0‖,?_⟩⟩
  intro x
  have ht : (fun y => char25 (y+x)) = fun y => char25 x • char25 y := by
    funext y
    rw [add_comm]
    simp only [char25,AddChar.map_add_eq_mul,Circle.coe_mul,smul_eq_mul]
  have he := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=char25) n x 0
  rw [ht,zero_add,iteratedFDeriv_const_smul_apply'
    (hs.of_le (by exact WithTop.coe_le_coe.mpr le_top)).contDiffAt] at he
  rw [← he,norm_smul,show ‖char25 x‖ = 1 from Circle.norm_coe _,one_mul]

theorem restrict_deriv {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P × E → ℂ} (hg : ContDiff ℝ ∞ g) (p : P) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun z => g (p,z)) x‖ ≤ ‖iteratedFDeriv ℝ n g (p,x)‖ := by
  let L := ContinuousLinearMap.inr ℝ P E
  let a : P × E := (p,0)
  have hl : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one (by
    intro y
    simp [L,Prod.norm_def])
  have he : (fun z => g (p,z)) = (fun y => g (y+a)) ∘ L := by ext z; simp [a,L]
  have hf : ContDiff ℝ ∞ (fun y => g (y+a)) := hg.comp (contDiff_id.add contDiff_const)
  rw [he,L.iteratedFDeriv_comp_right hf _ (by exact WithTop.coe_le_coe.mpr le_top),
    iteratedFDeriv_comp_add_right,show L x + a = (p,x) by simp [L,a]]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hl))

end Estimate
end MX19
