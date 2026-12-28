import Ranges90
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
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

open CongruenceSubgroup ModularGroup ModularForm UpperHalfPlane SlashInvariantForm
open scoped ModularForm MatrixGroups Manifold Pointwise
open Matrix.SpecialLinearGroup
set_option maxRecDepth 26000
set_option maxHeartbeats 5000000
local notation "B" => (Gamma0 N : Subgroup (GL (Fin 2) ℝ))
local notation "Q" => (𝒮ℒ ⧸ Subgroup.subgroupOf B 𝒮ℒ)

theorem number : Nat.card Q = (Gamma0 N).index := by
  change (B).relIndex 𝒮ℒ = _
  rw [← Subgroup.index_comap]
  exact congrArg Subgroup.index (Subgroup.comap_map_eq_self_of_injective mapGL_injective (Gamma0 N))

variable [NeZero N]
theorem divide (g : CF N k) :
    ∃ v : ℍ → ℂ, AnalyticAt ℂ (cuspFunction 1 v) 0 ∧
      (ModularForm.norm 𝒮ℒ g : ℍ → ℂ) = (g : ℍ → ℂ) * v := by
  let := Fintype.ofFinite Q
  let o : Q := ⟦(1:𝒮ℒ)⟧
  let I := (univ : Finset Q).erase o
  let F := quotientFunc (ℋ:=𝒮ℒ) g
  let v := ∏ q ∈ I, F q
  have hc : B ≤ 𝒮ℒ := by
    rintro x ⟨y,_,rfl⟩
    exact ⟨y,rfl⟩
  have inv (a : GL (Fin 2) ℝ) (ha : a ∈ B) :
      v ∣[(k:ℤ)*I.card] a = v := by
    let b : 𝒮ℒ := ⟨a,hc ha⟩
    have r : b • o = o := by
      change (⟦b*1⟧ : Q) = ⟦(1 : 𝒮ℒ)⟧
      rw [mul_one]
      symm
      rw [Quotient.eq,QuotientGroup.leftRel_apply,inv_one,one_mul]
      exact ha
    have e : I.image (MulAction.toPerm b⁻¹) = I := by
      ext q
      rw [mem_image]
      simp only [I,mem_erase,mem_univ,and_true]
      constructor
      · rintro ⟨p,hp,rfl⟩ z
        apply hp
        change b⁻¹ • p = o at z
        rw [←r,←z,smul_inv_smul]
      · exact fun w => ⟨b • q,fun u => w (MulAction.injective b (u.trans r.symm)),inv_smul_smul b q⟩
    unfold v
    rw [ModularForm.prod_slash,Subgroup.HasDetPlusMinusOne.abs_det ha,one_zpow,one_smul]
    change (∏ q ∈ I, quotientFunc g q ∣[(k:ℤ)] a) = _
    simp_rw [quotientFunc_smul g (hc ha)]
    exact (prod_image (MulAction.toPerm b⁻¹).injective.injOn (f:=F) (s:=I)).symm.trans
      (congrArg (fun s => ∏ q ∈ s, F q) e)
  let V : SlashInvariantForm B ((k:ℤ)*I.card) := ⟨v,inv⟩
  have hol : MDiff v := by
    exact .prod (Quotient.forall.mpr fun ⟨r,hr⟩ _ => (ModularForm.translate g r⁻¹).holo')
  have bdd : IsBoundedAtImInfty v := by
    unfold v IsBoundedAtImInfty Filter.BoundedAtFilter
    rw [show (1 : ℍ → ℝ) = (fun _ => ∏ _i ∈ I, (1:ℝ)) by ext; simp, Finset.prod_fn]
    apply Asymptotics.IsBigO.finsetProd
    refine Quotient.forall.mpr fun ⟨r,hr⟩ _ => ?_
    obtain ⟨t,rfl⟩ := hr
    change IsBoundedAtImInfty ((g : ℍ → ℂ) ∣[(k:ℤ)] (mapGL ℝ t)⁻¹)
    rw [←map_inv]
    have w := ModularFormClass.bdd_at_infty_slash g t⁻¹
    rw [ModularForm.SL_slash] at w
    exact w
  refine ⟨v, UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex V (period N)) hol bdd,?_⟩
  rw [ModularForm.coe_norm]
  change (∏ q : Q, F q) = _
  rw [←mul_prod_erase _ F (mem_univ o)]
  have z : F o = (g : ℍ → ℂ) := by simp [F,o]
  rw [z]

theorem sturm : Sturm := by
  intro n sf k _ _ g h
  let : NeZero n := ⟨sf.ne_zero⟩
  have ord : (↑(depth43 n k) : ℕ∞) < (qExpansion 1 g).order := by
    refine lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) (PowerSeries.nat_le_order _
      (depth43 n k+1) ?_)
    intro i hi
    by_cases z : i=0
    · subst i
      exact CuspFormClass.qExpansion_coeff_zero g one_pos (period n)
    exact h i (by omega) (by omega)
  obtain ⟨v,av,e⟩ := divide g
  have prod : ModularForm.norm 𝒮ℒ g = 0 := by
    apply ModularForm.sturm_bound_levelOne
    rw [e,number,UpperHalfPlane.qExpansion_mul (ModularFormClass.analyticAt_cuspFunction_zero
      g one_pos (period n)) av, PowerSeries.order_mul]
    rw [←Nat.cast_mul, Int.toNat_natCast, Nat.mul_comm]
    exact lt_of_lt_of_le ord le_self_add
  exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ g).mp prod)
end MX90
