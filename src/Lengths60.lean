import Checks60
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

namespace Scene
variable (s : Scene) {H : ℕ} {Q K f z : ℝ}

theorem lengths (a : s.Check H Q K f z) (i : s.I) (sp : Spectra H (s.selected i)) :
    Lengths H Q K f z (s.selected i) := by
  let v := s.selected i
  have hh := a.hh
  have ht := a.big
  have hg : 0 < (v.g:ℝ) := by exact_mod_cast v.hg
  have hp : 0 < (v.P:ℝ) := by exact_mod_cast v.hp
  have hv : 1 ≤ (v.V:ℝ) := by exact_mod_cast v.hV
  have hy := v.hb
  have hz : 0 < (H:ℝ)^z := by positivity
  let J := (H:ℝ)^z
  obtain ⟨h₁,h₂,hc,_⟩ := s.pool_size i
  have he := s.live_props i
  obtain ⟨hl,hu⟩ := a.short _ h₁
  obtain ⟨hr,hw⟩ := a.short _ h₂
  change J ≤ (v.J₁:ℝ) at hl
  change (v.J₁:ℝ) ≤ 2*J at hu
  change J ≤ (v.J₂:ℝ) at hr
  change (v.J₂:ℝ) ≤ 2*J at hw
  have hj : (v.P:ℝ)*v.g=v.J₁*(v.J₂:ℝ) := by rw [v.first,v.j₂];push_cast;ring
  have hm : (v.C:ℝ)*v.g ≤ s.K.n*(2*J)*(2*J) := by
    rw [v.vol]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (s.K.n:ℝ)))
      hw (by positivity) (by positivity)
  have hD : v.Z*v.g ≤ 4*v.e*J*v.U := by
    apply (mul_le_mul_of_nonneg_right (v.heightZ he.1) hg.le).trans
    have hd : v.topD*v.g=((v.c:ℝ)*v.J₂+v.e*v.J₁)*v.U := by
      rw [Lane.topD,Lane.a,v.j₁,v.j₂];push_cast;ring
    rw [hd]
    have ho : (v.c:ℝ) ≤ v.e := by exact_mod_cast he.2.1
    apply le_trans (b:=((v.e:ℝ)*(2*J)+v.e*(2*J))*v.U)
    · gcongr
    · exact le_of_eq (by ring)
  have he' : v.e ∈ s.C := (s.valid (mem_sigma.mp i.val.property).1).he
  refine ⟨a.hu,sp.aux.trans (sp.cost.trans (rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hh) (by unfold eps;norm_num))),v.y_le.trans a.q,a.k,?_,hl,?_,a.sq,
    ?_,?_,?_,?_,a.u,a.kmax⟩
  · exact hm.trans ((le_of_eq (by ring :
      (s.K.n:ℝ)*(2*J)*(2*J)=4*s.K.n*J^2)).trans
      (mul_le_mul_of_nonneg_right a.mult (sq_nonneg J)))
  · apply le_trans (b:=(v.J₁:ℝ))
    · exact_mod_cast Nat.le_of_dvd (by have := v.large₁;omega : 0 < v.J₁)
        (show v.g ∣ v.J₁ from ⟨v.j,by rw [mul_comm];exact v.j₁⟩)
    exact hu.trans (mul_le_mul_of_nonneg_right ht hz.le)
  · change v.Z ≤ T H*(v.U*J/v.g)
    rw [←mul_div_assoc,le_div_iff₀ hg]
    apply hD.trans
    rw [mul_assoc (4*(v.e:ℝ)),mul_comm J]
    exact mul_le_mul_of_nonneg_right (a.aux _ he') (by positivity)
  · apply le_trans _ (a.thin _ he')
    apply add_le_add le_rfl
    rw [div_le_div_iff₀ hp hz]
    apply le_of_mul_le_mul_right _ hg
    have h₀ : J*J ≤ (v.P:ℝ)*v.g := by rw [hj];gcongr
    calc
      _ = v.Z*v.g*J := by ring
      _ ≤ 4*v.e*J*v.U*J := mul_le_mul_of_nonneg_right hD hz.le
      _ = 4*v.e*v.U*(J*J) := by ring
      _ ≤ 4*v.e*v.U*((v.P:ℝ)*v.g) := mul_le_mul_of_nonneg_left h₀ (by positivity)
      _ = _ := by change 4*v.e*v.U*((v.P:ℝ)*v.g)=4*v.e*v.U*v.P*v.g;ring
  · have hX : (v.A:ℝ)*v.V=s.X := by exact_mod_cast s.commonX i.val
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hv).trans
      ((le_of_eq hX).trans (a.X.trans (mul_le_mul_of_nonneg_right ht (by positivity))))
  · change v.C*v.B*v.Y ≤ (T H)^3*H*(v.U*J/v.g)
    rw [←mul_div_assoc,le_div_iff₀ hg]
    have hd : v.C*v.B*v.Y*v.g = v.C*v.g*s.Q.n*v.c/v.V := by
      change v.C*v.B*((s.Q.n:ℝ)*v.c/(v.V*v.B))*v.g = _
      field_simp
    rw [hd]
    have := v.posC
    apply (div_le_self (by positivity : 0 ≤ v.C*v.g*s.Q.n*v.c) hv).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity :
      0 ≤ (s.Q.n:ℝ))) (by positivity : 0 ≤ (v.c:ℝ))).trans
    have h := mul_le_mul_of_nonneg_right (a.prod _ hc) hz.le
    change 4*(s.K.n:ℝ)*J*s.Q.n*v.c*J ≤ (T H)^3*H*v.U*J at h
    apply le_trans _ (h.trans _)
    · exact le_of_eq (by ring)
    · exact le_of_eq (by ring)
end Scene

end MX60
