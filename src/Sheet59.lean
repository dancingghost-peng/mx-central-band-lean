import Profile59
import Test59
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
def par59 (p : Ax) (t F C Y L : ℝ) (neg : Bool) :=
  vec t p.d p.a p.b (p.u/L) (p.v/L) (p.s/L) (p.t/L) (t*Y*F/C/L) 0 p.w neg

theorem mem59 {p : Ax} {t F C Y L : ℝ} (neg : Bool) (h : p.Small L)
    (ht : t ∈ Set.Icc (0:ℝ) 5) (hf : 0 < F) (hc : 0 < C) (hy : 0 < Y)
    (he : Y*F/C ≤ L) : par59 p t F C Y L neg ∈ fixed.pars := by
  have hp := zero_lt_one.trans_le h.hl
  have tt : |t| ≤ 64 := by rw [abs_of_nonneg ht.1];linarith [ht.2]
  have hq (x : ℝ) (hh : |x| ≤ L) : |x/L| ≤ 64 := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp];linarith
  have hh : |t*Y*F/C/L| ≤ 64 := by
    have := ht.1
    rw [abs_of_nonneg (by positivity),div_le_iff₀ hp,show t*Y*F/C=t*(Y*F/C) by ring]
    nlinarith [ht.2]
  change par59 p t F C Y L neg ∈ Metric.closedBall (0:V) 64
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 64)]
  intro i
  rw [Real.norm_eq_abs]
  have h₁ := h.ha.trans (by norm_num : (12:ℝ) ≤ 64)
  have h₂ := h.hd.trans (by norm_num : (12:ℝ) ≤ 64)
  have h₃ := h.hw.trans (by norm_num : (4:ℝ) ≤ 64)
  have hn : |if neg then (1:ℝ) else 0| ≤ 64 := by split <;> norm_num
  fin_cases i <;> simp [par59,vec,tt,h₁,h₂,h₃,h.hb,hq _ h.hu,hq _ h.hv,hq _ h.hs,hq _ h.ht,hh,hn]

def at59 (i : V) (L : ℝ) (v : Plane) (z : Plane) := fixed.eval L (i,z+v)

theorem supp (i : V) (L : ℝ) (v : Plane) :
    tsupport (at59 i L v) ⊆ (fun x => x+v) ⁻¹' fixed.box := by
  apply closure_minimal _
    (fixed.cb.isClosed.preimage (continuous_id.add continuous_const))
  intro z hz
  change z+v ∈ Metric.closedBall (0:Plane) 12
  by_contra he
  rw [Metric.mem_closedBall,not_le] at he
  have he' : pad (z+v) = 0 := pad.zero_of_le_dist he.le
  exact hz (by simp [at59,Profile.eval,fixed,A,he'])

def sch (i : V) (L : ℝ) (v : Plane) : 𝓢(Plane,ℂ) :=
  (show HasCompactSupport (at59 i L v) from
    IsCompact.of_isClosed_subset ((Homeomorph.addRight v).isProperMap.isCompact_preimage fixed.cb)
      (isClosed_tsupport _) (supp i L v)).toSchwartzMap
    ((fixed.deriv.1 L).comp (contDiff_const.prodMk (contDiff_id.add contDiff_const)))

def chart (p : Ax) (t F C Y L : ℝ) (neg : Bool) :=
  sch (par59 p t F C Y L neg) L (MX49.move C F)

theorem sample {p : Ax} {t F C Y L : ℝ} (neg : Bool) (h : p.Small L)
    (ht : t ∈ Set.Icc (0:ℝ) 5) (hf : 0 < F) (hc : 0 < C) (hy : 0 < Y)
    (he : Y*F/C ≤ L) : fixed.Sample L (chart p t F C Y L neg) :=
  ⟨_,mem59 neg h ht hf hc hy he,_,supp _ _ _,fun _ => rfl⟩

theorem evaluate (p : Ax) (t Y : ℝ) (neg : Bool) {F C L c l : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hC : 0 < C) (hl : 0 < l) (hF : 0 < F)
    (hr : C ≤ 2*c ∧ c ≤ 5*C) (hs : F ≤ 2*l ∧ l ≤ 2*F) :
    chart p t F C Y L neg (pt (log c) (log l)) =
      MX49.orient neg (p.weight (c/C) t)*char25 (-(t*(Y*l/c))) := by
  let z := pt (log c) (log l) + MX49.move C F
  have hx : exp (z 0) = c/C := by simp [z,MX49.move,pt,exp_add,exp_neg,exp_log hc,exp_log hC,div_eq_mul_inv]
  have hy : exp (z 1) = l/F := by simp [z,MX49.move,pt,exp_add,exp_neg,exp_log hl,exp_log hF,div_eq_mul_inv]
  have hu : (pad z:ℂ) = 1 := surface_one hc hC hl hF hr hs
  have hm (x : ℝ) : L*(x/L)=x := by field_simp
  change fixed.eval L (par59 p t F C Y L neg,z) = _
  unfold par59
  rw [←combine_sign]
  dsimp only
  rw [hx,hy,hu,one_mul,hm,hm,hm,hm,hm,mul_zero,zero_mul,neg_zero,
    show t*Y*F/C*(l/F)/(c/C) = t*(Y*l/c) by field_simp]
  simp only [char25,AddChar.map_zero_eq_one,Circle.coe_one,mul_one]
  rfl
end Sheet59

end MX59
