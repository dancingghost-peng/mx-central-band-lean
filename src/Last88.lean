import Rate88
open Finset Filter Real
noncomputable section
namespace MX88
open MX MX19 MX48 MX19.Estimate.Spec
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 22000
variable {H X t n q r i u : ℕ} {B : ℝ}
variable {a x : Vec r}


open scoped Topology
def C (B : ℝ) := totalC B 4 + totalC B 5 + farC 7

theorem Cnonneg (B : ℝ) : 0 ≤ C B := by
  have hh := MX75.lc
  have hz := ln2
  unfold C totalC farC tagC cw rowC cp cc cm MX87.constant MX87.rcost MX72.Y MX53.B
  positivity

theorem original_three (H X t : ℕ) (B : ℝ) :
    MX86.last H X t (moduli H X B) ≤
       root H X t 5 B + root H X t 6 B + root H X t 7 B := by
  unfold MX86.last root normQ cost
  refine add_le_add (add_le_add (sum_le_sum fun q _ => ?_) (sum_le_sum fun q _ => ?_))
    (sum_le_sum fun q _ => ?_)
  · have h : early (MX55.fixed H) X t 8 q = (MX86.test H X t q (MX48.F (cut H)^5))/5 := by
      simp only [MX86.test,early,atN,MX48.line,power,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sum_div]
      apply sum_congr rfl
      intro i _
      norm_num [large]
      split <;> ring
    rw [h,abs_div]
    exact div_le_self (abs_nonneg _) (by norm_num)
  · have h : early (MX55.fixed H) X t 9 q = -(MX86.test H X t q (MX48.F (cut H)^6))/6 := by
      simp only [MX86.test,early,atN,MX48.line,power,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sum_div,←sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      norm_num [large]
      split <;> ring
    rw [h,abs_div,abs_neg]
    exact div_le_self (abs_nonneg _) (by norm_num)
  · have h : early (MX55.fixed H) X t 10 q = (MX86.test H X t q (MX48.F (cut H)^7))/7 := by
      simp only [MX86.test,early,atN,MX48.line,power,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sum_div]
      apply sum_congr rfl
      intro i _
      norm_num [large]
      split <;> ring
    rw [h,abs_div]
    exact div_le_self (abs_nonneg _) (by norm_num)

theorem last_bound (base : Foundations43) (arith : MX86.RootInput) (refs : References42)
    (ls : MX54.LS) (sw : MX79.SW) (bt : MX87.Brun87) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ X, H ≤ X → X < 2*H → ∀ t, t ≤ H/2 →
    MX86.last H X t (moduli H X B) ≤ C B * rate H := by
  filter_upwards [reduce base arith refs ls sw B,MX53.room53,MX49.small B,MX49.small (|B|+500)]
    with H h a h₁ h₂
  intro X hx hX t ht
  have e : Env H X t B := ⟨a,h₁,h₂,hx,hX,ht⟩
  have five : root H X t 5 B ≤ totalC B 4 * rate H := by
    rw [totalC,add_mul]
    exact (h e (by decide : 5≤7)).trans
      (add_le_add (far_bound a _) (near_bound e bt (by decide : 4 ≤ 4) (tag5 e)))
  have six : root H X t 6 B ≤ totalC B 5 * rate H := by
    rw [totalC,add_mul]
    exact (h e (by decide : 6≤7)).trans
      (add_le_add (far_bound a _) (near_bound e bt (by decide : 4 ≤ 5) (tag6 e)))
  have seven' : root H X t 7 B ≤ farC 7 * rate H := by
    have h7 := h e (le_refl 7)
    rw [seven e,sum_empty,add_zero] at h7
    exact h7.trans (far_bound a _)
  apply (original_three H X t B).trans
  rw [C,add_mul,add_mul]
  exact add_le_add (add_le_add five six) seven'

/-- Maximize after summing at the common endpoint. -/
def E567 (B : ℝ) (H : ℕ) :=
  (insert 0 (((Ico H (2*H)) ×ˢ (Icc 0 (H/2))).image
    (fun p => MX86.last H p.1 p.2 (moduli H p.1 B)))).max' (insert_nonempty ..)

theorem ele {B : ℝ} (hx : H ≤ X) (hu : X < 2*H) (ht : t≤H/2) :
    MX86.last H X t (moduli H X B) ≤ E567 B H := by
  unfold E567
  apply le_max'
  apply mem_insert_of_mem
  apply mem_image.mpr
  exact ⟨(X,t),mem_product.mpr ⟨mem_Ico.mpr ⟨hx,hu⟩,mem_Icc.mpr ⟨Nat.zero_le _,ht⟩⟩,rfl⟩

theorem Epos (B : ℝ) (H : ℕ) : 0 ≤ E567 B H := le_max' _ 0 (mem_insert_self ..)

theorem max_bound (base : Foundations43) (arith : MX86.RootInput) (refs : References42)
    (ls : MX54.LS) (sw : MX79.SW) (bt : MX87.Brun87) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, E567 B H ≤ C B * H / logScale H ^ (5/2:ℝ) := by
  filter_upwards [last_bound base arith refs ls sw bt B,MX53.room53] with H h a
  have he : logScale H ^ (5/2:ℝ) = g H^50 := by
    rw [Real.rpow_def_of_pos a.pos,g,←exp_nat_mul]
    congr 1;push_cast;ring
  rw [he,mul_div_assoc]
  apply max'_le
  intro v hv
  rcases mem_insert.mp hv with rfl|h'
  · exact mul_nonneg (Cnonneg B) (by have := g_pos H;positivity)
  obtain ⟨⟨X,t⟩,hi,rfl⟩ := mem_image.mp h'
  obtain ⟨hx,ht⟩ := mem_product.mp hi
  exact h X (mem_Ico.mp hx).1 (mem_Ico.mp hx).2 t (mem_Icc.mp ht).2

theorem limit (base : Foundations43) (arith : MX86.RootInput) (refs : References42)
    (ls : MX54.LS) (sw : MX79.SW) (bt : MX87.Brun87) (B : ℝ) :
    Tendsto (fun H : ℕ => E567 B H * (logScale H)^2 / H) atTop (𝓝 0) := by
  have ht : Tendsto logScale atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hd := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp ht
  have hu := hd.const_div_atTop (C B)
  refine squeeze_zero' (Eventually.of_forall fun H => div_nonneg (mul_nonneg (Epos B H)
    (sq_nonneg _)) (Nat.cast_nonneg H)) ?_ hu
  filter_upwards [max_bound base arith refs ls sw bt B,MX53.room53] with H h a
  have hp : 0 < (H:ℝ) := by have := a.big;positivity
  have hl := a.pos
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) hp.le).trans ?_
  change _ ≤ C B / (logScale H)^(1/2:ℝ)
  rw [show (5/2:ℝ)=↑(2:ℕ)+1/2 by norm_num,rpow_add hl,rpow_natCast]
  apply le_of_eq
  field_simp

theorem E567_isLittleO (base : Foundations43) (arith : MX86.RootInput) (refs : References42)
    (ls : MX54.LS) (sw : MX79.SW) (bt : MX87.Brun87) (B : ℝ) :
    Asymptotics.IsLittleO atTop (E567 B) (fun H : ℕ => (H:ℝ) / (logScale H)^2) := by
  have hgf : ∀ᶠ H : ℕ in atTop, (H:ℝ) / (logScale H)^2 = 0 → E567 B H = 0 := by
    filter_upwards [MX53.room53] with H a
    have := a.big
    have := a.pos
    exact fun he => ((by positivity : 0 < (H:ℝ) / (logScale H)^2).ne' he).elim
  apply (Asymptotics.isLittleO_iff_tendsto' hgf).2
  simpa only [div_div_eq_mul_div] using limit base arith refs ls sw bt B
end MX88
#print axioms MX88.max_bound
#print axioms MX88.limit
#print axioms MX88.E567_isLittleO
