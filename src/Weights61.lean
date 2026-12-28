import Norm60
import First52
open Finset
noncomputable section
namespace MX61
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX48 MX49 MX52A MX59 MX60
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 16000

def cap := 4*derivMass one.test 0 + 100*derivMass one.test 2
theorem cp : 0 ≤ cap := by
  unfold cap
  have := derivMass_nonneg one.test 0
  have := derivMass_nonneg one.test 2
  positivity

def wid (s : Scene) : ℝ := (s.Q.n:ℝ)/s.M.n
theorem wp (s : Scene) : 0 < wid s := by
  have := s.Q.pos
  have := s.M.pos
  unfold wid
  positivity

def wt (a x : ℝ) := a^2/(a+x)^2
theorem wt0 (a x : ℝ) : 0 ≤ wt a x := by unfold wt;positivity

theorem series {a : ℝ} (ha : 0 < a) (U : ℕ) :
    ∑ t ∈ Icc 1 U, wt a t ≤ a := by
  suffices h : ∑ t ∈ Icc 1 U, wt a t ≤ a - a^2/(a+U) by
    exact h.trans (sub_le_self _ (by positivity))
  induction U with
  | zero => simp [show a^2/a = a by field_simp]
  | succ U ih =>
    rw [show Icc 1 (U+1) = insert (U+1) (Icc 1 U) by ext i;simp;omega,
      sum_insert (by simp)]
    push_cast
    have hp : 0 < a+(U:ℝ) := by positivity
    have h : wt a ((U:ℝ)+1) ≤ a^2/(a+U)-a^2/(a+(U+1:ℝ)) := by
      unfold wt
      rw [←add_assoc]
      have h' : 0 < a+(U:ℝ)+1 := by positivity
      field_simp
      nlinarith [sq_nonneg a]
    linarith

theorem estimate (s : Scene) (h : ℤ) {y : ℝ} (hy : s.Q.bump y ≠ 0) :
    ‖((s.Q.n:ℝ)/s.M.n:ℝ)‖ * ‖fQ s.Q s.M h y‖ ≤ cap * wt (wid s) h.natAbs := by
  obtain ⟨h₁,h₂⟩ := q_window _ _ hy
  have hq : 4 ≤ (s.Q.n:ℝ) := by exact_mod_cast s.hQ
  have hm : 0 < (s.M.n:ℝ) := by exact_mod_cast s.M.pos
  have hp : 0 < y := by linarith
  have hf := wp s
  have hc := homogeneous one.test 0 (s.M.n * ((h:ℝ)*y⁻¹))
  have hd := homogeneous one.test 2 (s.M.n * ((h:ℝ)*y⁻¹))
  rw [pow_zero, one_mul] at hc
  change ‖g _‖ ≤ _ at hc
  change _ * ‖g _‖ ≤ _ at hd
  let v := ‖g (s.M.n * ((h:ℝ)*y⁻¹))‖
  have hv : 0 ≤ v := norm_nonneg _
  change v ≤ _ at hc
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hm,abs_mul,abs_of_pos (by positivity : 0 < y⁻¹),
    ←Int.cast_abs,←Int.natCast_natAbs] at hd
  rw [Int.cast_natCast] at hd
  change _ * v ≤ _ at hd
  have hh : (h.natAbs:ℝ)^2*v ≤ 25*(wid s)^2*derivMass one.test 2 := by
    have hw : y/(s.M.n:ℝ) ≤ 5*wid s := by
      unfold wid
      rw [←mul_div_assoc]
      gcongr
    calc
      _ = (y/(s.M.n:ℝ))^2 * ((s.M.n*((h.natAbs:ℝ)*y⁻¹))^2*v) := by field_simp
      _ ≤ (5*wid s)^2 * derivMass one.test 2 := by gcongr
      _ = _ := by ring
  have hw : ‖((s.Q.n:ℝ)/s.M.n:ℝ)‖ * ‖fQ s.Q s.M h y‖ ≤ 2*v := by
    rw [fQ,inv_exact (by linarith : 1 ≤ y),scaling,norm_mul,norm_mul,norm_mul,
      Complex.norm_natCast,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (s.Q.n:ℝ)/s.M.n),
      abs_of_nonneg (ContDiffBump.nonneg _),abs_of_pos (by positivity : 0 < y⁻¹)]
    change _ * (_ * (_ * (_ * v))) ≤ _
    calc
      _ ≤ ((s.Q.n:ℝ)/s.M.n) * (1 * (y⁻¹ * ((s.M.n:ℝ) * v))) := by
        gcongr
        exact ContDiffBump.le_one _
      _ = (s.Q.n/y)*v := by field_simp
      _ ≤ 2*v := by gcongr;exact (div_le_iff₀ hp).mpr h₁.le
  refine hw.trans ?_
  rw [wt,←mul_div_assoc,le_div_iff₀ (by positivity)]
  unfold cap
  nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg (wid s)),
    mul_nonneg hv (sq_nonneg (wid s - h.natAbs))]

theorem leg_bound (s : Scene) (r n : ℤ) (k j c : ℕ) (h : ℤ) :
    ‖s.leg r k n j c h‖ ≤ cap * wt (wid s) h.natAbs := by
  have hh := mul_nonneg cp (wt0 (wid s) h.natAbs)
  unfold Scene.leg
  dsimp only
  split
  · rw [norm_mul,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real]
    by_cases hy : s.Q.bump (((n-k*(j:ℤ))/(r*c):ℤ):ℝ) = 0
    · simpa [fQ,hy] using hh
    exact estimate s h hy
  simpa using hh

theorem leg_cap (s : Scene) (r n : ℤ) (k j c : ℕ) (h : ℤ) :
    ‖s.leg r k n j c h‖ ≤ cap := by
  apply (leg_bound _ _ _ _ _ _ _).trans
  have := wp s
  apply mul_le_of_le_one_right cp
  rw [wt,div_le_iff₀ (by positivity),one_mul]
  gcongr
  simp

theorem weight_sum {α : Type} (E : Finset α) (m : ℕ) (f : α → ℤ)
    (hi : Set.InjOn f E) (hr : ∀ x ∈ E, f x ≠ 0 ∧ (f x).natAbs ≤ m)
    {a : ℝ} (ha : 0 < a) :
    ∑ x ∈ E, wt a (f x).natAbs ≤ 2*a := by
  let b (x : α) := ((f x).natAbs,decide (f x < 0))
  have hb : Set.InjOn b E := by
    intro x hx y hy eq
    apply hi hx hy
    simp only [b,Prod.mk.injEq,decide_eq_decide] at eq
    omega
  have hs : E.image b ⊆ (Icc 1 m) ×ˢ (univ : Finset Bool) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have := hr x hx
    simp only [b,mem_product,mem_Icc,mem_univ,and_true]
    omega
  let g (z : ℕ × Bool) := wt a z.1
  calc
    _ = ∑ z ∈ E.image b, g z := (sum_image hb).symm
    _ ≤ ∑ z ∈ (Icc 1 m) ×ˢ (univ : Finset Bool), g z :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => wt0 _ _)
    _ ≤ 2*a := by
      rw [sum_product]
      simp only [g,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,←mul_sum]
      exact mul_le_mul_of_nonneg_left (series ha m) (by norm_num)
end MX61
