import Rule55
namespace MX65
open Filter Real Finset
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

/-- Four cross-color exclusions. No exclusions on the two same-color pairs. -/
theorem coprime65 {p P t T u v : ℕ}
    (h₀ : Nat.Coprime t p) (h₁ : Nat.Coprime t P)
    (h₂ : Nat.Coprime T p) (h₃ : Nat.Coprime T P) :
    Nat.Coprime (t*T*u) (p*P*v) ↔
    Nat.Coprime u v ∧ Nat.Coprime u p ∧ Nat.Coprime u P ∧
    Nat.Coprime t v ∧ Nat.Coprime T v := by
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
  tauto

/-- A,B are the two divided differences, a,b,c the three modular inverses. -/
theorem phase65 {p P t T u v a b c : ℤ} (X h H A B : ℤ)
    (ha : p*v ∣ t*u*a-1) (hb : P*v ∣ T*u*b-1) (hc : p*P*v ∣ t*T*u*c-1) :
    p*P*v ∣ X*(h*A*a*P-H*B*b*p-(h*A*P*T-H*B*p*t)*c) := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨w,hw⟩ := hc
  refine ⟨X*(h*A*(T*c*x-a*P*w)-H*B*(t*c*y-b*p*w)),?_⟩
  linear_combination X*h*A*P*T*c*hx - X*H*B*p*t*c*hy - X*(h*A*a*P-H*B*b*p)*hw

theorem collision {p A B h H k K : ℤ} (ha : IsCoprime p A) (hb : p ∣ B)
    (he : h*A-H*B=k*A-K*B) : p ∣ h-k := by
  apply ha.dvd_of_dvd_mul_right
  rw [show (h-k)*A=(H-K)*B by linarith]
  exact dvd_mul_of_dvd_right hb _

theorem shared_both {A h H k K : ℤ} (ha : A ≠ 0) :
    h*A-H*A=k*A-K*A ↔ h-H=k-K := by
  rw [←sub_mul,←sub_mul,mul_left_inj' ha]

/-- No loss H^ε in this low-end estimate. -/
theorem subpower65 {δ : ℝ} (hδ : 0 < δ) (D : ℝ) :
    Tendsto (fun L : ℝ => L^D / exp (L^δ)) atTop (𝓝 0) := by
  have ht := (tendsto_exp_div_rpow_atTop (D/δ)).comp (tendsto_rpow_atTop hδ)
  apply Tendsto.congr' _ ht.inv_tendsto_atTop
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  change (exp (L^δ) / (L^δ)^(D/δ))⁻¹ = L^D / exp (L^δ)
  rw [inv_div, ←Real.rpow_mul hL.le, mul_div_cancel₀ _ hδ.ne']

theorem low_end {δ : ℝ} (hδ : 0 < δ) (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ N : ℝ, exp (L^δ)/2 ≤ N → N*L^D < N^2 := by
  filter_upwards [(subpower65 hδ D).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with L h N hn
  have hN : 0 < N := lt_of_lt_of_le (by positivity) hn
  rw [pow_two]
  exact mul_lt_mul_of_pos_left (by linarith [(div_lt_iff₀ (exp_pos (L^δ))).mp h]) hN

theorem chargeS {x : ℝ} (hx : x ≤ 51/400) :
    -1+7/32+6*x ≤ -13/800 ∧
    (1+(7:ℝ)/32)+(2+2*(7/32)+4*(1-7/32)+2*(1-2*(7/32)))*x+6*x-(2+8*x) ≤ -13/800 := by
  constructor <;> linarith
end MX65
