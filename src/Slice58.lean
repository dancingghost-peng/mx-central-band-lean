import Level58
open Finset Filter
noncomputable section
namespace MX58
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX19.Family
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
open Real

variable {q R P A b M k s N Y B W : ℕ} {D : Finset ℕ} {Z : ℝ}

/-- No coprimality on d or A with the small part of the level. -/
def Band (D : Finset ℕ) (Z : ℝ) : Prop :=
  0 < Z ∧ ∀ d ∈ D, Z < d ∧ (d:ℝ) ≤ 2*Z

theorem Band.pos (u : Band D Z) (d : ℕ) (hd : d ∈ D) : 0 < d := by
  exact_mod_cast u.1.trans (u.2 d hd).1

theorem Band.divided (u : Band D Z) (hb : 0 < b) :
    Band (slice D b) (Z/b) := by
  have hz := u.1
  refine ⟨by positivity,?_⟩
  intro x hx
  obtain ⟨ha,hc⟩ := u.2 _ (slice_mem hx)
  rw [Nat.cast_mul] at ha hc
  rw [div_lt_iff₀ (by positivity),←mul_div_assoc,le_div_iff₀ (by positivity)]
  constructor <;> linarith

variable {T K η : ℝ} {f : Forms q}

def drPrice (T K η Z : ℝ) := 2*K*((4*T)^2+Z^η)
theorem dr_nn (a : Drappeau f T K η) (hz : 0 < Z) : 0 ≤ drPrice T K η Z := by
  have := a.hk
  unfold drPrice; positivity

theorem base_column (a : Drappeau f T K η) (hd : Band D Z) (v : ℕ → ℂ) :
    ∑ i ∈ f.I, ‖f.a i‖^2 * ‖col D v (f.eig i)‖^2 ≤
    drPrice T K η Z * (1+Z/q)*energy D v := by
  rcases D.eq_empty_or_nonempty with h|⟨d,h⟩
  · simp [h,col,energy]
  have h1 : 1/2 ≤ Z := by
    have h2 : 1 ≤ (d:ℝ) := by exact_mod_cast hd.pos d h
    linarith [(hd.2 d h).2]
  have hp := hd.1
  have hk := a.hk
  apply (a.restrict D v hd.pos).trans
  apply (mul_le_mul_of_nonneg_left (a.prop47 D v Z h1 hd.2) (by norm_num : (0:ℝ) ≤ 2)).trans
  have h2 : (4*T)^2+Z^(1+η)/q ≤ ((4*T)^2+Z^η)*(1+Z/q) := by
    rw [Real.rpow_add hp,Real.rpow_one]
    nlinarith [show 0 ≤ (4*T)^2*(Z/q) by positivity,show 0 ≤ Z^η by positivity,
      show Z*Z^η/(q:ℝ)=Z^η*(Z/q) by ring]
  unfold drPrice energy
  rw [←mul_assoc,←mul_assoc,mul_assoc (2*K) _ (1+Z/q)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)

theorem paid_slice (l : Level N B W P A) (a : Drappeau f T K η) (hd : Band D Z)
    (hq : 0 < q) (he : q*R=N) (hb : b ∣ R) (hp : 0 < b) (hk : 0 < k) (v : ℕ → ℂ) :
    (b:ℝ)/R * (∑ i ∈ f.I, ‖f.a i‖^2 *
      ‖col (dst D b A k) (lifted v b A k) (f.eig i)‖^2) ≤
    drPrice T K η Z * (1+Z/P)*energy D v := by
  have hg := (small_pos hp l.ha).1
  let x := Z/(smallB b A:ℝ)/k
  have hz := hd.1
  have hx : 0 < x := by unfold x; positivity
  have h1 : x ≤ Z/(smallB b A:ℝ) := div_le_self (by positivity) (by exact_mod_cast hk)
  have h2 : x ≤ Z := h1.trans (div_le_self hz.le (by exact_mod_cast hg))
  have hm := l.scaled (Z:=Z) hq he hb hp hx.le (by
    rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp h1)
  have hh : drPrice T K η x ≤ drPrice T K η Z := by
    have := a.hk
    unfold drPrice
    exact mul_le_mul_of_nonneg_left (by gcongr;exact a.he) (by positivity)
  have hv : energy (dst D b A k) (lifted v b A k) ≤ energy D v :=
    (pull_le _ _ k).trans (pull_le D v (smallB b A))
  have hp' := dr_nn a hz
  have hx' := dr_nn a hx
  apply (mul_le_mul_of_nonneg_left (base_column a ((hd.divided hg).divided hk)
    (lifted v b A k)) (by positivity : (0:ℝ) ≤ (b:ℝ)/R)).trans
  change (b:ℝ)/R*(drPrice T K η x*(1+x/q)*energy (dst D b A k) (lifted v b A k)) ≤ _
  rw [←mul_assoc,mul_left_comm ((b:ℝ)/R)]
  exact mul_le_mul (mul_le_mul hh hm (by positivity) hp') hv (energy_nn ..) (by positivity)

end MX58
