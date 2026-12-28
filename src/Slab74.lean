import Uniform74
import Restrict74
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

open MX19.Estimate.Spec
variable {A : Finset ℕ} {α β : ℕ → ℂ} {lo t : ℕ}
def unit (H M N d r : ℕ) := 320128 * base M N d * logScale H * eps M N d r

theorem cut_bound (W : Weil42) (a : MX53.Room H) (hs : MX50.Divs H) (b : Block H M N A)
    (win : Window H M N d r) (hp : Sieve X d r P) (hc : X.Coprime d)
    (ha : ∀ n ∈ A, ‖α n‖ ≤ 1) (hb : ∀ m ∈ Icc M (2*M), ‖β m‖ ≤ 1)
    (hh : clear H M β) (t : ℕ) :
    (∑ p ∈ P, ‖cut M A α β X d p t‖) ≤
      5*(1+log (period M)) * unit H M N d r := by
  have hu : 0 ≤ unit H M N d r := by
    have := a.pos
    unfold unit base eps;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (step_mass M) hu)
  simp only [sep b,sum_mul]
  apply le_trans (b:=∑ p ∈ P, ∑ h ∈ range (period M),
    ‖weight M h * inc M A (fw M t h α) (bw M h β) X d p‖)
  · exact sum_le_sum fun _ _ => norm_sum_le ..
  rw [sum_comm]
  apply sum_le_sum
  intro h _
  simp only [norm_mul,←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply lift74 W a hs b win hp hc
  · intro n hn
    simpa only [fw,norm_mul,upperWave,E,Circle.norm_coe,one_mul] using ha n hn
  · intro m hm
    simpa only [bw,norm_mul,lowerWave,E,Circle.norm_coe,one_mul] using hb m hm
  intro m hm hne
  exact hh m hm (fun e => hne (by rw [bw,e,mul_zero]))

theorem log_period (a : MX53.Room H) (b : Block H M N A) :
    1+log (period M) ≤ 4*logScale H := by
  have h : period M ≤ H^3 := by
    apply le_trans _ b.prod
    have := b.m
    have hh := Nat.mul_le_mul_left (6*M) b.n
    unfold period;omega
  have hc := log_le_log (by exact_mod_cast pc M : 0 < (period M:ℝ))
    (by exact_mod_cast h : (period M:ℝ) ≤ (H:ℝ)^3)
  rw [log_pow] at hc
  push_cast at hc;linarith [a.oneL,a.lo]

def fee (H M N d r : ℕ) := 12805120 * base M N d * logScale H ^ 2 * eps M N d r

theorem slab74 (W : Weil42) (a : MX53.Room H) (hs : MX50.Divs H) (b : Block H M N A)
    (win : Window H M N d r) (hp : Sieve X d r P) (hc : X.Coprime d)
    (ha : ∀ n ∈ A, ‖α n‖ ≤ 1) (hb : ∀ m ∈ Icc M (2*M), ‖β m‖ ≤ 1)
    (hh : clear H M β) (lo t : ℕ) :
    (∑ p ∈ P, ‖slab M A α β X d p lo t‖) ≤ fee H M N d r := by
  by_cases h : lo ≤ t
  · apply le_trans (b:=∑ p ∈ P, (‖cut M A α β X d p t‖ + ‖cut M A α β X d p lo‖))
    · apply sum_le_sum
      intro p _
      rw [between M A α β X d p h]
      exact norm_sub_le ..
    rw [sum_add_distrib]
    have hb' := cut_bound W a hs b win hp hc ha hb hh
    apply (add_le_add (hb' t) (hb' lo)).trans
    have hu : 0 ≤ unit H M N d r := by
      have := a.pos
      unfold unit base eps;positivity
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (log_period a b)
      (by norm_num : (0:ℝ) ≤ 5)) hu
    apply (add_le_add he he).trans
    exact le_of_eq (by unfold unit fee;ring)
  have he (i : ℕ) : ¬(lo < i ∧ i ≤ t) := by omega
  simp only [slab,if_neg (he _),sum_const_zero,norm_zero]
  unfold fee base eps;positivity

theorem eventual74 (W : Weil42) :
    ∀ᶠ H : ℕ in atTop, ∀ {M N d r X : ℕ} {P A : Finset ℕ} {α β : ℕ → ℂ},
    Block H M N A → Window H M N d r → Sieve X d r P → X.Coprime d →
    (∀ n ∈ A, ‖α n‖ ≤ 1) → (∀ m ∈ Icc M (2*M), ‖β m‖ ≤ 1) → clear H M β →
    ∀ lo t : ℕ, (∑ p ∈ P, ‖slab M A α β X d p lo t‖) ≤ fee H M N d r := by
  filter_upwards [MX53.room53,MX50.divs] with H a hs
  intro M N d r X P A α β b win hp hc ha hb hh lo t
  exact slab74 W a hs b win hp hc ha hb hh lo t

end MX74
