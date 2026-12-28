import Budget49
open Finset Filter
noncomputable section
namespace MX49
open MX MX19 MX18 MX48
open scoped Classical ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H i X R U j v : ℕ} {r : ℤ} {e : ℤ × ℕ}
open MX19.Estimate MX19.Estimate.Spec MX19.Bands23 MX19.Track23
open Real
namespace Tile
variable (a : Tile H i X R U j v r e) {d n m : ℕ} {b : ℝ}

def Motion (H i X d n U : ℕ) (r : ℤ) :=
  let L := (H:ℝ)^δ
  let K' := ((K H i).n:ℝ)
  let Q := ((Qs d).n:ℝ)
  |(r:ℝ)| *Q ≤ 8*(N H i).n ∧ (U:ℝ)*X ≤ L*(K'*J H i)*Q ∧
  (2:ℝ)^n ≤ L*(|(r:ℝ)| *J H i)

theorem gradual (D : ℕ) :
    ∀ᶠ H : ℕ in atTop, 5 ≤ (H:ℝ)^δ ∧
      32*(logScale H)^20*(H:ℝ)^α ≤ (H:ℝ)^δ ∧
      4*(logScale H)^D*(H:ℝ)^β ≤ (H:ℝ)^δ := by
  have h (m : ℕ) (c t : ℝ) (ht : t < δ) (hc : 0 ≤ c) :
      ∀ᶠ H : ℕ in atTop, c*(logScale H)^m*(H:ℝ)^t ≤ (H:ℝ)^δ := by
    filter_upwards [slow_log (by linarith : 0 < 600*(δ-t)) (c*2^m) m,
      eventually_ge_atTop 2] with H hs hh
    have hu : (2:ℝ) ≤ H := by exact_mod_cast hh
    have hp : (0:ℝ) < H := by linarith
    have hl : logScale H ≤ 2*log H := by
      rw [logScale,log_mul (by norm_num) hp.ne']
      linarith [log_le_log (by norm_num : (0:ℝ)<2) hu]
    have hn : 0 ≤ logScale H := log_nonneg (by linarith : (1:ℝ) ≤ 2*H)
    calc
      _ ≤ c*(2*log H)^m*(H:ℝ)^t := by gcongr
      _ ≤ slack (600*(δ-t)) H*(H:ℝ)^t := by
        rw [mul_pow (2:ℝ) (log H),← mul_assoc]
        gcongr
      _ = _ := by unfold slack; rw [← rpow_add hp]; congr 1; ring
  filter_upwards [h 0 5 0 (by unfold δ; norm_num) (by norm_num),
    h 20 32 α (by unfold α δ; norm_num) (by norm_num),
    h D 4 β (by unfold β δ; norm_num) (by norm_num)] with H hu hv hw
  exact ⟨by simpa using hu,hv,hw⟩

theorem passes (hh : 2 ≤ H) : (H:ℝ)^α ≤ (H:ℝ)^δ ∧ (H:ℝ)^β ≤ (H:ℝ)^δ := by
  have hu : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  constructor <;> apply rpow_le_rpow_of_exponent_le hu <;> norm_num [α,β,δ]

theorem motion {D : ℕ} (a : Tile H i X (radius H i d D) U j v r e)
    (p : Lengths H i X d U j v n r b)
    (ha : r.natAbs*(Qs d).n ≤ 8*(N H i).n)
    (hu : 32*(logScale H)^20*(H:ℝ)^α ≤ (H:ℝ)^δ)
    (hv : 4*(logScale H)^D*(H:ℝ)^β ≤ (H:ℝ)^δ) :
    Motion H i X d n U r := by
  have hh : (2:ℝ) ≤ H := by exact_mod_cast p.hh
  have hq : (0:ℝ) < (Qs d).n := by exact_mod_cast (Qs d).pos
  have hm : (0:ℝ) < (M H i).n := by exact_mod_cast (M H i).pos
  have hj : (0:ℝ) < J H i := by exact_mod_cast a.Jpos
  have hl : 0 < logScale H := log_pos (by linarith : (1:ℝ) < 2*H)
  have hab : (r.natAbs:ℝ) = |(r:ℝ)| := by simp
  have hr : |(r:ℝ)| *(Qs d).n ≤ 8*(N H i).n := by rw [← hab]; exact_mod_cast ha
  refine ⟨hr,?_,?_⟩
  · have hs := scale_table p.hi
    rw [div_le_iff₀ (by positivity)] at hs
    have hX := p.hX
    have hy : (X:ℝ) ≤ 32*(logScale H)^20*(M H i).n*((K H i).n*J H i) := by linarith
    apply le_of_mul_le_mul_right _ hm
    calc
      (U:ℝ)*X*(M H i).n = (U*(M H i).n:ℝ)*X := by ring
      _ ≤ ((Qs d).n*(H:ℝ)^α)*(32*(logScale H)^20*(M H i).n*((K H i).n*J H i)) := by
        apply mul_le_mul p.first hy <;> positivity
      _ = 32*(logScale H)^20*(H:ℝ)^α*((K H i).n*J H i)*(Qs d).n*(M H i).n := by ring
      _ ≤ _ := by gcongr
  · have ht : (N H i).n/((Qs d).n*(logScale H)^D:ℝ) < r.natAbs :=
      Nat.lt_of_floor_lt (by change radius H i d D < r.natAbs; have := a.far; omega)
    rw [div_lt_iff₀ (by positivity),hab] at ht
    have hx : C H i j v ≤ 4*((N H i).n:ℝ)*J H i := by
      have h₁ : (j:ℝ) ≤ 2*J H i := by exact_mod_cast a.left.span.2.2.le
      have h₂ : (v:ℝ) ≤ 2*J H i := by exact_mod_cast a.right.span.2.2.le
      unfold C
      rw [Nat.cast_mul,show (N H i).n = (K H i).n*J H i from rfl,Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) (by positivity))
        (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
    apply le_of_mul_le_mul_right _ hq
    apply p.second.trans
    calc
      _ ≤ 4*(|(r:ℝ)| *((Qs d).n*(logScale H)^D))*J H i*(H:ℝ)^β := by
        apply mul_le_mul_of_nonneg_right (hx.trans _) (by positivity)
        gcongr
      _ = 4*(logScale H)^D*(H:ℝ)^β*(|(r:ℝ)| *J H i)*(Qs d).n := by ring
      _ ≤ _ := by gcongr
end Tile
end MX49
