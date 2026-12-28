import Column57
import Path60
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

open MX48
variable {H i d W X : ℕ}

def rowSeven (f : MX57.Frame H i d) (hw : 0 < W) (κ : Key)
    (hx : H ≤ X) (R : ℕ) (C : Finset ℕ)
    (ha : ∀ c ∈ C, c.Prime ∧ c.Coprime X ∧ c < MX49.J H i) : Scene where
  X := X
  K := K H i
  N := N H i
  Q := Qs d
  M := M H i
  U := firstCut H i d
  R := R
  S := shortAxis (cell H i hw X κ)
  C := C
  xp := by have := f.big;omega
  hQ := f.location.1
  short := fun _ hj => ⟨MX57.short_prime f (MX49.axis hj),(MX49.axis hj).cop⟩
  aux := fun c h => ⟨(ha _ h).1,(ha _ h).2.1,fun j hj =>
    (ha _ h).2.2.trans_le (MX49.axis hj).span.2.1⟩

def rowF (f : MX57.Frame H i d) := f.z+f.b-1/2
def rowZ (H i : ℕ) := Real.logb H (MX49.J H i)
def nomQ (H : ℕ) := (H:ℝ)^(1/2:ℝ)
def nomK (H : ℕ) (f z : ℝ) := (H:ℝ)^(1/2+f-z)

theorem nominal {f z : ℝ} (hh : 0 < H) :
    nomQ H*nomK H f z=(H:ℝ)^(1+f-z) := by
  unfold nomQ nomK
  rw [←Real.rpow_add (by positivity)]
  congr 1
  ring

theorem margins (f : MX57.Frame H i d) :
    Range59 (rowF f) (rowZ H i) ∧ rowF f ≤ 12/100 ∧ rowZ H i ≤ 1 ∧
    (H:ℝ)^(26/100:ℝ) ≤ nomK H (rowF f) (rowZ H i) := by
  have h := f.box
  have he : min (f.z+f.b) (1-(f.z+f.b)+f.z) = f.z+f.b := min_eq_left (by linarith [h.short])
  have hr := route59 h.rule h.loJ
  have hm := MX55.t_margins h.rule h.loJ
  dsimp only at hm
  rw [he] at hr hm
  obtain ⟨h₀,_,h₁,_,h₂,_,_⟩ := hm
  have hz : rowZ H i ≤ f.z := f.Jh
  unfold rowF
  refine ⟨⟨by linarith [hr.top],by linarith [hr.low]⟩,by linarith,by linarith,?_⟩
  exact rpow_le_rpow_of_exponent_le f.h.le (by linarith)

theorem axis_size (f : MX57.Frame H i d) (hw : 0 < W) (κ : Key) (X : ℕ)
    {j : ℕ} (hj : j ∈ shortAxis (cell H i hw X κ)) :
    (H:ℝ)^(rowZ H i) ≤ j ∧ (j:ℝ) ≤ 2*(H:ℝ)^(rowZ H i) := by
  rw [rowZ,Real.rpow_logb (zero_lt_one.trans f.h) f.h.ne' (by exact_mod_cast f.jp : 0 < (MX49.J H i:ℝ))]
  exact ⟨by exact_mod_cast (MX49.axis hj).span.2.1,by exact_mod_cast (MX49.axis hj).span.2.2.le⟩

end MX60
