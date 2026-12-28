import Size83
open Finset Filter
noncomputable section
namespace MX83
open MX Real MX79
open MX80 MX81 MX82
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

open MX48 (moduli bands band Qs Ax tile low oriented Perm cut rough)
open MX77 (m0 n0 breadth)
open MX55 (active55 sorted55 perm55)
variable {e : Ax} {a₀ y₀ : Four}

open MX48 (slope)
theorem far_half (a : MX53.Room H) (ha : a₀ ∈ tile H e) (ht : a₀.prod ≤ H)
    (hf : MX72.Far H B (a₀.k*a₀.j*a₀.u)) :
    1/2 ≤ slope a₀ a₀.u + (slope a₀ a₀.j + slope a₀ a₀.k) := by
  obtain ⟨h₁,h₂⟩ := MX77.large ha
  have hp : 1 < a₀.prod := by rw [MX77.prod_eq];exact one_lt_mul_of_lt_of_le h₁ h₂.le
  have hh : (1:ℝ) < a₀.prod := by exact_mod_cast hp
  have hb := log_pos hh
  have hi := (log_le_log (by positivity) (by exact_mod_cast ht : (a₀.prod:ℝ)≤H)).trans a.lo
  have hv := mul_nonneg (by positivity : 0 ≤ |B|+405) (log_nonneg a.oneL)
  have h₀ : 0 < a₀.k*a₀.j*a₀.u := Nat.zero_lt_one.trans h₂
  obtain ⟨⟨u,_⟩,k,j⟩ := MX19.tile_mem.mp ha
  have hu := (mem_filter.mp u).2.1
  have hk := (mem_filter.mp k).2.1
  have hj := (mem_filter.mp j).2.1
  unfold MX72.Far at hf
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at hf
  unfold MX48.slope
  rw [←add_div,←add_div,le_div_iff₀ hb]
  linarith

theorem shape83 (a : MX53.Room H) (he : e ∈ MX78.stayed H t)
    (ht : t ≤ H/2) (hx : a₀ ∈ active55 H t e) :
    let y := sorted55 a₀
    MXB72.BBox 0 (slope y y.u) (slope y y.j+slope y y.k) (slope y y.v) ∧
    slope y y.u ≤ 9/50 := by
  obtain ⟨hl,hf⟩ := MX78.other a he ht hx
  have hy : sorted55 a₀ ∈ active55 H t (oriented e (perm55 a₀).symm) :=
    MX71.reindex (perm55 a₀).symm hx
  obtain ⟨hm,_,hp⟩ := mem_filter.mp hy
  have hu : (sorted55 a₀).prod ≤ H := by omega
  obtain ⟨h₁,h₂⟩ := MX55.slopes hu hm
  have hf' := far_half a hm hu hf
  obtain ⟨h₃,h₄,h₅⟩ := MX55.ordered a₀
  unfold MX72.long at hl
  dsimp only
  constructor
  · constructor <;> linarith
  linarith

end MX83

