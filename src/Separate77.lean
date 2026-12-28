import Split77
open Finset Filter
noncomputable section
namespace MX77
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX48 (tile low high Ax oriented Perm moduli bands band)
open MX55 (active55 size)
open MX72 (keep D Central)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
variable {H d X M N k j U p r t n m l u q v Y R Z w y z W : ℕ}
variable {e : Ax} {x : Four} {B : ℝ} {P Q : Finset ℕ}

open MX72 (Far)
open MX55 (perm55 sorted55)
theorem move8 (a : MX53.Room H) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (he : |log i-logScale H/2| ≤ (|B|+426)*log (logScale H))
    (h1 : i ≤ 8*j) (h2 : j ≤ 8*i) : Central H B j := by
  have f := log_le_log (by positivity) (by exact_mod_cast h1 : (i:ℝ) ≤ 8*j)
  have g := log_le_log (by positivity) (by exact_mod_cast h2 : (j:ℝ) ≤ 8*i)
  rw [log_mul (by norm_num) (by positivity)] at f g
  have h8 : log 8 = 3*log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow];norm_num
  obtain ⟨hl,hu⟩ := abs_le.mp he
  apply abs_le.mpr
  constructor <;> linarith [MX72.two_log a,log_nonneg a.oneL]

theorem to_center (a : MX53.Room H) (σ : Perm)
    (hx : x ∈ active55 H (H/2) (oriented e σ))
    (hv : ¬Far H B x.v) (ht : ¬Far H B (x.k*x.j*x.u)) : center H B e := by
  obtain ⟨hm,hlo,_⟩ := mem_filter.mp hx
  have hp : (H:ℝ)/(logScale H)^20 < (x.v:ℝ)*↑(x.k*x.j*x.u) := by
    rw [←Nat.cast_mul,←prod_eq]
    exact Nat.lt_of_floor_lt hlo
  obtain ⟨ha,hb⟩ := large hm
  have ha' : 0 < x.v := by omega
  have hb' : 0 < x.k*x.j*x.u := by omega
  have hz : |log x.v - logScale H/2| ≤ (|B|+426)*log (logScale H) ∧
      |log ↑(x.k*x.j*x.u) - logScale H/2| ≤ (|B|+426)*log (logScale H) := by
    rcases le_total (log x.v) (log ↑(x.k*x.j*x.u)) with h|h
    · exact MX72.near_pair a ha' hb' h hp ht
    rw [mul_comm] at hp
    exact (MX72.near_pair a hb' ha' h hp hv).symm
  refine ⟨σ,?_⟩
  intro y hy
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := ranges hm
  obtain ⟨⟨h5,h6⟩,h7,h8⟩ := ranges hy
  obtain ⟨hu,hw⟩ := large hy
  exact ⟨move8 a ha' (by omega) hz.1 (by omega) (by omega),
    move8 a hb' (by omega) hz.2 (by omega) (by omega)⟩

theorem beyond (a : MX53.Room H) (he : e ∈ outside H B) (σ : Perm)
    (hx : x ∈ active55 H (H/2) (oriented e σ)) :
    Far H B x.v ∨ Far H B (x.k*x.j*x.u) := by
  by_contra! h
  exact (mem_filter.mp he).2 (to_center a σ hx h.1 h.2)

theorem separated (a : MX53.Room H) (he : e ∈ outside H B)
    (hx : x ∈ active55 H (H/2) e) :
    let y := sorted55 x
    MX72.long y ∧ (Far H B y.v ∨ Far H B (y.k*y.j*y.u)) := by
  exact ⟨MX72.single (mem_filter.mp he).1 hx,
    beyond a he (perm55 x).symm (MX71.reindex (perm55 x).symm hx)⟩

end MX77
