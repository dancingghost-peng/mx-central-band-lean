import Cusp26
import Coefficient26
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

namespace Spec
variable {q R M H X s P r j : ℕ} {D S : Finset ℕ} {Y Z t ε K B W L E : ℝ}
variable {g : Test} {v w : ℕ → ℂ}

variable {hol : Bool} {b : Budget H (slack ε H) L} {he : 0 ≤ E}
variable {a : ℤ} {o : Cusp q R M j hol ε K B W}

theorem Cusp.source (a₀ : Geometry X P s r H D S Y Z g)
    (hk : Enough H ε K) (hw : 0 ≤ W) (pr : Ready H ε K B W g)
    (jp : PoissonJ) (ig : Integrable (gauss 1))
    (lev : q*R = s*P) (hd : M ∣ R) (hq : 0 < q) (hr : 0 < R)
    (wave : ∀ i ∈ o.f.I, Wave (slack ε H) L E t j (o.h t i))
    (x : ℝ) (v : ℕ → ℂ) (a : ℤ) :
    ∃ fee, Source X P s r D S Y Z b he j t (1+|t|+|2*x+t|) v
      (axisWeight (pshift g Y (2*x+t)) Y r a)
      (block o.f R M o.old.xi (o.h t)) fee := by
  rw [block_eq]
  have d := a₀.d
  have hm : M ≤ H^16 := (Nat.le_of_dvd hr hd).trans
    ((Nat.le_mul_of_pos_left R hq).trans (lev.le.trans d.size))
  have oc := hk.size M hm
  have old := o.old.bound hq hr hd
  have ht : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  by_cases e : hol = false ∧ P ∣ q
  · let k := o.raw e.1
    let box := a₀.box e.2 (2*x+t)
    obtain ⟨kd⟩ := kernel_from_test (B:=box) (f:=k.level) b.sml d ht (by exact le_rfl)
      jp ig hw o.weil (o.cost e.1) pr.base pr.weil pr.length le_rfl rfl rfl rfl
    exact ⟨_,.keep lev kd rfl (by linarith [abs_nonneg t]) pr.band a rfl
      (a₀.unit_shift _) old wave oc hm⟩
  have hh : hol = true ∨ ¬ P ∣ q := by cases hol <;> simp_all
  obtain ⟨δ,hδ,hj,hp⟩ := a₀.drop hq hol hh
  have layer : Layer q X P s R M D δ :=
    ⟨lev,⟨hq,hr,d.dom.hs,d.dom.hp⟩,hd,fun i hi => (d.dom.left i hi).2.2.2,hδ⟩
  have hX := d.hx.trans (pow_le_pow_right₀ hk.up (by decide : 4 ≤ 16))
  have hn := hk.zero
  have hle : amp X hol ≤ ram X := by
    unfold amp
    split
    · exact Real.one_le_rpow (by exact_mod_cast d.dom.hx) (by norm_num)
    exact le_rfl
  have hy := d.dom.hy
  refine ⟨_,.small (o.sieve hk.pos d.dom.hx) (by unfold regular; positivity) layer
    old wave oc hm (hk.regular hX _) (mul_le_mul_of_nonneg_right (hk.size _ hX) (amp_nn ..))
    hj hp ?_⟩
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans a₀.short

end Spec

end Estimate
end MX19
