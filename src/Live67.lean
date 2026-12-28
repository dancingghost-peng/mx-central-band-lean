import Numeric67
open Finset Filter
noncomputable section
namespace MX67S
open MX59 MX49 MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58 MX66
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 17000
variable {H : ℕ} {s : Seeds32}

def rows (R : References42) (r : Ready42 s) (g : Scene) (i : g.I)
    (w : Finset ℕ) (b : Bool) (H : ℕ) (j : Dy ((g.selected i).cut H)) :=
  let l := g.selected i
  MX67.Grouping (MX67.ofRef R r (MX67.sign l b)) (MX66.factor w*l.P) (l.levelN w)
    (l.B*(speed H^16)) dust (cutoff (l.ξ (MX66.base j)))

def supply (R : References42) (r : Ready42 s) (g : Scene) (i : g.I)
    (w : Finset ℕ) (hw : w ⊆ (g.selected i).mask) (b : Bool) (j : Dy ((g.selected i).cut H))
    (grp : rows R r g i w b H j) :
    let l := g.selected i
    MX67.Supply (l.levelN w) l.B (MX66.factor w*l.P) l.A (speed H^16) dust
      (cutoff (l.ξ (MX66.base j))) (l.sg b) := by
  intro l
  obtain ⟨hp,hq,hb,ha⟩ := MX67.active_data g i
  exact ⟨l.c,l.e,hp,hq,hb,ha,MX66P.all_squarefree g i w hw,by unfold dust;norm_num,
    s,MX67.ofRef R r (MX67.sign l b),grp,MX67.window _,MX67.sign l b⟩

def Price (H : ℕ) (l : MX66.Lane) (w : Finset ℕ) (b : Bool) (j : Dy (l.cut H)) : Prop :=
  let S := MX66.band (l.cut H) j
  let F := MX66.base j
  let ξ := l.ξ F
  ∀ (f : ℕ × ℕ → ℂ) (u : ℕ → ℂ) (y : Plane),
    (∀ x ∈ l.E, ‖f x‖ ≤ 1) → (∀ t ∈ S, ‖u t‖ ≤ 1) →
    ‖auxSum (MX66.factor w*l.P) l.B l.A (l.sg b) l.labels S
      (MX58.project l.a l.e l.j l.U l.E f) u (modulate (phi l.K l.P) (y 0))‖ ≤
    freeCost y*(H:ℝ)^eps*√l.B*ram l.A*(1+((ξ^2)⁻¹)^(7/64:ℝ))*
      Real.sqrt ((1+l.Z/l.P)*detBill l.labels l.e l.j l.U ⌈l.Z⌉₊*((1+F/l.levelN w)*S.card))

theorem live67 (R : References42) (r : Ready42 s) :
    ∀ᶠ H : ℕ in atTop, ∀ (g : Scene) {Q K f z : ℝ},
    g.Coarse H → g.Check H Q K f z → ∀ i : g.I, ∀ w ⊆ (g.selected i).mask,
      ∀ (b : Bool) (j : Dy ((g.selected i).cut H)),
        rows R r g i w b H j → Price H (g.selected i) w b j := by
  filter_upwards [projected67 (δ:=eps) (by unfold eps;norm_num)] with H h
  intro g Q K f z o c i w hw b j d
  let l := g.selected i
  let a := localSize g c (numbers g o) i
  have hh := c.hh
  have hs : Size (l.levelN w) l.B (MX66.factor w*l.P) l.P l.A l.labels
      (MX66.band (l.cut H) j) l.Z (MX66.base j) (speed H^16) dust :=
    ⟨l.level hw,l.label_band,band_ok _ _,a.one,a.aux,a.dn _ hw,a.da,a.dd,
      fun t ht => a.ds t (mem_filter.mp ht).1,a.ep,a.dz,
      (Real.rpow_le_rpow (band_ok (l.cut H) j).1.le (top_base (l.cut_pos hh) j) a.ep.le).trans a.df⟩
  have low : ((l.ξ (MX66.base j))^2)⁻¹ ≤ (H:ℝ)^16 := by
    have hξ := l.xi_pos (by norm_num : (0:ℝ) < 1/2)
    apply le_trans _ a.low
    exact inv_anti₀ (by positivity : 0 < l.ξ (1/2)^2)
      (pow_le_pow_left₀ hξ.le (l.xi_mono (base_half j)) 2)
  have high := (mul_le_mul_of_nonneg_left (l.xi_mono (top_base (l.cut_pos hh) j)) (by positivity :
    0 ≤ 80*π)).trans a.high
  exact h l.K (supply R r g i w hw b j d) hs a.cost low high (MX67.sign l b) l.plane

end MX67S
