import Packed67
import Reverse42
open Finset Filter
noncomputable section
namespace MX67
open MX MX19 MX58 MX19.Estimate MX19.Estimate.Spec
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 15000
variable {p c z t B W m n : ℕ} {a b sg : ℤ}

open MeasureTheory MX18 MX49 Real
variable {s : Seeds32} {N x y : ℕ} {H : ℝ → ℂ}
def region (j : ℕ) := boxJ ⁻¹' ({j} : Set ℕ)

theorem in_band {j : ℕ} {u : ℝ} (hu : u ∈ region j) :
    u ∈ Set.Icc (-ht58 j) (ht58 j) := by
  have hb := shell_hi u
  rw [show boxJ u = j from hu,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  rw [Set.mem_Icc,←abs_le]
  unfold ht58
  linarith [abs_nonneg u]

theorem line_split {f : ℝ → ℂ} (h : Integrable f) :
    HasSum (fun j : ℕ => ∫ u in region j, f u) (∫ u, f u) := by
  have hm : Measurable boxJ :=
    (measurable_of_countable (Nat.log 2)).comp
      (show Measurable (fun u : ℝ => ⌊|2*u|⌋₊) from
        (show Measurable (fun u : ℝ => |2*u|) by fun_prop).nat_floor)
  have hd : Pairwise (fun i j => Disjoint (region i) (region j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun u hi hj =>
      hij ((show boxJ u=i from hi).symm.trans (show boxJ u=j from hj))
  have hu : ⋃ j, region j = Set.univ := by
    apply Set.eq_univ_of_forall
    intro u
    exact Set.mem_iUnion.mpr ⟨boxJ u,rfl⟩
  have e := hasSum_integral_iUnion (s:=region) (fun j => hm (measurableSet_singleton j)) hd
    (h.integrableOn (s:=⋃ j, region j))
  rwa [hu,setIntegral_univ] at e

def shell (s : Seeds32) (N : ℕ) (sg : ℤ) (rank : Roster42 s N sg → ℕ)
    (H : ℝ → ℂ) (x y j : ℕ) :=
  (∑' v : rank ⁻¹' ({j} : Set ℕ), reverseTerm42 s H x y v.val) +
    ∑ m : DivAt N, ∫ u in region j, densityLine N H sg 0 x y m u

theorem shell_sum (B₀ : Base32 s) (a : Ordinary s sg) (sf : Squarefree N)
    (hs : sg=1 ∨ sg= -1) (rank : Roster42 s N sg → ℕ)
    (p : Test) (h : ∀ u, H (exp u) = p.f u) (hx : 0 < x) (hy : 0 < y) :
    HasSum (shell s N sg rank H x y) (a.spec H N x y) := by
  obtain ⟨Z,z'⟩ := B₀.zeta
  let f := fun v : Roster42 s N sg => reverseTerm42 s H x y v
  have ha : Summable (fun v => ‖f v‖) :=
    B₀.originals.sources.inverse_abs32 sf hs p h hx hy 0
  have d : (∑' v : Roster42 s N sg, mell42 H (kernel42 (s.basis32 N v.val.1) sg v.val.2) *
       discrete42 (a.cols N sf v.val.1) sg x y v.val.2) = ∑' v, f v := by
    apply tsum_congr
    intro v
    exact inverse_eq42 (a.cols N sf v.val.1) v.property.1 v.property.2 hx hy H
  rw [Ordinary.spec,dif_pos sf,d,reverse_line42 sf]
  exact (ha.of_norm.hasSum.tsum_fiberwise rank).add
    (hasSum_sum (s:=univ) (f:=fun m j => ∫ u in region j, densityLine N H sg 0 x y m u)
      (fun m _ => line_split (inv_line32 z' hs p h hx hy 0 m)))

/-- Matching on single shells suffices. No infinite-series field is required. -/
structure OnShell (a : Ordinary s sg) (W N : ℕ) (L η ξ : ℝ) where
  rank : ∀ M, W ∣ M → M ∣ N → Roster42 s M sg → ℕ
  packet : ∀ M, W ∣ M → M ∣ N → ∀ j, Packet M L η (cutoff ξ) sg j
  match_one : ∀ M (d : W ∣ M) (e : M ∣ N) (t : ℝ) (x y : ℕ), 0 < x → 0 < y → ∀ j,
    (packet M d e j).eval t x y =
      shell s M sg (rank M d e) (shiftTest (cutoff ξ) t) x y j

def regroup {a : Ordinary s sg} {L η ξ : ℝ} (B₀ : Base32 s) (sf : Squarefree N)
    (hs : sg=1 ∨ sg= -1) (p : OnShell a W N L η ξ) :
    Grouping a W N L η (cutoff ξ) where
  packet := p.packet
  group M d e t x y hx hy := by
    simp_rw [p.match_one M d e t x y hx hy]
    exact shell_sum B₀ a (sf.squarefree_of_dvd e) hs (p.rank M d e)
      (modulate (mask ξ) (-t)) (by intro u;simp [modulate,osc23,shiftTest,cutoff]) hx hy

theorem shell_price (R : References42) (r : Ready42 s) (B₀ : Base32 s)
    {g : MX66.Scene} {H : ℕ} (a : MX67S.All R r H g) (i : g.I)
    (w : Finset ℕ) (hw : w ⊆ (g.selected i).mask) (b : Bool) (j : MX66.Dy ((g.selected i).cut H)) :
    let l := g.selected i
    OnShell (ofRef R r (sign l b)) (MX66.factor w*l.P) (l.levelN w)
        (l.B*(MX66.speed H^16)) MX66.dust (l.ξ (MX66.base j)) →
      MX67S.Price H l w b j := by
  intro l packet
  exact a i w hw b j (regroup B₀ (MX66P.all_squarefree g i w hw) (sign l b) packet)

end MX67
