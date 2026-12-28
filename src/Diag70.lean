import Hit70
open Finset Filter
noncomputable section
namespace MX70
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}

open MX53 (B unitCost)
variable {i : Shape} {F : Finset UVJ} {e : MX48.Ax} {u : Bool}

def equalCost (i : Shape) (X q : ℕ) (F : Finset UVJ) (t : UVJ) :=
    ∑ z ∈ F, if (pn t).Coprime q ∧ pn z = pn t then MX69.testHigh i X q (pn t%q) else 0

theorem piece (f : Frame H i d) (hq : q ∈ MX69.modSet X d)
    (hF : MX69.Light F (4*i.n.n)) {t : UVJ} (ht : t ∈ F) :
    ‖equalCost i X q F t‖ ≤ B^2 * unitCost i.m.span i.m.n X q (pn t) := by
  have h := (mem_Icc.mp (mem_filter.mp hq).1).1
  have := f.location.1
  have hq' : 1 < q := by omega
  have hz : 0 ≤ unitCost i.m.span i.m.n X q (pn t) := by
    unfold unitCost
    exact add_nonneg (sum_nonneg fun m _ => by split <;> norm_num) (by positivity)
  unfold equalCost
  by_cases hc : (pn t).Coprime q
  · have he : F.filter (fun z => (pn t).Coprime q ∧ pn z = pn t) =
        F.filter (fun z => pn z = pn t) := by
      ext z
      rw [mem_filter,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hc,h.2⟩⟩
    rw [←sum_filter,he,sum_const,nsmul_eq_mul,norm_mul,Complex.norm_natCast]
    apply mul_le_mul (hF t ht).2 _ (norm_nonneg _) (sq_nonneg _)
    have ht' := MX53.back_le i.m (MX69.window i.m q) (MX69.smooth _ hq') X
      (mem_singleton_self q) (show pn t%q ∈ MX19.units q from mem_filter.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),(MX54.cpp ..).mpr hc⟩)
    simp only [MX53.unitCost,Nat.mod_mul_mod] at ht' ⊢
    exact ht'
  simp only [hc,false_and,if_false,sum_const_zero,norm_zero]
  exact mul_nonneg (sq_nonneg _) hz

def diagonal (F : Finset UVJ) (_c q : ℕ) (g : ℕ → ℂ) := MX69.diag F q g
def middle (F : Finset UVJ) (c q : ℕ) (g : ℕ → ℂ) :=
  -2*((MX69.B0 F q:ℂ)/(c*q).totient)*MX69.lin F q g +
  ((MX69.B0 F q:ℂ)/(c*q).totient)*((MX69.B0 F q:ℂ)/q.totient)*MX69.unitTrace q g

theorem detach (H X d : ℕ) (i : Shape) (F : Finset UVJ) :
    MX69.collect H X d i F MX69.correction =
    MX69.collect H X d i F diagonal + MX69.collect H X d i F middle := by
  simp only [MX69.collect,← sum_add_distrib]
  refine sum_congr rfl fun c _ => sum_congr rfl fun q _ => ?_
  unfold MX69.correction diagonal middle
  ring

theorem one_aux (f : Frame H i d) (divs : MX50.Divs H)
    (hu : X < 2*H) (hF : MX69.Light F (4*i.n.n)) (hc : F.card ≤ i.n.n)
    (hn : ∀ t ∈ F, 1 < pn t ∧ (pn t).Coprime X) :
    ‖∑ q ∈ MX69.modSet X d, ((Qs d).val q:ℂ) * MX69.diag F q (MX69.testHigh i X q)‖ ≤
      i.n.n*(B^2*(55*i.m.n*MX50.T H)) := by
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ q ∈ MX69.modSet X d, ∑ t ∈ F,
    B^2 * unitCost i.m.span i.m.n X q (pn t))
  · refine sum_le_sum fun q hq => ?_
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (MX50.shape_le ..)).trans
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun t ht => piece f hq hF ht
  rw [sum_comm]
  have ht : 0 ≤ MX50.T H := by unfold MX50.T; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hc) (by positivity))
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro t h
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left
    (counts f divs (hn t h).2 (hn t h).1 (mem_Icc.mp (hF t h).1).2 hu) (sq_nonneg _)
end MX70
