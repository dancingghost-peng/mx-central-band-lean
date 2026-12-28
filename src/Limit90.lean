import Gram90
open MeasureTheory Filter Real
open scoped Topology UpperHalfPlane ENNReal ContDiff Classical
noncomputable section
namespace MX90
open Finset MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
attribute [local irreducible] code32 origin32 key32
variable {N i j x y k : ℕ} {h : Bool} {s r : Seeds32} {U : ℝ} {sg : ℤ}

def term (s : Seeds32) (N : ℕ) (h : Bool) (w : Tag → ℂ) (x y i : ℕ) :=
  if s.live32 N h i then entry s N h w x y i else 0

def diagonal (s : Seeds32) (N : ℕ) (h : Bool) (w : Tag → ℂ) (x i : ℕ) :=
  ‖w (key s N h i)‖ * ‖row s N h i x‖^2

def Bound (s : Seeds32) (N : ℕ) (h : Bool) (w : Tag → ℂ) :=
  ∀ x : ℕ, 0 < x → ∃ C : ℝ, ∀ U : ℝ, 1 ≤ U →
    ∑ i ∈ rows s N h U, diagonal s N h w x i ≤ C

variable {w : Tag → ℂ}

theorem diag_eq (a : Ready42 s) (b : Ready42 r) (sf : Squarefree N)
    (w : Tag → ℂ) (hx : 0 < x) (U : ℝ) (h : Bool) :
    ∑ i ∈ rows s N h U, diagonal s N h w x i =
    ∑ i ∈ rows r N h U, diagonal r N h w x i := by
  have f (z : Seeds32) : (↑(∑ i ∈ rows z N h U, diagonal z N h w x i) : ℂ) =
      ∑ i ∈ rows z N h U, entry z N h (fun t => ↑‖w t‖) x x i := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [diagonal,entry,Complex.ofReal_mul,Complex.star_def,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_injective ((f s).trans ((weighted sf a b _ hx hx U h).trans (f r).symm))

theorem Bound.move (g : Bound r N h w) (a : Ready42 s) (b : Ready42 r) (sf : Squarefree N) :
    Bound s N h w := by
  intro x hx
  obtain ⟨C,c⟩ := g x hx
  exact ⟨C,fun U hu => (diag_eq a b sf w hx U h).le.trans (c U hu)⟩

def exhaust (s : Seeds32) (N : ℕ) (h : Bool) (U : ℝ) :=
  rows s N h U ∪ (range ⌊U⌋₊).filter fun i => ¬s.live32 N h i

theorem exhausts (s : Seeds32) (N : ℕ) (h : Bool) :
    Tendsto (exhaust s N h) atTop atTop := by
  apply tendsto_atTop.2
  intro I
  change ∀ᶠ U : ℝ in atTop, ∀ i ∈ I, i ∈ exhaust s N h U
  rw [eventually_all_finset]
  intro i _
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((Tab s N h).ν i),
    eventually_ge_atTop ((Tab s N h).k i:ℝ),eventually_ge_atTop ((↑(i+1:ℕ)):ℝ)] with U u v k t
  by_cases l : s.live32 N h i
  · refine mem_union_left _ ((Tab s N h).modes.cap_mem.mpr ⟨l,?_⟩)
    split
    · exact k
    exact v.trans (by nlinarith)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (Nat.le_floor t),l⟩)

theorem truncate (s : Seeds32) (N : ℕ) (h : Bool) (U : ℝ) (f : ℕ → ℂ)
    (z : ∀ i, ¬s.live32 N h i → f i = 0) :
    ∑ i ∈ exhaust s N h U, f i = ∑ i ∈ rows s N h U, f i := by
  symm
  apply sum_subset (subset_union_left)
  intro i e d
  exact z i (mem_filter.mp ((mem_union.mp e).resolve_left d)).2

theorem abs_sum (g : Bound s N h w) (hx : 0 < x) (hy : 0 < y) :
    Summable (term s N h w x y) := by
  obtain ⟨C,c⟩ := g x hx
  obtain ⟨D,d⟩ := g y hy
  apply Summable.of_norm
  apply summable_of_sum_le (c:=C+D) (fun i => norm_nonneg _)
  intro I
  obtain ⟨V,z,u⟩ := ((tendsto_atTop.1 (exhausts s N h) I).and (eventually_ge_atTop 1)).exists
  apply (sum_le_sum_of_subset_of_nonneg z (fun i _ _ => norm_nonneg _)).trans
  have t : ∑ i ∈ exhaust s N h V, ‖term s N h w x y i‖ =
      ∑ i ∈ rows s N h V, ‖term s N h w x y i‖ := by
    symm
    apply sum_subset subset_union_left
    intro i e j
    simp [term,(mem_filter.mp ((mem_union.mp e).resolve_left j)).2]
  rw [t]
  apply le_trans _ (add_le_add (c V u) (d V u))
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [term,if_pos (live hi),entry,norm_mul,norm_mul,norm_star,diagonal,diagonal,←mul_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖row s N h i x‖ - ‖row s N h i y‖)]) (norm_nonneg _)

theorem move_sum (a : Ready42 s) (b : Ready42 r) (sf : Squarefree N)
    (g : Bound r N h w) (hx : 0 < x) (hy : 0 < y) :
    ∑' i, term s N h w x y i = ∑' i, term r N h w x y i := by
  have l (z : Seeds32) (d : Bound z N h w) :
      Tendsto (fun U => ∑ i ∈ rows z N h U, entry z N h w x y i)
        atTop (𝓝 (∑' i, term z N h w x y i)) := by
    refine ((abs_sum d hx hy).hasSum.comp (exhausts z N h)).congr' ?_
    refine Eventually.of_forall fun U => ?_
    change (∑ i ∈ exhaust z N h U, term z N h w x y i) = _
    rw [truncate z N h U _ (fun i e => by simp [term,e])]
    exact sum_congr rfl fun i hi => if_pos (live hi)
  exact tendsto_nhds_unique ((l s (g.move a b sf)).congr' (Eventually.of_forall fun U =>
    weighted sf a b w hx hy U h)) (l r g)
end MX90
