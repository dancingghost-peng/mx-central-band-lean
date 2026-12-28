import Plan48
import Dispersion
open Finset
noncomputable section
namespace MX48
open MX MX19
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {H W X i d : ℕ} {hw : 0 < W} {k : Key} {Q : Finset ℕ}
theorem inner_span {a : Two} (h : a ∈ (cell H i hw X k).image inn) :
    (times a ∈ (N H i).span ∧ (N H i).val (times a) = 1) ∧
    (a.1 ∈ (K H i).span ∧ (K H i).val a.1 = 1) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨_,b,c,_⟩ := axes_span hx
  exact ⟨Scale.inside (product_span c b), Scale.inside ⟨c.2.1,
    c.2.2.le.trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))⟩⟩
def mult (C : Finset Four) := ((C.image inn).image times).sup (fun n => (reps C n).card)
theorem mult_bound (C : Finset Four) (n : ℕ) : (reps C n).card ≤ mult C := by
  by_cases h : (reps C n).Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨hm,he⟩ := mem_filter.mp hx
    exact le_sup (f:=fun n => (reps C n).card) (mem_image.mpr ⟨x,hm,he⟩)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _
def outer {h : Cover (cell H i hw X k) (band Q d)} (R : ℕ) : Window h R where
  T := ((records h R).image Rec.r) ×ˢ (N H i).span ×ˢ (K H i).span
  W := fun t => (N H i).val t.2.1 * (K H i).val t.2.2
  B := mult (cell H i hw X k)
  incl := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have hy := (mem_sigma.mp (mem_sigma.mp (mem_filter.mp hx).1).2).2
    obtain ⟨ha,hb⟩ := mem_product.mp hy
    exact mem_product.mpr ⟨mem_image_of_mem _ hx,mem_product.mpr
      ⟨(inner_span (mem_filter.mp ha).1).1.1,(inner_span (mem_filter.mp hb).1).2.1⟩⟩
  pos := fun _ _ => mul_nonneg (ContDiffBump.nonneg _) (ContDiffBump.nonneg _)
  major := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have hy := (mem_sigma.mp (mem_sigma.mp (mem_filter.mp hx).1).2).2
    obtain ⟨ha,hb⟩ := mem_product.mp hy
    change 1 ≤ (N H i).val (times x.2.2.1) * (K H i).val x.2.2.2.1
    rw [(inner_span (mem_filter.mp ha).1).1.2,(inner_span (mem_filter.mp hb).1).2.2,one_mul]
  mult := fun n => by exact_mod_cast mult_bound _ n
def radius (H i d D : ℕ) := ⌊((N H i).n:ℝ)/((Qs d).n*(logScale H)^D)⌋₊
def plan (H i : ℕ) (hw : 0 < W) (X D : ℕ) (hq : ∀ q ∈ Q, 1 < q) (d : ℕ) :
    Plan (lab H i) hw X (band Q d) where
  c k := cover H i hw X k hq d
  p _ := (M H i).test
  hp _ := smooth hq
  R _ := radius H i d D
  a _ := outer _
def bill (H i : ℕ) (hw : 0 < W) (X t D : ℕ) (hq : ∀ q ∈ Q, 1 < q) :=
  ∑ d ∈ bands Q, (plan H i hw X D hq d).amount t
def charge (H : ℕ) (hw : 0 < W) (X t D : ℕ) (hq : ∀ q ∈ Q, 1 < q) :=
  ∑ i ∈ indices H, bill H i hw X t D hq
variable {t D : ℕ}
def partition (hw : 0 < W) (ht : t ≤ H/2) (hx : t < X) (hq : ∀ q ∈ Q, 1 < q)
    (hcop : ∀ q ∈ Q, X.Coprime q) {C : ℝ} (hc : charge H hw X t D hq ≤ C*budget H) :
    Partition (table H hw) X t Q C where
  I := indices H
  b := part H hw
  disjoint := distinct H hw
  cover := rfl
  cost := fun i => bill H i hw X t D hq
  estimates i _ := Piece.planned _ (inj (σ H i)) (preserve _) rfl _ _ (bands_dis Q) (bands_eq Q)
    (plan H i hw X D hq) ht hx (fun q h => ⟨hq q h,hcop q h⟩)
  total := hc
end MX48
