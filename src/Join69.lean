import Finish69
import Hit69
open Finset Filter
noncomputable section
namespace MX69
open MX MX66G MX66J
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open DirichletCharacter
open MX54 (Ch prim LS)

open MX48 (Qs)
open MX66 (bandPrimes poly)
variable {H X d c q : ℕ} {i : Shape}

def linePay (H X d : ℕ) (i : Shape) (F : Finset UVJ) (q : ℕ) :=
  (Qs d).val q * ∑ c ∈ bandPrimes X (poly H 1200), posSum i.m F X c q

def dispersion (H X d : ℕ) (i : Shape) (F : Finset UVJ) :=
  ∑ q ∈ modSet X d, linePay H X d i F q

def remainder (H X d : ℕ) (i : Shape) (F : Finset UVJ) :=
  ∑ c ∈ bandPrimes X (poly H 1200), ∑ q ∈ modSet X d,
    ((Qs d).val q:ℂ) * highSum i.m F X c q

theorem pay_nn (H X d : ℕ) (i : Shape) (F : Finset UVJ) (q : ℕ) :
    0 ≤ linePay H X d i F q := by
  unfold linePay
  apply mul_nonneg (ContDiffBump.nonneg _)
  apply sum_nonneg
  intro c _
  rw [pos_eq]
  exact sum_nonneg fun m _ => mul_nonneg (ContDiffBump.nonneg _) (cell_nn ..)

theorem split_table (f : Frame H i d) (F : Finset UVJ) (X : ℕ) :
    (dispersion H X d i F:ℂ) = firstZero H X d i F + remainder H X d i F := by
  unfold dispersion linePay firstZero remainder
  simp only [mul_sum,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [sum_comm (s:=modSet X d),←sum_add_distrib]
  apply sum_congr rfl
  intro c hc
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have q₀ := f.location.1
  have := (mem_Icc.mp (mem_filter.mp hq).1).1
  rw [split_q i.m F X (mem_filter.mp hc).2.1.pos (by omega : 1 < q),mul_add,←mul_assoc]

theorem residual69 (ls : LS) (sw : ∀ᶠ H in atTop, AP H) :
    ∀ᶠ H : ℕ in atTop, ∀ {X d : ℕ} {e : MX48.Ax} {u : Bool},
    Frame H (box e u) d → H ≤ X → X < 2*H → ∀ a b : Four,
    let i := box e u
    let F := legs H X e a b u
    Real.log H^2798 * ‖(dispersion H X d i F:ℂ) - remainder H X d i F‖ ≤
      16000 * MX53.B^4 * V i d := by
  filter_upwards [zero69 ls sw] with H h
  intro X d e u f hx hu a b i F
  rw [split_table f,add_sub_cancel_right]
  exact h f hx hu a b

theorem aux_cp {e : MX48.Ax} {a b : Four} {u : Bool} (hH : 1 < (H:ℝ))
    (hl : 2*(poly H 1200:ℝ) ≤ MX66.speed H) (hc : c ∈ bandPrimes X (poly H 1200)) :
    ∀ t ∈ legs H X e a b u, (pn t).Coprime c := by
  intro t ht
  obtain ⟨hp,hj⟩ := mem_product.mp ht
  have h₁ := (partOK a b u hp).2.1
  obtain ⟨_,h₂,h₃,_⟩ := bounds hj
  have hk : 0 < pk t.1 := (box e u).k.pos.trans_le (partOK a b u hp).1.1
  have hn : 1 < pn t := h₂.trans_le (Nat.le_mul_of_pos_left _ hk)
  have hlim : (c:ℝ) ≤ MX48.cut H := (MX66.band_size hl c hc).trans
    (Real.rpow_le_rpow_of_exponent_le hH.le (by norm_num : (1/1000000000:ℝ) ≤ 13/100))
  exact MX49.short_cp hn (MX53.rough_prod h₁ h₃) (mem_filter.mp hc).2.1.pos (Nat.le_floor hlim)

def row (F : Finset UVJ) (X q : ℕ) (T : Finset ℕ) (b : ℕ → ℝ) :=
  ∑ m ∈ T, b m * hits F X q m

theorem first_q (F : Finset UVJ) (T : Finset ℕ) (b : ℕ → ℝ)
    (hq : 0 < q) (hx : X.Coprime q) (he : (Qs d).val q = 1)
    (hT : ∀ m ∈ T, i.m.n ≤ m ∧ m ≤ 4*i.m.n)
    (hc : ∀ c ∈ bandPrimes X (poly H 1200), ∀ t ∈ F, (pn t).Coprime c) :
    ((bandPrimes X (poly H 1200)).card:ℝ) * row F X q T b ^ 2 ≤
      ((∑ m ∈ T, b m^2)*(2*poly H 1200:ℝ)) * linePay H X d i F q := by
  rw [linePay,he,one_mul,mul_sum]
  conv_lhs => rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro c h
  rw [mul_assoc,pos_eq]
  apply (sum_mul_sq_le_sq_mul_sq T b (hits F X q)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht : T ⊆ i.m.span := fun m hm => (MX48.Scale.inside (hT m hm)).1
  have hw (m : ℕ) (_ : m ∈ i.m.span) : 0 ≤ i.m.val m * cell F X c q m :=
    mul_nonneg (ContDiffBump.nonneg _) (cell_nn ..)
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ht
    (fun m hm _ => hw m hm)) (by positivity : 0 ≤ (2*poly H 1200:ℝ)))
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  rw [(MX48.Scale.inside (s:=i.m) (hT m hm)).2,one_mul]
  apply (per_m F hx hq (mem_filter.mp h).2.1 (hc c h) m).trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_Icc.mp
    (mem_filter.mp h).1).2) (cell_nn ..)

theorem first_table {e : MX48.Ax} {u : Bool} (f : Frame H (box e u) d)
    (hl : 2*(poly H 1200:ℝ) ≤ MX66.speed H) (a a' : Four)
    (T : Finset ℕ) (b : ℕ → ℝ) (hT : ∀ m ∈ T, (box e u).m.n ≤ m ∧ m ≤ 4*(box e u).m.n)
    {Q : Finset ℕ} (hq : ∀ q ∈ Q, 1 < q) (hx : ∀ q ∈ Q, X.Coprime q) :
    let S := MX48.band Q d
    let F := legs H X e a a' u
    ((bandPrimes X (poly H 1200)).card:ℝ) * (∑ q ∈ S, |row F X q T b|)^2 ≤
      S.card * (((∑ m ∈ T, b m^2)*(2*poly H 1200:ℝ)) *
        dispersion H X d (box e u) F) := by
  intro S F
  have hs : S ⊆ modSet X d := fun q h =>
    mem_filter.mpr ⟨(mem_erase.mp (MX48.qspan hq h).1).2,(hx _ (mem_filter.mp h).1).symm⟩
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun q => |row F X q T b|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at h
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
  rw [mul_left_comm,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold dispersion
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (fun q _ _ => mul_nonneg (by positivity) (pay_nn ..)))
  apply sum_le_sum
  intro q hq'
  have hh := (mem_filter.mp hq').1
  exact first_q F T b (zero_lt_one.trans (hq _ hh)) (hx _ hh)
    (MX48.qspan hq hq').2 hT (fun c h => aux_cp f.h hl h)

end MX69
