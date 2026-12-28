import Word87
import Bins75
open Finset Filter
noncomputable section
namespace MX87
open MX MX19 MX48 MX19.Estimate.Spec
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
variable {H X t : ℕ} {B : ℝ}
attribute [local irreducible] cap

/-- Each nonempty slot is specified using only integers and length tests. -/
structure Entry (H : ℕ) (B : ℝ) where
  e : Ax
  x : Four
  S : Finset Triple
  T : Finset Triple
  pt : Point H x e
  roughJ : 13/100 ≤ MX48.slope x x.j
  shape : usable (width87 H x.prod B) (MX48.slope x x.j) (MX48.slope x x.k)
  outside : S.image value ⊆ MX83.mAxis H e
  inside : T.image value ⊆ MX87B.binK H e false

/-- length minus five, seven padded dyadic axes, two merged offsets -/
abbrev Index (H : ℕ) := Fin 3 × (Fin 7 → Fin (Nat.log 2 H+1)) × Fin 3 × Fin 3
abbrev Table (H : ℕ) (B : ℝ) := Index H → Option (Entry H B)
def read (X t q : ℕ) : Option (Entry H B) → ℝ
 | none => 0
 | some a => actual H X t q a.e a.S a.T

def bill (X t : ℕ) (F : Table H B) :=
  ∑ i : Index H, ∑ q ∈ moduli H X B, |read X t q (F i)|

def constant := 27*MX75.logCost^8*(4*(cap:ℝ)^2)*(1+40*MX53.B^3)

theorem band_count (a : MX53.Room H) (X : ℕ) (B : ℝ) :
    ((bands (moduli H X B)).card : ℝ) ≤ MX75.logCost * logScale H := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (MX75.number a)
  intro d hd
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (mem_filter.mp hq).1).2))

theorem rate_le (a : MX53.Room H) :
    rate H ≤ (1+40*MX53.B^3)*(H:ℝ)/logScale H^18 := by
  have hl := a.pos
  have hex : logScale H^161*MX55.size H 191 = (H:ℝ)/logScale H^30 := by
    unfold MX55.size
    rw [show 191=161+30 by decide,pow_add]
    field_simp
  unfold rate
  rw [hex]
  have h : (H:ℝ)/logScale H^30 ≤ (H:ℝ)/logScale H^18 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ a.oneL (by decide))
  exact (add_le_add_left h _).trans (by unfold MX55.size;apply le_of_eq;ring)

theorem table (base : Foundations43) (arith : MX86.RootInput) (refs : References42)
    (ls : MX54.LS) (sw : MX79.SW) (B : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ}, H ≤ X → X < 2*H → t ≤ H/2 →
    ∀ F : Table H B, bill X t F ≤ constant * (H:ℝ)/logScale H^10 := by
  filter_upwards [ordered base arith refs ls sw B,MX53.room53] with H h a
  intro X t hx hX ht F
  have hl := a.pos
  have hc := MX75.lc
  have hb := MX53.bp
  have hp : 0 < MX53.B := zero_lt_one.trans_le hb
  let Q := moduli H X B
  let L := logScale H
  let D := 4*(cap:ℝ)^2 * ((1+40*MX53.B^3)*(H:ℝ)/L^18)
  have hD : 0 ≤ D := by unfold D L;positivity
  have localBound (i : Index H) (d : ℕ) (hd : d ∈ bands Q) :
      (∑ q ∈ band Q d, |read X t q (F i)|) ≤ D := by
    cases he : F i with
    | none => simpa [read] using hD
    | some x =>
      exact (h hx hX ht hd x.pt x.roughJ x.shape x.S x.T x.outside x.inside).trans
        (mul_le_mul_of_nonneg_left (rate_le a) (by positivity))
  have totalBound (i : Index H) : (∑ q ∈ Q, |read X t q (F i)|) ≤
      MX75.logCost*L*D := by
    have eq : (∑ d ∈ bands Q, ∑ q ∈ band Q d, |read X t q (F i)|) =
        ∑ q ∈ Q, |read X t q (F i)| := by rw [←sum_biUnion (bands_dis Q),bands_eq]
    rw [←eq]
    refine (sum_le_sum (localBound i)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (band_count a X B) hD
  unfold bill
  refine (sum_le_sum fun i _ => totalBound i).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]
  have hi : (Fintype.card (Index H):ℝ) ≤ 27*(MX75.logCost*L)^7 := by
    have h₁ := MX75.number a
    rw [MX75.bins,card_range] at h₁
    simp only [Index,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat]
    linarith [pow_le_pow_left₀ (by positivity) h₁ 7]
  refine (mul_le_mul_of_nonneg_right hi (by unfold L;positivity : 0 ≤ MX75.logCost*L*D)).trans ?_
  unfold D L constant
  apply le_of_eq
  field_simp
  <;> ring

end MX87
#print axioms MX87.table
