import Tag74
import Table73
open Finset Filter
noncomputable section
namespace MX74
open MX MX19 MX19.Estimate MX73.Shift
open MX54 (nearInt)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N p r h k U V w T : ℕ} {P : Finset ℕ}

open MX48 (tile low high Ax)
open MX72 (keep D)
variable {e : Ax} {x : Four} {t : ℕ}

open MX19.Estimate.Spec
open MX48 (oriented Perm)
variable {B : ℝ}

def floorSide (H : ℕ) (B : ℝ) :=
  exp (logScale H/2-(|B|+430)*log (logScale H))/4

def gap (H d r : ℕ) (B : ℝ) :=
  √(1/(r:ℝ)) + √(d/floorSide H B) + √(√(d/floorSide H B))

def chargeTag (H d r : ℕ) (B : ℝ) :=
  2*MX53.B^2*(12805120 * (2*H/(d:ℝ)) * logScale H ^ 2 * gap H d r B)

theorem min_side {i m : ℕ} (hc : MX72.Central H B i) (hi : 0 < i) (hm : i < 4*m) :
    floorSide H B ≤ m := by
  have hp : 0 < (i:ℝ) := by exact_mod_cast hi
  have hl := (abs_le.mp hc).1
  have he : exp (logScale H/2-(|B|+430)*log (logScale H)) ≤ i :=
    (Real.exp_le_exp.mpr (by linarith : logScale H/2-(|B|+430)*log (logScale H) ≤ log i)).trans_eq
      (Real.exp_log hp)
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    (he.trans (by rw [mul_comm];exact_mod_cast hm.le))

theorem fee_le (hm : floorSide H B ≤ M) (hn : floorSide H B ≤ N)
    (hu : M*N ≤ 2*H) (d r : ℕ) :
    fee H M N d r ≤ 12805120 * (2*H/(d:ℝ)) * logScale H ^ 2 * gap H d r B := by
  have hl : 0 < floorSide H B := by unfold floorSide;positivity
  have hb : base M N d ≤ 2*H/(d:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hu) (by positivity)
  unfold fee eps gap;gcongr

theorem active (W : Weil42) (a : MX53.Room H) (hs : MX50.Divs H)
    (hb : 4 ≤ H) (ht : t ≤ H/2)
    (hl : (H:ℝ)^(46/100:ℝ) ≤ d) (hd : d ≤ H) (hm : (d:ℝ) ≤ floorSide H B)
    (hr : 0 < r) (hu : (r:ℝ) ≤ (H:ℝ)^(19/1000:ℝ))
    (hp : Sieve X d r P) (hc : X.Coprime d) (he : e ∈ MX72.centralTags H B) :
    (∑ p ∈ P, |stepD H X t d p e|) ≤ chargeTag H d r B := by
  by_cases g : (keep H X t e).Nonempty
  · obtain ⟨x,hx⟩ := g
    obtain ⟨σ,hσ⟩ := MX72.paired a he
    let f := oriented e σ
    let y := MX48.undo σ.symm x
    have hy : y ∈ tile H f := (mem_filter.mp (MX71.reindex σ (mem_filter.mp hx).1)).1
    obtain ⟨a1,a2⟩ := hσ y hy
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := ranges hy
    obtain ⟨h5,h6⟩ := MX72.both_large hy
    have hM : floorSide H B ≤ m0 f := min_side a1 (Nat.zero_lt_of_lt h5) h2
    have hN : floorSide H B ≤ n0 f := min_side a2 (Nat.zero_lt_of_lt h6) h4
    have hn' : floorSide H B ≤ (↑(2*n0 f):ℝ) := hN.trans (Nat.cast_le.mpr (by omega))
    have hm' : floorSide H B ≤ (↑(2*m0 f):ℝ) := hM.trans (Nat.cast_le.mpr (by omega))
    have hmn : m0 f*n0 f ≤ H/2 := by
      apply (Nat.mul_le_mul h1 h3).trans
      change y.prod ≤ H/2
      rw [show y.prod = x.prod from MX48.preserve ..]
      exact (support hx).2.trans ht
    have wg : Window H (m0 f) (2*n0 f) d r :=
      ⟨hl,hd,Nat.cast_le.mp (hm.trans hM),Nat.cast_le.mp (hm.trans hn'),hr,hu⟩
    apply (oriented74 W a hs hb ht σ wg hp hc).trans
    have h7 : (2*m0 f)*(2*n0 f) ≤ 2*H := by
      rw [show (2*m0 f)*(2*n0 f) = 4*(m0 f*n0 f) by ring];omega
    have h8 : m0 f*(2*n0 f) ≤ 2*H := by rw [show m0 f*(2*n0 f)=2*(m0 f*n0 f) by ring];omega
    apply (add_le_add (mul_le_mul_of_nonneg_left (fee_le hM hn' h8 d r) (sq_nonneg MX53.B))
      (mul_le_mul_of_nonneg_left (fee_le hm' hn' h7 d r) (sq_nonneg MX53.B))).trans
    exact le_of_eq (by unfold chargeTag;ring)
  have he' := not_nonempty_iff_eq_empty.mp g
  simp only [stepD,D,he',sum_empty,zero_div,sub_zero,abs_zero,sum_const_zero]
  unfold chargeTag gap;positivity

theorem batch74 (W : Weil42) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d r : ℕ} {P : Finset ℕ} {B : ℝ},
    t ≤ H/2 → (H:ℝ)^(46/100:ℝ) ≤ d → d ≤ H → (d:ℝ) ≤ floorSide H B →
    0 < r → (r:ℝ) ≤ (H:ℝ)^(19/1000:ℝ) → Sieve X d r P → X.Coprime d →
    (∑ p ∈ P, MX73.liftD H X t B d p) ≤
      (MX72.centralTags H B).card * chargeTag H d r B := by
  filter_upwards [MX53.room53,MX50.divs,eventually_ge_atTop 4] with H a hs hb
  intro X t d r P B ht hl hd hm hr hu hp hc
  change (∑ p ∈ P, ∑ e ∈ MX72.centralTags H B, |stepD H X t d p e|) ≤ _
  rw [sum_comm,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ he => active W a hs hb ht hl hd hm hr hu hp hc he

end MX74
