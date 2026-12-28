import DirectGap
import Lines96

/- Companion for the spectral normalization in Appendix B.
   Only a valid physical family is used for the exact identities.
   The discrete inequality is used separately in the last transfer. -/
noncomputable section
open Real Finset MX96 MX19.Estimate.Spec
open scoped Classical ComplexConjugate
namespace MXPaper
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {N i m n : ℕ} {a : Family N} {h : Bool} {U J : ℝ}

def gain (h : Bool) : ℝ := if h then 2/π else 2

theorem gain_pos (h : Bool) : 0 < gain h := by
  unfold gain
  split <;> positivity

theorem live_band (p : a.Valid) (t : a.live h i) :
    ∃ j, eligible j h (a.k h i) (a.ν h i) := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt
    (max (a.k h i : ℝ) (a.ν h i)) (show (1:ℝ) < 2 by norm_num)
  refine ⟨j, ?_⟩
  have hk := lt_of_le_of_lt (le_max_left _ _) hj
  have ht := lt_of_le_of_lt (le_max_right _ _) hj
  have big : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have r := p.range_ok h i t
  cases h
  · simp only [eligible, Bool.false_eq_true, if_false] at r ⊢
    exact ⟨r, by nlinarith⟩
  · simp only [eligible, if_true] at r ⊢
    exact ⟨r.1,r.2,by linarith⟩

theorem column (p : a.Valid) (t : a.live h i) (hn : 0 < n) :
    a.bk h i n = factor h * ((√(drWeight h (a.k h i) (a.ν h i)) : ℂ) *
      ((√(n:ℝ) : ℂ) * a.dr h i n)) := by
  obtain ⟨j,hj⟩ := live_band p t
  apply align hj
  have e := MX96.calibration p t hn
  rw [asDr42] at e
  have c : normBK42 h (a.k h i) (a.ν h i) =
      √(bkBase h (a.k h i) (a.ν h i)) := by
    unfold normBK42 bkBase
    split <;> rfl
  rw [c] at e
  rw [mul_comm _ (a.bk h i n),e]
  ring

/-- Exact Petersson summand on the same live row, including zero columns. -/
theorem petersson_row (p : a.Valid) (t : a.live true i) (hm : 0 < m) (hn : 0 < n) :
    (↑(2*π^2/((a.k true i:ℝ)-1):ℝ):ℂ) * (a.bk true i m * star (a.bk true i n)) =
    (↑(4*π*Real.Gamma ((a.k true i:ℝ)-1)*√((m:ℝ)*n):ℝ):ℂ) *
      (a.dr true i m * star (a.dr true i n)) := by
  have r := p.range_ok true i t
  simp only [if_true] at r
  have hk : 1 < (a.k true i : ℝ) := by exact_mod_cast (show 1 < a.k true i by omega)
  have hg := Real.Gamma_pos_of_pos (lt_trans zero_lt_one hk)
  have id : (2*π^2/((a.k true i:ℝ)-1)) * (√(2/π))^2 *
      (√(Real.Gamma (a.k true i:ℝ)))^2 = 4*π*Real.Gamma ((a.k true i:ℝ)-1) := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hg.le, MX96.hol_constant hk]
  rw [column p t hm,column p t hn,← id,Real.sqrt_mul (by positivity)]
  simp only [factor,drWeight,if_true,star_mul',Complex.star_def,Complex.conj_ofReal,
    Complex.ofReal_mul,Complex.ofReal_pow]
  ring

def bkDot (a : Family N) (h : Bool) (J : ℝ) (i : ℕ) (b : ℕ → ℂ) :=
  ∑ n ∈ window31 J, b n * a.bk h i n

def bkMass (a : Family N) (h : Bool) (U J : ℝ) (b : ℕ → ℂ) :=
  ∑ i ∈ a.cut h U, ‖bkDot a h J i b‖^2

theorem mass_eq (p : a.Valid) (h : Bool) (hu : 1 ≤ U) (hj : 1/2 ≤ J) (b : ℕ → ℂ) :
    bkMass a h U J b = gain h * quad a h U J b := by
  unfold bkMass quad
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have t := ((p.window h U hu i).mp hi).1
  obtain ⟨j,hb⟩ := live_band p t
  have hpos := (scales hb).2.1
  have col : bkDot a h J i b =
      factor h * ((√(drWeight h (a.k h i) (a.ν h i)) : ℂ) * MX96.dot a h J i b) := by
    unfold bkDot MX96.dot
    rw [mul_sum,mul_sum]
    refine sum_congr rfl ?_
    intro n hn
    have hnr := ((window31_mem hj).mp hn).1
    have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
    rw [column p t hn']
    ring
  have f : ‖factor h‖^2 = gain h := by
    rw [factor,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact Real.sq_sqrt (gain_pos h).le
  rw [col,norm_mul,norm_mul,mul_pow,mul_pow,f,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt hpos.le]

/-- The exact identity summed over any finite part of a pure weight block. -/
theorem petersson_block (p : a.Valid) (I : Finset ℕ) (k : ℕ)
    (rows : ∀ i ∈ I, a.live true i ∧ a.k true i = k) (hm : 0 < m) (hn : 0 < n) :
    (↑(2*π^2/((k:ℝ)-1):ℝ):ℂ) * (∑ i ∈ I, a.bk true i m * star (a.bk true i n)) =
    (↑(4*π*Real.Gamma ((k:ℝ)-1)*√((m:ℝ)*n):ℝ):ℂ) *
      (∑ i ∈ I, a.dr true i m * star (a.dr true i n)) := by
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨live,eq⟩ := rows i hi
  simpa only [eq] using petersson_row p live hm hn

/-- A single constant chosen before both the level and the discrete branch. -/
def CalibratedSieve := ∀ α : ℝ, 0 < α →
    ∃ C : ℝ, ∀ N, Squarefree N → ∀ a : Family N, a.Valid → ∀ h U J, 1 ≤ U → 1/2 ≤ J →
    ∀ b : ℕ → ℝ, bkMass a h U J (fun n => b n) ≤
      gain h * (C * (U^2+J^(1+α)/(N:ℝ)) * ∑ n ∈ window31 J, (b n)^2)

theorem bk_sieve (dr : DrReal) : CalibratedSieve := by
  intro α hα
  obtain ⟨C,hC⟩ := dr α hα
  refine ⟨C, ?_⟩
  intro N sf a p h U J hu hj b
  rw [mass_eq p h hu hj]
  exact mul_le_mul_of_nonneg_left (hC N sf a p h U J hu hj b) (gain_pos h).le

theorem sieve_iff : CalibratedSieve ↔ DrReal := by
  refine ⟨?_, bk_sieve⟩
  intro bk α hα
  obtain ⟨C,hC⟩ := bk α hα
  refine ⟨C, ?_⟩
  intro N sf a p h U J hu hj b
  have e := hC N sf a p h U J hu hj b
  rw [mass_eq p h hu hj] at e
  exact le_of_mul_le_mul_left e (gain_pos h)

/-- Instantiation on the very family used in the common spectral construction. -/
theorem physical_block {s : Seeds32} (r : Ready42 s) (sf : Squarefree N)
    (I : Finset ℕ) (k : ℕ)
    (rows : ∀ i ∈ I, (physical s N).live true i ∧ (physical s N).k true i = k)
    (hm : 0 < m) (hn : 0 < n) :
    (↑(2*π^2/((k:ℝ)-1):ℝ):ℂ) *
        (∑ i ∈ I, (physical s N).bk true i m * star ((physical s N).bk true i n)) =
    (↑(4*π*Real.Gamma ((k:ℝ)-1)*√((m:ℝ)*n):ℝ):ℂ) *
        (∑ i ∈ I, (physical s N).dr true i m * star ((physical s N).dr true i n)) :=
  petersson_block (certify r sf) I k rows hm hn

open MX MX48 MX53 MX89 MX90 MXRelease Filter
open scoped Topology

/-- Same conditional endpoint in calibrated columns. No Petersson trace identity
from Drappeau is used. Slot seven is equivalent to the released slot seven. -/
theorem mx_zero_calibrated (D : DeligneStatement) (K : Satake) (t : CuspGap)
    (f : BK14) (g : BK19) (j : KI) (u : CalibratedSieve)
    (weil : Weil42) (zeta : Tail)
    (ls : Large) (w : Walfisz) (abl : MX83.Positive83) (bt : IntervalBT)
    (pv : PV) (hb : HB)
    {base b radius : ℝ} (hs : 0 < base) (hd : 0 < radius) (φ : ℝ → ℝ)
    (flat : ∀ y, |y - 1/2| ≤ radius → φ y = 1/2)
    (X : ℕ → ℕ) (shell : ∀ᶠ H in atTop, H ≤ X H ∧ X H < 2*H)
    (mask : ℕ → ℕ → ℝ) (bad : ℕ → ℕ → Prop) [∀ H, DecidablePred (bad H)]
    (bounded : ∀ H q, |mask H q| ≤ 1) :
    Tendsto (fun H => original H (X H) (moduli H (X H) b)
      (MX.coeff (mask H) (bad H)) (singular base (X H)) φ) atTop (𝓝 0) :=
  MXRelease.mx_zero (b:=b) D K t f g j (sieve_iff.mp u) weil zeta ls w abl bt pv hb
    hs hd φ flat X shell mask bad bounded

end MXPaper
#print axioms MXPaper.petersson_row
#print axioms MXPaper.mass_eq
#print axioms MXPaper.bk_sieve
#print axioms MXPaper.physical_block
#print axioms MXPaper.sieve_iff
#print axioms MXPaper.mx_zero_calibrated
