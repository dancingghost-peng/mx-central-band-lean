import Decay
import Trace
open Finset MeasureTheory
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- The single joint height equals max(1,x,|s|,|t|)/x. Here R=Y√(dd'). -/
structure Scale where
  Y : ℝ
  R : ℝ
  r : ℕ
  hy : 0 < Y
  hR : 0 < R
  hr : 0 < r

namespace Scale
variable (b : Scale)
def freq (c : ℕ) (u : ℤ) := b.Y * u / (b.r * (c:ℝ))
def height (c : ℕ) (l : Point) :=
  max 1 (max ((c:ℝ)/b.R) (max (b.Y*|l.u|/(b.r*b.R)) (b.Y*|l.v|/(b.r*b.R))))

theorem height_eq (l : Point) {c : ℕ} (hc : 0 < c) :
    b.height c l * (b.R / c) =
    max (max 1 (b.R / c)) (max |b.freq c l.u| |b.freq c l.v|) := by
  have hR := b.hR
  have hr := b.hr
  have hy := b.hy
  have h : 0 ≤ b.R / (c:ℝ) := by positivity
  have eq (u : ℤ) : b.Y*|u|/(b.r*b.R)*(b.R/c) = |b.freq c u| := by
    rw [freq,abs_div,abs_mul,abs_of_pos hy,abs_of_pos (by positivity : 0 < (b.r:ℝ)*c)]
    push_cast
    field_simp
  unfold height
  simp only [max_mul_of_nonneg _ _ h,one_mul,eq]
  rw [show (c:ℝ)/b.R*(b.R/c) = 1 by field_simp,← max_assoc,max_comm (b.R / (c:ℝ)) 1]

def bin (c : ℕ) (l : Point) : ℕ :=
  Classical.choose (exists_nat_pow_near (le_max_left (1:ℝ)
    (max ((c:ℝ)/b.R) (max (b.Y*|l.u|/(b.r*b.R)) (b.Y*|l.v|/(b.r*b.R)))))
    (by norm_num : (1:ℝ) < 2))

theorem bounds (c : ℕ) (l : Point) :
    (2:ℝ)^b.bin c l ≤ b.height c l ∧ b.height c l < 2 * (2:ℝ)^b.bin c l := by
  have h := Classical.choose_spec (exists_nat_pow_near (show 1 ≤ b.height c l from le_max_left _ _)
    (by norm_num : (1:ℝ) < 2))
  rw [pow_succ,mul_comm _ (2:ℝ)] at h
  exact h

def radius (j : ℕ) := 2 * (2:ℝ)^j * b.r * b.R / b.Y

theorem limits {c j : ℕ} {l : Point} (h : b.bin c l = j) :
    (c:ℝ) < 2 * 2^j * b.R ∧ |l.u| ≤ ⌊b.radius j⌋ ∧ |l.v| ≤ ⌊b.radius j⌋ := by
  have hw := (b.bounds c l).2
  rw [h] at hw
  simp only [height,max_lt_iff] at hw
  have hR := b.hR
  have hr := b.hr
  refine ⟨(div_lt_iff₀ hR).mp hw.2.1,?_,?_⟩
  · apply Int.le_floor.mpr
    rw [radius, le_div_iff₀ b.hy]
    linarith [(div_lt_iff₀ (by positivity : 0 < (b.r:ℝ)*b.R)).mp hw.2.2.1]
  · apply Int.le_floor.mpr
    rw [radius, le_div_iff₀ b.hy]
    linarith [(div_lt_iff₀ (by positivity : 0 < (b.r:ℝ)*b.R)).mp hw.2.2.2]

def term (K : ℝ → ℂ) (p q : Test) (c : ℕ) (l : Point) : ℂ :=
  ((b.Y^2/(c:ℝ):ℝ):ℂ) * coeffI K p q (b.R/c) (b.freq c l.u) (b.freq c l.v)

def limit (A : ℝ) (j : ℕ) := A*b.Y^2 / (b.R * ((2:ℝ)^j)^8)

theorem entry {K : ℝ → ℂ} {C : ℝ} (h : BK K C) (p q : Test)
    {c j : ℕ} (hc : 0 < c) {l : Point} (hb : b.bin c l = j) :
    ‖b.term K p q c l‖ ≤ b.limit (testCost p q C) j := by
  have hR := b.hR
  have hy := b.hy
  have hx : 0 < b.R / (c:ℝ) := by positivity
  have hv := h.weighted p q hx (b.freq c l.u) (b.freq c l.v)
  rw [← b.height_eq l hc] at hv
  have hh := (b.bounds c l).1
  rw [hb] at hh
  have hw := (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hh hx.le) 8)
      (norm_nonneg _)).trans hv
  rw [term,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < b.Y^2/(c:ℝ))]
  unfold limit
  rw [mul_pow,div_pow,div_pow] at hw
  field_simp at hw ⊢
  nlinarith only [hw]
end Scale

def tauMax (N : ℕ) := 1 + (range (N^4+1)).sup (fun n => n.divisors.card)

theorem tau_shell {N S : ℕ} (hS : 1 ≤ S) {m : ℤ}
    (hm : m.natAbs ≤ (S*N)^2) : m.natAbs.divisors.card ≤ tauMax N * S^4 := by
  by_cases h : S ≤ N
  · have ha : m.natAbs ≤ N^4 := hm.trans
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_right N h) 2).trans (by ring_nf; exact le_rfl))
    have h1 := Finset.le_sup (f:=fun n : ℕ => n.divisors.card)
      (mem_range.mpr (Nat.lt_succ_of_le ha))
    apply le_trans _ (Nat.le_mul_of_pos_right (tauMax N) (by positivity : 0 < S^4))
    exact h1.trans (Nat.le_add_left _ _)
  · apply (Nat.card_divisors_le_self _).trans
    apply hm.trans
    calc
      _ ≤ (S*S)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega : N ≤ S)) _
      _ = S^4 := by ring
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by unfold tauMax; omega)
end MX18
