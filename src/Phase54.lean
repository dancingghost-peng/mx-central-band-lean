import Harmonic54
open Finset Filter
noncomputable section
namespace MX54
open MX MX18 MX19 MX19.Estimate MX48 MX49 MX50 MX53
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 12000
open Real
variable {H W X i d v Z : ℕ} {hw : 0 < W} {κ : Key}
open MX19.Estimate.Spec MX52 MX52A

variable {q n : ℕ}
theorem turn_one (hq : 1 < q) (hn : q < n) (hc : n.Coprime q) (X : ℕ) (h : ℤ) :
    (𝐞 ((h:ℝ)*root X q (n%q)/q):ℂ) =
    char25 ((h:ℝ)*X/q/n) * eInv n (-h*X) q := by
  have hu : n%q ∈ units q := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
    (cpp ..).mpr hc⟩
  have hz : q ∈ unitsK n := mem_filter.mpr ⟨mem_range.mpr hn,hc.symm⟩
  obtain ⟨t,ht⟩ := one_phase (X:=X) (r:=0) h (by omega : (q:ℤ) ≠ 0) (by omega : (n:ℤ) ≠ 0)
    (by simp : (n:ℤ) = (n:ℤ) + 0*q) (actual_root hq hu) (unit_ab hz)
  push_cast at ht
  rw [ht,character_period,char25,eInv,←Circle.coe_mul,←AddChar.map_add_eq_mul]
  congr 2
  unfold invK
  push_cast
  ring

def test1 (s t : MX48.Scale) (n X : ℕ) (h : ℤ) :=
  kernel ((t.n:ℝ)*h/s.n) (h*X/(s.n:ℝ)/n)
def row (s t : MX48.Scale) (m n X : ℕ) (h : ℤ) (q : ℕ) :=
  if n.Coprime q ∧ m.Coprime q then (s.val q:ℂ) *
    freqTerm t.test q (root X q (n%q)) h * (1/(q.totient:ℂ)) else 0

theorem row_identity (s t : MX48.Scale) (hs : 4 ≤ s.n) (hq : 1 < q) (hn : q < n)
    (m X : ℕ) (h : ℤ) :
    row s t m n X h q =
      (t.n:ℂ)/s.n^2 * (if n.Coprime q ∧ m.Coprime q then (q:ℂ)/q.totient*
      (test1 s t n X h (q/(s.n:ℝ))*eInv n (-h*X) q) else 0) := by
  have hp : 0 < q := by omega
  have hs' := s.pos
  unfold row
  split
  · rename_i hcp
    have ht : 1 ≤ (q:ℝ) := by exact_mod_cast hp
    rw [freqTerm, turn_one hq hn hcp.1,← mul_assoc]
    have he : (s.val q:ℂ)*(((q:ℝ):ℂ)⁻¹*𝓕 t.test.f (h/(q:ℝ))) = fQ s t h q := by
      rw [fQ,inv_exact ht,Complex.ofReal_inv,div_eq_mul_inv];rfl
    rw [he,amp_scale s t hs,test1,kernel,skin]
    by_cases hy : s.bump q = 0
    · simp [densityQ,← scale_bump,hy]
    have hl := (q_scale s hs q hy).symm.trans (inv_exact ht)
    have hv : ρ (q/(s.n:ℝ)) = (q:ℝ)⁻¹*s.n := (div_eq_iff (by positivity)).mp hl
    rw [hv,show (h:ℝ)*X/s.n/n*((q:ℝ)⁻¹*s.n) = h*X/q/n by field_simp]
    push_cast
    have := Nat.totient_pos.mpr hp
    field_simp
    rw [mul_div_mul_right _ _ (by exact_mod_cast hp.ne' : (q:ℂ) ≠ 0)]
  rw [mul_zero]

end MX54
