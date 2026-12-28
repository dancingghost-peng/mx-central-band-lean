import Jet54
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
open MX52 MX52A

def block (Q : ℕ) := Icc ((Q+1)/2) (5*Q)
def eInv (n : ℕ) (z : ℤ) (q : ℕ) := (𝐞 ((z:ℝ)*invK n q/n):ℂ)

/-- Fourier interpolation for a smooth interval sampled on multiples.
Only additive characters occur. -/
def Interpolation := ∀ᶠ H : ℕ in atTop, ∀ n Q : ℕ, 0 < Q → 5*Q < n → n ≤ 25*H →
  ∀ l : ℕ, 0 < l → ∀ g : ℝ → ℂ, SmoothOne g (T H) →
    ∃ c : ℕ → ℂ, (∑ j ∈ range n, ‖c j‖) ≤ T H^2 ∧
    ∀ q ∈ unitsK n, (if q ∈ block Q ∧ l ∣ q then g (q/(Q:ℝ)) else 0) =
      ∑ j ∈ range n, c j * (𝐞 ((j:ℝ)*q/n):ℂ)

def Stage (H n Q : ℕ) := ∀ l : ℕ, 0 < l → ∀ g : ℝ → ℂ, SmoothOne g (T H) →
    ∃ c : ℕ → ℂ, (∑ j ∈ range n, ‖c j‖) ≤ T H^2 ∧
    ∀ q ∈ unitsK n, (if q ∈ block Q ∧ l ∣ q then g (q/(Q:ℝ)) else 0) =
      ∑ j ∈ range n, c j * (𝐞 ((j:ℝ)*q/n):ℂ)

variable {n Q l : ℕ} {z : ℤ}
theorem complete (w : Spec.Weil42) (st : Stage H n Q) (hn : 5*Q < n) (hz : n.Coprime z.natAbs)
    (ht : tau n ≤ T H) (hl : 0 < l) {g : ℝ → ℂ} (hg : SmoothOne g (T H)) :
    ‖∑ q ∈ block Q, if q.Coprime n ∧ l ∣ q then g (q/(Q:ℝ))*eInv n z q else 0‖ ≤
      T H^3*√n := by
  obtain ⟨c,hc,he⟩ := st l hl g hg
  have hh : (∑ q ∈ block Q, if q.Coprime n ∧ l ∣ q then g (q/(Q:ℝ))*eInv n z q else 0) =
      ∑ q ∈ unitsK n, (if q ∈ block Q ∧ l ∣ q then g (q/(Q:ℝ)) else 0) * eInv n z q := by
    simp only [ite_mul,zero_mul,←sum_filter]
    have hs : ((block Q).filter fun q => q.Coprime n ∧ l ∣ q) =
        ((unitsK n).filter fun q => q ∈ block Q ∧ l ∣ q) := by
      ext q
      simp only [unitsK,block,mem_filter,mem_range,mem_Icc]
      exact ⟨fun h => ⟨⟨by omega,h.2.1⟩,h.1,h.2.2⟩, fun h => ⟨h.2.1,h.1.2,h.2.2⟩⟩
    rw [hs]
  rw [hh]
  have hx : (∑ q ∈ unitsK n, (if q ∈ block Q ∧ l ∣ q then g (q/(Q:ℝ)) else 0) * eInv n z q) =
      ∑ j ∈ range n, c j * signedKl j z n := by
    simp only [signedKl,mul_sum]
    rw [sum_comm (s:=range n)]
    apply sum_congr rfl
    intro q hq
    rw [he q hq,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_assoc,eInv,← Circle.coe_mul,← AddChar.map_add_eq_mul,←add_div,Int.cast_natCast]
  rw [hx]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=(∑ j ∈ range n, ‖c j‖)*(T H*√n))
  · rw [sum_mul]
    apply sum_le_sum
    intro j _
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := MX51.signed_weil w (by omega : 0 < n) (j:ℤ) z
    rw [hz.gcd_eq_one,Nat.cast_one,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right ht (by positivity))
  exact (mul_le_mul_of_nonneg_right hc (by unfold T;positivity)).trans (by rw [←mul_assoc,←pow_succ])

end MX54
