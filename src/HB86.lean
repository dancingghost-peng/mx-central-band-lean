import Short86
open Finset Filter
noncomputable section
namespace MX86
open MX MX79 Real
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

def classes (q : ℕ) := (range q).filter (fun a => q.Coprime a)

theorem class_mem {q : ℕ} (hq : 0 < q) (n : ℕ) :
    n % q ∈ classes q ↔ n.Coprime q := by
  rw [classes,mem_filter,mem_range,and_iff_right (Nat.mod_lt n hq)]
  unfold Nat.Coprime
  rw [Nat.gcd_comm q (n%q),←Nat.gcd_rec q n,Nat.gcd_comm q n]

def hit (q a n : ℕ) : ℝ := if n%q=a then 1 else 0
def raw (f : ℕ → ℝ) (t q a : ℕ) := ∑ n ∈ Icc 1 t, f n * hit q a n
def centered (f : ℕ → ℝ) (t q X : ℕ) := ∑ n ∈ Icc 1 t, f n * residue X q n

theorem centered_identity {q : ℕ} (hq : 0 < q) (f : ℕ → ℝ) (t X : ℕ) :
    centered f t q X * (q.totient:ℝ) =
    ∑ a ∈ classes q, (raw f t q (X%q) - raw f t q a) := by
  have hp : (q.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  unfold centered raw
  simp only [←sum_sub_distrib]
  rw [sum_mul,sum_comm (s:=classes q)]
  refine sum_congr rfl fun n _ => ?_
  have hs : ∑ a ∈ classes q, hit q a n = if n.Coprime q then (1:ℝ) else 0 := by
    simp only [hit,sum_ite_eq,class_mem hq]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,hs]
  change _ = (q.totient:ℝ)*(f n * hit q (X%q) n) - _
  rw [residue,hit]
  by_cases he : n.Coprime q
  · rw [if_pos he,if_pos he]
    field_simp
  · rw [if_neg he,if_neg he]
    ring

/-- Conversion from the unit-class common main term to the exact mean.
    The envelope may depend on q, and the main term may depend on t and q. -/
theorem recenter {q X : ℕ} (hq : 0 < q) (hx : X.Coprime q)
    (f : ℕ → ℝ) (t : ℕ) (m E : ℝ)
    (h : ∀ a ∈ classes q, |raw f t q a - m| ≤ E) :
    |centered f t q X| ≤ 2*E := by
  have hp : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [←abs_of_pos hp,←abs_mul,centered_identity hq,abs_of_pos hp]
  apply (abs_sum_le_sum_abs ..).trans
  have hX := h _ ((class_mem hq X).mpr hx)
  calc
    _ ≤ ∑ _a ∈ classes q, (2*E) := by
      apply sum_le_sum
      intro a ha
      exact (abs_sub_le _ m _).trans (by rw [abs_sub_comm m]; linarith [h a ha])
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      rfl

theorem two_ends (f : ℕ → ℝ) (Q : Finset ℕ) (X : ℕ → ℕ) (t l : ℕ)
    (m : ℕ → ℕ → ℝ) (E : ℕ → ℝ)
    (hq : ∀ q ∈ Q, 0 < q ∧ (X q).Coprime q)
    (h : ∀ q ∈ Q, ∀ u ∈ ({l,t} : Finset ℕ), ∀ a ∈ classes q, |raw f u q a - m q u| ≤ E q) :
    (∑ q ∈ Q, |centered f t q (X q) - centered f l q (X q)|) ≤ 4 * ∑ q ∈ Q, E q := by
  rw [mul_sum]
  apply sum_le_sum
  intro q hq'
  obtain ⟨hp,hx⟩ := hq q hq'
  have ha := recenter hp hx f t _ _ (h q hq' t (by simp))
  have hb := recenter hp hx f l _ _ (h q hq' l (by simp))
  exact (abs_sub _ _).trans (by linarith)

theorem exponents86 :
    (40/51:ℚ) + 7/34 = 101/102 ∧
    (101/102:ℚ) + 3/100*(1-40/51) = 299/300 ∧
    (101/102:ℚ) + 1/100*(1-40/51) = 1687/1700 ∧
    (97/100:ℚ)*(11/21) > 1/2 ∧
    (2:ℚ)*(375/10000)-13/100 = -55/1000 ∧
    (-1/4:ℚ)+5/2*(375/10000)+9/100 = -53/800 ∧
    (-1:ℚ)+7/32+6*(13/100) = -1/800 := by norm_num
/-- Arbitrary families of short-prime boxes. Here f is already divided by L^40.
    The cardinal bound and coefficient conditions are finite, with no distribution input. -/
theorem boxes86 (B : ℝ) (sw : SW) (hp : MX83.Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t : ℕ} {Q I : Finset ℕ} {N b : ℕ → ℕ} {f : ℕ → ℕ → ℝ},
      H ≤ X → X < 2*H → Q ⊆ MX48.moduli H X B → t ≤ H/2 →
      (I.card:ℝ) ≤ logScale H^(73:ℝ) →
      (∀ i ∈ I, MX77.y0 H < N i ∧ N i ≤ b i ∧ b i ≤ 2*N i ∧
        (b i:ℝ) ≤ MX48.cut H ∧ MX78.CoeffWindow H X t (f i) (PrimeBand (N i) (b i))) →
      (∑ q ∈ Q, |∑ i ∈ I, logScale H^(40:ℝ) *
        MX79.inner X t q (PrimeBand (N i) (b i)) (f i)|) ≤ H/logScale H^(34:ℝ) := by
  filter_upwards [short86 B sw hp,MX53.room53] with H h env
  intro X t Q I N b f hx hu hs ht hI ha
  have he := env.pos
  apply (sum_le_sum fun q (_ : q ∈ Q) => abs_sum_le_sum_abs _ _).trans
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ I, logScale H^(40:ℝ) * (H/logScale H^(147:ℝ)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := ha i hi
      have hpos : 0 < logScale H^(40:ℝ) := by positivity
      simp only [abs_mul,abs_of_pos hpos,←mul_sum]
      exact mul_le_mul_of_nonneg_left (h hx hu hs ht h₀ h₁ h₂ h₃ h₄) hpos.le
    _ ≤ logScale H^(73:ℝ) * (logScale H^(40:ℝ) * (H/logScale H^(147:ℝ))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hI (by positivity)
    _ = _ := by
      rw [show (147:ℝ)=73+40+34 by norm_num,Real.rpow_add he,Real.rpow_add he]
      field_simp

end MX86
#print axioms MX86.two_ends
#print axioms MX86.exponents86
#print axioms MX86.boxes86
