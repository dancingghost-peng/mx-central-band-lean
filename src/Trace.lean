import Level
import Mathlib.RingTheory.Coprime.Lemmas
open Finset
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Input *before* counting the transformed lattice points. The field geom
bounds a single geometric block, indexed by level multiples. The variables
I can be absolute values of complex integrals with their Y²/c factors. -/
structure Block (P r d e : ℕ) (a : ℤ) (Y Z : ℝ) where
  M : ℕ
  C : Finset ℕ
  pos : 0 < M
  region : ∀ c ∈ C, M ≤ c ∧ c ≤ 2*M ∧ P ∣ c
  pts : ℕ → Finset Point
  T : ℕ → ℤ
  cap : ℕ
  G : ℝ
  hG : 0 ≤ G
  K : ℕ → ℝ
  I : ℕ → Point → ℝ
  lattice : ∀ c ∈ C, ∀ p ∈ pts c, Lift r c d e a p ∧ |p.u| ≤ T c ∧ |p.v| ≤ T c
  divs : ∀ c ∈ C, ∀ m : ℤ, m ≠ 0 → |m| ≤ T c ^ 2 → m.natAbs.divisors.card ≤ cap
  major : ∀ c ∈ C, 0 ≤ K c ∧ K c * c ≤ G * Y^2 ∧
      K c * (T c:ℝ)^2 ≤ G * (r:ℝ)^2 * Z * Y ∧ ∀ p ∈ pts c, I c p ≤ K c

variable {P r d e : ℕ} {a : ℤ} {Y Z : ℝ}

def Block.geom (B : Block P r d e a Y Z) := ∑ c ∈ B.C, ∑ p ∈ B.pts c, B.I c p

def Block.cost (B : Block P r d e a Y Z) : ℝ :=
  4 * B.cap * B.G * d.divisors.card

theorem block_bound (B : Block P r d e a Y Z) (hP : 1 < P) (hr : 0 < r)
    (hd : 0 < d) (h1 : P.Coprime r) (h2 : P.Coprime d) (h3 : P.Coprime e)
    (hy : 0 ≤ Y) (hz : 0 ≤ Z) :
    B.geom ≤ B.cost / P * (Y^2 + 2*r*Z*Y) := by
  let W := Y^2 + 2*r*Z*Y
  have hW : 0 ≤ W := by unfold W; positivity
  have h := dyadic_weight B.pos (by omega : 0 < P) hd h2 B.region
  calc
    B.geom ≤ ∑ c ∈ B.C, (↑(c.gcd d) / (c:ℝ)) * (2 * B.cap * B.G * W) := by
      apply sum_le_sum
      intro c hc
      have hcm := B.region c hc
      have hc' : 0 < c := B.pos.trans_le hcm.1
      obtain ⟨hK,hK1,hK2,hI⟩ := B.major c hc
      have h4 := packet (r:=(r:ℤ)) (c:=(c:ℤ)) (P:=(P:ℤ)) (a:=a)
        (d:=(d:ℤ)) (e:=(e:ℤ)) (D:=B.cap) (T:=B.T c) (G:=B.G) (Z:=Z) (Y:=Y)
        (by exact_mod_cast hP) (by exact_mod_cast hcm.2.2) h1.isCoprime
        h2.isCoprime h3.isCoprime (by exact_mod_cast hr) (by exact_mod_cast hc')
        (B.lattice c hc) (B.divs c hc) hK (by simpa using hK1)
        (by simpa using hK2) (B.I c) hI
      refine h4.trans (le_of_eq ?_)
      unfold W
      simp only [Int.gcd, Int.natAbs_natCast, Int.cast_natCast]
      ring
    _ ≤ _ := by
      rw [← sum_mul]
      have hG := B.hG
      refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2 * B.cap * B.G * W)).trans ?_
      unfold Block.cost W
      exact le_of_eq (by ring)

/-- Finite truncated product trace. The assumptions concern diagonal mass,
the unfolded trace majorization and scalar cutoff costs. No product moment
or bound for the number of Poisson points is assumed. -/
theorem product_trace {ι : Type} (S : Finset ℕ) (J : Finset ι)
    (B : ∀ d e : ℕ, ι → Block P r d e a Y Z)
    (hP : 1 < P) (hr : 0 < r) (h1 : P.Coprime r)
    (hs : ∀ d ∈ S, 0 < d ∧ P.Coprime d) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    {energy diag C : ℝ}
    (htrace : energy ≤ diag + ∑ d ∈ S, ∑ e ∈ S, ∑ i ∈ J, (B d e i).geom)
    (hd : diag ≤ C*S.card*Y)
    (hc : ∀ d ∈ S, ∀ e ∈ S, ∑ i ∈ J, (B d e i).cost ≤ C) :
    energy ≤ C * (S.card*Y + (S.card:ℝ)^2 / P * (Y^2+2*r*Z*Y)) := by
  refine trace_total S J (fun d e i => (B d e i).geom)
    (fun d e i => (B d e i).cost / P) htrace hd ?_ ?_ (by positivity)
  · exact fun d h e h' i _ => block_bound _ hP hr (hs d h).1 h1
      (hs d h).2 (hs e h').2 hy hz
  · intro d h e h'
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_le_mul_of_nonneg_right (hc d h e h') (by positivity)

/-- Cauchy in the amplified spectral index. The second factor retains the
product of the two short sums, not their separate second moments. -/
theorem spectral_pair {ι : Type} (S : Finset ι) (w A D F : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) {single joint : ℝ}
    (h1 : ∑ i ∈ S, w i * (A i)^2 ≤ single)
    (h2 : ∑ i ∈ S, w i * (D i * F i)^2 ≤ joint) :
    (∑ i ∈ S, w i * |A i| * |D i| * |F i|)^2 ≤ single * joint := by
  have hp (f : ι → ℝ) :
      ∑ i ∈ S, (Real.sqrt (w i) * |f i|)^2 = ∑ i ∈ S, w i * (f i)^2 := by
    apply sum_congr rfl
    intro i hi
    rw [mul_pow,Real.sq_sqrt (hw i hi),sq_abs]
  have h := sum_mul_sq_le_sq_mul_sq S
    (fun i => Real.sqrt (w i) * |A i|) (fun i => Real.sqrt (w i) * |D i * F i|)
  rw [hp A,hp (fun i => D i * F i)] at h
  have hl : 0 ≤ ∑ i ∈ S, w i * (A i)^2 :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  refine (le_of_eq ?_).trans (h.trans (mul_le_mul h1 h2
    (sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) (hl.trans h1)))
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [abs_mul]
  linear_combination -(|A i| * |D i| * |F i|) * Real.sq_sqrt (hw i hi)

/-- Main-scale Fourier estimates suffice for the two inequalities in Block.
S represents the enlargement of a frequency shell; W represents its decay. -/
theorem small_scale {K T C Y Z S W r : ℝ}
    (hk : 0 ≤ K) (hc : 0 < C) (hy : 0 < Y) (_hz : 0 < Z)
    (hw : 0 ≤ W) (hs : 1 ≤ S) (he : Z*Y ≤ C)
    (bound : K*C^2 ≤ W*Y^2*(Z*Y)) (freq : T^2*Y^2 ≤ S^2*r^2*C^2) :
    K*C ≤ (S^2*W)*Y^2 ∧ K*T^2 ≤ (S^2*W)*r^2*Z*Y := by
  have h1 : 1 ≤ S^2 := by nlinarith
  constructor
  · apply le_of_mul_le_mul_right _ hc
    calc
      _ = K*C^2 := by ring
      _ ≤ W*Y^2*(Z*Y) := bound
      _ ≤ W*Y^2*C := mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ W*Y^2*C)]
  · apply le_of_mul_le_mul_right _ (pow_pos hy 2)
    calc
      _ = K*(T^2*Y^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left freq hk
      _ = (S^2*r^2)*(K*C^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ S^2*r^2)
      _ = _ := by ring

theorem large_scale {K T C Y Z S W r : ℝ}
    (hk : 0 ≤ K) (_hc : 0 < C) (hy : 0 < Y) (hz : 0 < Z)
    (hw : 0 ≤ W) (hs : 1 ≤ S) (he : C ≤ Z*Y)
    (bound : K*Z ≤ W*Y) (freq : T^2 ≤ S^2*r^2*Z^2) :
    K*C ≤ (S^2*W)*Y^2 ∧ K*T^2 ≤ (S^2*W)*r^2*Z*Y := by
  have h1 : 1 ≤ S^2 := by nlinarith
  constructor
  · calc
      _ ≤ _ := mul_le_mul_of_nonneg_left he hk
      _ = K*Z*Y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right bound hy.le
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ W*Y^2)]
  · calc
      _ ≤ _ := mul_le_mul_of_nonneg_left freq hk
      _ = (S^2*r^2*Z)*(K*Z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ S^2*r^2*Z)
      _ = _ := by ring
end MX18
