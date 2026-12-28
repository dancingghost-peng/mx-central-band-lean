import ShortPair
import Realification
open Finset MeasureTheory
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000


def coeffRow (v w : ℕ → ℂ) (u : Row) := v u.1 * w u.2

theorem off_eq (M : ℕ → ℕ → ℝ) (D S : Finset ℕ) (v w : ℕ → ℂ) :
    (∑ i ∈ D ×ˢ S, ∑ j ∈ D ×ˢ S,
      (coeffRow v w i * star (coeffRow v w j)) * (M (index i) (index j):ℂ)) =
    ∑ d ∈ D, ∑ e ∈ D, (v d * star (v e)) * shortPair M S w d e := by
  simp only [sum_product,coeffRow,index,shortPair,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro k _
  rw [star_mul]; ring

theorem complex_off (M : ℕ → ℕ → ℝ) (D S : Finset ℕ) (v w : ℕ → ℂ)
    (hv : ∀ d ∈ D, ‖v d‖ ≤ 1) {A : ℝ}
    (bound : ∀ d ∈ D, ∀ e ∈ D, ‖shortPair M S w d e‖ ≤ A) :
    (∑ i ∈ D ×ˢ S, ∑ j ∈ D ×ˢ S,
      (coeffRow v w i * star (coeffRow v w j)) * (M (index i) (index j):ℂ)).re ≤
      (D.card:ℝ)^2*A := by
  rw [off_eq]
  apply (Complex.re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _d ∈ D, ∑ _e ∈ D, A := by
      apply sum_le_sum
      intro d hd
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro e he
      rw [norm_mul,norm_mul,norm_star]
      have hde := mul_le_mul (hv d hd) (hv e he) (norm_nonneg _) zero_le_one
      rw [one_mul] at hde
      exact (mul_le_of_le_one_left (norm_nonneg _) hde).trans (bound d hd e he)
    _ = _ := by simp [sq,mul_assoc]

/-- Geometric data only. Neither a local Fourier bound nor any bound on
a complete or truncated geometric side occurs among the fields. -/
structure Band (level P r : ℕ) (Y Z : ℝ) (D S : Finset ℕ)
    (p q : Test) (K : ℝ → ℂ) (a : ℤ) where
  b : ℕ → ℕ → Scale
  N : ℕ
  L : ℕ
  U : ℕ
  W : ℕ
  positive : 0 < Y ∧ 0 < Z
  hp : P ∣ level
  hd : ∀ d ∈ D, 0 < d ∧ d.divisors.card ≤ U
  hs : ∀ l ∈ S, 0 < l
  hq : ∀ x, q.read x = star (p.read x)
  cap : ∀ d ∈ D, ∀ l ∈ S, (d*l).divisors.card ≤ W
  ranges : ∀ d ∈ D, ∀ e ∈ D, RangeData (b d e) P d e N L
  same : ∀ d ∈ D, ∀ e ∈ D, (b d e).Y = Y ∧ (b d e).r = r ∧
    scaleMatches (b d e) d e ∧ (b d e).R ≤ 2*Y*Z
  reg : ∀ d ∈ D, ∀ e ∈ D, Regular level K p q (b d e) d e a S

variable {P r level : ℕ} {Y Z C : ℝ} {D S : Finset ℕ} {p q : Test} {K : ℝ → ℂ} {a : ℤ}
  {I : Finset ℕ} {w : ℕ → ℝ} {eig : ℕ → ℕ → ℝ} {B : ℝ} {M : ℕ → ℕ → ℝ}

def Band.loss (F : Band level P r Y Z D S p q K a) (C : ℝ) :=
  32*((F.L:ℝ)+1)*F.U*(tauMax F.N)*testCost p q C

theorem Band.uniform (F : Band level P r Y Z D S p q K a)
    (bk : BK K C) (h : KloostermanEntries level K M)
    (d : ℕ) (hd : d ∈ D) (e : ℕ) (he : e ∈ D) :
    ‖shortPair M S (axisWeight p Y r a) d e‖ ≤
      F.loss C / P * (Y^2 + 4*r*Z*Y) := by
  obtain ⟨hy,hr,hs,hR⟩ := F.same d hd e he
  have hv := short_bound h bk F.hp (F.ranges d hd e he) (F.hd e he).1 F.hs F.hq hs (F.reg d hd e he)
  rw [hy,hr] at hv
  apply hv.trans
  unfold Lattice.rate Scale.fee
  rw [hy,hr]
  have ht := cost_pos p q C
  have hpos := (F.b d e).hR
  have hcard : (d.divisors.card:ℝ) ≤ F.U := by exact_mod_cast (F.hd d hd).2
  have hy' := F.positive.1
  have hz := F.positive.2
  calc
    _ ≤ 2 * (((F.L:ℝ)+1) * (2*(F.U:ℝ)/P) *
        (8*tauMax F.N*testCost p q C*(Y^2+2*r*(2*Y*Z)))) := by gcongr
    _ = _ := by unfold Band.loss; ring

def moment (I D S : Finset ℕ) (w : ℕ → ℝ) (eig : ℕ → ℕ → ℝ)
    (v : ℕ → ℂ) (p : Test) (Y : ℝ) (r : ℕ) (a : ℤ) : ℝ :=
  ∑ i ∈ I, w i * ‖∑ d ∈ D, ∑ l ∈ S, (v d * axisWeight p Y r a l) * (eig i (d*l):ℂ)‖^2

/-- Manuscript 18 (3), with explicit finite costs. Only pointwise trace
data, the raw one-variable Mellin input, support, smoothness and
arithmetic size parameters are supplied. -/
theorem moment_bound (F : Band level P r Y Z D S p q K a)
    (bk : BK K C) (h : KloostermanEntries level K M)
    (tr : TraceIdentity I w eig B M) (hB : 0 ≤ B)
    (v : ℕ → ℂ) (hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    {V : ℝ} (hV : ∀ l ∈ S, ‖p.read (l/Y)‖ ≤ V) :
    moment I D S w eig v p Y r a ≤
    B * (F.W * ((D.card:ℝ)*S.card*V^2)) +
    (D.card:ℝ)^2 * (F.loss C / P * (Y^2 + 4*r*Z*Y)) := by
  let u := axisWeight p Y r a
  have cap (x : Row) (hx : x ∈ D ×ˢ S) : index x ≠ 0 ∧ (index x).divisors.card ≤ F.W := by
    obtain ⟨hd,hl⟩ := mem_product.mp hx
    exact ⟨(Nat.mul_pos (F.hd _ hd).1 (F.hs _ hl)).ne', F.cap _ hd _ hl⟩
  have ht := tr.complex_rows hB (coeffRow v u) cap
  have he : moment I D S w eig v p Y r a =
      ∑ i ∈ I, w i * ‖∑ x ∈ D ×ˢ S, coeffRow v u x * (eig i (index x):ℂ)‖^2 := by
    simp only [moment,u,sum_product,coeffRow,index]
  rw [he]
  apply ht.trans
  apply add_le_add _ (complex_off M D S v u hv (F.uniform bk h))
  apply mul_le_mul_of_nonneg_left _ hB
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ _x ∈ D ×ˢ S, V^2 := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hd,hl⟩ := mem_product.mp hx
      apply pow_le_pow_left₀ (norm_nonneg _)
      simp only [coeffRow,u,axisWeight,Test.sample,norm_mul,Circle.norm_coe,one_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hv _ hd)).trans (hV _ hl)
    _ = _ := by simp
end MX18
