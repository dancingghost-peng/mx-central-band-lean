import SmoothTile
import Moment
open Finset
open scoped ContDiff
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- Data of the physical short sum. All frequency and modulus
parameters in Band are constructed below. -/
structure Box (level P r : ℕ) (Y Z : ℝ) (D S : Finset ℕ) (p : Test) where
  N : ℕ
  L : ℕ
  U : ℕ
  W : ℕ
  pos : 0 < Y ∧ 0 < Z ∧ 0 < r
  dvd : P ∣ level
  large : 1 < P
  cr : P.Coprime r
  hd : ∀ d ∈ D, 0 < d ∧ (d:ℝ) ≤ 2*Z ∧ P.Coprime d ∧ d.divisors.card ≤ U
  hs : ∀ l ∈ S, 0 < l
  supp : ∀ i : ℤ, i ∉ intSet S → p.read (i/Y) = 0
  cap : ∀ d ∈ D, ∀ l ∈ S, (d*l).divisors.card ≤ W
  hN : 4*(r:ℝ)*Z ≤ N
  hL : 4*Y*Z ≤ 2^L

def Test.dual (p : Test) : Test where
  f u := star (p.f u)
  sm := Complex.conjCLE.contDiff.comp p.sm
  cp := by
    obtain ⟨s,hc,hs⟩ := exists_compact_iff_hasCompactSupport.mpr p.cp
    exact exists_compact_iff_hasCompactSupport.mp ⟨s,hc,fun x hx => by simp [hs x hx]⟩

theorem Test.dual_read (p : Test) (x : ℝ) : p.dual.read x = star (p.read x) := by
  simp only [Test.read,Test.dual]
  split <;> simp

namespace Box
variable {level P r : ℕ} {Y Z : ℝ} {D S : Finset ℕ} {p : Test} (b : Box level P r Y Z D S p)

def scale (d e : ℕ) : Scale where
  Y := Y
  R := Y * Real.sqrt ((max d 1:ℕ) * (max e 1:ℕ) : ℝ)
  r := r
  hy := b.pos.1
  hr := b.pos.2.2
  hR := by
    have := b.pos.1
    positivity

theorem ratio (d : ℕ) (hd : d ∈ D) (e : ℕ) (he : e ∈ D) :
    (b.scale d e).R = Y * Real.sqrt ((d:ℝ)*e) := by
  dsimp only [scale]
  rw [max_eq_left (show 1 ≤ d from (b.hd d hd).1),max_eq_left (show 1 ≤ e from (b.hd e he).1)]

theorem matched (d : ℕ) (hd : d ∈ D) (e : ℕ) (he : e ∈ D) :
    scaleMatches (b.scale d e) d e := by
  have hy := b.pos.1
  have hh := (b.hd d hd).1
  have hk := (b.hd e he).1
  rw [scaleMatches,b.ratio d hd e he,Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity),Real.log_mul (by positivity) (by positivity)]
  change _ = 2*Real.log Y + Real.log d + Real.log e
  ring

theorem length (d : ℕ) (hd : d ∈ D) (e : ℕ) (he : e ∈ D) :
    (b.scale d e).R ≤ 2*Y*Z := by
  have hy := b.pos.1
  have hz := b.pos.2.1
  rw [b.ratio d hd e he,show 2*Y*Z=Y*(2*Z) by ring]
  exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff.mpr
    ⟨by positivity, by
      rw [sq]
      exact mul_le_mul (b.hd d hd).2.1 (b.hd e he).2.1 (by positivity) (by positivity)⟩)) hy.le

def band {K : ℝ → ℂ} (hk : ContDiff ℝ ∞ K) (a : ℤ) : Band level P r Y Z D S p p.dual K a where
  b := b.scale
  N := b.N
  L := b.L
  U := b.U
  W := b.W
  positive := ⟨b.pos.1,b.pos.2.1⟩
  hp := b.dvd
  hd d hd := ⟨(b.hd d hd).1,(b.hd d hd).2.2.2⟩
  hs := b.hs
  hq := p.dual_read
  cap := b.cap
  ranges := by
    intro d hd e he
    refine ⟨b.large,(b.hd d hd).1,b.cr,(b.hd d hd).2.2.1,(b.hd e he).2.2.1,?_,?_⟩
    · change 2*(r:ℝ)*(b.scale d e).R/Y ≤ b.N
      apply (div_le_iff₀ b.pos.1).mpr
      exact (mul_le_mul_of_nonneg_left (b.length d hd e he) (by positivity :
        0 ≤ 2*(r:ℝ))).trans (by nlinarith [mul_le_mul_of_nonneg_right b.hN b.pos.1.le])
    · nlinarith [b.length d hd e he,b.hL]
  same d hd e he := ⟨rfl,rfl,b.matched d hd e he,b.length d hd e he⟩
  reg d _ e _ := smooth_regular hk p p.dual p.dual_read (b.scale d e) level d e a S b.supp
end Box
end MX18
