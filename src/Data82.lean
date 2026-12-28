import Equal82
open Finset Filter
noncomputable section
namespace MX82
open MX Real MX79
open MX80 MX81
open MeasureTheory
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

def labels82 (X N b g : ℕ) (S : Finset ℕ) (U : ℝ) :=
  (commonD X N b g S U).image (rank g g)
def weights (X N b g : ℕ) (S : Finset ℕ) (U : ℝ) (W : Trip → ℂ) :=
  push g g (commonD X N b g S U) (coeff82 W)

def Eligible (X N : ℕ) (U : ℝ) (a : Key) : Prop :=
  N^2 ≤ a.1 ∧ a.1 ≤ (2*N)^2 ∧ N^2 ≤ a.2.1 ∧ a.2.1 ≤ (2*N)^2 ∧
  a.2.2 ≠ 0 ∧ |(a.2.2:ℝ)| ≤ (N:ℝ)^4 * stretch N U ∧
  a.2.1.Coprime a.1 ∧ (a.2.1 * a.1).Coprime X

theorem upper_prime (hb : b≤2*N) (hp : p ∈ usable X q N b) : p ≤ 2*N :=
  ((mem_Icc.mp (mem_filter.mp (band_ok hp)).1).2).trans hb

theorem good_X (hp : p ∈ usable X q N b) : p.Coprime X := by
  rw [usable_eq] at hp
  exact (mem_filter.mp (mem_filter.mp hp).1).2

theorem eligible (hn : 0<N) (hb : b≤2*N) {a : Key}
    (ha : a ∈ labels82 X N b g S U) : Eligible X N U a := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  have hs := of_pair (mem_filter.mp hz).1
  have hr := hs.l.rb
  have ht := hs.r.rb
  simp only [Eligible,rank,sq]
  refine ⟨Nat.mul_le_mul hs.l.loR hs.r.loR,Nat.mul_le_mul (upper_prime hb hr.a)
    (upper_prime hb ht.a),Nat.mul_le_mul hs.l.loB hs.r.loB,
    Nat.mul_le_mul (upper_prime hb hr.b') (upper_prime hb ht.b'),
    (mem_filter.mp hz).2,det_height hn hb hs,?_,?_⟩
  · exact Nat.coprime_mul_iff_left.mpr
      ⟨Nat.coprime_mul_iff_right.mpr ⟨opposing hr hr,opposing hr ht⟩,
       Nat.coprime_mul_iff_right.mpr ⟨opposing ht hr,opposing ht ht⟩⟩
  · exact ((good_X hr.b').mul_left (good_X ht.b')).mul_left
      ((good_X hr.a).mul_left (good_X ht.a))

end MX82

