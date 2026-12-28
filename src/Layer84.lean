import Column83

open Finset Filter
noncomputable section
namespace MX84
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d W : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

def reps84 (H : ℕ) (e : Ax) (n : ℕ) : ℕ :=
  ((kPairs H e).filter (fun z => times z = n)).card
def layers := range ((2:ℕ)^24)
def slice (H : ℕ) (e : Ax) (δ : Bool) (l : ℕ) :=
  (halfK H e δ).filter fun n => l < reps84 H e n

theorem layers_count : (layers.card:ℝ) = MX53.B := by
  rw [layers,card_range,MX53.B]
  norm_num

theorem copies (hy : Setup H t B e y) (hn : n ∈ halfK H e δ) :
    reps84 H e n ≤ 2^24 := by
  have hh : (reps84 H e n:ℝ) ≤ (2:ℝ)^24 := (hy.mult n (mem_filter.mp hn).1).2
  exact_mod_cast hh

theorem by_level (hy : Setup H t B e y) (δ : Bool) (F : ℕ → ℝ) :
    (∑ n ∈ halfK H e δ, multiplicity H e n * F n) =
      ∑ l ∈ layers, ∑ n ∈ slice H e δ l, F n := by
  simp only [slice,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [←sum_filter]
  have hh : layers.filter (fun l => l < reps84 H e n) = range (reps84 H e n) := by
    ext l
    rw [mem_filter,layers,mem_range,mem_range]
    have := copies hy hn
    omega
  rw [hh,sum_const,nsmul_eq_mul,card_range]
  rfl

def layerCost (H X t q : ℕ) (e : Ax) (δ : Bool) (l : ℕ) :=
  -(1:ℝ)/4 * ∑ p ∈ jAxis H e, ∑ m ∈ mAxis H e,
    ∑ n ∈ slice H e δ l, interval83 H X t q (n*(p*m))

attribute [irreducible] layers

theorem half_layers (hy : Setup H t B e y) (X q : ℕ) (δ : Bool) :
    halfCell H X t q e δ = ∑ l ∈ layers, layerCost H X t q e δ l := by
  rw [halfCell]
  unfold layerCost
  rw [←mul_sum]
  apply congrArg (fun s : ℝ => (-(1:ℝ)/4)*s)
  rw [sum_comm (s:=layers)]
  apply sum_congr rfl
  intro p _
  rw [sum_comm (s:=layers)]
  exact sum_congr rfl (fun m _ => by_level hy δ (fun n => interval83 H X t q (n*(p*m))))

end MX84

