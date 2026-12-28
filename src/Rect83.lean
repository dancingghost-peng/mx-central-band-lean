import Pair83
open Finset Filter
noncomputable section
namespace MX83
open MX Real MX79
open MX80 MX81 MX82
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

open MX48 (moduli bands band Qs Ax tile low oriented Perm cut rough)
open MX77 (m0 n0 breadth)
open MX55 (active55 sorted55 perm55)
variable {e : Ax} {a₀ y₀ : Four}

open MX19 (Two times glue out inn roughAxis tile_mem)

theorem exact_k (H : ℕ) (e : Ax) (F : ℕ → ℝ) :
    (∑ z ∈ kPairs H e, F (times z)) = ∑ n ∈ kAxis H e, multiplicity H e n * F n := by
  rw [← sum_fiberwise_of_maps_to (s:=kPairs H e) (t:=kAxis H e) (g:=times)
      (fun z hz => mem_image_of_mem _ hz)]
  apply sum_congr rfl
  intro n _
  rw [show multiplicity H e n * F n =
      ∑ _z ∈ (kPairs H e).filter (fun w => times w=n), F n by
        rw [sum_const,nsmul_eq_mul];rfl]
  exact sum_congr rfl (fun z hz => congrArg F (mem_filter.mp hz).2)

theorem exact_tile (H : ℕ) (e : Ax) (F : ℕ → ℝ) :
    (∑ x ∈ tile H e, F x.prod) =
      ∑ p ∈ jAxis H e, ∑ m ∈ mAxis H e, ∑ n ∈ kAxis H e, multiplicity H e n * F (n*(p*m)) := by
  have he : tile H e = ((jAxis H e ×ˢ mAxis H e) ×ˢ kPairs H e).image
      (fun z => glue z.1 z.2) := rfl
  have hi : Function.Injective (fun z : Two × Two => glue z.1 z.2) :=
    Function.LeftInverse.injective (g:=fun y => (out y,inn y)) (fun _ => rfl)
  rw [he,sum_image hi.injOn,sum_product,sum_product]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro m _
  exact exact_k H e (fun n => F (n*(p*m)))

def interval83 (H X t q n : ℕ) :=
  if MX19.Labels.lower H < n ∧ n ≤ t then
    if n.Coprime X then residue X q n else 0 else 0

def cell83 (H X t q : ℕ) (e : Ax) : ℝ :=
  -(1:ℝ)/4 * ∑ p ∈ jAxis H e, ∑ m ∈ mAxis H e,
    ∑ n ∈ kAxis H e, multiplicity H e n * interval83 H X t q (n*(p*m))

theorem exact_cell (H X t q : ℕ) (e : Ax) (σ : Perm) :
    MX72.unitSum H X t q e = cell83 H X t q (oriented e σ) := by
  rw [MX78.rotate H X t q e σ,MX72.unitSum,cell83,
    ←exact_tile H _ (interval83 H X t q), MX72.keep,active55,sum_filter,sum_filter]
  rfl

end MX83

