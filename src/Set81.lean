import Shared80
import Range81
open Finset Filter
noncomputable section
namespace MX81
open MX Real MX79
open MX80
open scoped FourierTransform ComplexConjugate
open MX53 (tau tn)
open MX76 (Env slack76 environs)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ} {c f : ℕ → ℝ}

abbrev Trip := ℕ × ℕ × ℤ
def support (X N b q d : ℕ) (S : Finset ℕ) (U : ℝ) : Finset Trip :=
  (usable X q N b ×ˢ usable X d N b ×ˢ liveHz U).filter fun x =>
    (x.1 ∈ S ∧ x.2.1 ∉ S) ∧ (x.2.1:ZMod (q.gcd d)) = x.1

abbrev compatible (q d : ℕ) (x : Trip) : Prop :=
  (x.2.1:ZMod (q.gcd d)) = x.1

structure Row (X N b q d : ℕ) (S : Finset ℕ) (U : ℝ) (x : Trip) : Prop where
  rb : RedBlue X q d N b x.1 x.2.1 S
  eq : compatible q d x
  nz : x.2.2 ≠ 0
  bd : |(x.2.2:ℝ)| ≤ U

variable {x y : Trip}
theorem row_iff : x ∈ support X N b q d S U ↔ Row X N b q d S U x := by
  rw [support,mem_filter,mem_product,mem_product,mem_live]
  exact ⟨fun ⟨⟨hp,hr,hi,hb⟩,⟨ha,hc⟩,he⟩ => ⟨⟨hp,hr,ha,hc⟩,he,hi,hb⟩,
    fun h => ⟨⟨h.rb.a,h.rb.b',h.nz,h.bd⟩,⟨h.rb.red,h.rb.blue⟩,h.eq⟩⟩

theorem band_ok (hp : p ∈ usable X q N b) : p ∈ PrimeBand N b :=
  (mem_filter.mp hp).1

theorem Row.red (h : Row X N b q d S U x) : x.1.Prime := prime_ok h.rb.a
theorem Row.blue (h : Row X N b q d S U x) : x.2.1.Prime := prime_ok h.rb.b'
theorem Row.loR (h : Row X N b q d S U x) : N ≤ x.1 :=
  (mem_Icc.mp (mem_filter.mp (band_ok h.rb.a)).1).1
theorem Row.loB (h : Row X N b q d S U x) : N ≤ x.2.1 :=
  (mem_Icc.mp (mem_filter.mp (band_ok h.rb.b')).1).1
theorem Row.ne (h : Row X N b q d S U x) : x.1 ≠ x.2.1 :=
  fun e => h.rb.blue (e ▸ h.rb.red)

def delta81 (q d : ℕ) (x y : Trip) :=
  MX80.det q d x.1 x.2.1 y.1 y.2.1 x.2.2 y.2.2
def coeff (T : MX18.Test) (X q d : ℕ) (x : Trip) :=
  waves T X q d x.1 x.2.1 x.2.2
def fullCell (T : MX18.Test) (X N b q d : ℕ) (S : Finset ℕ) (U : ℝ) :=
  ∑ x ∈ support X N b q d S U, coeff T X q d x

end MX81

