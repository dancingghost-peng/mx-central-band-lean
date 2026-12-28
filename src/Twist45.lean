import Strip45
import Exchange45
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000

open scoped MatrixGroups Modular Pointwise ComplexInnerProductSpace
open CongruenceSubgroup ModularGroup Finset
open scoped Classical
variable {n m i j p q k : ℕ} {h : Bool} {F G H : Field31} {f g : ℍ → ℂ}

open Module Module.End
open DirichletCharacter
variable {N b l d : ℕ}

def input45 (a : ℕ → ℂ) (w : ℝ → ℝ) (N : ℕ) (χ : Char45 q) :=
  ∑ b ∈ Finset.range (2*N+1), χ (b:ZMod q)*((w (((b:ℝ)/N)^2):ℂ)*a b)

variable [Fact q.Prime]
def slot45 (B : Expansion45) (q : ℕ) [Fact q.Prime] (r : Entry45) :=
  B.residue q r.2 * ((r.1:ℕ):ZMod q)⁻¹

def multiplier45 (m : ℕ) (B : Expansion45) (ψ : AddChar (ZMod q) ℂ)
    (χ : Char45 q) (r : Entry45) :=
  χ (slot45 B q r) * gaussSum χ ψ ^ m

def spec45 (a : ℕ → ℂ) (m : ℕ) (B : Expansion45) (ψ : AddChar (ZMod q) ℂ)
    (χ : Char45 q) (r : Entry45) :=
  multiplier45 m B ψ χ r * term45 a B r

/-- The left edge is specified pointwise, before Mellin integration.
s = 2 - i z on the closed strip -3 ≤ Im z ≤ 0. -/
def TwistedFE45 (a : ℕ → ℂ) (w : ℝ → ℝ) (m : ℕ)
    (B : Expansion45) (A : Arch45) (ψ : AddChar (ZMod q) ℂ) :=
  ∀ (η : Char45 q), η.Even → η.IsPrimitive → (η^2).IsPrimitive →
    ∀ N : ℕ, 0 < N → ¬ q ∣ N →
    ∃ f : ℂ → ℂ, ShiftStrip45 f ∧
      input45 a w N (η^2) = (∫ t, MX18.row f 0 t) ∧
      ∀ t : ℝ, MX18.row f (-3) t =
        ∑' r, spec45 a m B ψ (η^2) r * A.atom (ratio45 B m q N r) t

variable {a : ℕ → ℂ} {w : ℝ → ℝ} {B : Expansion45}
  {A : Arch45} {ψ : AddChar (ZMod q) ℂ}
theorem swapTwist45 (s : Fixed45 B) (u : absolute44 a) (N m : ℕ) (A : Arch45)
    (ψ : AddChar (ZMod q) ℂ) (χ : Char45 q) :
    Summable (fun r => spec45 a m B ψ χ r * A.W (ratio45 B m q N r)) ∧
    (∫ t : ℝ, ∑' r, spec45 a m B ψ χ r * A.atom (ratio45 B m q N r) t)
      = ∑' r, spec45 a m B ψ χ r * A.W (ratio45 B m q N r) := by
  apply swap45 A (ratioPos45 s)
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (ratioPos45 s i)) ?_
    ((majorLine45 s u m q N).mul_left ‖gaussSum χ ψ ^ m‖)
  intro i
  rw [spec45,norm_mul,multiplier45,norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _))
      (norm_nonneg _)) (ratioPos45 s i)

theorem rowEval45 (s : Fixed45 B) (u : absolute44 a) (fe : TwistedFE45 a w m B A ψ)
    (r : q%4 = 3) (hn : 0 < N) (v : ¬ q ∣ N) (χ : Char45 q) (h : χ ∈ twists45 q) :
    rowTwist45 (N:ZMod q) N a w χ =
    factor45 (N:ZMod q) χ * ∑' j, spec45 a m B ψ χ j * A.W (ratio45 B m q N j) := by
  change factor45 _ χ * input45 a w N χ = _
  rcases χ.even_or_odd with e|o
  · obtain ⟨η,y,z,t,b⟩ := squareRoot45 r e (mem_erase.mp h).1
    obtain ⟨f,l,g,k⟩ := fe η y z b N hn v
    rw [t] at g k
    rw [g,l.move]
    simp_rw [k]
    rw [(swapTwist45 s u N m A ψ χ).2]
  rw [vanish45 o,zero_mul,zero_mul]

end Spec
end Estimate
end MX19
