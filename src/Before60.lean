import Path60
import Window60
import Reflect60
open Finset Filter
noncomputable section
namespace MX60
open MX59 MX49
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000

namespace Scene
variable (s : Scene) {b : Tuple}
def ks (b : Tuple) := s.K.span.filter fun k => k.Coprime b.B ∧ k.Coprime (b.r.natAbs*s.X)
def places := s.N.span.image (fun n : ℕ => (n:ℤ))
def prog (b : Tuple) (k : ℕ) := s.places.filter fun n =>
  b.r*b.T₁ ∣ n-(k:ℤ)*b.j ∧ b.r*b.T₂ ∣ n-(k:ℤ)*b.l

def body (b : Tuple) (x : ℤ × ℤ) (k : ℕ) (n : ℤ) :=
  let q := (n-(k:ℤ)*b.j)/(b.r*b.c)
  let q' := (n-(k:ℤ)*b.l)/(b.r*b.e)
  let a := Int.gcdA n q*s.X
  let a' := Int.gcdA n q'*s.X
  let w := (one.bump ((n:ℝ)/s.N.n):ℂ)*((((s.Q.n:ℝ)/s.M.n)^2:ℝ)*
    (fQ s.Q s.M x.1 q * star (fQ s.Q s.M x.2 q')))
  if IsCoprime n ((k*b.P:ℕ):ℤ) then
    w*(𝐞 ((x.1:ℝ)*a/q-(x.2:ℝ)*a'/q'):ℂ)
  else 0

def cross (b : Tuple) (x : ℤ × ℤ) := ∑ k ∈ s.ks b,
  b.coeff*(s.K.val k:ℂ)*∑ n ∈ s.prog b k, s.body b x k n
def expanded := ∑ b ∈ s.paths, ∑ x ∈ s.support b, s.cross b x

theorem raw_eq (a : s.Valid b) (tag : Bool × ℕ) (x : MX59.Pair) {k : ℕ}
    (hk : 0 < k) (t : ℤ) :
    (s.build a tag).raw x hk t =
      s.body b ((s.build a tag).recover x) k ((s.build a tag).n k t) := by
  rw [Lane.raw,body]
  dsimp only
  split
  · rename_i hn
    rw [if_pos (show IsCoprime ((s.build a tag).n k t) ((k*b.P:ℕ):ℤ) from hn)]
    have e (z : ℤ) : z*(s.X:ℤ)=z*(s.X/b.V:ℕ)*b.V := by
      rw [mul_assoc,←Nat.cast_mul,a.recover]
    rw [e (Int.gcdA _ _),e (Int.gcdA _ _)]
    rfl
  · rename_i hn
    exact (if_neg hn).symm

theorem body_support {x : ℤ × ℤ} {k : ℕ} {n : ℤ} (h : s.body b x k n ≠ 0) :
    n ∈ s.places := by
  have hv : one.bump ((n:ℝ)/s.N.n) ≠ 0 := by
    intro e;apply h;simp [body,e]
  have h₁ := q_window one _ hv
  have hn := s.N.pos
  have hp : 0 < (s.N.n:ℝ) := by exact_mod_cast hn
  simp only [one,Nat.cast_one,←mul_div_assoc,lt_div_iff₀ hp,div_le_iff₀ hp,one_mul,mul_one] at h₁
  have he : (s.N.n:ℤ)<2*n ∧ n ≤ 5*s.N.n := by exact_mod_cast h₁
  exact mem_image.mpr ⟨n.toNat,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
end Scene

end MX60
