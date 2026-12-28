import Sign23
import Mobius23
import Separate23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open scoped SchwartzMap RealInnerProductSpace

open ArithmeticFunction
/-- Form BEFORE Möbius inversion and two-coordinate separation. -/
def primal23 (r P X : ℕ) (sgn : ℤ) (D S K : Finset ℕ) (F : Sheet)
    (a : ℕ → ℂ) (φ : Test) :=
  ∑ d ∈ D, ∑ l ∈ S, ∑ k ∈ K, if k.Coprime r then
     star (a l) * (klSigned sgn (X*d) l (k*P) / ((k*P:ℕ):ℂ)) *
     φ.f (Real.log (k*P:ℕ)) * F d (pt (Real.log (k*P:ℕ)) (Real.log l)) else 0

theorem invert_level {r P : ℕ} (hr : 0 < r) (hp : 0 < P)
    (X : ℕ) (sgn : ℤ) (D S K : Finset ℕ) (F : Sheet)
    (a : ℕ → ℂ) (φ : Test) (hk : ∀ k ∈ K, 0 < k) :
    primal23 r P X sgn D S K F a φ =
      ∑ s ∈ r.divisors, (moebius s:ℂ) *
        triple23 D S (K.image (·*P)) F (entry23 (s*P) X sgn a φ) := by
  unfold primal23 triple23
  simp only [mul_sum]
  rw [sum_comm (s:=r.divisors)]
  apply sum_congr rfl
  intro d _
  rw [sum_comm (s:=r.divisors)]
  apply sum_congr rfl
  intro l _
  have he := level23 hp hr K hk (fun c => star (a l) *
    (klSigned sgn (X*d) l c / c)*φ.f (Real.log c)*F d (pt (Real.log c) (Real.log l)))
  simpa only [entry23,ite_mul,zero_mul,mul_sum] using he

theorem to_seven {r P : ℕ} (hr : 0 < r) (hp : 0 < P)
    (X : ℕ) (sgn : ℤ) (D S K : Finset ℕ) (F : Sheet)
    (a : ℕ → ℂ) (φ : Test) (m : ℕ) (hk : ∀ k ∈ K, 0 < k)
    (ho : ∀ k ∉ K, 0 < k → φ.f (Real.log (k*P:ℕ)) = 0) :
    primal23 r P X sgn D S K F a φ =
      ∑ s ∈ r.divisors, (moebius s:ℂ) *
      ∫ w : Plane, (allowance (physical D F (m+3)) m w:ℂ) *
        atom23 (s*P) X sgn D S F a φ m w := by
  rw [invert_level hr hp X sgn D S K F a φ hk]
  apply sum_congr rfl
  intro s _
  congr 1
  apply separate23
  intro c hc hc' hd
  obtain ⟨k,rfl⟩ := (dvd_mul_left P s).trans hd
  rw [mul_comm P k] at *
  exact ho _ (fun h => hc (mem_image_of_mem _ h)) (Nat.pos_of_mul_pos_right hc')

def post23 (p : Test) (c l : ℕ) (r : ℤ) (v : ℕ) :=
  𝓕 p.f (l/(c:ℝ)) * (𝐞 (-(l:ℝ)/(r*v)):ℂ)

theorem unfold_dual {b v : ℕ} {r ι a : ℤ} (X d l : ℕ) (sgn : ℤ)
    (hr : r ≠ 0) (hv : 0 < v) (hu : (v:ℤ) ∣ r*ι-1) (ha : r ∣ (v:ℤ)*a-1)
    (p : Test) :
    dual23 p b v ι (sgn*(X*d:ℕ)) l =
    (𝐞 ((residueNum r a:ℝ)/r.natAbs*l):ℂ) *
      (klSigned sgn (X*d) l (b*v) / ((b*v:ℕ):ℂ)) * post23 p (b*v) l r v := by
  unfold dual23 post23
  rw [Int.cast_natCast,signed_shift r a ι l v hr hv hu ha,
      coeff_eq _ _ _ _ _ _ rfl rfl]
  ring
end MX19
