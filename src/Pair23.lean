import Progressions23
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18

/-- b=k*j₁, B=k*j₂, c=b*v=B*u, r*δ=b-B; δ=q₂-q₁. -/
structure Lane where
  b : ℕ
  B : ℕ
  v : ℕ
  u : ℕ
  r : ℤ
  δ : ℤ
  ι : ℤ
  hb : 0 < b
  hv : 0 < v
  common : b*v = B*u
  shift : r*δ = (b:ℤ)-B
  unit : IsCoprime r ((b*v:ℕ):ℤ)
  inv : (v:ℤ) ∣ r*ι-1

namespace Lane
variable (s : Lane)
def c := s.b*s.v
def n (q : ℤ) := (s.b:ℤ)+s.r*q
def det (h h' : ℤ) := h*s.v-h'*s.u
def θ (X h h' q : ℤ) : ℝ :=
  (h:ℝ)*X/(q*s.b)-(h':ℝ)*X/((q+s.δ)*s.B)

theorem cp (q : ℤ) : IsCoprime (s.n q) (s.c:ℤ) ↔
    IsCoprime (q+s.b*s.ι) (s.c:ℤ) := by
  apply units_for_shift s.unit rfl
  obtain ⟨t,ht⟩ := s.inv
  exact ⟨t,by rw [ht,Nat.cast_mul];ring⟩

theorem right_eq (q : ℤ) : s.n q = (s.B:ℤ)+s.r*(q+s.δ) := by
  unfold n
  linear_combination -s.shift

theorem right_unit : IsCoprime (s.B:ℤ) s.r :=
  s.unit.symm.of_isCoprime_of_dvd_left (by rw [s.common,Nat.cast_mul];exact dvd_mul_right _ _)

theorem pair_to_dual (p : Test) (S : Finset ℤ) (X h h' : ℤ)
    (A : ℤ → ℂ) (a a' : ℤ → ℤ)
    (hout : ∀ i : ℤ, i ∉ S → p.f i = 0)
    (hp : ∀ q ∈ S, p.f q = A q * (𝐞 (s.θ X h h' q):ℂ))
    (hq : ∀ q ∈ S, q ≠ 0 ∧ q+s.δ ≠ 0)
    (ha : ∀ q ∈ S, IsCoprime (s.n q) (s.c:ℤ) → q ∣ s.n q*a q-X ∧
      (q+s.δ) ∣ s.n q*a' q-X) :
    (∑ q ∈ S, if IsCoprime (s.n q) (s.c:ℤ) then
      A q * (𝐞 ((h:ℝ)*a q/q-(h':ℝ)*a' q/((q:ℝ)+s.δ)):ℂ) else 0) =
    ∑' l : ℤ, dual23 p s.b s.v s.ι (-X*s.det h h') l := by
  simp_rw [s.cp]
  apply poisson_units p S s.hb s.hv _ _ hout
  intro q hqs z _ hz
  have hc := (s.cp q).mpr (coprime_of_lift hz)
  have he := join_phase (c:=(s.c:ℤ)) h h' (hq q hqs).1 (hq q hqs).2
    (by have := s.hb; have := s.hv; unfold c; positivity)
    (by rw [c,Nat.cast_mul]) (by rw [c,s.common,Nat.cast_mul])
    rfl (s.right_eq q) (ha q hqs hc).1 (ha q hqs hc).2 s.right_unit s.inv hz
  simp only [Int.cast_add,Int.cast_natCast] at he
  rw [he,hp q hqs]
  have hu : (h:ℝ)*X/(q*s.b) - (h':ℝ)*X/((q+s.δ)*s.B) -
      (X:ℝ)*(h*s.v-h'*s.u)*z/s.c =
      s.θ X h h' q + ((-X*s.det h h':ℤ):ℝ)*z/((s.b*s.v:ℕ):ℝ) := by
    unfold θ det c; push_cast; ring
  rw [hu,AddChar.map_add_eq_mul,Circle.coe_mul]
  ring
end Lane
end MX19
