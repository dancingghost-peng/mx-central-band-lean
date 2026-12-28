import Join59
import Tail59
open Finset Filter
noncomputable section
namespace MX59
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX58
open scoped FourierTransform ContDiff Classical SchwartzMap
open Real MeasureTheory FourierTransform
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {k P B : ℕ} {r V A a u D : ℤ} {Y σ y : ℝ}

def position (k : ℕ) (a r V : ℤ) (B : ℕ) (t : ℤ) := (k:ℤ)*a+r*V*B*t

/-- This is a pointwise description of the original two Fourier phases.
The amplitude can contain either of the two smooth cutoffs. -/
def record (r V A n : ℤ) (c : ℕ) (D : ℤ) (F G : ℂ) :=
  (F = 0 ∧ G = 0) ∨ ∃ (x y : Side r V A c n) (w : ℂ),
    x.num-y.num=D ∧ F=w*(𝐞 (x.angle-y.angle):ℂ) ∧ G=w*(𝐞 (x.realPart-y.realPart):ℂ)

def original (k P B : ℕ) (a r V : ℤ) (S : Finset ℤ) (F : ℤ → ℂ) :=
  ∑ t ∈ S, if IsCoprime (position k a r V B t) ((k*P:ℕ):ℤ) then F t else 0

theorem choose_shift (h : IsCoprime (r*V*B) (P:ℤ)) (a : ℤ) :
    ∃ u : ℤ, (P:ℤ) ∣ r*V*B*u-a := by
  obtain ⟨u,v,e⟩ := h
  exact ⟨u*a,-v*a,by linear_combination a*e⟩

theorem joinedCast {r V B I t z n X C k P u A₀ : ℤ} (hC : C=k*P)
    (x y : Side r V X C n) (hc : C ≠ 0)
    (hr : IsCoprime (r*V*B) C) (hn : n=k*A₀+r*V*B*t)
    (hu : P ∣ r*V*B*u-A₀) (hz : C ∣ (t+k*u)*z-1) (hi : C ∣ B*I-1) :
    (𝐞 (x.angle-y.angle):ℂ) =
      (𝐞 (((-X*(x.num-y.num)*I:ℤ):ℝ)*z/(C:ℝ)):ℂ) *
      (𝐞 (x.realPart-y.realPart):ℂ) := by
  subst C
  exact joined x y hc hr hn hu hz hi

theorem equation3 (hk : 0 < k) (hp : 0 < P)
    (hr : IsCoprime (r*V*B) ((k*P:ℕ):ℤ)) (hb : B.Coprime (k*P))
    (hu : (P:ℤ) ∣ r*V*B*u-a)
    (p : Test) (hy : 0 < Y) (σ : ℝ) (S : Finset ℤ)
    (out : ∀ t : ℤ, t ∉ S → p.f ((t+k*σ)/Y) = 0)
    (F : ℤ → ℂ) (ha : ∀ t ∈ S, IsCoprime (position k a r V B t) ((k*P:ℕ):ℤ) →
      record r V A (position k a r V B t) (k*P) D (F t) (p.f ((t+k*σ)/Y))) :
    original k P B a r V S F =
      ∑' i, freq p Y σ k P u (-A*D*Nat.gcdA B (k*P)) i := by
  have hi : ((k*P:ℕ):ℤ) ∣ (B:ℤ)*Nat.gcdA B (k*P)-1 := by
    have he := Nat.gcd_eq_gcd_ab B (k*P)
    rw [hb.gcd_eq_one,Nat.cast_one] at he
    exact ⟨-Nat.gcdB B (k*P),by linear_combination -he⟩
  have ht (t : ℤ) : IsCoprime (position k a r V B t) ((k*P:ℕ):ℤ) ↔
      IsCoprime (t+k*u) ((k*P:ℕ):ℤ) := by
    rw [Nat.cast_mul] at hr ⊢
    exact unit_iff a rfl hr hu
  unfold original
  simp_rw [ht]
  apply shifted_poisson p hy hk hp σ _ S out
  intro t ht' z _ hz
  have hn := (ht t).mpr (coprime_of_lift hz)
  rcases ha t ht' hn with ⟨h₁,h₂⟩|⟨x,y,w,hD,hF,hG⟩
  · simp [h₁,h₂]
  have hpos : ((k*P:ℕ):ℤ) ≠ 0 := by positivity
  have ht₀ : position k a r V B t = (k:ℤ)*a+r*V*B*t := rfl
  have he : (𝐞 (x.angle-y.angle):ℂ) =
      (𝐞 (((-A*(x.num-y.num)*Nat.gcdA B (k*P):ℤ):ℝ)*z/((k*P:ℕ):ℝ)):ℂ) *
      (𝐞 (x.realPart-y.realPart):ℂ) := by
    have e := joinedCast (Nat.cast_mul k P : ((k*P:ℕ):ℤ) = k*P) x y hpos hr ht₀ hu hz hi
    simpa only [Int.cast_natCast] using e
  rw [hF,hG,he,hD]
  ring

end MX59
