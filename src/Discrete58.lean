import Tensor58
open Finset Filter
noncomputable section
namespace MX58
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX19.Family
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000
open Real

variable {q R P A b M k s N Y B W : ℕ} {D : Finset ℕ} {Z : ℝ}
variable {S I : Finset ℕ} {T L F η V : ℝ} {v u : ℕ → ℂ}

/-- Only divisor counts, dyadic sizes and the auxiliary part enter the size conditions. -/
structure Size (N B W P A : ℕ) (D S : Finset ℕ) (Z F L η : ℝ) : Prop extends Level N B W P A where
  left : Band D Z
  right : Band S F
  one : 1 ≤ L
  aux : (B:ℝ) ≤ L
  dn : (N.divisors.card:ℝ) ≤ L
  da : (A.divisors.card:ℝ) ≤ L
  dd : ∀ d ∈ D, ((A*d).divisors.card:ℝ) ≤ L
  ds : ∀ x ∈ S, (x.divisors.card:ℝ) ≤ L
  ep : 0 < η
  dz : Z^η ≤ L
  df : F^η ≤ L

/-- A single new level and old index inside a height cut.
The right hand sieve is the ordinary unshifted one at the second cusp. -/
structure Disc (N : ℕ) (L T η : ℝ) where
  q : ℕ
  R : ℕ
  M : ℕ
  hq : 0 < q
  ne : 0 < M
  eq : q*R=N
  dv : M ∣ R
  f : Forms q
  dr : Drappeau f T L η
  bm : OldVector f R M L
  eig : ∀ i ∈ f.I, ∀ n, 0 < n → |f.eig i n| ≤ n.divisors.card * (n:ℝ)^(7/64:ℝ)
  other : ℕ → ℕ → ℂ
  ls : ∀ S : Finset ℕ, ∀ F : ℝ, Band S F → 1/2 ≤ F → ∀ u : ℕ → ℂ,
    col2 f.I other S 1 u ≤ 2*L*((4*T)^2+F^(1+η)/N)*energy S u

def Disc.orig (a : Disc N L T η) (i n : ℕ) :=
  a.f.a i * rho (a.f.eig i) a.M (oldCoeff a.q a.R a.M a.bm.xi i) n
def Disc.mat (a : Disc N L T η) (h : ℕ → ℂ) :=
  tensor a.f.I h a.orig a.other

def rateD (L T : ℝ) := 34*L^10*T^2

variable (u0 : Size N B W P A D S Z F L η) (a : Disc N L T η)
include u0

theorem lower_L : 0 < L := lt_of_lt_of_le zero_lt_one u0.one
theorem lower_ram : 1 ≤ ram A :=
  Real.one_le_rpow (by exact_mod_cast u0.ha) (by norm_num)

theorem left_discrete (ht : 1 ≤ T) (v : ℕ → ℂ) :
    col2 a.f.I a.orig D A v ≤ (ram A)^2 * (rateD L T * shape P Z D v) := by
  have hl := lower_L u0
  have hp := u0.left.1
  have hn := energy_nn D v
  have hL := u0.one
  have hu : 0 < T := by linarith
  have hm : (a.M.divisors.card:ℝ) ≤ L :=
    (Nat.cast_le.mpr (divisors_le (a.dv.trans (show a.R ∣ N from ⟨a.q,a.eq.symm.trans (Nat.mul_comm ..)⟩)) u0.hn)).trans u0.dn
  have bound (i : ℕ) (hi : i ∈ a.f.I) (x : ℕ) (hx : x ∈ A.divisors) :
      |a.f.eig i x| ≤ L*ram A := by
    have hd := (Nat.mem_divisors.mp hx).1
    exact (a.eig i hi x (Nat.pos_of_mem_divisors hx)).trans (mul_le_mul
      ((Nat.cast_le.mpr (divisors_le hd u0.ha)).trans u0.da)
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd u0.ha hd))
        (by norm_num)) (by positivity) hl.le)
  have hm' : (4*T)^2 + Z^η ≤ 17*L*T^2 := by
    have h1 : 1 ≤ T^2 := one_le_pow₀ ht
    nlinarith only [mul_le_mul_of_nonneg_right hL (sq_nonneg T),
      mul_le_mul_of_nonneg_left h1 hl.le,u0.dz]
  apply (shifted_old u0.toLevel a.dr u0.left a.hq a.eq a.bm a.dv v bound).trans
  unfold cuspMass drPrice
  apply le_trans (b := L^2*(L^2*(L^2*(L*ram A)^2*
    (2*L*(17*L*T^2)*(1+Z/P)*energy D v))))
  · have := u0.da
    gcongr
  unfold shape rateD
  exact le_of_eq (by ring)

theorem right_discrete (ht : 1 ≤ T) (u : ℕ → ℂ) :
    col2 a.f.I a.other S 1 u ≤ rateD L T * shape N F S u := by
  rcases S.eq_empty_or_nonempty with h|⟨d,h⟩
  · simp [col2,shape,energy,h]
  have hz := u0.right.1
  have hh : 1/2 ≤ F := by
    have h2 : 1 ≤ (d:ℝ) := by exact_mod_cast u0.right.pos d h
    linarith [(u0.right.2 d h).2]
  have hl := lower_L u0
  have hu := energy_nn S u
  have hL := u0.one
  have hp : 0 < T := by linarith
  have hd : (4*T)^2+F^(1+η)/N ≤ 17*L*T^2*(1+F/N) := by
    rw [Real.rpow_add hz,Real.rpow_one,show F*F^η/N=F^η*(F/N) by ring]
    have h₁ : 1 ≤ T^2 := one_le_pow₀ ht
    have h₂ : F^η ≤ L*T^2 := u0.df.trans (le_mul_of_one_le_right hl.le h₁)
    nlinarith only [mul_le_mul_of_nonneg_right hL (sq_nonneg T),
      mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ F/N),
      show 0 ≤ L*T^2*(F/N) by positivity]
  apply (a.ls S F u0.right hh u).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 2*L)) hu).trans
  unfold rateD shape
  have h₁ := pow_le_pow_right₀ hL (show 2 ≤ (10:ℕ) by decide)
  have hh' := mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ 34*T^2*(1+F/N)*energy S u)
  linarith only [hh']

def budget (P N : ℕ) (Z F : ℝ) (D S : Finset ℕ) (v u : ℕ → ℂ) :=
  √(shape P Z D v * shape N F S u)

theorem discrete (ht : 1 ≤ T) (v u : ℕ → ℂ) (h : ℕ → ℂ) (hv : 0 ≤ V)
    (hh : ∀ i ∈ a.f.I, ‖h i‖ ≤ V) :
    ‖contract D S A v u (a.mat h)‖ ≤ V * (ram A * (rateD L T * budget P N Z F D S v u)) := by
  apply (tensor_bound a.orig a.other h hv hh (left_discrete u0 a ht v)
    (right_discrete u0 a ht u)).trans
  have ha := lower_ram u0
  have hl := lower_L u0
  rw [mul_assoc ((ram A)^2),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by linarith : 0 ≤ ram A),
    product_scale (by unfold rateD;positivity : 0 ≤ rateD L T)]
  exact le_rfl

end MX58
