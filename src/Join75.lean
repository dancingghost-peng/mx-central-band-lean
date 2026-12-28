import Cut75
import Low75
open Finset Filter
noncomputable section
namespace MX75
open MX MX19 MX19.Estimate MX19.Estimate.Spec
open MX72 (centralTags)
open MX73 (allowed primes liftD changes old price)
open MX74 (floorSide gap chargeTag Sieve)
open Real
open scoped FourierTransform Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
variable {H d X M N l u R Z r W k t : ℕ} {P : Finset ℕ} {B : ℝ}

open MX54 (Ch prim LS)
open MX55 (barrier size)
open MX72 (keep D)
open MX48 (Ax)
variable {a b : ℕ → ℂ} {v q Y j : ℕ} {e : Ax} {Q : Finset ℕ}

variable {f g : (s : ℕ) → Ch s → ℂ}
open MX74 (I J m0 n0 number_zero step_mass weight period lowerWave upperWave)
open MX73.Shift (E)
variable {A C : Finset Two}

def readAt (H t n : ℕ) (χ : Ch q) := if Labels.lower H < n ∧ n ≤ t then χ n else 0

theorem join (H X t : ℕ) (e : Ax) (χ : Ch q) :
    profile H X t e q χ = ∑ i ∈ I H X t e, ∑ j ∈ J H X t e,
      readAt H t (times i*times j) χ := by
  rw [profile,←sum_product (f:=fun u : Two × Two =>
    readAt H t (times u.1*times u.2) χ)]
  simp only [readAt,←sum_filter]
  symm
  apply sum_bij (fun u _ => glue u.2 u.1)
  · intro u hu
    obtain ⟨hs,h⟩ := mem_filter.mp hu
    exact MX74.combine (mem_product.mp hs).1 (mem_product.mp hs).2 h
  · intro u _ v _ h
    exact Prod.ext (congrArg inn h) (congrArg out h)
  · intro x hx
    exact ⟨(inn x,out x),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩,MX74.support hx⟩,rfl⟩
  intro u _;rfl

theorem window (ht : Labels.lower H ≤ t) (X : ℕ) (e : Ax) :
    profile H X t e = fun q χ => slice (I H X t e) (J H X t e) t q χ -
      slice (I H X t e) (J H X t e) (Labels.lower H) q χ := by
  funext q χ
  rw [join,slice,slice,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  unfold readAt
  split_ifs <;> first | omega | simp

theorem dual (ls : LS) (h : MX53.Room H) (hu : Y ≤ H) (hs : Q ⊆ Icc 1 Y)
    (ht : Labels.lower H ≤ t) (hm : Axis H Y M (I H X t e)) (hn : Axis H Y N (J H X t e))
    (area : M*N ≤ 8*H) :
    fare H Q (profile H X t e) ≤ 1920*MX53.B^2*size H 94 := by
  rw [window ht]
  apply (minus ..).trans
  apply (add_le_add (sliced ls h hm hn hu hs _) (sliced ls h hm hn hu hs _)).trans
  have hp := h.pos
  have hr := rate_nn H
  calc
    _ = 10*logScale H^2*rate H*((M:ℝ)*N) := by ring
    _ ≤ 10*logScale H^2*rate H*(8*H) := mul_le_mul_of_nonneg_left (by exact_mod_cast area)
      (by positivity)
    _ = _ := by unfold size rate;field_simp;ring

end MX75
