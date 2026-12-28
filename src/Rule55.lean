import End54
open Finset Filter
noncomputable section
namespace MX55
open MX MX19 MX19.Estimate MX48 MX49 MX50 MX53 MX54
open scoped FourierTransform ContDiff Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
open Real
variable {H W X i d t n : ℕ} {hw : 0 < W} {Q : Finset ℕ} {b : ℝ}

/-- Slopes with respect to the product of the actual four axes. -/
def routeB (a : ℝ) := a < 53750/100000 ∧ 46250/100000 < a
def routeT (a j : ℝ) := 53600/100000 < a ∧ 53600/100000 < 1-a+j ∧
    j < 24000/100000 ∧ a+3*j < 128000/100000
def routeW (a j : ℝ) := 53600/100000 < a ∧ 2*a-j < 99980/100000 ∧ 5*a+j < 299900/100000
def routes (u z k v : ℝ) :=
  46250/100000 < v ∨ routeB (u+z) ∨ routeB (u+k) ∨ routeB (u+v) ∨
  routeT (u+v) u ∨ routeT (z+k) z ∨ routeT (z+v) z ∨ routeW (z+k) z

/-- A replay in linear arithmetic of the four-variable part of the certificate.
The two upper/lower tests for u and z that follow immediately are done directly. -/
theorem envelope {u z k v : ℝ} (hs : u+z+k+v=1) (hu : 13/100 ≤ u)
    (hs1 : u ≤ z) (hs2 : z ≤ k) (hs3 : k ≤ v) (hf : ¬routes u z k v) :
    Box u z k v ∧ u ≤ z ∧ u < 1822/10000 ∧ 2399/10000 < z ∧ z < 2901/10000 ∧
      2726/10000 < k ∧ k < 3151/10000 ∧ 2726/10000 < v ∧ v < 3248/10000 := by
  simp only [routes,not_or,not_lt] at hf
  obtain ⟨hv,b01,b02,b03,t03,t12,t13,w12⟩ := hf
  simp only [routeT,routeB,routeW,not_and_or,not_lt] at b01 b02 b03 t03 t12 t13 w12
  have uU : u < 1822/10000 := by
    by_contra! hh
    rcases t03 with f0|f0|f0|f0
    · rcases b02 with f1|f1
      · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1]
      · rcases b03 with f2|f2
        · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2]
        · rcases w12 with f3|f3|f3
          · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2,f3]
          · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2,f3]
          · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2,f3]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
    · rcases b01 with f1|f1
      · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1]
      · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
  have zL : 2399/10000 < z := by
    by_contra! hh
    rcases t03 with f0|f0|f0|f0
    · rcases b03 with f1|f1
      · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1]
      · rcases t12 with f2|f2|f2|f2
        · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2]
        · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2]
        · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2]
        · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
  have zU : z < 2901/10000 := by
    by_contra! hh
    linarith only [hs,hu,hs1,hs2,hs3,hv,hh]
  have kL : 2726/10000 < k := by
    by_contra! hh
    rcases t03 with f0|f0|f0|f0
    · rcases b03 with f1|f1
      · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1]
      · rcases w12 with f2|f2|f2
        · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2]
        · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2]
        · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
    · rcases b01 with f1|f1
      · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1]
      · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
  have kU : k < 3151/10000 := by
    by_contra! hh
    rcases t03 with f0|f0|f0|f0
    · rcases b02 with f1|f1
      · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1]
      · rcases b03 with f2|f2
        · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2]
        · rcases t13 with f3|f3|f3|f3
          · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2,f3]
          · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2,f3]
          · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2,f3]
          · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2,f3]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
  have vL : 2726/10000 < v := by
    by_contra! hh
    rcases w12 with f0|f0|f0
    · rcases b02 with f1|f1
      · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1]
      · rcases b03 with f2|f2
        · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2]
        · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
  have vU : v < 3248/10000 := by
    by_contra! hh
    rcases t03 with f0|f0|f0|f0
    · rcases b02 with f1|f1
      · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1]
      · rcases w12 with f2|f2|f2
        · rcases b03 with f3|f3
          · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2,f3]
          · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2,f3]
        · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2]
        · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0,f1,f2]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
    · linarith only [hs,hu,hs1,hs2,hs3,hv,hh,f0]
  exact ⟨⟨hs,hu,zL.le,kL.le,kU.le,hs2,hs3⟩,hs1,uU,zL,zU,kL,kU,vL,vU⟩

end MX55
