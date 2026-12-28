import Packet68
open Finset Filter MeasureTheory Real
noncomputable section
namespace MX68
open MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec MX49 MX58 MX67
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
variable {N j x y : ℕ} {L η ξ Z : ℝ} {sg : ℤ} {s : Seeds32}

variable {a : Sources31} {ε K : ℝ}
local notation "Slot" => MX19.Estimate.Spec.Disc

variable (m : a.Match N sg)

abbrev Cut (a : Sources31) (N : ℕ) (sg : ℤ) (j : ℕ) :=
  Σ d : Key N, ↥((a.native (N:=N) (j,d)).shell sg j)
def allRows : a.Grouped N sg ≃ a.Roster N sg := (a.ungroup sg).trans m.enum
def rank (v : a.Roster N sg) : ℕ := ((allRows m).symm v).1.1

def cutEq (a : Sources31) (N : ℕ) (sg : ℤ) (j : ℕ) :
    Cut a N sg j ≃ {u : a.Grouped N sg // u.1.1 = j} where
  toFun v := ⟨⟨(j,v.1),v.2⟩,rfl⟩
  invFun := by
    rintro ⟨⟨⟨k,d⟩,z⟩,h⟩
    change k = j at h
    subst k
    exact ⟨d,z⟩
  left_inv := by rintro ⟨d,z⟩;rfl
  right_inv := by
    rintro ⟨⟨⟨k,d⟩,z⟩,h⟩
    change k = j at h
    subst k
    rfl

def selectRows (j : ℕ) :
    Cut a N sg j ≃ ↥(rank m ⁻¹' ({j} : Set ℕ)) :=
  (cutEq a N sg j).trans ((allRows m).subtypeEquiv (by
    intro u
    change u.1.1 = j ↔ ((allRows m).symm ((allRows m) u)).1.1 = j
    rw [Equiv.symm_apply_apply]))

theorem finite_rank (j : ℕ) : (rank m ⁻¹' ({j} : Set ℕ)).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv (Cut a N sg j) (selectRows m j))

theorem dsum (b : a.Budget ε K) (sf : Squarefree N) (χ : ℝ → ℂ)
    (t : ℝ) (hx : 0 < x) (hy : 0 < y) (j : ℕ) :
    (∑ d : Key N, (a.books31 b sg sf).discrete χ sg t x y (j,d)) =
    ∑' v : rank m ⁻¹' ({j} : Set ℕ), a.whole (shiftTest χ t) 0 x y v.val := by
  rw [←(selectRows m j).tsum_eq,tsum_fintype,Fintype.sum_sigma]
  apply sum_congr rfl
  intro d _
  rw [Library.discrete,←Finset.sum_attach]
  apply sum_congr rfl
  intro k _
  have h := a.group_atom31 b sf m χ t hx hy (j,d) k
  refine h.symm.trans ?_
  change a.whole χ t x y _ = a.whole (shiftTest χ t) 0 x y
    (m.enum ((a.ungroup sg) ⟨(j,d),k⟩))
  unfold Sources31.whole transformD
  simp_rw [tf31]

variable {W : ℕ} (B₀ : Base32 s)
def arrange (B₀ : Base32 s) (a₀ : Ordinary s sg)
    (b : B₀.originals.sources.Budget ε K) (sf : Squarefree N)
    (hz : lower113 Z) (hs : sg=1 ∨ sg= -1)
    (pay : ∀ M, M ∣ N → Funds M K ε L Z)
    (W : ℕ) (ξ : ℝ) : OnShell a₀ W N L (Estimate.allowance ε) ξ where
  rank M _ e := rank ((B₀.old32 M).match31 (sf.squarefree_of_dvd e) sg)
  packet M _ e := pack b (sf.squarefree_of_dvd e)
    ((B₀.old32 M).match31 (sf.squarefree_of_dvd e) sg) hz hs (pay M e) ξ
  match_one M _ e t x y hx hy j := by
    rw [MX68.eval b (sf.squarefree_of_dvd e) _ hz hs (pay M e) ξ t hx hy j]
    exact congrArg (· + cpart M (cutoff ξ) sg t x y j)
      (dsum ((B₀.old32 M).match31 (sf.squarefree_of_dvd e) sg) b (sf.squarefree_of_dvd e)
        (cutoff ξ) t hx hy j)

end MX68
