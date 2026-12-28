import Point25
open Finset
open MeasureTheory Real FourierTransform
open scoped FourierTransform ContDiff
noncomputable section
namespace MX19
set_option autoImplicit false
set_option maxHeartbeats 2200000
open MX18
open Filter
open MX
open scoped Classical
namespace Estimate

variable {q X H P s M r : ℕ} {D S : Finset ℕ} {G W Y Z U T V : ℝ} {p : Test}
variable {f : NewLevel q} {B : MX18.Box q P r Y Z D S p}
structure Basic (H X : ℕ) (U T V : ℝ) (f : NewLevel q)
    (B : MX18.Box q P r Y Z D S p) where
  G : ℝ
  W : ℝ
  L : ℕ
  prim : Primary f G W
  bits : X^2 < 2^L
  bw : W ≤ U
  bg : G ≤ U*T^184
  bl : (L:ℝ) ≤ U
  bn : B.N ≤ H^4
  sz : (B.L:ℝ)+1 ≤ U
  ud : (B.U:ℝ) ≤ U
  wd : (B.W:ℝ) ≤ U
  cf : f.C ≤ U*T^184
  test : testCost p p.dual 1 ≤ U^3*V^16

theorem test_linear (p q : Test) {C : ℝ} (hc : 0 ≤ C) :
    testCost p q C = C * testCost p q 1 := by
  unfold testCost
  simp only [one_mul, mul_max_of_nonneg _ _ hc, mul_zero]

theorem Basic.raw {s : ℕ} (z : soft H U) (d : Domain X P s D S Y Z)
    (ht : 1 ≤ T) (hv : 1 ≤ V) (hx : X ≤ H^4) (cp : P.Coprime X)
    (a : Basic H X U T V f B) :
    Nonempty (RawKeep f B X (priceK U T V)) := by
  have h := z.big
  have h₀ := a.prim
  have hi := h₀.diag
  have hg := a.bg
  have hw := a.wd
  have hu := a.ud
  have h₁ := z.max hx
  have h₂ := z.2.1
  have hh := floorT_pos
  have hd := diag_pos f.T
  refine ⟨⟨a.G,a.W,a.L,tauMax X,h₀,d.hx,cp,a.bits,?_,
    fun i h => (d.right i h).2.1,?_,?_,?_⟩⟩
  · intro i hi
    have hx' : X ≤ X^4 := by simpa using pow_le_pow_right₀ d.hx (by decide : 1 ≤ 4)
    exact (le_sup (f:=fun i : ℕ => i.divisors.card)
      (mem_range.mpr (Nat.lt_succ_of_le ((d.right i hi).2.2.trans hx')))).trans (Nat.le_add_left _ _)
  · exact (base_cap z hx ht a.bl h₀.g h₀.w a.bg a.bw).trans (price_mon z ht hv (by decide))
  · unfold dg
    rw [div_eq_mul_inv]
    have h₃ := hi.trans hg
    apply le_trans (b:=U*T^184*U*U*U*U)
    · gcongr
    exact (le_of_eq (by ring : _ = U^5*T^184)).trans (price_mon z ht hv (by decide))
  · apply kernel_cap z ht hv a.bn a.sz a.ud
    rw [test_linear _ _ f.mg.pos]
    exact (mul_le_mul a.cf a.test (cost_pos ..) (by positivity)).trans (le_of_eq (by ring))

end Estimate
end MX19
