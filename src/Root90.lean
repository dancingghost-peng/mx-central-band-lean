import Cusp90
import Direct86
open MeasureTheory Filter Real
open scoped Topology UpperHalfPlane ENNReal ContDiff Classical
noncomputable section
namespace MX90
open Finset MX MX18 MX19 MX19.Estimate MX19.Estimate.Spec
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
attribute [local irreducible] code32 origin32 key32
variable {N i j x y k : ℕ} {h : Bool} {s r : Seeds32} {U : ℝ} {sg : ℤ}
open CongruenceSubgroup ModularGroup ModularForm UpperHalfPlane
open scoped ModularForm MatrixGroups
variable {F : Field31} {l : ℕ → ℝ} {ν : ℝ}


def Eigen (g : CF N k) (p : ℕ) (c : ℂ) :=
  ∀ n, a g (p*n) + (if p ∣ n then (p:ℂ)^((k:ℤ)-1) * a g (n/p) else 0) = c * a g n

/-- Natural-weight restriction of the AxiomMath Gamma0 theorem. -/
def RP : Prop := ∀ N : ℕ, ∀ [NeZero N], ∀ k : ℕ, 2 ≤ k → ∀ g : CF N k, a g 1 = 1 →
  (∀ p : ℕ, p.Prime → ¬ p ∣ N → ∃ c, Eigen g p c) →
  ∀ p : ℕ, p.Prime → ¬p ∣ N → ‖a g p‖ ≤ 2 * wt k p

theorem eig (e : Even k) (g : CF N k)
    (u : ∀ z : ℍ, pull33 F z = (z.im:ℂ)^(k/2)*g z)
    (d : Rec35 N l (fun n => scaled31 F n 1))
    {p : ℕ} (hp : p.Prime) (v : ¬p ∣ N) : Eigen g p (wt k p * (l p:ℂ)) := by
  intro n
  have hw : N.Coprime p := (hp.coprime_iff_not_dvd.mpr v).symm
  by_cases hn : n=0
  · have h : a g 0 = 0 := CuspFormClass.qExpansion_coeff_zero g one_pos (period N)
    simp [hn,h]
  have np := Nat.pos_of_ne_zero hn
  have q := d p hp n np
  change (l p:ℂ)*scaled31 F n 1 = scaled31 F (p*n) 1 +
    (if N.Coprime p ∧ p ∣ n then scaled31 F (n/p) 1 else 0) at q
  rw [converted e g u (Nat.mul_pos hp.pos np),converted e g u np,mult,Complex.ofReal_mul]
  by_cases w : p ∣ n
  · rw [if_pos w,converted e g u (Nat.div_pos (Nat.le_of_dvd np w) hp.pos),square_wt _ hp.pos]
    rw [if_pos ⟨hw,w⟩] at q
    have z : wt k n = wt k p * wt k (n/p) := by rw [←mult,Nat.mul_div_cancel' w]
    rw [z,Complex.ofReal_mul]
    linear_combination -((Real.exp (2*π):ℂ)*(wt k p:ℂ)^2*(wt k (n/p):ℂ))*q
  · rw [if_neg w,add_zero]
    rw [if_neg (by simp [w]),add_zero] at q
    linear_combination -((Real.exp (2*π):ℂ)*(wt k p:ℂ)*(wt k n:ℂ))*q

theorem normed (g : CF N k) (c : ℂ) (n : ℕ) :
    a (c • g) n = c * a g n := by
  change (qExpansion 1 (c • (g : ℍ → ℂ))).coeff n = _
  rw [ModularForm.qExpansion_smul one_pos (period N) c g]
  simp [a]

theorem coeff_prime {g : CF N k} {p : ℕ} {c : ℂ} (hp : p.Prime) (q : Eigen g p c) :
    a g p = c * a g 1 := by simpa [hp.not_dvd_one] using q 1

theorem holomorphic (D : RP) (sf : Squarefree N) (S : Source41 N true k ν F l)
    {p : ℕ} (hp : p.Prime) (v : ¬p ∣ N) : |l p| ≤ 2 := by
  have : NeZero N := ⟨sf.ne_zero⟩
  have h : 2 ≤ k ∧ Even k := S.valid
  obtain ⟨g,u⟩ := unlift sf h.2 (atCusps38 S.fresh.1.1 S.fresh.1.2)
  have nz : a g 1 ≠ 0 := by
    obtain ⟨c,hc,hc'⟩ := S.first
    rw [converted h.2 g u one_pos,hc' 1 one_pos,shape31,if_pos rfl,wt]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      (by simp)) (mul_ne_zero hc (Complex.ofReal_ne_zero.mpr (by positivity)))
  let r := (a g 1)⁻¹
  have hr : a (r • g) 1 = 1 := by rw [normed];exact inv_mul_cancel₀ nz
  have q (m : ℕ) (hm : m.Prime) (hu : ¬m ∣ N) : Eigen (r • g) m (wt k m * (l m:ℂ)) := by
    have e := eig h.2 g u (S.recLaw 1 one_pos) hm hu
    intro n
    simp only [normed]
    have b := e n
    by_cases v : m ∣ n <;> simp only [v,if_true,if_false] at b ⊢ <;> linear_combination r*b
  have z := D N k h.1 (r • g) hr (fun m hm hu => ⟨_,q m hm hu⟩) p hp v
  have wtpos : 0 < wt k p := by have := hp.pos;unfold wt;positivity
  rw [coeff_prime hp (q p hp v),hr,mul_one,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos wtpos,Real.norm_eq_abs,mul_comm] at z
  exact (mul_le_mul_iff_left₀ wtpos).mp z

/-- Classical cuspidal good-place input. No artificial field values below y=0,
no normalized Fourier coefficients, no newvector hypothesis or level change. -/
def Satake : Prop := ∀ (N : ℕ), Squarefree N → ∀ (f : ℍ → ℂ) (lam : ℝ) (l : ℕ → ℝ),
  Autom33 N false 0 f → Continuous f → MemLp f 2 (area43 N) → f ≠ 0 →
  (∀ b : G33, ∀ {y : ℝ} (hy : 0 < y),
    (∫ x in (0:ℝ)..N, line38 (Slash33 false 0 b f) hy x) = 0) →
  Eigen37 lam f → 0 < lam →
  (∀ p : ℕ, ∀ [inst : Fact p.Prime], ¬p ∣ N → ∀ z,
    f (zoom33 inst.out.ne_zero z) + ∑ i : ZMod p, f (lower33 p i z) =
      ((Real.sqrt p*l p:ℝ):ℂ)*f z) →
  ∀ p : ℕ, p.Prime → ¬p ∣ N → ∃ a b : ℂ, a+b = (l p:ℂ) ∧ a*b = 1 ∧
    ‖a‖ ≤ (p:ℝ)^(7/64:ℝ) ∧ ‖b‖ ≤ (p:ℝ)^(7/64:ℝ)

theorem nonzero (S : Source41 N h k ν F l) : pull33 F ≠ 0 := by
  obtain ⟨t,ht,v⟩ := shape31_some S.valid
  obtain ⟨c,hc,e⟩ := S.first
  intro z
  apply mul_ne_zero hc v
  rw [←e t ht]
  have a (x : ℝ) : F x t = 0 := congrFun z (point38 x ht)
  simp [scaled31,four31,a]

theorem roots (D : RP) (K : Satake) : MX86.RootInput where
  deligne sf S hp v := holomorphic D sf S hp v
  kimSarnak {N k p ν F l} sf S hp v := by
    have m := S.fresh.1
    rw [maass39 N k 0] at m
    have z := atCusps38 m.1 m.2
    have low : -(7/64:ℝ)^2 ≤ ν := S.valid
    have e := K N sf (pull33 F) (1/4+ν) l z.auto z.cont (regular38.lp sf m.1 m.2)
      (nonzero S) z.vanish (S.laplace rfl) (by linarith)
    have a : Pair41 ((p:ℝ)^(7/64:ℝ)) (l p) := by
      refine e ?_ p hp v
      intro q hq b y
      rw [←zoomval33]
      exact S.good q (hq.out.coprime_iff_not_dvd.mpr b).symm y
    exact a.trace (by have := hp.pos; positivity)

end MX90
