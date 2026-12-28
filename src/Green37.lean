import Area37
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19
namespace Estimate
namespace Spec
set_option autoImplicit false
set_option maxHeartbeats 900000


def H37 (x : ℂ) := 0 < x.im

structure Jet37 (f a b : ℂ → ℝ) (v : ℂ) : Prop where
  f0 : ∀ x, H37 x → ContinuousAt f x
  f1 : ∀ x, H37 x → ContinuousAt a x
  f2 : ∀ x, H37 x → ContinuousAt b x
  d0 : ∀ x, H37 x → HasLineDerivAt ℝ f (a x) x v
  d1 : ∀ x, H37 x → HasLineDerivAt ℝ a (b x) x v

def Classical37 (l : ℝ) (f : ℂ → ℝ) : Prop :=
  ∃ a b c d, Jet37 f a b 1 ∧ Jet37 f c d Complex.I ∧
    ∀ x, H37 x → -(x.im^2)*(b x+d x) = l * f x

variable {f a b g u w : ℂ → ℝ} {K : Set ℂ} {v : ℂ}

theorem int37 (hc : IsCompact K) (hk : ∀ x ∈ K, H37 x)
    (h : ∀ x, H37 x → ContinuousAt f x) (i : ∀ x, H37 x → ContinuousAt g x)
    (z : ∀ x ∉ K, f x = 0) :
    Integrable (fun x => f x * g x) := by
  have e : K.indicator (fun x => f x*g x) = (fun x => f x*g x) := by
    funext x
    by_cases d : x ∈ K
    · rw [indicator_of_mem d]
    rw [indicator_of_notMem d,z x d,zero_mul]
  have j : ContinuousOn (fun x => f x * g x) K :=
    fun x m => ((h x (hk x m)).mul (i x (hk x m))).continuousWithinAt
  exact e ▸ (integrable_indicator_iff hc.measurableSet).mpr (j.integrableOn_compact hc)

theorem lineGlobal37 (hc : IsCompact K) (hk : ∀ x ∈ K, H37 x)
    (z : ∀ x ∉ K, f x = 0) (t : ∀ x ∉ K, a x = 0)
    (d : ∀ x, H37 x → HasLineDerivAt ℝ f (a x) x v) (x : ℂ) :
    HasLineDerivAt ℝ f (a x) x v := by
  by_cases e : x ∈ K
  · exact d x (hk x e)
  have m : Continuous (fun t : ℝ => x+t • v) := by fun_prop
  have n := m.continuousAt (x:=0) |>.preimage_mem_nhds
    (hc.isClosed.isOpen_compl.mem_nhds (show x+(0:ℝ) • v ∈ Kᶜ by simpa using e))
  rw [t x e,HasLineDerivAt]
  apply (hasDerivAt_const 0 (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [n] with r hr
  exact z _ hr

theorem parts37 (hc : IsCompact K) (hk : ∀ x ∈ K, H37 x)
    (z : ∀ x ∉ K, f x = 0) (t : ∀ x ∉ K, a x = 0)
    (h : ∀ x, H37 x → ContinuousAt f x) (i : ∀ x, H37 x → ContinuousAt g x)
    (j : ∀ x, H37 x → ContinuousAt a x) (m : ∀ x, H37 x → ContinuousAt u x)
    (d : ∀ x, H37 x → HasLineDerivAt ℝ f (a x) x v)
    (e : ∀ x, H37 x → HasLineDerivAt ℝ g (u x) x v) :
    (∫ x, f x * u x) = -(∫ x, a x * g x) := by
  have b : tsupport f ⊆ K := closure_minimal
    (fun x hx => by by_contra y;exact hx (z x y)) hc.isClosed
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B:=ContinuousLinearMap.mul ℝ ℝ) (f:=f) (f':=a) (g:=g) (g':=u) (v:=v)
    (int37 hc hk j i t) (int37 hc hk h m z) (int37 hc hk h i z)
    (fun x _ => lineGlobal37 hc hk z t d x) (fun x hx => e x (hk x (b hx)))

theorem green37 (hc : IsCompact K) (hk : ∀ x ∈ K, H37 x)
    (r : Jet37 f a b v) (q : Jet37 g u w v)
    (z : ∀ x ∉ K, f x = 0) (t : ∀ x ∉ K, a x = 0) (y : ∀ x ∉ K, b x = 0) :
    (∫ x, f x * w x) = ∫ x, b x * g x := by
  rw [parts37 hc hk z t r.f0 q.f1 r.f1 q.f2 r.d0 q.d1,
    parts37 hc hk t y r.f1 q.f0 r.f2 q.f1 r.d1 q.d0,neg_neg]

end Spec
end Estimate
end MX19
