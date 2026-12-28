import Lines
open MeasureTheory Real FourierTransform
open scoped FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1200000

def Test.scale (p : Test) (a : ℝ) : Test where
  f u := (Real.exp (a*u):ℂ) * p.f u
  sm := by
    have hcast : ContDiff ℝ ∞ (Complex.ofReal) := Complex.ofRealCLM.contDiff
    have h := p.sm
    fun_prop
  cp := p.cp.mul_left (f:=fun u => (Real.exp (a*u):ℂ))

def translate (m : ℝ → ℂ) (z w : ℝ) : ℂ := m w * (𝐞 (-(z*w)) : ℂ)

/-- H(x)=K(exp(x/2)), a=-σ/2 and m(w)=2 K̂(σ+4πiw).
Weak inversion is tested on a single compact function. -/
structure Vertical (H m : ℝ → ℂ) (a : ℝ) (n : ℕ) (C : ℝ) : Prop where
  cont : Continuous m
  symbol : SymbolBound m n C
  inversion : ∀ (z : ℝ) (g : Test),
    (∫ v, H (z+v) * g.f v) =
    (Real.exp (a*z):ℂ) * ∫ w, translate m z w * 𝓕 (g.scale a).f w

def integral2 (H : ℝ → ℂ) (p q : Test) (z s t : ℝ) : ℂ :=
  ∫ u, (p.twist s).f u * ∫ v, H (z+u+v) * (q.twist t).f v

variable {H m : ℝ → ℂ} {a C : ℝ} {n : ℕ}

theorem translate_bound (h : Vertical H m a n C) (z : ℝ) :
    SymbolBound (translate m z) n C := by
  intro w
  rw [translate,norm_mul,Circle.norm_coe,mul_one]; exact h.symbol w

theorem exchange {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ w, 𝓕 f w * g w) = ∫ u, f u * 𝓕 g u := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ)
    continuous_fourierChar continuous_inner hf hg

theorem Vertical.int (h : Vertical H m a n C) (z : ℝ) (g : Test) :
    Integrable (fun w => translate m z w * 𝓕 g.f w) := by
  have hF : Integrable (𝓕 g.f) := (𝓕 g.sch).integrable
  have ht : Continuous (translate m z) := by
    have := h.cont
    unfold translate
    simp only [fourierChar_apply]
    fun_prop
  apply (hF.norm.const_mul C).mono' (ht.aestronglyMeasurable.mul hF.aestronglyMeasurable)
  filter_upwards with w
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (norm_nonneg _)
    (one_le_pow₀ (by simp : 1 ≤ 1+|w|) (n:=n))).trans (translate_bound h z w)) (norm_nonneg _)

theorem Vertical.separate (h : Vertical H m a n C) (p q : Test) (z s t : ℝ) :
    integral2 H p q z s t =
      (Real.exp (a*z):ℂ) * pair (translate m z) (p.scale a) (q.scale a) s t := by
  let f := (p.scale a).twist s
  let g := (q.scale a).twist t
  let G := fun w => translate m z w * 𝓕 g.f w
  have hg : ((q.twist t).scale a).f = g.f := by
    funext v
    simp only [Test.scale,Test.twist,g]
    ring
  have hp : pair (translate m z) (p.scale a) (q.scale a) s t = ∫ u, f.f u * 𝓕 G u := by
    rw [← exchange f.int (h.int z g)]
    apply integral_congr_ae
    filter_upwards with w
    unfold f g Test.wave
    ring
  rw [hp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have hz : (∫ w, translate m (z+u) w * 𝓕 g.f w) = 𝓕 G u := by
    rw [Real.fourier_real_eq]
    apply integral_congr_ae
    filter_upwards with w
    simp only [G,translate,add_mul,neg_add,AddChar.map_add_eq_mul,Circle.coe_mul,Circle.smul_def,
      smul_eq_mul,mul_comm w u]
    ring
  rw [h.inversion (z+u),hg,hz,mul_add,Real.exp_add,Complex.ofReal_mul]
  simp only [f,Test.twist,Test.scale]
  ring
end MX18
