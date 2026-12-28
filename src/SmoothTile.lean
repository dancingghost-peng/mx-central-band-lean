import Physical
import ShortPair
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open MeasureTheory Real FourierTransform Filter Set
open scoped FourierTransform SchwartzMap Topology ContDiff Interval Convolution
noncomputable section
namespace MX18
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem sample_nice (p : Test) {Y : ℝ} (hy : 0 < Y) (α : ℝ)
    {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) :
    Nice (fun x => p.sample Y α x * g (Real.log (x/Y))) := by
  obtain ⟨s,hc,hs⟩ := exists_compact_iff_hasCompactSupport.mpr p.cp
  let k := (fun u => Y*Real.exp u) '' s
  have hk : IsCompact k := hc.image (by fun_prop)
  have hz (x : ℝ) (hx : x ∉ k) : p.sample Y α x * g (Real.log (x/Y)) = 0 := by
    unfold Test.sample Test.read
    split
    · next h =>
      have he : Real.log (x/Y) ∉ s := fun hm =>
        hx ⟨_,hm,by dsimp only; rw [Real.exp_log h]; field_simp⟩
      rw [hs _ he]; ring
    · ring
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,exists_compact_iff_hasCompactSupport.mp ⟨k,hk,hz⟩⟩
  intro x
  by_cases hx : x ∈ k
  · have hv : 0 < x := by
      obtain ⟨u,_,rfl⟩ := hx
      positivity
    have hcast : ContDiff ℝ ∞ (Complex.ofReal) := Complex.ofRealCLM.contDiff
    have hn : x/Y ≠ 0 := by positivity
    have hn' : ((x/Y:ℝ):ℂ) ≠ 0 := by exact_mod_cast hn
    have hp := p.sm
    have hf : ContDiffAt ℝ ∞ (fun x : ℝ =>
        (𝐞 (α*x):ℂ) * (((x/Y:ℝ):ℂ)⁻¹ * p.f (Real.log (x/Y))) * g (Real.log (x/Y))) x := by
      simp only [fourierChar_apply]
      fun_prop (disch:=assumption)
    apply hf.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hv] with u hu
    simp [Test.sample,Test.read,div_pos hu hy]
  · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with u hu
    exact hz u hu

theorem convolution_smooth (w : Test) {K : ℝ → ℂ} (hk : Continuous K) :
    ContDiff ℝ ∞ (fun x => ∫ t, K (x+t)*w.f t) := by
  let f := fun t => w.f (-t)
  have hc : HasCompactSupport f := w.cp.comp_homeomorph (Homeomorph.neg ℝ)
  have hf : ContDiff ℝ ∞ f := w.sm.comp contDiff_id.neg
  let L := ContinuousLinearMap.mul ℝ ℂ
  have he : (fun x => ∫ t, K (x+t)*w.f t) = (f ⋆[L,volume] K) := by
    funext x
    rw [convolution_def,← integral_neg_eq_self (fun t => L (f t) (K (x-t))) volume]
    simp [L,f,mul_comm]
  rw [he]
  exact hc.contDiff_convolution_left L hf hk.locallyIntegrable

theorem tile_ready {K : ℝ → ℂ} (hk : ContDiff ℝ ∞ K) (p q : Test)
    {Y : ℝ} (hy : 0 < Y) (z α β : ℝ) (c : ℕ) (S : Finset ℤ)
    (hs : ∀ i : ℤ, i ∉ S → p.read (i/Y) = 0) :
    PSReady (tile K p q Y z α β c) S := by
  refine ⟨?_,?_,?_⟩
  · intro x
    exact sample_nice q hy β (g:=fun v => K (z+Real.log (x/Y)+v)*(p.sample Y α x/c))
      (by fun_prop)
  · intro n
    let w := q.twist (Y*(β-n))
    let g := fun u => (Y:ℂ)/c * ∫ v, K (z+u+v)*w.f v
    have hh : partialY (tile K p q Y z α β c) n =
        fun x => p.sample Y α x * g (Real.log (x/Y)) := by
      funext x
      unfold partialY tile
      rw [axis q hy β n (fun v => K (z+Real.log (x/Y)+v)*(p.sample Y α x/c))]
      change (Y:ℂ) * (∫ v, w.f v * (K (z+Real.log (x/Y)+v)*(p.sample Y α x/c))) = _
      unfold g
      simp only [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with v
      ring
    rw [hh]
    have hv := convolution_smooth w hk.continuous
    have hs' : ContDiff ℝ ∞ g :=
      contDiff_const.mul (hv.comp (contDiff_const.add contDiff_id))
    exact sample_nice p hy α hs'
  · intro i hi y
    simp [tile,Test.sample,hs i hi]

theorem smooth_regular {K : ℝ → ℂ} (hk : ContDiff ℝ ∞ K) (p q : Test)
    (hq : ∀ x, q.read x = star (p.read x)) (b : Scale) (level d e : ℕ) (a : ℤ) (S : Finset ℕ)
    (hs : ∀ i : ℤ, i ∉ intSet S → p.read (i/b.Y) = 0) :
    Regular level K p q b d e a S := by
  refine ⟨fun _ => tile_ready hk p q b.hy _ _ _ _ _ hs,?_⟩
  intro u j hj x
  simp [Scale.opened,tile,Test.sample,hq,hs j hj]
end MX18
