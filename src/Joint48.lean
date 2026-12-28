import Modulated48
import EndPNT47
open MeasureTheory Filter Set Real
open scoped Topology UpperHalfPlane ENNReal ContDiff
noncomputable section
namespace MX19.Estimate.Spec
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000
open MX18 MX Finset
theorem equation8Joint {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (K B W : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (jp : PoissonJ) (ig : Integrable (gauss 1)) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (a : Literature (s*P) (ε/3) K B W)
    (_raw : Corrected a.lib sgn cutoff)
    (_disc : ∀ t i, ∀ k ∈ (a.lib.level i).d.f.I,
      Wave (slack (ε/3) H) (spread (ε/3) 0 H) (exceptional Y Z ((K₀*P)^2/X)) t i.1 (a.lib.discTest cutoff sgn i t k))
    (_line : ∀ t u, Wave (slack (ε/3) H) (spread (ε/3) 0 H) (exceptional Y Z ((K₀*P)^2/X)) t (boxJ u)
      (transformE cutoff sgn t u)),
    ∀ ξ : Plane, ‖seven (s*P) X sgn D S v (rightTwist (axisWeight g Y r l) (ξ 1)) (modulate φ (ξ 0))‖ ≤
      ((H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z) * (1+‖ξ‖)^224 := by
  have he : 0 < ε/3 := by positivity
  have ht := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [uniform48 he (le_refl 0) mother g K B W hk hw jp ig,
    ht.eventually (eventually_ge_atTop 2)] with H h hc
  intro X P s r sgn D S Y Z K₀ J B₀ F₀ φ v l cutoff hx hj hJ hr hR ax hv loc hφ a raw disc cont ξ
  have h0 : 0 ≤ (K₀*P)^2/X := by positivity
  have h1 := h v l cutoff h0 ax hv loc hφ (a.lib.toAtlas cutoff sgn) (raw.inverse ax.sf).reverse ⟨disc,cont⟩ ξ
  rw [mul_zero,add_zero] at h1
  apply h1.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (scale_printed D H X P r hx (by have := ax.large; omega) hj hJ hc
    ax.d.dom.hy ax.d.dom.hz hr h0 hR).trans
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (H:ℝ)),
    show ε/3*(↑(3:ℕ):ℝ) = ε by push_cast;ring]

theorem final_eightJoint {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (K G W D₀ : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (hD : 1 ≤ D₀) (q₀ : Test)
    (st : Stirling G) (origin : Positive65) (sp : Formulae (delta (ε/3))) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (a : BasisPack (s*P) (ε/3) K W)
    (_raw : Corrected (a.attach st (from_positive st origin)).lib sgn cutoff)
    (_grade : Graded (a.attach st (from_positive st origin)).lib)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ∀ ξ : Plane, ‖seven (s*P) X sgn D S v (rightTwist (axisWeight g Y r l) (ξ 1)) (modulate φ (ξ 0))‖ ≤
      ((H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z) * (1+‖ξ‖)^224 := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨C,hC,hr'⟩ := uniform_ratio (delta_pos he)
  have hcp : 0 ≤ maxPrice C := le_max_of_le_left (by positivity)
  filter_upwards [equation8Joint heps mother g K (chargeM G) W hk hw actualPoisson gaussian27,
    prepared he hcp hD q₀] with H h pr
  intro X P s r sgn D S Y Z K₀ J B₀ F₀ φ v l cutoff hx hj hJ hr hR ax hv loc hφ a raw grade p fit tr cut
  let b : Prepared p cutoff (delta (ε/3)) C (slack (ε/3) H) (spread (ε/3) 0 H)
      (exceptional Y Z ((K₀*P)^2/X)) :=
    ⟨delta_pos he,min_le_left ..,hC,hr',pr fit tr,cut,sp⟩
  exact h v l cutoff hx hj hJ hr hR ax hv loc hφ (a.attach st (from_positive st origin)) raw
    (b.disc (a.attach st (from_positive st origin)).lib grade raw.sign) (b.line raw.sign)

theorem original_eightJoint {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (K G W D₀ : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (hD : 1 ≤ D₀) (q₀ : Test)
    (st : GammaStrip G) (origin : BK6Input) (sp : BK313) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (a : BasisPack (s*P) (ε/3) K W)
    (_raw : Corrected (a.attach st.build (from_positive st.build origin.feed)).lib sgn cutoff)
    (_grade : Graded (a.attach st.build (from_positive st.build origin.feed)).lib)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ∀ ξ : Plane, ‖seven (s*P) X sgn D S v (rightTwist (axisWeight g Y r l) (ξ 1)) (modulate φ (ξ 0))‖ ≤
      ((H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z) * (1+‖ξ‖)^224 := by
  exact final_eightJoint heps mother g K (enlarged G) W D₀ hk hw hD q₀ st.build origin.feed
    (sp.feed (by positivity : 0 < ε/3))

theorem series_eightJoint {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (K G W D₀ : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (hD : 1 ≤ D₀) (q₀ : Test)
    (st : GammaStrip G) (sp : BK313) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (a : BasisPack (s*P) (ε/3) K W)
    (_raw : Corrected (a.attach st.build (from_positive st.build series_bk6.feed)).lib sgn cutoff)
    (_grade : Graded (a.attach st.build (from_positive st.build series_bk6.feed)).lib)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ∀ ξ : Plane, ‖seven (s*P) X sgn D S v (rightTwist (axisWeight g Y r l) (ξ 1)) (modulate φ (ξ 0))‖ ≤
      ((H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z) * (1+‖ξ‖)^224 := by
  exact original_eightJoint heps mother g K G W D₀ hk hw hD q₀ st series_bk6 sp

theorem uniform_eightJoint {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (K W D₀ : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (hD : 1 ≤ D₀) (q₀ : Test)
    (sp : BK313) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (a : BasisPack (s*P) (ε/3) K W)
    (_raw : Corrected (a.attach stirling29 contours29).lib sgn cutoff)
    (_grade : Graded (a.attach stirling29 contours29).lib)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ∀ ξ : Plane, ‖seven (s*P) X sgn D S v (rightTwist (axisWeight g Y r l) (ξ 1)) (modulate φ (ξ 0))‖ ≤
      ((H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z) * (1+‖ξ‖)^224 := by
  exact series_eightJoint heps mother g K G29 W D₀ hk hw hD q₀ gamma_strip29 sp

theorem complete_eightJoint {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (K W D₀ : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (hD : 1 ≤ D₀) (q₀ : Test) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (a : BasisPack (s*P) (ε/3) K W)
    (_raw : Corrected (a.attach stirling29 contours29).lib sgn cutoff)
    (_grade : Graded (a.attach stirling29 contours29).lib)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ∀ ξ : Plane, ‖seven (s*P) X sgn D S v (rightTwist (axisWeight g Y r l) (ξ 1)) (modulate φ (ξ 0))‖ ≤
      ((H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z) * (1+‖ξ‖)^224 := by
  exact uniform_eightJoint heps mother g K W D₀ hk hw hD q₀ bk313_30

theorem spectral_eight31Joint (A : Spectral31) {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (D₀ : ℝ) (hD : 1 ≤ D₀) (q₀ : Test) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (_hs : sgn=1 ∨ sgn= -1)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ∀ ξ : Plane, ‖seven (s*P) X sgn D S v (rightTwist (axisWeight g Y r l) (ξ 1)) (modulate φ (ξ 0))‖ ≤
      ((H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z) * (1+‖ξ‖)^224 := by
  have he : 0 < ε/3 := by positivity
  let a := A.toSources31
  obtain ⟨K,b⟩ := a.uniform31 he
  filter_upwards [complete_eightJoint heps mother g K 1 D₀ (zero_le_one.trans b.hk) zero_le_one hD q₀]
    with H h
  intro X P s r sg D S Y Z K₀ J B₀ F₀ φ v l cutoff hx hj hJ hr hR ax hv loc hm hs p fit tr cut
  let m := A.matchOld _ ax.sf sg hs
  exact h v l cutoff hx hj hJ hr hR ax hv loc hm (a.build31 b sg ax.sf)
    (a.corrected31 b ax.sf m (A.inverse _ ax.sf sg hs) hs p cut)
    (a.grades31 b sg ax.sf) p fit tr cut

theorem joint_eight48 (L : Foundations43)
    (A : Arithmetic47)
    (R : References42)
    {ε : ℝ} (heps : 0 < ε) (mother g : Test)
    (D₀ : ℝ) (hD : 1 ≤ D₀) (q₀ : Test) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z K₀ J B₀ F₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hx : (X:ℝ) ≤ 2*H) (_hj : 0 < J) (_hJ : J^2 ≤ 2*P)
    (_hr : 0 ≤ B₀*F₀)
    (_hR : (K₀*P)^2/X ≤ (H:ℝ)^(ε/3)*(B₀*F₀)) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (_hs : sgn=1 ∨ sgn= -1)
    (p : Test)
    (_fit : Fit p H (ε/3) D₀ (((K₀*P)^2/X)/(Z*Y)))
    (_tr : ∃ c : ℝ, ∀ x, p.f x = q₀.f (x+c))
    (_cut : ∀ x, cutoff (Real.exp x) = p.f x),
    ∀ ξ : Plane, ‖seven (s*P) X sgn D S v (rightTwist (axisWeight g Y r l) (ξ 1)) (modulate φ (ξ 0))‖ ≤
      ((H:ℝ)^ε * printed D H P r J B₀ F₀ Y Z) * (1+‖ξ‖)^224 := by
  let D := L.spectral
  let G := (A.previous pnt44_unconditional).classical41 L.valence
  let B := D.decomp.blocks
  let T := (B.modes reg38).chain regular38 reg38 B.first40 (B.good41 G)
  let E := B.literature42 T R
  have t := inputs35 (cusp33 regular38) T.build.family
  exact spectral_eight31Joint (E.inputs32 t.1 t.2).spectral heps mother g D₀ hD q₀
end MX19.Estimate.Spec
