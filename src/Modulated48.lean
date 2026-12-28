import Seven26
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

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {X P s r m : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z : ℝ}
variable {F : Sheet} {a : ℕ → ℂ} {φ : Test}
/-- The Fourier parameter is paid pointwise, with no measurable spectral choices. -/
theorem modulated48 (ξ : Plane) (v w : ℕ → ℂ) (cutoff : ℝ → ℂ)
    (dom : Domain X P s D S Y Z)
    (hv : ∀ d ∈ D, ‖v d‖ ≤ 1) (hw : ∀ l ∈ S, ‖w l‖ ≤ 1)
    (loc : ∀ d ∈ D, ∀ l ∈ S, Localisation (s*P) (X*d) l (modulate φ (ξ 0)) cutoff)
    (A : ℝ → Ω → ℕ → ℕ → ℂ)
    (entry : ∀ t, ∀ d ∈ D, ∀ l ∈ S,
      geometricSide (s*P) (klSigned sgn) (shiftTest cutoff t) (X*d) l =
        ∫ o, A t o (X*d) l ∂μ)
    (int : ∀ t, ∀ d ∈ D, ∀ l ∈ S, Integrable (fun o => A t o (X*d) l) μ)
    (sh : Shells μ) (e : Schedule m)
    (pieces : ∀ t o, ∃ fee, Input X P s r D S Y Z (e.raw ξ t (sh.j o)) e
      (sh.j o) t (twistL v X t) (twistR w t) (A t o) fee) :
    ‖seven (s*P) X sgn D S v w (modulate φ (ξ 0))‖ ≤
      (sh.count*2*(e.B*e.H)*(2*target D X P r Y Z)) * ∫ t, poly23 φ m ξ t := by
  have hx := dom.hx
  have hd (i : ℕ) (h : i ∈ D) := (dom.left i h).1
  have hs (i : ℕ) (h : i ∈ S) := (dom.right i h).1
  let G := fun t => geometricSide (s*P) (klSigned sgn) (shiftTest cutoff t)
  let K := fun t i j => 𝓕 (modulate φ (ξ 0)).f t * (chi t i * chi t j * G t i j)
  have hm (d : ℕ) (h₁ : d ∈ D) (l : ℕ) (h₂ : l ∈ S) :=
    local_mellin (Nat.mul_pos hx (hd d h₁)) (hs l h₂) (klSigned sgn) (loc d h₁ l h₂)
  rw [seven,contract_integral _ K (μ:=volume)
      (fun d h₁ l h₂ => (hm d h₁ l h₂).2) (fun d h₁ l h₂ => (hm d h₁ l h₂).1)]
  let R := 2*target D X P r Y Z
  let B := sh.count*2*(e.B*e.H)*R
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((poly_int φ m ξ).1.const_mul B)
  filter_upwards with t
  have he : contract D S X v w (K t) =
      𝓕 (modulate φ (ξ 0)).f t * contract D S X (twistL v X t) (twistR w t) (G t) := by
    simp only [contract,mul_sum,twistL,twistR,star_mul,star_star,K]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro l _
    ring
  have vt (i : ℕ) (h : i ∈ D) : ‖twistL v X t i‖ ≤ 1 := by
    simpa only [twistL,chi,norm_mul,Circle.norm_coe,mul_one] using hv i h
  have wt (l : ℕ) (h : l ∈ S) : ‖twistR w t l‖ ≤ 1 := by
    simpa only [twistR,chi,norm_mul,norm_star,Circle.norm_coe,mul_one] using hw l h
  let L := e.B*e.H*R*(freq ξ t)^m
  have hr : 0 ≤ R := (eight_nn ..).trans (compare8 D X P r dom.hy dom.hz)
  have h₀ := e.hh
  have h₁ := e.hb
  have hl : 0 ≤ L := by unfold L freq; positivity
  have hu : ‖contract D S X (twistL v X t) (twistR w t) (G t)‖ ≤ sh.count*2*L := by
    rw [contract_integral _ (A t) (entry t) (int t)]
    apply le_trans _ (mul_le_mul_of_nonneg_right sh.full.2 hl)
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (sh.full.1.mul_const L)
    filter_upwards with o
    obtain ⟨_,h⟩ := pieces t o
    have hb := h.make.bound dom (e.nn _ _) vt wt
    apply ((hb.1.bound hx vt).trans hb.2.2).trans
    rw [← mul_assoc]
    have hc := e.cost ξ t (sh.j o)
    have hh := (mul_le_mul_of_nonneg_right hc (eight_nn D X P r Y Z)).trans
      (mul_le_mul_of_nonneg_left (compare8 D X P r dom.hy dom.hz) (by unfold freq; positivity))
    exact hh.trans (le_of_eq (by unfold L R Shells.price; ring))
  rw [he,norm_mul]
  apply (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans
  exact le_of_eq (by unfold B L poly23 freq; ring)

variable {H : ℕ} {U L E : ℝ} {b : Budget H U L} {he : 0 ≤ E}
set_option maxRecDepth 12000 in
theorem at_modulated48 (ξ : Plane) (v w : ℕ → ℂ) (cutoff : ℝ → ℂ)
    (d : RangeData X P s H D S Y Z)
    (hv : ∀ d ∈ D, ‖v d‖ ≤ 1) (hw : ∀ l ∈ S, ‖w l‖ ≤ 1)
    (loc : ∀ d ∈ D, ∀ l ∈ S, Localisation (s*P) (X*d) l φ cutoff)
    (A : ℝ → Ω → ℕ → ℕ → ℂ)
    (entry : ∀ t, ∀ d ∈ D, ∀ l ∈ S,
      geometricSide (s*P) (klSigned sgn) (shiftTest cutoff t) (X*d) l =
        ∫ o, A t o (X*d) l ∂μ)
    (int : ∀ t, ∀ d ∈ D, ∀ l ∈ S, Integrable (fun o => A t o (X*d) l) μ)
    (tiles : Tiles μ (s*P)) {q : Test} (hp : 4^224*lineMass q 224 ≤ U)
    (hφ : ∃ c : ℝ, ∀ u, φ.f u = q.f (u+c))
    (pieces : ∀ t o, ∃ fee, Source X P s r D S Y Z b he (tiles.j o) t (freq ξ t)
      (twistL v X t) (twistR w t) (A t o) fee) :
    ‖seven (s*P) X sgn D S v w (modulate φ (ξ 0))‖ ≤
      (U^134*L^204)*(target D X P r Y Z * E) * (1+‖ξ‖)^224 := by
  have hj := b.up
  have hl := b.pos
  have h₀ := he
  apply (modulated48 (φ:=φ) (r:=r) ξ v w cutoff d.dom hv hw (fun d hd j hj => (loc d hd j hj).turn (ξ 0)) A entry int tiles.shells (b.plan E he) ?_).trans
  · have hc := b.coeff tiles d.size he
    have ht : 0 ≤ target D X P r Y Z := by unfold target; positivity
    obtain ⟨c,hc'⟩ := hφ
    have hm := (poly_int φ 224 ξ).2
    rw [translate_mass φ q c hc'] at hm
    have hnn : 0 ≤ (∫ t, poly23 φ 224 ξ t) := integral_nonneg fun _ => by unfold poly23; positivity
    have h₂ : (2:ℝ) ≤ U := by linarith [b.sml.1]
    change tiles.shells.count*2*((b.plan E he).B*(b.plan E he).H)*
      (2*target D X P r Y Z)*(∫ t, poly23 φ 224 ξ t) ≤ _

    apply le_trans (b:=U^132*L^204*E*(U*target D X P r Y Z)*(U*(1+‖ξ‖)^224))
    · exact mul_le_mul (mul_le_mul hc (mul_le_mul_of_nonneg_right h₂ ht)
          (by positivity) (by positivity)) (hm.trans
        (mul_le_mul_of_nonneg_right hp (by positivity))) hnn (by positivity)
    generalize (1+‖ξ‖)^224 = w₀
    exact le_of_eq (by ring)
  intro t o
  obtain ⟨fee,h⟩ := pieces t o
  exact ⟨fee,h.build d ξ⟩

namespace Spec


set_option maxRecDepth 14000 in
theorem uniform48 {ε β : ℝ} (heps : 0 < ε) (hb : 0 ≤ β) (mother g : Test)
    (K B W : ℝ) (hk : 0 ≤ K) (hw : 0 ≤ W) (jp : PoissonJ) (ig : Integrable (gauss 1)) :
    ∀ᶠ H : ℕ in atTop,
    ∀ {X P s r : ℕ} {sgn : ℤ} {D S : Finset ℕ} {Y Z R₀ : ℝ} {φ : Test}
    (v : ℕ → ℂ) (l : ℤ) (cutoff : ℝ → ℂ)
    (_hR : 0 ≤ R₀) (_ax : Geometry X P s r H D S Y Z g)
    (_hv : ∀ d ∈ D, ‖v d‖ ≤ 1)
    (_loc : ∀ d ∈ D, ∀ u ∈ S, Localisation (s*P) (X*d) u φ cutoff)
    (_hφ : ∃ c : ℝ, ∀ u, φ.f u = mother.f (u+c))
    (a : Atlas (s*P) ε K B W)
    (_raw : Reverse a sgn cutoff)
    (_waves : Waves a (slack ε H) (spread ε β H) (exceptional Y Z R₀)),
    ∀ ξ : Plane, ‖seven (s*P) X sgn D S v (rightTwist (axisWeight g Y r l) (ξ 1)) (modulate φ (ξ 0))‖ ≤
      ((H:ℝ)^(ε+(204:ℕ)*β)*(target D X P r Y Z * exceptional Y Z R₀)) * (1+‖ξ‖)^224 := by
  filter_upwards [ready heps hb (4^224*lineMass mother 224),enough heps hk,
    prepare heps K B W g] with H init en pr
  obtain ⟨hH,hq,b⟩ := init
  intro X P s r sgn D S Y Z R₀ φ v l cutoff hR ax hv loc hφ a raw waves ξ
  have hy := ax.d.dom.hy
  have hz := ax.d.dom.hz
  have he : 0 ≤ exceptional Y Z R₀ := by unfold exceptional;positivity
  have val (t : ℝ) (d : ℕ) (hd : d ∈ D) (u : ℕ) (hu : u ∈ S) :=
    assemble raw waves b he hk (Nat.mul_pos ax.d.dom.hx (ax.d.dom.left d hd).1)
      (ax.d.dom.right u hu).1 t
  have hu (i : ℕ) (hi : i ∈ S) : ‖axisWeight g Y r l i‖ ≤ 1 := by
    rw [axisWeight,Test.sample,norm_mul,Circle.norm_coe,one_mul]
    exact ax.unit i hi
  have hw' (i : ℕ) (hi : i ∈ S) : ‖rightTwist (axisWeight g Y r l) (ξ 1) i‖ ≤ 1 := by
    simpa only [rightTwist,osc23,norm_mul,norm_star,Circle.norm_coe,mul_one] using hu i hi
  apply (at_modulated48 (r:=r) ξ v _ cutoff ax.d hv hw' loc a.value
    (fun t d hd i hi => (val t d hd i hi).2) (fun t d hd i hi => (val t d hd i hi).1)
    (tiles _) hq hφ (fun t i => panels ax en hw pr jp ig waves b he t (ξ 1) (twistL v X t) l i)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (absorb heps hH (by decide)) (by unfold target; positivity)

end Spec

end Estimate
end MX19
