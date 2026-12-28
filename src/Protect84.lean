import Guard84
import Far84

open Finset Filter
noncomputable section
namespace MX84
open MX Real MX83
open MX19
open MX48 (Ax moduli bands band Qs low tile oriented Perm cut rough)
open MX77 (m0 breadth)
open MX55 (size)
open scoped FourierTransform ComplexConjugate Classical
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 20000
variable {H X M N m n p q r g t a b k s w v l u i j d W : ℕ}
variable {P Q S : Finset ℕ} {G A B U : ℝ}
variable {e : Ax} {y x : Four} {δ : Bool} {hw : 0<W} {κ : Key}

variable {R : ℕ} {hq : ∀ q ∈ Q,1<q}
def protect84 (f : Geom84 H (e,δ) d) :
    Window (cover H X e δ l hw κ hq d) R :=
  {outer R with
    W := fun t => (ns e δ).val t.2.1 * (if t.2.2.Coprime t.1.natAbs then (ks e δ).val t.2.2 else 0)
    pos := by
      intro t _
      apply mul_nonneg (ContDiffBump.nonneg _)
      split
      · exact ContDiffBump.nonneg _
      · exact le_rfl
    major := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨hr,hu,hk,hrough⟩ := rec84 (i:=(e,δ)) hx
      have he := Nat.le_of_mul_le_mul_right (hu.trans (narrow84 f)) (Qs d).pos
      have hc : x.k.Coprime x.r.natAbs := by
        by_cases h : x.k=1
        · rw [h];exact Nat.coprime_one_left _
        exact MX49.short_cp (by omega) hrough (by omega) he
      change 1 ≤ (ns e δ).val x.n * (if x.k.Coprime x.r.natAbs then (ks e δ).val x.k else 0)
      rw [if_pos hc]
      exact (outer (h:=cover H X e δ l hw κ hq d) R).major _ (mem_image_of_mem _ hx)}

def guardedFee (H X : ℕ) (e : Ax) (δ : Bool) (l : ℕ) (hw : 0<W) (κ : Key)
    (hq : ∀ q ∈ Q,1<q) (d : ℕ) :=
  let h := cover H X e δ l hw κ hq d
  let R := radius H e δ d
  let a := outer (h:=h) R
  Real.sqrt ((((records h R).image Rec.key).card:ℝ) *
    (a.B^2 * enlarged h (ms e).test X R a.T
      (fun t => (ns e δ).val t.2.1 * (if t.2.2.Coprime t.1.natAbs then (ks e δ).val t.2.2 else 0))))

theorem guard_energy (f : Geom84 H (e,δ) d) (hq : ∀ q ∈ Q, 1 < q) (hc : ∀ q∈Q, X.Coprime q) :
    energy (cell H X e δ l hw κ) X (band Q d) ≤ chargeWindow (ms e).test X (protect84 (X:=X) (l:=l) (hw:=hw) (κ:=κ) (hq:=hq) (R:=radius H e δ d) f) := by
  let c := cover H X e δ l hw κ hq d
  have hq' : ∀ q∈band Q d, 1<q ∧ X.Coprime q := fun q ht =>
    ⟨hq q (mem_filter.mp ht).1,hc q (mem_filter.mp ht).1⟩
  apply (enlarge c hq').trans
  have hp := smooth (d:=d) (κ:=κ) (hw:=hw) (H:=H) (X:=X) (e:=e) (δ:=δ) (l:=l) hq
  have he := congrArg Complex.re (poisson_first c _ hp X)
  rw [Complex.ofReal_re] at he
  rw [he]
  exact (charge_le c _ X (radius H e δ d) hp).trans
    (window_le _ _ (protect84 (X:=X) (l:=l) (hw:=hw) (κ:=κ) (hq:=hq) (R:=radius H e δ d) f) (independent84 H X e δ l hw κ))


theorem guard_first (f : Geom84 H (e,δ) d) (a:MX53.Room H) (hv:size3 e δ≤H) (hq:∀ q∈Q,1<q) (hc:∀ q∈Q,X.Coprime q)
    (hk : κ∈(grid H X e δ l hw).good (Labels.lower H) t)
    (hh : size H 191 < total (cell H X e δ l hw κ) (band Q d) X t) :
    4*price H e δ d < chargeWindow (ms e).test X (protect84 (X:=X) (l:=l) (hw:=hw) (κ:=κ) (hq:=hq) (R:=radius H e δ d) f) := by
  by_contra! fail
  have hu := rect_cell (full_label H X e δ l hw) κ
  have hcell (x:Four) (he:x∈cell H X e δ l hw κ) : 1≤x.prod ∧ x.prod ≤t := by
    have := (mem_filter.mp hk).2 x he
    omega
  have hi := first_square hu hcell X (band Q d)
  apply hh.not_ge
  apply hi.trans
  apply le_trans _ (one_price a (M:=m0 e) (N:=(ns e δ).n) hv (Qs d).pos)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  have hp : 0≤energy (cell H X e δ l hw κ) X (band Q d) := by
    unfold energy; exact sum_nonneg fun _ _ => sq_nonneg _
  have hl := a.pos
  exact mul_le_mul (mul_le_mul (MX50.q_count Q d) (beta_cost a X e δ l hw κ)
    (by unfold beta2;positivity) (by positivity)) ((guard_energy f hq hc).trans fail) hp (by positivity)


theorem guard_bill (f : Geom84 H (e,δ) d) (a : MX53.Room H) (hv : size3 e δ ≤ H) (hX : X < 2*H)
    (hq : ∀ q ∈ Q,1<q) (hc : ∀ q∈Q,X.Coprime q) (hr : logScale H^400 ≤ ratio H e δ d)
    (hk : κ∈(grid H X e δ l hw).good (Labels.lower H) t)
    (hh : size H 191 < total (cell H X e δ l hw κ) (band Q d) X t) :
    3*price H e δ d < zfee H X e δ l hw κ hq d + cfee H X e δ l hw κ hq d + guardedFee H X e δ l hw κ hq d := by
  have hu := guard_first f a hv hq hc hk hh
  have hn := (paired_le (d:=d) (l:=l) a hv hX hw κ hq (radius H e δ d)).trans (fee_le a hr le_rfl)
  change 4*price H e δ d < zfee H X e δ l hw κ hq d + cfee H X e δ l hw κ hq d +
    (‖paired (cover H X e δ l hw κ hq d) (ms e).test X (fun q u v => near q (radius H e δ d) u v)‖ +
      guardedFee H X e δ l hw κ hq d) at hu
  linarith only [hu,hn]


open MX48 (slope moduli_gt)
open MX50 (width)
theorem obstruction84 (B : ℝ) (w : MX19.Estimate.Spec.Weil42) (ls : MX54.LS) (sw : MX79.SW) (abl : Positive83) :
    ∀ᶠ H : ℕ in atTop, ∀ {X t d : ℕ},
    H ≤ X → X < 2*H → t ≤ H/2 → d ∈ bands (moduli H X B) →
    3*MX76.quota H B <
      ∑ q∈band (moduli H X B) d, |MX72.signed H X t q (MX78.outside H)| →
    ∃ e ∈ MX78.stayed H t, ∃ σ : Perm, ∃ y : Four, ∃ δ : Bool,
      let f := oriented e σ
      Setup H t B f y ∧
      Lengths H f δ d (slope y y.u) (slope y y.j+slope y y.k) (slope y y.v) ∧
      ((H:ℝ)/logScale H^20 < 16 * (size3 f δ:ℝ) ∧ size3 f δ ≤ H) ∧
      (∀ q, MX72.unitSum H X t q e = halfCell H X t q f true + halfCell H X t q f false) ∧
      ∃ l ∈ layers, ∃ hw : 0 < width H, ∃ κ ∈ (grid H X f δ l hw).good (Labels.lower H) t,
      let hq := moduli_gt H X B
      size H 191 < total (cell H X f δ l hw κ) (band (moduli H X B) d) X t ∧
      2*price H f δ d < dfee H X f δ l hw κ hq d ∧
      2*price H f δ d < guardedFee H X f δ l hw κ hq d := by
  have hi : ∀ᶠ H in atTop, MX54.Can H := MX54.interpolation
  have hp : MX54.SW := MX54.exclude (MX69.old_intervals (MX83.sw69 sw))
  filter_upwards [final84 B w ls sw abl,hp,MX53.room53,hi,MX50.divs,MX54.regular,
    MX52.tight_eventually,MX52A.prep (le_refl MX52.order)] with H ha hsw a hc hdiv hr htight hprep
  intro X t d hx hu ht hd hb
  obtain ⟨e,he,σ,y,δ,hy,hs,hv,hq,l,hl,hw,κ,hk,htot,hbig⟩ := ha hx hu ht hd hb
  refine ⟨e,he,σ,y,δ,hy,hs,hv,hq,l,hl,hw,κ,hk,htot,hbig,?_⟩
  let i := (oriented e σ,δ)
  let f : Geom84 H i d := ⟨_,_,_,hs,hv.2,hv.1,a⟩
  have ctx : Ctx84 H i d X := ⟨a,⟨f⟩,hx,hu,hdiv,hr,htight,hc,w,hprep⟩
  have hz : cfee H X (oriented e σ) δ l hw κ (moduli_gt H X B) d ≤ price H (oriented e σ) δ d / 2 :=
    corr_bound (l:=l) ctx hw κ (moduli_gt H X B)
  have hcp : ∀ q ∈ moduli H X B, X.Coprime q := fun _ h => (mem_filter.mp h).2.2.1
  have hg := guard_bill f a hv.2 hu (moduli_gt H X B) hcp hs.rate hk htot
  have hez : zfee H X (oriented e σ) δ l hw κ (moduli_gt H X B) d ≤ price H (oriented e σ) δ d / 2 :=
    zero84 ls hsw a hy hv.2 hs.rate hx hu hw κ (moduli_gt H X B)
  linarith only [hg,hz,hez]


end MX84

