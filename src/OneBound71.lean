import OneOff71
import Box71
open Finset Filter
noncomputable section
namespace MX71.K1
open MX MX66 MX66G MX66J MX70
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 21000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {h : ℤ} {t z : UVJ}
theorem k_route70 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Single H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q)
        (a a' : Four) (T : Finset ℕ) (b : ℕ → ℝ),
        (∀ m ∈ T, (oneBox e).m.n ≤ m ∧ m ≤ 4*(oneBox e).m.n) →
        let i := oneBox e
        let F := oneLegs H X e a a'
        let S := MX48.band Q d
        let C := poly H 1200
        (∑ q ∈ S, |MX69.row F X q T b|)^2 ≤
          S.card * (∑ m ∈ T, b m^2) * (40*Real.log C) *
          (D*MX69.V i d/Real.log H^600 + (MX69.collect H X d i F middle).re) := by
  obtain ⟨D,hd,h⟩ := k_off70 base arith refs B
  refine ⟨16000*MX53.B^4+D+1,by positivity,?_⟩
  filter_upwards [h,MX71.K1.first69 ls sw,save,MX50.divs,poly_range 1200,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop 1)] with H h hf hg hτ hL hl
  intro e Q d X w hm hq hb hx hu hX a a' T b hT i F S C
  obtain ⟨⟨f⟩,ho⟩ := h w hm hq hb hx hu a a'
  have he := hf f hx hu a a' T b hT hq hX
  dsimp only at he
  rw [detach] at he
  apply he.trans
  have hc : 0 ≤ Real.log C := Real.log_nonneg (by exact_mod_cast (show 1 ≤ C from hL.1))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hv : 0 ≤ MX69.V i d := by unfold MX69.V;positivity
  exact merge hl hv rfl ho (k_diag70 f a a' hτ hg hu)

theorem k_finite70 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Single H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q)
        (a a' : Four) (T : Finset ℕ) (b : ℕ → ℝ),
        (∀ m ∈ T, (oneBox e).m.n ≤ m ∧ m ≤ 4*(oneBox e).m.n) →
        let i := oneBox e
        let F := oneLegs H X e a a'
        let S := MX48.band Q d
        let C := poly H 1200
        (∑ q ∈ S, |MX69.row F X q T b|)^2 ≤
          S.card * (∑ m ∈ T, b m^2) * (40*Real.log C) *
          (D*MX69.V i d/Real.log H^600 + (residual H X d i F).re) := by
  obtain ⟨D,hd,h⟩ := k_route70 base arith refs ls sw B
  obtain ⟨D',_,g⟩ := k_off70 base arith refs B
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [h,g,MX52A.prep (le_refl MX52.order),poly_range 1200,
    grow (by norm_num : (0:ℝ) < 53/100) 1 600] with H h g p hL ht
  intro e Q d X w hm hq hb hx hu hX a a' T b hT i F S C
  obtain ⟨f⟩ := (g w hm hq hb hx hu a a').1
  have he := h w hm hq hb hx hu hX a a' T b hT
  have hv : Real.log H^600 ≤ MX69.V i d := by
    rw [one_mul,Real.rpow_zero,mul_one] at ht
    exact ht.trans (volume f)
  have h0 : 0 < Real.log H := Real.log_pos f.h
  have h1 := (le_div_iff₀ (by positivity : 0 < Real.log H^600)).mpr
    (show 1*Real.log H^600 ≤ MX69.V i d by simpa)
  have h2 : (MX69.collect H X d i F middle).re - (residual H X d i F).re ≤ 1 := by
    rw [←Complex.sub_re]
    exact (Complex.re_le_norm _).trans
      (mid70 f p (k_pcard f a a') hL.1 hL.2)
  have hc : 0 ≤ Real.log C := Real.log_nonneg (by exact_mod_cast (show 1 ≤ C from hL.1))
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change D*MX69.V i d / Real.log H^600 + (MX69.collect H X d i F middle).re ≤ _
  rw [add_mul D,one_mul,add_div]
  linarith

theorem k_dual70 (f : Frame H (oneBox e) d) (dv : MX50.Divs H) (ht : Tiny H)
    (hx : H ≤ X) (hu : X < 2*H) (a b : Four) :
    Real.log H^600 * ‖dual H X d (oneBox e) (oneLegs H X e a b)‖ ≤
      MX69.V (oneBox e) d := by
  have hf : (oneLegs H X e a b).card ≤ (oneBox e).n.n := by
    rw [oneLegs,card_product]
    exact Nat.mul_le_mul (oneSize ..) (coreSize ..)
  have he : ((shortModes H (oneBox e) d).card:ℝ) ≤ 2*MX48.cut H := by
    rw [shortModes,MX49.Tile.card_freq,Nat.cast_mul,Nat.cast_ofNat]
    have hp : 0 ≤ MX48.cut H := by unfold MX48.cut;positivity
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr f.first_info.2.2.2.1).trans
      (Nat.floor_le hp)) (by positivity)
  have hc : 0 ≤ MX70.cost H (oneBox e) d := by unfold MX70.cost MX70.fee MX50.T;positivity
  apply le_trans _ (fee_bound f ht)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans
  have hp : 0 ≤ MX48.cut H := by unfold MX48.cut;positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (MX69.aux_count H X) (by positivity))
  rw [←nsmul_eq_mul,←sum_const]
  refine sum_le_sum fun c h => ?_
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right he hc)
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun k hk => charge f dv hf hx hu (mem_filter.mp h).2.1.pos hk

theorem k_main70 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Single H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q)
        (a a' : Four) (T : Finset ℕ) (b : ℕ → ℝ),
        (∀ m ∈ T, (oneBox e).m.n ≤ m ∧ m ≤ 4*(oneBox e).m.n) →
        let i := oneBox e
        let F := oneLegs H X e a a'
        let S := MX48.band Q d
        let C := poly H 1200
        (∑ q ∈ S, |MX69.row F X q T b|)^2 ≤
          S.card * (∑ m ∈ T, b m^2) * (40*Real.log C) *
          (D*MX69.V i d/Real.log H^600 - 2*(cross H X d i F).re) := by
  obtain ⟨D,hd,h⟩ := k_finite70 base arith refs ls sw B
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [h,tiny,MX50.divs,MX49.small B,poly_range 1200] with H h hg dv hs hL
  intro e Q d X w hm hq hb hx hu hX a a' T b hT i F S C
  obtain ⟨f⟩ := w.make hs hm hq hb
  have he := h w hm hq hb hx hu hX a a' T b hT
  have h0 : 0 < Real.log H := Real.log_pos f.h
  have h2 : (dual H X d i F).re ≤ MX69.V i d / Real.log H^600 :=
    (Complex.re_le_norm _).trans ((le_div_iff₀' (by positivity)).mpr (k_dual70 f dv hg hx hu a a'))
  have hc : 0 ≤ Real.log C := Real.log_nonneg (by exact_mod_cast (show 1 ≤ C from hL.1))
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change D*MX69.V i d / Real.log H^600 + (residual H X d i F).re ≤ _
  rw [bothCenters,Complex.sub_re,show ((2:ℂ)*cross H X d i F).re =
      2*(cross H X d i F).re by simp [two_mul],add_mul D,one_mul,add_div]
  linarith

theorem k_labels {a b : Four} (ht : t ∈ oneLegs H X e a b) :
    (oneBox e).n.n ≤ pn t ∧ pn t ≤ 4*(oneBox e).n.n ∧
    MX48.rough (MX48.cut H) (pn t) ∧ (pn t).Coprime X := by
  obtain ⟨hp,hj⟩ := mem_product.mp ht
  obtain ⟨⟨lp,up⟩,rp,xp⟩ := oneOK a b hp
  obtain ⟨⟨lj,uj⟩,_,rj,xj⟩ := bounds hj
  exact ⟨Nat.mul_le_mul lp lj, (Nat.mul_le_mul up.le uj.le).trans
    (by unfold Shape.n; apply le_of_eq;ring), MX53.rough_prod rp rj,xp.mul_left xj⟩

theorem k_mask {a b : Four} (f : Frame H (oneBox e) d) (hx : H ≤ X) (hu : X < 2*H)
    (hL : 2*(poly H 1200:ℝ) ≤ speed H) (hc : c ∈ bandPrimes X (poly H 1200))
    (hz : z ∈ oneLegs H X e a b) :
    (0 < pn z*X ∧ pn z*X ≤ H^8) ∧ (0 < pn z*X*c ∧ pn z*X*c ≤ H^8) := by
  have hb := f.big
  have cp := (mem_filter.mp hc).2.1.pos
  have cl : c ≤ H := by
    have h : (c:ℝ) ≤ 2*(poly H 1200:ℝ) := by
      exact_mod_cast (mem_Icc.mp (mem_filter.mp hc).1).2
    have he : (c:ℝ) ≤ H := (h.trans hL).trans
      ((rpow_le_rpow_of_exponent_le f.h.le (by norm_num : (1/1000000000:ℝ) ≤ 1)).trans_eq
        (rpow_one _))
    exact_mod_cast he
  have ht := k_labels hz
  have zp := (oneBox e).n.pos.trans_le ht.1
  have hl : (oneBox e).n.n ≤ H := (Nat.le_mul_of_pos_left _ (oneBox e).m.pos).trans f.vol
  have zc : pn z ≤ 4*H := ht.2.1.trans (Nat.mul_le_mul_left _ hl)
  have xp : 0 < X := by omega
  have hi : pn z*X*c ≤ H^8 := by
    apply (Nat.mul_le_mul (Nat.mul_le_mul zc hu.le) cl).trans
    rw [show 4*H*(2*H)*H = 8*H^3 by ring,show 8=5+3 by decide,pow_add]
    exact Nat.mul_le_mul_right _ ((show 5+3 ≤ 4^5 by decide).trans (Nat.pow_le_pow_left hb _))
  exact ⟨⟨by positivity,(Nat.le_mul_of_pos_right _ cp).trans hi⟩,by positivity,hi⟩


theorem k_center71 (w : Weil42) :
    ∀ᶠ H : ℕ in atTop, ∀ {e : MX48.Ax} {d X : ℕ},
      Frame H (oneBox e) d → FloorOK H (oneBox e) → H ≤ X → X < 2*H →
      ∀ a b : Four, Real.log H^600 * ‖MX70.cross H X d (oneBox e) (oneLegs H X e a b)‖ ≤
          MX69.V (oneBox e) d := by
  filter_upwards [MX70.strand70 w,eventualSaving,poly_range 1200] with H g hs hL
  intro e d X f hf hx hu a b
  let i := oneBox e
  let F := oneLegs H X e a b
  have hF : (F.card:ℝ) ≤ i.n.n := by
    apply Nat.cast_le.mpr
    unfold F
    rw [oneLegs,card_product]
    exact Nat.mul_le_mul (oneSize ..) (coreSize ..)
  have he : ((MX70.shortModes H i d).card:ℝ) ≤ 2*MX48.cut H := by
    rw [MX70.shortModes,MX49.Tile.card_freq,Nat.cast_mul,Nat.cast_ofNat]
    have hp : 0 ≤ MX48.cut H := by unfold MX48.cut;positivity
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr f.first_info.2.2.2.1).trans
      (Nat.floor_le hp)) (by positivity)
  have ht : 0 ≤ lineCost H i d := by unfold lineCost MX50.T;positivity
  have hp : 0 ≤ MX48.cut H := by unfold MX48.cut;positivity
  apply le_trans _ (expense f hs)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold MX70.cross
  refine pool _ (MX69.aux_count H X) (by positivity) (fun c hc => ?_)
  refine pool _ he (by positivity) (fun h hh => ?_)
  have cp := (mem_filter.mp hc).2.1
  rw [MX70.linear70 _ _ _ _ cp]
  refine pool _ hF (by positivity) (fun t ht => pool _ hF (by positivity) (fun z hz => ?_))
  obtain ⟨lt,ut,rt,xt⟩ := k_labels ht
  obtain ⟨⟨l₁,u₁⟩,l₂,u₂⟩ := k_mask f hx hu hL.2 hc hz
  exact convex cp ((g f hf hu lt ut rt xt l₁ u₁ hh).trans (MX71.fee f ut))
    ((g f hf hu lt ut rt xt l₂ u₂ hh).trans (MX71.fee f ut))

theorem singleBox71 (base : Foundations43) (arith : Arithmetic47) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Single H e)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q)
        (a a' : Four) (T : Finset ℕ) (b : ℕ → ℝ),
        (∀ m ∈ T, (oneBox e).m.n ≤ m ∧ m ≤ 4*(oneBox e).m.n) →
        let i := oneBox e
        let F := oneLegs H X e a a'
        let S := MX48.band Q d
        let C := poly H 1200
        (∑ q ∈ S, |MX69.row F X q T b|)^2 ≤
          S.card * (∑ m ∈ T, b m^2) * (40*Real.log C) *
          (D*MX69.V i d/Real.log H^600) := by
  obtain ⟨D,hd,h⟩ := k_main70 base arith refs ls sw B
  refine ⟨D+2,by positivity,?_⟩
  filter_upwards [h,k_center71 refs.weil,MX49.small B,poly_range 1200] with H h g hs hL
  intro e Q d X w hm hq hb hx hu hX a a' T b hT i F S C
  obtain ⟨f⟩ := w.make hs hm hq hb
  have he := h w hm hq hb hx hu hX a a' T b hT
  have h0 : 0 < Real.log H := Real.log_pos f.h
  have hh : -(MX70.cross H X d i F).re ≤ MX69.V i d/Real.log H^600 := by
    apply (neg_le_abs _).trans
    apply (Complex.abs_re_le_norm _).trans
    exact (le_div_iff₀' (by positivity)).mpr (g f w.physical.1 hx hu a a')
  have hc : 0 ≤ Real.log C := Real.log_nonneg (by exact_mod_cast (show 1 ≤ C from hL.1))
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change D*MX69.V i d / Real.log H^600 - 2*(MX70.cross H X d i F).re ≤ _
  rw [add_mul D,add_div,mul_div_assoc (2:ℝ)]
  linarith
end MX71.K1
