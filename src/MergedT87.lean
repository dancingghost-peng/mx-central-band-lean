import Projection86
/- Adapt the single-axis T proof of draft 71. Allow any subset on the
   K axis, keep a complete rough interval on J, and separate data from
   the particular choice of four axes. No assertion about the K mean. -/
section
open Finset Filter
open MX71 (oneBox)
noncomputable section
namespace MX87T
open MX MX66 MX66G MX66J
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {u : Bool} {h : ℤ}
open MX19
open MX48 (tile low)
variable {W l a b m : ℕ} {hw : 0 < W} {κ : Key} {x : Four} {t : ℕ}
open MX48 (rough cut)
open MX53 (Room few rough_prod)
open MX54 (high_room tlarge)
open MX55 (fiber_three size short_bound width_le)
open MX50 (width Divs)
variable {Q : Finset ℕ}
open MX48 (moduli bands band oriented Perm undo preserve invert)
open MX55 (active55 tileSum highTile activeTags)

open MX18 MX59 MX58 MX52A MX66P
structure Prepared (H : ℕ) (e : MX48.Ax) (d : ℕ) : Prop where
  ready : Nonempty (Frame H (oneBox e) d)
  physical : FloorOK H (oneBox e) ∧ (oneBox e).m.n*(oneBox e).n.n ≤ H ∧
    (oneBox e).k.n ≤ 4*(oneBox e).m.n

structure Rect87 where
  k : ℕ
  j : ℕ
  allowed : Finset ℕ

def onePart (H X : ℕ) (e : MX48.Ax) (a b : Rect87) : Finset UV :=
   ((core H X (low e).k a.k b.k).filter (· ∈ a.allowed)).image fun k => (k,1)

theorem oneOK (a b : Rect87) {p : UV} (hp : p ∈ onePart H X e a b) :
    ((oneBox e).k.n ≤ pk p ∧ pk p < 2*(oneBox e).k.n) ∧
      rough (cut H) (pk p) ∧ (pk p).Coprime X := by
  obtain ⟨k,hf,rfl⟩ := mem_image.mp hp
  have hk := (mem_filter.mp hf).1
  simp only [pk,mul_one]
  exact ⟨(bounds hk).1,(bounds hk).2.2⟩

theorem oneSize (H X : ℕ) (e : MX48.Ax) (a b : Rect87) :
    (onePart H X e a b).card ≤ (oneBox e).k.n :=
  card_image_le.trans ((card_filter_le ..).trans (coreSize ..))

def oneLegs (H X : ℕ) (e : MX48.Ax) (a b : Rect87) :=
   onePart H X e a b ×ˢ core H X (oneBox e).j a.j b.j

set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
theorem oneSquared {s₀ : Seeds32} (ref68 : References42) (ready68 : Ready42 s₀) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X L : ℕ} (_ : Prepared H e d)
        (_hm : ∀ q ∈ Q, Thin H B q) (_hq : ∀ q ∈ Q, 1 < q) (_hd : d ∈ bands Q)
        (hx : H ≤ X) (_ : X < 2*H) (_ : 0 < L) (hl : 2*(L:ℝ) ≤ speed H)
        (a b : Rect87),
      Nonempty (Frame H (oneBox e) d) ∧
      ∀ f : Frame H (oneBox e) d,
        let s := scene f (actual f X a.j b.j) hx (rad63 H (oneBox e) d L)
          (bandPrimes X L) (prime63 f hl X)
        (L:ℝ)*‖raw s (onePart H X e a b)‖^2 ≤ D*(s.N.n:ℝ)^4 := by
  obtain ⟨A,D,ha,hd,h⟩ := secondPriceP68 ref68 ready68
  have hp : 0 ≤ MX53.B := zero_le_one.trans MX53.bp
  refine ⟨64*(MX53.B^3*factor63 A D),by unfold factor63;positivity,?_⟩
  filter_upwards [h,MX49.small B] with H h hs
  intro e Q d X L w hm hq hband hx hu hl' hl a b
  refine ⟨w.ready,?_⟩
  intro f s
  have price := h f (actual f X a.j b.j) hx hu w.physical.1 w.physical.2.2 hl' hl
  have hsup : Support s (onePart H X e a b) :=
    support f a.j b.j hx _ _ _ _ (fun p hp => ⟨(oneOK a b hp).1,(oneOK a b hp).2.1⟩)
  have hj : s.S.card*s.K.n ≤ s.N.n := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ (coreSize ..)
  have he := transfer hsup (oneSize ..) hj
  have hr : s.R*(L*s.Q.n) ≤ 32*s.N.n := Nat.div_mul_le_self _ _
  have hjp := (oneBox e).jp
  apply rate (K:=(s.K.n:ℝ)) (J:=((oneBox e).j:ℝ)) (Q:=(s.Q.n:ℝ)) (R:=(s.R:ℝ))
    (by positivity) (by positivity) (by unfold factor63;positivity)
    (by exact_mod_cast (show s.N.n = s.K.n*(oneBox e).j from rfl))
    (by exact_mod_cast hr) (by positivity)
  apply he.trans
  rw [mul_assoc (MX53.B^3)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left price (by positivity)) (by positivity)


theorem logOne71 (base : Foundations43) (arith : MX86.RootInput) (ref68 : References42) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      let L := MX66.poly H 1200
      0 < L ∧ ∃ hl : 2*(L:ℝ) ≤ speed H,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Prepared H e d)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ bands Q)
        (hx : H ≤ X) (_ : X < 2*H) (a b : Rect87),
      Nonempty (Frame H (oneBox e) d) ∧
      ∀ f : Frame H (oneBox e) d,
        let s := scene f (actual f X a.j b.j) hx (rad63 H (oneBox e) d L)
          (bandPrimes X L) (prime63 f hl X)
        (Real.log H)^600 * ‖raw s (onePart H X e a b)‖ ≤ D*(s.N.n:ℝ)^2 := by
  let A := base.spectral.decomp.blocks
  let C := arith
  let T := (A.modes reg38).chain regular38 reg38 A.first40 (MX86.rootGood A C)
  obtain ⟨D,hd,h⟩ := oneSquared ref68 (A.ready42 T) B
  refine ⟨Real.sqrt (2*D),by positivity,?_⟩
  filter_upwards [h,poly_range 1200] with H h h'
  refine ⟨h'.1,h'.2,?_⟩
  intro e Q d X w hm hq hb hx hu a b
  obtain ⟨hf,he⟩ := h w hm hq hb hx hu h'.1 h'.2 a b
  exact ⟨hf,fun f => floorRate h'.1 hd (he f)⟩



end MX87T

end
section
open Finset Filter
open MX71 (oneBox)
noncomputable section
namespace MX87T.K1
open MX MX66G MX66J MX69
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
open DirichletCharacter
open MX54 (Ch prim LS)
open MX48 (Qs)
open MX66 (poly bandPrimes)
open MX53 (B)
open Real
variable {H X d c q : ℕ} {i : Shape}
theorem physical {e : MX48.Ax} (f : Frame H (oneBox e) d) (a b : Rect87) :
    Light (oneLegs H X e a b) (4*(oneBox e).n.n) := by
  intro z h
  let i := oneBox e
  obtain ⟨hp,hj⟩ := mem_product.mp h
  obtain ⟨⟨lp,up⟩,rp,_⟩ := oneOK a b hp
  obtain ⟨⟨lq,uq⟩,_,rq,_⟩ := bounds hj
  have lower : i.n.n ≤ pn z := Nat.mul_le_mul lp lq
  have upper : pn z ≤ 4*i.n.n :=
    (Nat.mul_le_mul up.le uq.le).trans (by unfold Shape.n;dsimp [i];apply le_of_eq;ring)
  have hn := i.n.pos.trans_le lower
  have hn' : i.n.n ≤ H := (Nat.le_mul_of_pos_left _ i.m.pos).trans f.vol
  have hl : 4*H ≤ H^3 := by
    have := f.big
    rw [pow_succ]; exact Nat.mul_le_mul_right H (by nlinarith)
  have ht := MX53.few f.h hn (show pn z ≤ H^3 by omega) (MX53.rough_prod rp rq)
  refine ⟨mem_Icc.mpr ⟨hn,upper⟩,(Nat.cast_le.mpr (fiberN _ hn)).trans ?_⟩
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) ht 2

theorem zero69 (ls : LS) (sw : ∀ᶠ H in atTop, AP H) :
    ∀ᶠ H : ℕ in atTop, ∀ {X d : ℕ} {e : MX48.Ax},
    Frame H (oneBox e) d → H ≤ X → X < 2*H → ∀ a b : Rect87,
    Real.log H^2798 * ‖firstZero H X d (oneBox e) (oneLegs H X e a b)‖ ≤
      16000 * B^4 * V (oneBox e) d := by
  filter_upwards [rooms sw] with H h
  intro X d e f hx hu a b
  exact budget ls f h hx hu (onePart H X e a b) a.j b.j (oneSize ..) (physical f a b)

theorem residual69 (ls : LS) (sw : ∀ᶠ H in atTop, AP H) :
    ∀ᶠ H : ℕ in atTop, ∀ {X d : ℕ} {e : MX48.Ax},
    Frame H (oneBox e) d → H ≤ X → X < 2*H → ∀ a b : Rect87,
    let i := oneBox e
    let F := oneLegs H X e a b
    Real.log H^2798 * ‖(dispersion H X d i F:ℂ) - remainder H X d i F‖ ≤
      16000 * MX53.B^4 * V i d := by
  filter_upwards [zero69 ls sw] with H h
  intro X d e f hx hu a b i F
  rw [split_table f,add_sub_cancel_right]
  exact h f hx hu a b

theorem aux_cp {e : MX48.Ax} {a b : Rect87} (hH : 1 < (H:ℝ))
    (hl : 2*(poly H 1200:ℝ) ≤ MX66.speed H) (hc : c ∈ bandPrimes X (poly H 1200)) :
    ∀ t ∈ oneLegs H X e a b, (pn t).Coprime c := by
  intro t ht
  obtain ⟨hp,hj⟩ := mem_product.mp ht
  have h₁ := (oneOK a b hp).2.1
  obtain ⟨_,h₂,h₃,_⟩ := bounds hj
  have hk : 0 < pk t.1 := (oneBox e).k.pos.trans_le (oneOK a b hp).1.1
  have hn : 1 < pn t := h₂.trans_le (Nat.le_mul_of_pos_left _ hk)
  have hlim : (c:ℝ) ≤ MX48.cut H := (MX66.band_size hl c hc).trans
    (Real.rpow_le_rpow_of_exponent_le hH.le (by norm_num : (1/1000000000:ℝ) ≤ 13/100))
  exact MX49.short_cp hn (MX53.rough_prod h₁ h₃) (mem_filter.mp hc).2.1.pos (Nat.le_floor hlim)

theorem first_table {e : MX48.Ax} (f : Frame H (oneBox e) d)
    (hl : 2*(poly H 1200:ℝ) ≤ MX66.speed H) (a a' : Rect87)
    (T : Finset ℕ) (b : ℕ → ℝ) (hT : ∀ m ∈ T, (oneBox e).m.n ≤ m ∧ m ≤ 4*(oneBox e).m.n)
    {Q : Finset ℕ} (hq : ∀ q ∈ Q, 1 < q) (hx : ∀ q ∈ Q, X.Coprime q) :
    let S := MX48.band Q d
    let F := oneLegs H X e a a'
    ((bandPrimes X (poly H 1200)).card:ℝ) * (∑ q ∈ S, |row F X q T b|)^2 ≤
      S.card * (((∑ m ∈ T, b m^2)*(2*poly H 1200:ℝ)) *
        dispersion H X d (oneBox e) F) := by
  intro S F
  have hs : S ⊆ modSet X d := fun q h =>
    mem_filter.mpr ⟨(mem_erase.mp (MX48.qspan hq h).1).2,(hx _ (mem_filter.mp h).1).symm⟩
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun q => |row F X q T b|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at h
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
  rw [mul_left_comm,mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold dispersion
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (fun q _ _ => mul_nonneg (by positivity) (pay_nn ..)))
  apply sum_le_sum
  intro q hq'
  have hh := (mem_filter.mp hq').1
  exact first_q F T b (zero_lt_one.trans (hq _ hh)) (hx _ hh)
    (MX48.qspan hq hq').2 hT (fun c h => aux_cp f.h hl h)

theorem bridge69 (ls : LS) (sw : ∀ᶠ H in atTop, AP H) :
    ∀ᶠ H : ℕ in atTop, ∀ {X d : ℕ} {e : MX48.Ax},
    Frame H (oneBox e) d → H ≤ X → X < 2*H → ∀ a a' : Rect87,
    ∀ (T : Finset ℕ) (b : ℕ → ℝ), (∀ m ∈ T, (oneBox e).m.n ≤ m ∧ m ≤ 4*(oneBox e).m.n) →
    ∀ {Q : Finset ℕ}, (∀ q ∈ Q, 1 < q) → (∀ q ∈ Q, X.Coprime q) →
    let i := oneBox e
    let C := poly H 1200
    let S := MX48.band Q d
    let F := oneLegs H X e a a'
    (∑ q ∈ S, |row F X q T b|)^2 ≤
      S.card * (∑ m ∈ T, b m^2) * (40*Real.log C) *
        (allowance H i d + (remainder H X d i F).re) := by
  filter_upwards [zero69 ls sw,supply69,MX66.poly_range 1200] with H h hs hl
  intro X d e f hx hu a a' T b hT Q hq hX i C S F
  let P := (bandPrimes X C).card
  let D := dispersion H X d i F
  have hd : 0 ≤ D := sum_nonneg fun _ _ => pay_nn .. 
  have hm : 0 < Real.log H := Real.log_pos f.h
  have hz : ‖firstZero H X d i F‖ ≤ allowance H i d :=
    (le_div_iff₀ (by positivity : 0 < Real.log H^2798)).mpr
      ((mul_comm _ _).le.trans (h f hx hu a a'))
  have ht : D ≤ allowance H i d + (remainder H X d i F).re := by
    have he := congrArg Complex.re (split_table f F X)
    rw [Complex.ofReal_re,Complex.add_re] at he
    exact he.le.trans (add_le_add (Complex.re_le_norm _ |>.trans hz) le_rfl)
  obtain ⟨hp,hc⟩ := hs X hx hu
  have hp' : 0 < (P:ℝ) := Nat.cast_pos.mpr hp
  have lc : 0 ≤ Real.log C := log_nonneg (by exact_mod_cast hl.1)
  apply le_of_mul_le_mul_left _ hp'
  apply (first_table f hl.2 a a' T b hT hq hX).trans
  calc
    _ ≤ (S.card:ℝ)*(((∑ m ∈ T, b m^2)*(2*(20*Real.log C*P))) * D) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hd
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hc (by norm_num)
    _ = (P:ℝ)*((S.card:ℝ)*(∑ m ∈ T, b m^2)*(40*Real.log C)*D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity)) hp'.le

theorem decompose {e : MX48.Ax} {d : ℕ} (f : Frame H (oneBox e) d)
    (hl : 2*(MX66.poly H 1200:ℝ) ≤ MX66.speed H) (a b : Rect87) (X : ℕ) :
    let i := oneBox e
    let F := oneLegs H X e a b
    remainder H X d i F = collect H X d i F off + collect H X d i F correction := by
  intro i F
  unfold remainder collect
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro c hc
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have h0 := f.location.1
  have := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hp : 0 < c ∧ 0 < q := ⟨(mem_filter.mp hc).2.1.pos,by omega⟩
  have : NeZero c := ⟨hp.1.ne'⟩
  have : NeZero q := ⟨hp.2.ne'⟩
  rw [←mul_add,highSum,dif_pos hp]
  congr 1
  have hh := expand (q:=q) (testHigh i X q) (show ∀ t ∈ F, (pn t).Coprime c from aux_cp f.h hl hc)
  apply hh.trans
  rw [adjusted,separate,correction]
  ring

theorem first69 (ls : LS) (sw : SiegelWalfisz) :
    ∀ᶠ H : ℕ in atTop, ∀ {X d : ℕ} {e : MX48.Ax},
    Frame H (oneBox e) d → H ≤ X → X < 2*H → ∀ a a' : Rect87,
    ∀ (T : Finset ℕ) (b : ℕ → ℝ), (∀ m ∈ T, (oneBox e).m.n ≤ m ∧ m ≤ 4*(oneBox e).m.n) →
    ∀ {Q : Finset ℕ}, (∀ q ∈ Q, 1 < q) → (∀ q ∈ Q, X.Coprime q) →
    let i := oneBox e
    let C := poly H 1200
    let S := MX48.band Q d
    let F := oneLegs H X e a a'
    (∑ q ∈ S, |row F X q T b|)^2 ≤
      S.card * (∑ m ∈ T, b m^2) * (40*Real.log C) *
        (allowance H i d + (collect H X d i F off + collect H X d i F correction).re) := by
  filter_upwards [bridge69 ls (localAP sw),MX66.poly_range 1200] with H h hl
  intro X d e f hx hu a a' T b hT Q hq hX i C S F
  have ht := h f hx hu a a' T b hT hq hX
  have he : remainder H X d i F = collect H X d i F off + collect H X d i F correction :=
    decompose f hl.2 a a' X
  rw [← he]
  exact ht


end MX87T.K1

end
section
open Finset Filter
open MX71 (oneBox)
noncomputable section
namespace MX87T.K1
open MX MX66 MX66G MX66J MX70
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 21000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {h : ℤ} {t z : UVJ}
open MX52A
open MX53 (B)
def k_board (f : Frame H (oneBox e) d) (a b : Rect87) (hx : H ≤ X)
    (hL : 2*(L:ℝ) ≤ speed H) :=
  scene f (actual f X a.j b.j) hx (rad63 H (oneBox e) d L) (bandPrimes X L) (prime63 f hL X)

theorem k_link (f : Frame H (oneBox e) d) (a b : Rect87) (hx : H ≤ X)
    (hl : 0 < L) (hL : 2*(L:ℝ) ≤ speed H) :
    let s := k_board f a b hx hL
    trunc s (oneLegs H X e a b) = MX70.factor s * MX66G.raw s (onePart H X e a b) := by
  intro s
  apply reorder
  intro c hc t ht p hp j hj
  have hlc : L ≤ c := (mem_Icc.mp (mem_filter.mp (show c ∈ bandPrimes X L from hc)).1).1
  obtain ⟨⟨lp,up⟩,rp,xp⟩ := oneOK a b hp
  obtain ⟨⟨_,uj⟩,bj,rj,_⟩ := bounds (show j ∈ core H X (oneBox e).j a.j b.j from hj)
  have hi : 1 < pk p*j := bj.trans_le (Nat.le_mul_of_pos_left _ ((oneBox e).k.pos.trans_le lp))
  have ht' : pn t ≤ 4*(oneBox e).n.n := (mem_Icc.mp ((MX87T.K1.physical f a b t ht).1)).2
  have hj' : pk p*j ≤ 4*(oneBox e).n.n :=
    (Nat.mul_le_mul up.le uj.le).trans (by unfold Shape.n;apply le_of_eq;ring)
  exact ⟨hl.trans_le hlc,fun hr hq h =>
    guard63 hr hlc hl rfl hq ht' hj' f.location.2.1 hi (MX53.rough_prod rp rj) xp h⟩

theorem k_scale (f : Frame H (oneBox e) d) (a b : Rect87) (hx : H ≤ X)
    (hl : 0 < L) (hL : 2*(L:ℝ) ≤ speed H) {D : ℝ}
    (h : (Real.log H)^600 * ‖MX66G.raw (k_board f a b hx hL) (onePart H X e a b)‖ ≤
        D*((oneBox e).n.n:ℝ)^2) :
    (Real.log H)^600 * ‖trunc (k_board f a b hx hL) (oneLegs H X e a b)‖ ≤
        D*MX69.V (oneBox e) d := by
  have he := k_link f a b hx hl hL
  dsimp only at he
  rw [he,norm_mul,MX70.factor,norm_div,Complex.norm_natCast,Complex.norm_natCast,mul_left_comm]
  unfold MX69.V
  rw [mul_left_comm D]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem k_remainder (f : Frame H (oneBox e) d) (a b : Rect87) (hx : H ≤ X)
    (hL : 2*(poly H 1200:ℝ) ≤ speed H) (p : Prep H MX52.order) (F : Finset UVJ) :
    let s := k_board f a b hx hL
    ‖MX69.collect H X d (oneBox e) F MX69.off - trunc s F‖ ≤
    s.C.card*((mods s).card*(F.card*(F.card*firstLoss H))) := by
  intro s
  apply fifo s.C
  intro c _
  apply fifo (mods s)
  intro q hq
  rw [show s.Q = Qs d from rfl,←mul_sub,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (MX50.shape_le (Qs d) q)).trans
  unfold MX69.off
  apply fifo F
  intro t _
  apply fifo F
  intro z _
  split_ifs
  · rw [←trim]
    exact lowTail f p (show q ∈ MX69.modSet X d from hq) _
  simp only [sub_self,norm_zero]
  unfold firstLoss; positivity

theorem k_pcard (f : Frame H (oneBox e) d) (a b : Rect87) :
    (oneLegs H X e a b).card ≤ H := by
  rw [oneLegs,card_product]
  have ht : (oneBox e).n.n ≤ H := (Nat.le_mul_of_pos_left _ (oneBox e).m.pos).trans f.vol
  exact (Nat.mul_le_mul (oneSize ..) (coreSize ..)).trans ht

theorem k_tail (f : Frame H (oneBox e) d) (a b : Rect87) (hx : H ≤ X)
    (hl₀ : 0 < poly H 1200) (hL : 2*(poly H 1200:ℝ) ≤ speed H) (p : Prep H MX52.order) :
    let F := oneLegs H X e a b
    let s := k_board f a b hx hL
    ‖MX69.collect H X d (oneBox e) F MX69.off - trunc s F‖ ≤ 1 := by
  intro F s
  have hp := zero_lt_one.trans f.h
  have hl : 0 ≤ firstLoss H := by unfold firstLoss;positivity
  have hc : s.C.card ≤ H := cardC hl₀ f.h.le hL
  have hq : (mods s).card ≤ 5*H := by
    have ht : (mods s).card ≤ 5*s.Q.n :=
      (card_filter_le ..).trans (by rw [MX48.Scale.span,Nat.card_Icc]; have := s.hQ;omega)
    exact ht.trans (Nat.mul_le_mul_left 5 (qtop f))
  have hf : F.card ≤ H := k_pcard f a b
  apply (k_remainder f a b hx hL p F).trans
  apply le_trans (b:=(H:ℝ)*((5*(H:ℝ))*(H*(H*firstLoss H))))
  · change (s.C.card:ℝ)*((mods s).card*(F.card*(F.card*firstLoss H))) ≤ _
    have hq' : ((mods s).card:ℝ) ≤ 5*H := by exact_mod_cast hq
    gcongr
  rw [firstLoss,Real.rpow_neg hp.le,show (40:ℝ) = ((40:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hh : (4:ℝ) ≤ H := by exact_mod_cast f.big
  have h : (5:ℝ) ≤ (H:ℝ)^36 := (show (5:ℝ) ≤ 4^36 by norm_num).trans (by gcongr)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ (H:ℝ)^4)]

theorem k_diag70 (f : Frame H (oneBox e) d) (a b : Rect87)
    (divs : MX50.Divs H) (budget : Save H) (hu : X < 2*H) :
    Real.log H^600*‖MX69.collect H X d (oneBox e) (oneLegs H X e a b) diagonal‖ ≤
      MX69.V (oneBox e) d := by
  let i := oneBox e
  let F := oneLegs H X e a b
  have hc : F.card ≤ i.n.n := by
    unfold F oneLegs
    rw [card_product]
    exact Nat.mul_le_mul (oneSize ..) (coreSize ..)
  have hn : ∀ t ∈ F, 1 < pn t ∧ (pn t).Coprime X := by
    intro t ht
    obtain ⟨hp,hj⟩ := mem_product.mp ht
    obtain ⟨⟨lp,_⟩,_,xp⟩ := oneOK a b hp
    obtain ⟨_,bj,_,xj⟩ := bounds hj
    exact ⟨bj.trans_le (Nat.le_mul_of_pos_left _ (i.k.pos.trans_le lp)),xp.mul_left xj⟩
  have ht := one_aux f divs hu (MX87T.K1.physical f a b) hc hn
  have hg : 0 ≤ MX50.T H := by unfold MX50.T; positivity
  apply le_trans _ (scalar f budget)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [MX69.collect]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (MX69.aux_count H X) (by positivity))
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ _ => ht

theorem k_total (f : Frame H (oneBox e) d) (a b : Rect87) (hx : H ≤ X)
    (hl : 0 < poly H 1200) (hL : 2*(poly H 1200:ℝ) ≤ speed H) (p : MX52A.Prep H MX52.order)
    (ht : Real.log H^600 ≤ (H:ℝ)^(53/100:ℝ)) {D : ℝ}
    (h : (Real.log H)^600 * ‖MX66G.raw (k_board f a b hx hL) (onePart H X e a b)‖ ≤
        D*((oneBox e).n.n:ℝ)^2) :
    Real.log H^600 * ‖MX69.collect H X d (oneBox e) (oneLegs H X e a b) MX69.off‖ ≤
      (D+1)*MX69.V (oneBox e) d := by
  have h1 := k_tail f a b hx hl hL p
  dsimp only at h1
  have h2 := k_scale f a b hx hl hL h
  have h3 := (norm_le_norm_sub_add _ _).trans (add_le_add_left h1 _)
  rw [add_mul,one_mul,add_comm (D*_)]
  apply (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ Real.log H^600)).trans
  rw [mul_add,mul_one]
  exact add_le_add (ht.trans (volume f)) h2

theorem k_off70 (base : Foundations43) (arith : MX86.RootInput) (ref68 : References42) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Prepared H e d)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (a b : Rect87),
      Nonempty (Frame H (oneBox e) d) ∧
      Real.log H^600 * ‖MX69.collect H X d (oneBox e) (oneLegs H X e a b) MX69.off‖ ≤
        D*MX69.V (oneBox e) d := by
  obtain ⟨D,hd,h⟩ := MX87T.logOne71 base arith ref68 B
  refine ⟨D+1,by positivity,?_⟩
  filter_upwards [h, MX52A.prep (le_refl MX52.order),
    grow (by norm_num : (0:ℝ) < 53/100) 1 600] with H h p hg
  intro e Q d X w hM hq hd hx hu a b
  rw [one_mul, Real.rpow_zero,mul_one] at hg
  obtain ⟨hl,hL,h⟩ := h
  obtain ⟨⟨f⟩,h⟩ := h w hM hq hd hx hu a b
  exact ⟨⟨f⟩,k_total f a b hx hl hL p hg (h f)⟩

end MX87T.K1

end
section
open Finset Filter
open MX71 (oneBox)
noncomputable section
namespace MX87T.K1
open MX MX66 MX66G MX66J MX70
open MX48 (Qs)
open scoped FourierTransform Classical
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 21000
variable {H d X q n k j c L : ℕ} {s : MX66.Scene} {r : ℤ}
open MX19.Estimate.Spec Real
variable {i : Shape} {e : MX48.Ax} {h : ℤ} {t z : UVJ}
theorem k_route70 (base : Foundations43) (arith : MX86.RootInput) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Prepared H e d)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q)
        (a a' : Rect87) (T : Finset ℕ) (b : ℕ → ℝ),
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
  filter_upwards [h,MX87T.K1.first69 ls sw,save,MX50.divs,poly_range 1200,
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

theorem k_finite70 (base : Foundations43) (arith : MX86.RootInput) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Prepared H e d)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q)
        (a a' : Rect87) (T : Finset ℕ) (b : ℕ → ℝ),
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
    (hx : H ≤ X) (hu : X < 2*H) (a b : Rect87) :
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

theorem k_main70 (base : Foundations43) (arith : MX86.RootInput) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Prepared H e d)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q)
        (a a' : Rect87) (T : Finset ℕ) (b : ℕ → ℝ),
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
  obtain ⟨f⟩ := w.ready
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

theorem k_labels {a b : Rect87} (ht : t ∈ oneLegs H X e a b) :
    (oneBox e).n.n ≤ pn t ∧ pn t ≤ 4*(oneBox e).n.n ∧
    MX48.rough (MX48.cut H) (pn t) ∧ (pn t).Coprime X := by
  obtain ⟨hp,hj⟩ := mem_product.mp ht
  obtain ⟨⟨lp,up⟩,rp,xp⟩ := oneOK a b hp
  obtain ⟨⟨lj,uj⟩,_,rj,xj⟩ := bounds hj
  exact ⟨Nat.mul_le_mul lp lj, (Nat.mul_le_mul up.le uj.le).trans
    (by unfold Shape.n; apply le_of_eq;ring), MX53.rough_prod rp rj,xp.mul_left xj⟩

theorem k_mask {a b : Rect87} (f : Frame H (oneBox e) d) (hx : H ≤ X) (hu : X < 2*H)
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


open MX71 (eventualSaving lineCost expense convex pool)
theorem k_center71 (w : Weil42) :
    ∀ᶠ H : ℕ in atTop, ∀ {e : MX48.Ax} {d X : ℕ},
      Frame H (oneBox e) d → FloorOK H (oneBox e) → H ≤ X → X < 2*H →
      ∀ a b : Rect87, Real.log H^600 * ‖MX70.cross H X d (oneBox e) (oneLegs H X e a b)‖ ≤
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

theorem singleBox71 (base : Foundations43) (arith : MX86.RootInput) (refs : References42)
    (ls : MX54.LS) (sw : MX69.SiegelWalfisz) (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ H : ℕ in atTop,
      ∀ {e : MX48.Ax} {Q : Finset ℕ} {d X : ℕ} (_ : Prepared H e d)
        (_ : ∀ q ∈ Q, Thin H B q) (_ : ∀ q ∈ Q, 1 < q) (_ : d ∈ MX48.bands Q)
        (_ : H ≤ X) (_ : X < 2*H) (_ : ∀ q ∈ Q, X.Coprime q)
        (a a' : Rect87) (T : Finset ℕ) (b : ℕ → ℝ),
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
  obtain ⟨f⟩ := w.ready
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
end MX87T.K1

end

#print axioms MX87T.K1.singleBox71

